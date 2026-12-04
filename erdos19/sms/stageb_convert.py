#!/usr/bin/env python3
"""Stage-B converter for the EFL (13,55) SMS certificate pipeline.

Implements the converter spec of 进展-03.md §3.4 (formats pinned by the
2026-11-30 observation run):

  combined.cnf  =  L_13_55.cnf  (base formula, stage0 / formula_stats.py)
                +  sb clauses   (symmetry-breaking clauses logged by smsg
                                 via --symClauses, translated from signed
                                 bipartite-edge-pair notation to DIMACS)
                +  added clauses (propagator-learned clauses logged via
                                 --print-added-clauses, already DIMACS)

The stage-A internal DRAT trace is NOT an input: stage B re-proves the
combined formula UNSAT with plain CaDiCaL, emitting a fresh standard
DRAT (see 进展-03 §3.4 and 进展-06). The combined CNF produced here is
the input of that independent verification chain (CaDiCaL + drat-trim),
and the sb permutation side is certified separately in stage C.

Truncated tails: if smsg was killed mid-write, the sb file can end in
a partial line and the added file in an unterminated clause (both
observed in the killed 2026-11-30 observation run). A malformed FINAL
line/clause of a file that does not end with a newline is dropped and
counted in the manifest (truncated_tail_dropped /
dropped_tail_literals); any other malformed input aborts. A cleanly
finished stage A must show 0 dropped -- nonzero means stage A did not
finish cleanly and stage B must not start (进展-06 handover list).

Variable map: sb literals are signed pairs (u,v) over the bipartite
vertex set 0..n1+n2-1. The DIMACS variable of a pair is the SMS
builder's edge variable var_edge(u,v) (pysms GraphEncodingBuilder:
edge variables are ids 1..C(n1+n2,2), assigned in combinations()
lexicographic order). The map is taken from the actual builder object
(built through the exact formula_stats.py path, same extra args as the
stage-A run) AND cross-checked against the closed form

    var_edge(u,v) = 67u - u(u-1)/2 + (v-u)        (n = 68, u < v)

for every pair; any mismatch aborts. For (13,55) the map must satisfy
max edge var = 2278 and builder vars = 77738 (== --min-intersection-var
2279 - 1, the value seen on the live smsg command line, 进展-05 §3).

Usage:
  python3 stageb_convert.py \
      --sb sb_13_55.txt --added added_13_55.txt --base L_13_55.cnf \
      --out combined_13_55.cnf [--extra-out sb_clauses.cnf] \
      [--manifest combined_13_55.manifest.json] \
      [--dump-map var_map_13_55.json] [--map var_map_13_55.json] \
      [--sb-limit N]

Environment: SMS_SRC points at the SMS v1.0.0 tree (as in
formula_stats.py); PYTHONPATH must include it unless --map is given
(and pysms is otherwise importable). No upstream code is modified.
"""
import argparse
import hashlib
import json
import os
import re
import sys
import time

PAIR_RE = re.compile(r"([+-]?)\((\d+)\s*,\s*(\d+)\)")


def sha256_file(path, bufsize=1 << 20):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(bufsize)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def closed_form_edge_var(u, v, n):
    """var_edge(u,v) for u<v under combinations() lexicographic order."""
    return (n - 1) * u - u * (u - 1) // 2 + (v - u)


def build_var_map(n1, n2, extra):
    """Build the EFL builder exactly as formula_stats.py does and read
    off its edge-variable table; cross-check with the closed form.
    Returns (map_dict, nvars) with map_dict[(u,v)] = var for u<v."""
    from pysms.incidince_matrix_builder import getParserIncidence
    parser = getParserIncidence()
    parser.add_argument("--intersectionMinDegree", type=int)
    parser.add_argument("--intersectionMinDegreeLarge", type=int)
    parser.add_argument("--selectCriticalSubgraph", type=int)
    parser.add_argument("--differentNeighborhood", action="store_true")
    parser.add_argument("--critical", action="store_true")
    parser.add_argument("--hindman", action="store_true")
    parser.add_argument("--maxClosedNeighborhood", type=int)
    parser.add_argument("--neighborhoodMaximal", action="store_true")
    parser.add_argument("--deactivateCovering", action="store_true", default=False)
    parser.add_argument("--vizing", type=int)
    parser.add_argument("--minDegreeAtmost", type=int)
    argv = ["--n1", str(n1), "--n2", str(n2)] + (extra.split() if extra else [])
    args = parser.parse_args(argv)

    src = os.environ.get("SMS_SRC", os.path.join(os.path.dirname(os.path.abspath(__file__)), "upstream"))
    sys.path.insert(0, os.path.join(src, "encodings"))
    from efl import EFL
    b = EFL(args.n1, args.n2, staticInitialPartition=args.static_partition)
    b.add_constraints_by_arguments(args)

    n = n1 + n2
    table = {}
    for u in range(n):
        for v in range(u + 1, n):
            var = b.varEdgeTable[u][v]
            cf = closed_form_edge_var(u, v, n)
            if var != cf:
                raise RuntimeError(
                    f"var map mismatch: builder var_edge({u},{v})={var} != closed form {cf}")
            table[(u, v)] = var
    return table, b.nextId - 1


def load_var_map(path):
    with open(path) as fh:
        d = json.load(fh)
    table = {}
    for key, var in d["map"].items():
        u, v = key.split(",")
        table[(int(u), int(v))] = int(var)
    return table, d["nvars"], d


def _ends_with_newline(path):
    with open(path, "rb") as fh:
        fh.seek(0, 2)
        if fh.tell() == 0:
            return True
        fh.seek(-1, 2)
        return fh.read(1) == b"\n"


def convert_sb(sb_path, out_fh, table, n_vertices, limit=0):
    """Translate sb lines to DIMACS clauses written to out_fh.
    Returns stats dict. Aborts (ValueError) on any malformed line,
    EXCEPT a malformed final line in a file that does not end with a
    newline: that is the truncated tail of a killed writer (observed in
    the 2026-11-30 observation run, killed mid-line by pkill). It is
    dropped and counted in stats['truncated_tail_dropped']; a cleanly
    finished stage A must show 0 there (see 进展-06 handover list)."""
    stats = {"lines": 0, "clauses": 0, "literals": 0, "empty_clauses": 0,
             "max_clause_len": 0, "perms_ok": 0, "max_var": 0,
             "truncated_tail_dropped": 0}
    full = list(range(n_vertices))
    ends_nl = _ends_with_newline(sb_path)

    def emit(line):
            stats["lines"] += 1
            clause_part, sep, perm_part = line.partition(";")
            if not sep:
                raise ValueError(f"sb line {stats['lines']}: missing ';'")
            lits = []
            pos = 0
            for m in PAIR_RE.finditer(clause_part):
                if clause_part[pos:m.start()].strip():
                    raise ValueError(
                        f"sb line {stats['lines']}: unexpected text "
                        f"{clause_part[pos:m.start()]!r} in clause part")
                pos = m.end()
                sign, u, v = m.group(1), int(m.group(2)), int(m.group(3))
                if u == v or u >= n_vertices or v >= n_vertices:
                    raise ValueError(
                        f"sb line {stats['lines']}: bad pair ({u},{v})")
                var = table[(u, v) if u < v else (v, u)]
                lits.append(-var if sign == "-" else var)
                if var > stats["max_var"]:
                    stats["max_var"] = var
            if clause_part[pos:].strip():
                raise ValueError(
                    f"sb line {stats['lines']}: trailing text in clause part")
            perm = [int(x) for x in perm_part.split()]
            if sorted(perm) != full:
                raise ValueError(
                    f"sb line {stats['lines']}: witness is not a permutation "
                    f"of 0..{n_vertices - 1}")
            stats["perms_ok"] += 1
            if not lits:
                stats["empty_clauses"] += 1
            stats["clauses"] += 1
            stats["literals"] += len(lits)
            stats["max_clause_len"] = max(stats["max_clause_len"], len(lits))
            out_fh.write(" ".join(map(str, lits)) + " 0\n")

    with open(sb_path, "r", buffering=1 << 20) as fh:
        pending = None
        for raw in fh:
            line = raw.strip()
            if not line:
                continue
            if pending is not None:
                emit(pending)
                if limit and stats["clauses"] >= limit:
                    return stats
            pending = line
        if pending is not None:
            try:
                emit(pending)
            except ValueError:
                if ends_nl:
                    raise
                stats["lines"] += 1
                stats["truncated_tail_dropped"] += 1
    return stats


def iter_dimacs_clauses(path, nvars, label, tail_stats=None):
    """Stream clauses from a DIMACS-ish file (token stream split on 0).
    Yields lists of ints. Validates literal ranges. If tail_stats (a
    dict) is given, an unterminated final clause in a file that does
    not end with a newline is dropped as a killed writer's truncated
    tail and its literal count recorded in
    tail_stats['dropped_tail_literals'] instead of raising."""
    buf = []
    with open(path, "r", buffering=1 << 20) as fh:
        for line in fh:
            if line.startswith(("c", "p")):
                continue
            for tok in line.split():
                x = int(tok)
                if x == 0:
                    yield buf
                    buf = []
                else:
                    if abs(x) > nvars:
                        raise ValueError(
                            f"{label}: literal {x} exceeds nvars={nvars}")
                    buf.append(x)
    if buf and tail_stats is not None and not _ends_with_newline(path):
        tail_stats["dropped_tail_literals"] = len(buf)
        buf = []
    if buf:
        raise ValueError(f"{label}: unterminated clause at EOF")


def count_added(added_path, nvars, tail_stats):
    n = 0
    lits = 0
    for clause in iter_dimacs_clauses(added_path, nvars, "added", tail_stats):
        n += 1
        lits += len(clause)
    return n, lits


def read_base_header(base_path):
    with open(base_path, "r") as fh:
        for line in fh:
            if line.startswith("p"):
                parts = line.split()
                return int(parts[2]), int(parts[3])
            if line.startswith("c"):
                continue
            break
    raise ValueError("base: no 'p cnf' header found")


def copy_base_body(base_path, out_fh, nvars):
    """Copy base clauses verbatim (skipping comments/header), counting
    clauses via the token stream."""
    count = 0
    pending = 0  # tokens seen in current clause
    with open(base_path, "r", buffering=1 << 20) as fh:
        for line in fh:
            if line.startswith(("c", "p")):
                continue
            out_fh.write(line if line.endswith("\n") else line + "\n")
            for tok in line.split():
                x = int(tok)
                if x == 0:
                    count += 1
                    pending = 0
                else:
                    if abs(x) > nvars:
                        raise ValueError(f"base: literal {x} exceeds nvars={nvars}")
                    pending += 1
    if pending:
        raise ValueError("base: unterminated clause at EOF")
    return count


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n1", type=int, default=13)
    ap.add_argument("--n2", type=int, default=55)
    ap.add_argument("--extra", type=str, default="--selectCriticalSubgraph 14",
                    help="builder extra args of the stage-A run (formula identity)")
    ap.add_argument("--sb", required=True)
    ap.add_argument("--added", required=True)
    ap.add_argument("--base", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--extra-out", default=None,
                    help="also write the translated sb clauses alone here")
    ap.add_argument("--manifest", default=None)
    ap.add_argument("--dump-map", default=None)
    ap.add_argument("--map", dest="map_in", default=None,
                    help="load a dumped var map instead of building it")
    ap.add_argument("--sb-limit", type=int, default=0,
                    help="convert only the first N sb lines (tests)")
    a = ap.parse_args()
    t0 = time.time()

    n_vertices = a.n1 + a.n2
    if a.map_in:
        table, nvars, map_meta = load_var_map(a.map_in)
        # a dumped map is only trusted after the closed-form audit
        for (u, v), var in table.items():
            if var != closed_form_edge_var(u, v, n_vertices):
                raise RuntimeError(f"map file: var({u},{v})={var} fails closed-form audit")
        map_source = f"file:{a.map_in}"
    else:
        table, nvars = build_var_map(a.n1, a.n2, a.extra)
        map_source = "builder+closed-form"
        if a.dump_map:
            with open(a.dump_map, "w") as fh:
                json.dump({"n1": a.n1, "n2": a.n2, "nvars": nvars,
                           "map": {f"{u},{v}": var for (u, v), var in sorted(table.items())}},
                          fh)
    max_edge_var = max(table.values())
    if max_edge_var != n_vertices * (n_vertices - 1) // 2:
        raise RuntimeError(f"edge vars should top out at C({n_vertices},2), got {max_edge_var}")

    base_vars, base_clauses_hdr = read_base_header(a.base)
    if base_vars != nvars:
        raise RuntimeError(f"base header vars {base_vars} != builder vars {nvars}")

    # pass 1: sb -> temp extra file (kept if --extra-out)
    extra_path = a.extra_out or (a.out + ".sb.tmp")
    with open(extra_path, "w", buffering=1 << 20) as fh:
        sb_stats = convert_sb(a.sb, fh, table, n_vertices, a.sb_limit)
    if sb_stats["max_var"] > max_edge_var:
        raise RuntimeError("sb literal exceeds edge-var range")

    # pass 2: count added clauses
    added_tail = {}
    added_count, added_lits = count_added(a.added, nvars, added_tail)
    added_dropped = added_tail.get("dropped_tail_literals", 0)

    # pass 3: write combined (to temp, rename on success)
    tmp_out = a.out + ".tmp"
    with open(tmp_out, "w", buffering=1 << 20) as out:
        out.write("c combined CNF for stage B: base + symmetry-breaking + added clauses\n")
        out.write(f"c produced by stageb_convert.py from {os.path.basename(a.sb)} + "
                  f"{os.path.basename(a.added)} + {os.path.basename(a.base)}\n")
        # header written last in DIMACS order is not possible in a stream;
        # write a placeholder-width header: counts are exact by construction
        total = base_clauses_hdr + sb_stats["clauses"] + added_count
        out.write(f"p cnf {nvars} {total}\n")
        base_count = copy_base_body(a.base, out, nvars)
        if base_count != base_clauses_hdr:
            raise RuntimeError(f"base clause count {base_count} != header {base_clauses_hdr}")
        with open(extra_path, "r", buffering=1 << 20) as fh:
            while True:
                chunk = fh.read(1 << 20)
                if not chunk:
                    break
                out.write(chunk)
        for clause in iter_dimacs_clauses(a.added, nvars, "added", {}):
            out.write(" ".join(map(str, clause)) + " 0\n")
    os.replace(tmp_out, a.out)
    if not a.extra_out:
        os.unlink(extra_path)

    manifest = {
        "tool": "stageb_convert.py",
        "created": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "n1": a.n1, "n2": a.n2, "nvars": nvars,
        "var_map_source": map_source,
        "max_edge_var": max_edge_var,
        "inputs": {
            "base": {"path": a.base, "bytes": os.path.getsize(a.base),
                     "sha256": sha256_file(a.base), "clauses": base_count},
            "sb": {"path": a.sb, "bytes": os.path.getsize(a.sb),
                   "sha256": sha256_file(a.sb), **sb_stats},
            "added": {"path": a.added, "bytes": os.path.getsize(a.added),
                      "sha256": sha256_file(a.added),
                      "clauses": added_count, "literals": added_lits,
                      "dropped_tail_literals": added_dropped},
        },
        "output": {"path": a.out, "bytes": os.path.getsize(a.out),
                   "sha256": sha256_file(a.out),
                   "clauses": base_count + sb_stats["clauses"] + added_count},
        "elapsed_s": round(time.time() - t0, 2),
    }
    if a.manifest:
        with open(a.manifest, "w") as fh:
            json.dump(manifest, fh, indent=1)
    print(f"base clauses:  {base_count}")
    print(f"sb clauses:    {sb_stats['clauses']} "
          f"(literals {sb_stats['literals']}, max len {sb_stats['max_clause_len']}, "
          f"perms ok {sb_stats['perms_ok']}, empty {sb_stats['empty_clauses']})")
    print(f"added clauses: {added_count} (literals {added_lits})")
    if sb_stats["truncated_tail_dropped"] or added_dropped:
        print(f"WARNING: truncated tails dropped (sb lines "
              f"{sb_stats['truncated_tail_dropped']}, added literals "
              f"{added_dropped}) -- inputs came from a killed writer; "
              f"a cleanly finished stage A must show 0")
    print(f"combined:      {manifest['output']['clauses']} clauses, "
          f"{manifest['output']['bytes']} bytes -> {a.out}")
    print(f"elapsed: {manifest['elapsed_s']} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
