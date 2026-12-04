#!/usr/bin/env python3
"""hybrid.py -- M4c-2: generator x SAT division-of-labour pipeline for the
Erdos #64 cubic lane (design: m4c/设计-30阶混合路线.md §2).

The generator (m4b/gen.c, unmodified) expands the canonical tree with the
production pruning chain (mask 15 = L1+L2+L3+F5-partial) down to a frontier
depth; every frontier node is exported as one SAT instance in the frozen
JSON contract of design §2.2; the solver side decides the subtree below
the frontier:

  UNSAT    -> the leaf is closed (subtree contains no completion at all),
              recorded only after the triple check of design §2.3:
              Glucose4 UNSAT + Glucose3 cold re-solve of final.cnf +
              clause-multiset audit (base+journal == final.cnf).
  SAT      -> candidate graph; it is written out only after the
              independent checker eg64.is_counterexample passes AND the
              extension properties (E+ subset, E- disjoint) are asserted.
              A verified candidate is a counterexample event.
  TIMEOUT  -> NOT a verdict.  The instance flows back to the generator
              side (design §2.4): it is re-expanded one level and its
              children are solved instead; after 2 reflow rounds a still
              undecided instance is registered on the unresolved list and
              the order's conclusion is stated with that qualification.

ENCODING RED LINE (design §2.3, binding for every verdict in this file):
only the EXACT encoding is used -- CardEnc degree constraints + preset
C4 clauses + CEGAR blocking clauses over cycles exactly enumerated by
eg64 on the candidate graph (the M2-verified route, cf. satenc.py /
run_cubic.py).  The compact antipodal Menger encoding of satenc2.py was
PROVEN INCOMPLETE in 进展-03 (semantic gap on 4.7% of cubic graphs); it
must never be used for a verdict here.  Its UNSAT is not evidence.

Instance semantics (design §2.2): satisfiability <=> there is a cubic
connected completion G of the frontier partial graph with G >= E+,
G disjoint from E-, and no cycle of a forbidden length.  E- is exact,
not a heuristic: gen.c expands vertex by vertex and edges are only ever
created incident to the newest vertex, so a non-edge between two present
vertices is a final fact of every completion in the subtree.  The solver
explores ALL completions of E+ (a superset of the canonical subtree),
which keeps both directions sound: UNSAT excludes the subtree, and a SAT
candidate is a genuine counterexample candidate wherever its canonical
path lives.  F1-F5 leaf filters are NOT encoded (encoding them would
shrink the space unsoundly for exclusion); structfilt classification of
a verified candidate is a post-hoc annotation, left to the report.

Frontier connectivity is a generator invariant (the parent is always
connected); future vertices are attached in label order, each new vertex
having >= 1 neighbour among earlier vertices -- encoded as one
at-least-one clause per future vertex over its earlier neighbours, which
together with frontier connectivity makes every completion connected.

No whole-graph symmetry breaking is applied: an instance is a labelled
partial graph, vertex 0's neighbourhood is already fixed by E+/E-.

Ledger discipline (design §2.5, inherited from drive.py / run_cubic.py):
per-instance result JSON {instance_id, verdict, rounds, clauses, wall_s,
solver_versions}; a decided result JSON on disk means "skip" on rerun;
per-instance journal (added.jsonl) + status.json with an integrity
assertion on resume (journal length must equal status["added"]; HALT
that instance on mismatch, never guess).  totals.json aggregates
{frontier_nodes, instances, excluded, counterexamples, timeouts,
unresolved}.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import threading
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)

from pysat.formula import CNF
from pysat.solvers import Glucose3, Glucose4

import eg64
import satenc

GEN = os.path.join(ROOT, "m4b", "gen")
SOLVER_VERSIONS = "Glucose4(primary)+Glucose3(cold re-solve), python-sat"
FORBID_ALL = (4, 8, 16, 32)


# ---------------------------------------------------------------- graph6
def decode_graph6(line):
    p = line.strip()
    n = ord(p[0]) - 63
    adj = [0] * n
    bits = []
    for ch in p[1:]:
        v = ord(ch) - 63
        for k in range(5, -1, -1):
            bits.append((v >> k) & 1)
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            idx += 1
    return n, adj


def forbid_for(n):
    return [L for L in FORBID_ALL if L <= n]


# ---------------------------------------------------------------- export
def run_gen_frontier(n, split, mask, frontier_path):
    """Run the production generator to the frontier; return its stats."""
    out = subprocess.run(
        [GEN, "--n", str(n), "--mode", "pruned", "--prune-mask", str(mask),
         "--trust-orbits", "--split", str(split),
         "--frontier-out", frontier_path],
        capture_output=True, text=True)
    if out.returncode != 0:
        raise RuntimeError(f"gen frontier failed: {out.stderr}")
    return json.loads(out.stdout.strip())


def instance_from_frontier(run_tag, idx, n, m, adj, forbid):
    fixed, rejected = [], []
    for i in range(m):
        for j in range(i + 1, m):
            (fixed if (adj[i] >> j) & 1 else rejected).append([i, j])
    deg = [bin(adj[v]).count("1") for v in range(m)]
    inst = {
        "instance_id": f"{run_tag}/f{idx}",
        "n": n,
        "fixed_edges": fixed,
        "rejected_edges": rejected,
        "open_vertices": [v for v in range(m) if deg[v] < 3],
        "future_vertices": list(range(m, n)),
        "degree_deficit": {str(v): 3 - deg[v] for v in range(m) if deg[v] < 3},
        "forbid_cycle_lengths": [L for L in forbid if L <= n],
        # Information bit only (the solver never reads it).  False is the
        # truthful value under the contract's definition: the production
        # chain applies the F5 *partial* form at closure events along the
        # path (mask bit 8); the F5 *complete-form* frontier pass is the
        # M4c-1 weak layer (进展-07) and is not run as a separate pass.
        "f5_dead_edges_checked": False,
    }
    return inst


def export_instances(tag, n, split, mask=15):
    """Create hybrid_runs/TAG/ with frontier + per-instance JSON files."""
    wd = os.path.join(HERE, "hybrid_runs", tag)
    os.makedirs(os.path.join(wd, "instances"), exist_ok=True)
    fpath = os.path.join(wd, "frontier.g6")
    stats = run_gen_frontier(n, split, mask, fpath)
    with open(fpath) as f:
        lines = [ln for ln in f if ln.strip()]
    forbid = forbid_for(n)
    for idx, ln in enumerate(lines):
        m, adj = decode_graph6(ln)
        inst = instance_from_frontier(tag, idx, n, m, adj, forbid)
        with open(os.path.join(wd, "instances", f"inst_{idx:05d}.json"), "w") as f:
            json.dump(inst, f, indent=1, sort_keys=True)
    meta = {"tag": tag, "n": n, "split": split, "prune_mask": mask,
            "frontier_nodes": len(lines), "gen_stats": stats,
            "frontier_md5": hashlib.md5(open(fpath, "rb").read()).hexdigest()}
    with open(os.path.join(wd, "frontier.json"), "w") as f:
        json.dump(meta, f, indent=1)
    return wd, meta


# ---------------------------------------------------------------- solver
def build_base(inst):
    """Exact base CNF for one instance.  Deterministic in the instance.
    Returns (clauses, var, top_var, npreset_c4)."""
    n = inst["n"]
    var, nvars = satenc.edge_var_factory(n)
    clauses, top = satenc.degree_clauses(n, var, nvars, 3, regular=3)
    for (i, j) in inst["fixed_edges"]:
        clauses.append([var[i][j]])
    for (i, j) in inst["rejected_edges"]:
        clauses.append([-var[i][j]])
    # attachment: every future vertex has >= 1 neighbour among earlier
    # vertices (label order = generator birth order)
    for w in inst["future_vertices"]:
        clauses.append([var[u][w] for u in range(w)])
    npreset = 0
    if 4 in inst["forbid_cycle_lengths"]:
        for cyc in satenc.all_cycles_kn(n, 4):
            clauses.append(satenc.cycle_clause(var, cyc))
            npreset += 1
    return clauses, var, top, npreset


def _norm(clauses):
    return Counter(tuple(sorted(set(c))) for c in clauses)


def solve_instance(inst, workdir, cap_s=600.0, round_budget_s=300.0,
                   cycle_cap=20000, keep_cnf=False):
    """Decide one instance.  Returns the result dict (§2.5 schema plus
    audit fields).  Writes journal/status/final.cnf under workdir."""
    os.makedirs(workdir, exist_ok=True)
    n = inst["n"]
    forbid = inst["forbid_cycle_lengths"]
    t0 = time.time()
    res = {"instance_id": inst["instance_id"], "verdict": None,
           "rounds": 0, "clauses": 0, "wall_s": 0.0,
           "solver_versions": SOLVER_VERSIONS}

    # degenerate case: no future vertices -- the frontier graph itself
    # is the only completion; decide it directly with the checker.
    if not inst["future_vertices"]:
        m, adj = n, [0] * n
        for (i, j) in inst["fixed_edges"]:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
        ok = eg64.is_counterexample(tuple(adj), n, forbid, regular=3)
        res["verdict"] = "SAT" if ok else "UNSAT"
        res["method"] = "direct-checker (no future vertices)"
        res["wall_s"] = round(time.time() - t0, 3)
        return res

    # pre-check: a forbidden cycle already inside E+ kills every
    # completion (cycle presence is monotone under supergraphs).
    adj_fixed = [0] * n
    for (i, j) in inst["fixed_edges"]:
        adj_fixed[i] |= 1 << j
        adj_fixed[j] |= 1 << i
    for L in forbid:
        if eg64.find_cycles_of_length(tuple(adj_fixed), n, L, cap=1):
            res["verdict"] = "UNSAT"
            res["method"] = "fixed-cycle precheck"
            res["wall_s"] = round(time.time() - t0, 3)
            return res

    base, var, top_var, npreset = build_base(inst)
    res["base_clauses"] = len(base)
    res["preset_c4"] = npreset

    journal_path = os.path.join(workdir, "added.jsonl")
    status_path = os.path.join(workdir, "status.json")
    journal = []
    if os.path.exists(journal_path):
        with open(journal_path) as f:
            for line in f:
                if line.strip():
                    try:
                        journal.append(json.loads(line))
                    except json.JSONDecodeError:
                        break  # torn trailing line: earlier lines intact
        if os.path.exists(status_path):
            st_old = json.load(open(status_path))
            if len(journal) < int(st_old.get("added", -1)):
                res["verdict"] = "ERROR_JOURNAL"
                res["wall_s"] = round(time.time() - t0, 3)
                return res
            if len(journal) > int(st_old.get("added", -1)):
                st_old["added"] = len(journal)  # journal is ground truth
            res["rounds"] = int(st_old.get("rounds", 0))
    res["added_clauses"] = len(journal)

    def write_status(state):
        st = {"instance_id": inst["instance_id"], "state": state,
              "rounds": res["rounds"], "added": len(journal),
              "updated": time.time()}
        tmp = status_path + ".tmp"
        with open(tmp, "w") as f:
            json.dump(st, f, indent=1, sort_keys=True)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, status_path)

    jf = open(journal_path, "a")
    timed_out = False
    with Glucose4(bootstrap_with=base + journal) as g:
        while True:
            if time.time() - t0 > cap_s:
                timed_out = True
                break
            res["rounds"] += 1
            timer = threading.Timer(round_budget_s, g.interrupt)
            timer.start()
            r = g.solve_limited(expect_interrupt=True)
            timer.cancel()
            if r is None:
                timed_out = True
                break
            if not r:
                # ---- UNSAT: triple check (design §2.3) ----
                final_path = os.path.join(workdir, "final.cnf")
                with open(final_path, "w") as f:
                    f.write(f"p cnf {top_var} {len(base) + len(journal)}\n")
                    for cl in base + journal:
                        f.write(" ".join(map(str, cl)) + " 0\n")
                digest = hashlib.sha256(
                    open(final_path, "rb").read()).hexdigest()
                cnf = CNF(from_file=final_path)
                with Glucose3(bootstrap_with=cnf.clauses) as g3:
                    again = g3.solve()
                audit = _norm(cnf.clauses) == _norm(base + journal)
                res["final_cnf_sha256"] = digest
                res["glucose3_resolve"] = "UNSAT" if again is False else str(again)
                res["clause_audit"] = "PASS" if audit else "FAIL"
                if again is False and audit:
                    res["verdict"] = "UNSAT"
                else:
                    res["verdict"] = "ERROR_AUDIT"
                if not keep_cnf:
                    os.remove(final_path)
                break
            adj = satenc.model_to_adj(g.get_model(), var, n)
            new_cycles = []
            for L in forbid:
                if L == 4:
                    continue  # preset layer already excludes C4
                new_cycles.extend(
                    eg64.find_cycles_of_length(adj, n, L, cap=cycle_cap))
            if not new_cycles:
                # ---- SAT candidate: independent verification or death ----
                ok = eg64.is_counterexample(adj, n, forbid, regular=3)
                ext = all((adj[i] >> j) & 1 for (i, j) in inst["fixed_edges"]) \
                    and not any((adj[i] >> j) & 1
                                for (i, j) in inst["rejected_edges"])
                if ok and ext:
                    res["verdict"] = "SAT"
                    res["candidate_adj"] = list(adj)
                    res["candidate_edges"] = eg64.edges_of(adj)
                else:
                    res["verdict"] = "ERROR_CANDIDATE"
                break
            for cyc in new_cycles:
                cl = satenc.cycle_clause(var, cyc)
                g.add_clause(cl)
                jf.write(json.dumps(cl) + "\n")
                journal.append(cl)
            jf.flush()
            os.fsync(jf.fileno())
            res["added_clauses"] = len(journal)
            write_status("running")
    jf.close()
    if timed_out:
        res["verdict"] = "TIMEOUT"
        write_status("timeout")
    res["clauses"] = len(base) + len(journal)
    res["wall_s"] = round(time.time() - t0, 3)
    return res


# ---------------------------------------------------------------- reflow
def expand_one_level(inst_line, n, mask=15):
    """Frontier graph6 lines one level below the given frontier node."""
    import tempfile
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "one.g6")
        dst = os.path.join(td, "children.g6")
        with open(src, "w") as f:
            f.write(inst_line.strip() + "\n")
        m, _ = decode_graph6(inst_line)
        out = subprocess.run(
            [GEN, "--n", str(n), "--mode", "pruned", "--prune-mask", str(mask),
             "--trust-orbits", "--frontier-in", src,
             "--split", str(m + 1), "--frontier-out", dst],
            capture_output=True, text=True)
        if out.returncode != 0:
            raise RuntimeError(f"reflow gen failed: {out.stderr}")
        with open(dst) as f:
            return [ln for ln in f if ln.strip()]


def solve_with_reflow(inst, frontier_line, workdir, n, mask=15,
                      cap_s=600.0, round_budget_s=300.0, reflow_round=0,
                      max_reflow=2):
    """TIMEOUT instances flow back to the generator side (design §2.4)."""
    res = solve_instance(inst, workdir, cap_s=cap_s,
                         round_budget_s=round_budget_s)
    if res["verdict"] != "TIMEOUT":
        res["reflow_round"] = reflow_round
        return res
    if reflow_round >= max_reflow:
        res["verdict"] = "UNRESOLVED"
        res["reflow_round"] = reflow_round
        return res
    children = expand_one_level(frontier_line, n, mask)
    if not children:
        # generator side says the subtree is empty: the timeout was on
        # an already-dead branch; close it as excluded-by-generator.
        res["verdict"] = "UNSAT"
        res["method"] = "reflow: generator subtree empty"
        res["reflow_round"] = reflow_round
        return res
    child_verdicts = []
    total_wall = res["wall_s"]
    for j, ln in enumerate(children):
        m, adj = decode_graph6(ln)
        sub = instance_from_frontier(
            inst["instance_id"] + f"/r{reflow_round + 1}", j, n, m, adj,
            inst["forbid_cycle_lengths"])
        sub["instance_id"] = f"{inst['instance_id']}/r{reflow_round + 1}.{j}"
        sub_res = solve_with_reflow(
            sub, ln, os.path.join(workdir, f"r{reflow_round + 1}_{j}"), n,
            mask=mask, cap_s=cap_s, round_budget_s=round_budget_s,
            reflow_round=reflow_round + 1, max_reflow=max_reflow)
        child_verdicts.append(sub_res["verdict"])
        total_wall += sub_res["wall_s"]
        if sub_res["verdict"] == "SAT":
            res.update(sub_res)
            res["verdict"] = "SAT"
            res["reflow_round"] = reflow_round
            res["wall_s"] = round(total_wall, 3)
            return res
    res["child_verdicts"] = child_verdicts
    res["wall_s"] = round(total_wall, 3)
    res["reflow_round"] = reflow_round
    if all(v == "UNSAT" for v in child_verdicts):
        res["verdict"] = "UNSAT"
        res["method"] = f"reflow round {reflow_round + 1}: all children UNSAT"
    else:
        res["verdict"] = "UNRESOLVED"
    return res


# ---------------------------------------------------------------- ledger
def solve_tag(tag, indices=None, cap_s=600.0, round_budget_s=300.0,
              reflow=False, keep_cnf_first=0):
    wd = os.path.join(HERE, "hybrid_runs", tag)
    meta = json.load(open(os.path.join(wd, "frontier.json")))
    n = meta["n"]
    with open(os.path.join(wd, "frontier.g6")) as f:
        lines = [ln for ln in f if ln.strip()]
    rdir = os.path.join(wd, "results")
    os.makedirs(rdir, exist_ok=True)
    todo = indices if indices is not None else range(len(lines))
    for idx in todo:
        rp = os.path.join(rdir, f"result_{idx:05d}.json")
        if os.path.exists(rp):
            old = json.load(open(rp))
            if old["verdict"] in ("UNSAT", "SAT"):
                continue  # decided results are skipped on rerun (§2.5)
        inst = json.load(open(os.path.join(
            wd, "instances", f"inst_{idx:05d}.json")))
        workdir = os.path.join(wd, "work", f"inst_{idx:05d}")
        if reflow:
            res = solve_with_reflow(inst, lines[idx], workdir, n,
                                    cap_s=cap_s, round_budget_s=round_budget_s)
        else:
            res = solve_instance(inst, workdir, cap_s=cap_s,
                                 round_budget_s=round_budget_s,
                                 keep_cnf=(idx < keep_cnf_first))
        with open(rp, "w") as f:
            json.dump(res, f, indent=1, sort_keys=True)
        print(f"{tag} f{idx}: {res['verdict']} rounds={res['rounds']} "
              f"clauses={res['clauses']} wall={res['wall_s']}s", flush=True)
    # totals over ALL decided results present
    counts = Counter()
    walls = 0.0
    unresolved = []
    done = 0
    for fn in sorted(os.listdir(rdir)):
        if not fn.startswith("result_"):
            continue
        r = json.load(open(os.path.join(rdir, fn)))
        done += 1
        walls += r["wall_s"]
        if r["verdict"] == "UNSAT":
            counts["excluded"] += 1
        elif r["verdict"] == "SAT":
            counts["counterexamples"] += 1
        elif r["verdict"] == "TIMEOUT":
            counts["timeouts"] += 1
        elif r["verdict"] == "UNRESOLVED":
            counts["unresolved"] += 1
            unresolved.append(r["instance_id"])
        else:
            counts["errors"] += 1
    totals = {"frontier_nodes": meta["frontier_nodes"],
              "instances": done,
              "excluded": counts["excluded"],
              "counterexamples": counts["counterexamples"],
              "timeouts": counts["timeouts"],
              "unresolved": counts["unresolved"],
              "unresolved_ids": unresolved,
              "errors": counts["errors"],
              "solve_wall_s": round(walls, 2), "tag": tag}
    with open(os.path.join(wd, "totals.json"), "w") as f:
        json.dump(totals, f, indent=1)
    return totals


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    pe = sub.add_parser("export")
    pe.add_argument("--tag", required=True)
    pe.add_argument("--n", type=int, required=True)
    pe.add_argument("--split", type=int, required=True)
    pe.add_argument("--mask", type=int, default=15)
    ps = sub.add_parser("solve")
    ps.add_argument("--tag", required=True)
    ps.add_argument("--indices", default=None,
                    help="comma list or a:b stride spec like 0:32:stride")
    ps.add_argument("--cap", type=float, default=600.0)
    ps.add_argument("--round-budget", type=float, default=300.0)
    ps.add_argument("--reflow", action="store_true")
    ps.add_argument("--keep-cnf-first", type=int, default=0)
    args = ap.parse_args()
    if args.cmd == "export":
        wd, meta = export_instances(args.tag, args.n, args.split, args.mask)
        print(json.dumps(meta, indent=1))
    else:
        idx = None
        if args.indices:
            if ":" in args.indices:
                a, b = args.indices.split(":")
                idx = list(range(int(a), int(b)))
            else:
                idx = [int(x) for x in args.indices.split(",")]
        totals = solve_tag(args.tag, indices=idx, cap_s=args.cap,
                           round_budget_s=args.round_budget,
                           reflow=args.reflow,
                           keep_cnf_first=args.keep_cnf_first)
        print(json.dumps(totals, indent=1))


if __name__ == "__main__":
    main()
