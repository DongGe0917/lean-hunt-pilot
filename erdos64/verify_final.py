#!/usr/bin/env python3
"""Offline dual-solver verification of a run_cubic UNSAT result.

1) Re-solve final.cnf from scratch with Glucose3 (independent solver run,
   fresh process): verdict must be UNSAT.
2) Clause audit:
   - regenerate the base CNF deterministically (satenc, same code path as
     run_cubic.build_base) and check final.cnf == base + journal exactly
     (as multisets of clauses);
   - every journal clause must be a genuine cycle clause: all literals are
     negative edge variables, and the edge set forms ONE simple cycle whose
     length is in {8, 16, 32} (each vertex degree exactly 2, connected).

Writes verify_report.json next to final.cnf and prints PASS/FAIL lines.
Exit code 0 iff everything passes.
"""
import argparse
import json
import os
import sys
import time
from collections import Counter

from pysat.formula import CNF
from pysat.solvers import Glucose3

import eg64
import run_cubic
import satenc


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True, help="run directory with final.cnf")
    args = ap.parse_args()
    out = args.out
    report = {"out": out}
    ok = True

    st = json.load(open(os.path.join(out, "status.json")))
    n = int(st["n"])
    cnf = CNF(from_file=os.path.join(out, "final.cnf"))
    report["cnf_vars"] = cnf.nv
    report["cnf_clauses"] = len(cnf.clauses)

    t0 = time.time()
    with Glucose3(bootstrap_with=cnf.clauses) as g:
        res = g.solve()
    dt = time.time() - t0
    report["glucose3_verdict"] = "UNSAT" if res is False else (
        "SAT" if res else "UNKNOWN")
    report["glucose3_solve_s"] = dt
    print(f"Glucose3 offline re-solve: {report['glucose3_verdict']} "
          f"in {dt:.1f}s", flush=True)
    if res is not False:
        ok = False

    # ---- audit: base regeneration + journal cycle check
    base_clauses, var, top_var, npreset = run_cubic.build_base(n)
    journal = []
    with open(os.path.join(out, "added.jsonl")) as f:
        journal = [json.loads(line) for line in f if line.strip()]
    expect = Counter(tuple(sorted(c)) for c in base_clauses + journal)
    got = Counter(tuple(sorted(c)) for c in cnf.clauses)
    report["base_match"] = (expect == got)
    print(f"base+journal == final.cnf (multiset): {expect == got} "
          f"(base {len(base_clauses)}, journal {len(journal)})", flush=True)
    if expect != got:
        ok = False

    inv = {}
    for i in range(n):
        for j in range(i + 1, n):
            inv[var[i][j]] = (i, j)
    bad = 0
    len_hist = Counter()
    for cl in journal:
        edges = []
        good = True
        for lit in cl:
            if lit >= 0 or -lit not in inv:
                good = False
                break
            edges.append(inv[-lit])
        if good:
            deg = {}
            for (u, v) in edges:
                deg[u] = deg.get(u, 0) + 1
                deg[v] = deg.get(v, 0) + 1
            if any(d != 2 for d in deg.values()) or len(deg) != len(edges):
                good = False
            else:
                # connectedness of the cycle
                adjl = {}
                for (u, v) in edges:
                    adjl.setdefault(u, []).append(v)
                    adjl.setdefault(v, []).append(u)
                seen = set()
                stack = [edges[0][0]]
                while stack:
                    x = stack.pop()
                    if x in seen:
                        continue
                    seen.add(x)
                    stack.extend(adjl[x])
                if seen != set(deg):
                    good = False
            if len(edges) not in (8, 16, 32):
                good = False
        if good:
            len_hist[len(edges)] += 1
        else:
            bad += 1
    report["journal_bad_clauses"] = bad
    report["journal_len_hist"] = dict(len_hist)
    print(f"journal clause audit: {len(journal) - bad}/{len(journal)} genuine "
          f"cycle clauses, by length {dict(len_hist)}", flush=True)
    if bad:
        ok = False

    report["verdict"] = "PASS" if ok else "FAIL"
    with open(os.path.join(out, "verify_report.json"), "w") as f:
        json.dump(report, f, indent=1)
    print("VERIFY:", report["verdict"], flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
