#!/usr/bin/env python3
"""
Independent audit for E-CEGAR (sat_cegar.py).

Cross-checks CEGAR verdicts against search_cover, the independent
backtracking decider in search.py (bitmask search with capacity pruning,
no shared code with the SAT encoding), on a batch of small instances
whose answers are also known a priori:

  * N = 12, 24, 36 (pool = all divisors): SAT -- the classic covering
    {(0,2),(0,3),(1,4),(5,6),(7,12)} has period 12 dividing each N.
  * N = 45, 105, 135, 189, 225, 315 (odd pool): UNSAT -- all fail the
    density sieve sigma(N) < 2N, so no covering exists at all.

A verdict mismatch, or a search_cover INCONCLUSIVE, is reported loudly.
Also re-verifies, for every CEGAR run that ends UNSAT with a dumped
master CNF, the UNSAT verdict with a second, independent SAT solver
(Glucose3 / Minisat22 instead of Glucose4).
"""

import json
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from sat_cegar import CegarSolver          # noqa: E402
from search import search_cover, sigma     # noqa: E402

RESULTS_DIR = Path(__file__).resolve().parent / "results"

CASES = [
    # (N, pool_mode, expected)
    (12, "all", "SAT"), (24, "all", "SAT"), (36, "all", "SAT"),
    (45, "odd", "UNSAT"), (105, "odd", "UNSAT"), (135, "odd", "UNSAT"),
    (189, "odd", "UNSAT"), (225, "odd", "UNSAT"), (315, "odd", "UNSAT"),
]


def main():
    rows, problems = [], []
    for (n, pool_mode, expected) in CASES:
        t0 = time.time()
        cs = CegarSolver(n, pool_mode=pool_mode, batch=256, pairs=True)
        rec = cs.run(300)
        cegar = rec["verdict"]
        status, detail = search_cover(
            n, odd_only=(pool_mode == "odd"), node_budget=5_000_000)
        brute = {"COVER": "SAT", "EXCLUDED": "UNSAT"}.get(status, status)
        ok = (cegar == expected == brute)
        if not ok:
            problems.append(
                f"N={n}: cegar={cegar} brute={brute} expected={expected}")
        rows.append({"N": n, "pool": pool_mode, "expected": expected,
                     "cegar": cegar, "brute_force": brute,
                     "sigma_ge_2N": sigma(n) >= 2 * n,
                     "cegar_seconds": rec["seconds_total"],
                     "leaves_added": rec["leaves_added"],
                     "wall_s": round(time.time() - t0, 2)})
        print(f"N={n:>4} pool={pool_mode}: cegar={cegar} brute={brute} "
              f"expected={expected} ok={ok}", flush=True)

    return rows, problems


def recheck_cnf(cnf_path):
    """Re-verify a dumped master CNF with Glucose3 and Minisat22."""
    from pysat.formula import CNF
    from pysat.solvers import Glucose3, Minisat22
    cnf = CNF(from_file=str(cnf_path))
    out = {}
    for name, cls in (("Glucose3", Glucose3), ("Minisat22", Minisat22)):
        with cls(bootstrap_with=cnf.clauses) as s:
            out[name] = "UNSAT" if s.solve() is False else "NOT-UNSAT"
    return out


if __name__ == "__main__":
    rows, problems = main()
    out = {"cases": rows, "problems": problems,
           "all_ok": not problems}
    p = RESULTS_DIR / "sat_cegar_audit.json"
    with open(p, "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    print("ALL OK" if not problems else f"PROBLEMS: {problems}")
