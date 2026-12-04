"""Semantic tests for the compact C8 layer (satenc2.build_c8_layer).

T1 counts: measured vars/clauses == closed formulas (n = 8, 12, 20).
T2 random-graph semantics: with every edge variable FIXED by a unit, the
   layer alone is SAT iff the fixed graph has no 8-cycle (independent
   eg64 DFS decides the truth). This tests the layer's exact meaning on
   hundreds of graphs, both directions of the correctness argument.
T3 forced C8: units forcing the 8-cycle 0-1-...-7-0 (other edges free)
   must make the layer UNSAT.
T4 controls through solve_compact: positive (min_deg=2, forbid {8} and
   {4,8}, n=12: solutions exist and verify) and negative (cubic n=10:
   no counterexample, UNSAT).
"""
import random
import sys
import time

from pysat.formula import IDPool
from pysat.solvers import Glucose4

import eg64
import satenc
import satenc2

FAILURES = []


def check(name, cond, detail=""):
    print(f"[{'PASS' if cond else 'FAIL'}] {name} {detail}", flush=True)
    if not cond:
        FAILURES.append(name)


def t1_counts():
    print("== T1: counts vs formulas ==")
    for n in (8, 12, 20):
        var, nvars = satenc.edge_var_factory(n)
        pool = IDPool(start_from=nvars + 1)
        t0 = time.time()
        clauses, stats = satenc2.build_c8_layer(n, var, pool)
        dt = time.time() - t0
        f = satenc2.c8_layer_counts(n)
        check(f"T1 n={n} path clauses == formula",
              stats["path_clauses"] == f["path_clauses"],
              f"({stats['path_clauses']} vs {f['path_clauses']}, build {dt:.1f}s)")
        check(f"T1 n={n} cut vars == formula",
              stats["cut_vars"] == f["cut_vars"],
              f"({stats['cut_vars']} vs {f['cut_vars']}; AMO clauses "
              f"{stats['amo_clauses']}, layer total {stats['layer_clauses']})")


def layer_sat_for_graph(adj, n, layer_clauses, var):
    units = []
    for i in range(n):
        for j in range(i + 1, n):
            v = var[i][j]
            units.append([v] if (adj[i] >> j) & 1 else [-v])
    with Glucose4(bootstrap_with=layer_clauses + units) as g:
        return g.solve()


def t2_semantics():
    print("== T2: random-graph semantics (layer SAT iff no C8) ==")
    rng = random.Random(6408)
    for n in (8, 9, 10):
        var, nvars = satenc.edge_var_factory(n)
        pool = IDPool(start_from=nvars + 1)
        layer, _ = satenc2.build_c8_layer(n, var, pool)
        bad = 0
        trials = 0
        n_with = 0
        for _ in range(120):
            p = rng.choice([0.2, 0.35, 0.5])
            edges = [(i, j) for i in range(n) for j in range(i + 1, n)
                     if rng.random() < p]
            adj = eg64.adj_from_edges(n, edges)
            truth_no_c8 = not eg64.has_cycle_of_length(adj, n, 8)
            if not truth_no_c8:
                n_with += 1
            got = layer_sat_for_graph(adj, n, layer, var)
            trials += 1
            if got != truth_no_c8:
                bad += 1
        check(f"T2 n={n}: {trials} graphs, layer verdict == DFS verdict",
              bad == 0, f"({bad} mismatches; {n_with} graphs had a C8)")


def t3_forced():
    print("== T3: forced C8 is UNSAT for the layer ==")
    n = 8
    var, nvars = satenc.edge_var_factory(n)
    pool = IDPool(start_from=nvars + 1)
    layer, _ = satenc2.build_c8_layer(n, var, pool)
    units = [[var[i][(i + 1) % 8]] for i in range(8)]
    with Glucose4(bootstrap_with=layer + units) as g:
        res = g.solve()
    check("T3 forced C8 -> UNSAT", res is False, f"(got {res})")


def t4_controls():
    print("== T4: solve_compact controls ==")
    adj, st = satenc2.solve_compact(12, {8}, min_deg=2)
    check("T4a forbid{8} min_deg=2 n=12: SAT + verified", adj is not None)
    adj, st = satenc2.solve_compact(12, {4, 8}, min_deg=2)
    check("T4b forbid{4,8} min_deg=2 n=12: SAT + verified", adj is not None)
    adj, st = satenc2.solve_compact(10, {4, 8}, regular=3)
    check("T4c cubic n=10: UNSAT (Petersen class all excluded)",
          adj is None)


if __name__ == "__main__":
    which = sys.argv[1:] or ["T1", "T2", "T3", "T4"]
    if "T1" in which: t1_counts()
    if "T2" in which: t2_semantics()
    if "T3" in which: t3_forced()
    if "T4" in which: t4_controls()
    print("=" * 60)
    if FAILURES:
        print(f"RESULT: {len(FAILURES)} FAILURES: {FAILURES}")
        sys.exit(1)
    print("RESULT: ALL CHECKS PASSED")
