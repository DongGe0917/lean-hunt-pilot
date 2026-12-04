"""Milestone-3 agreement battery.

G1 general lane (min_deg=3, forbid {4,8}) n = 8..11: verdict of the NEW
   compact encoding vs the three M1 methods (subset SAT / CEGAR /
   backtracking where its envelope allows). All are expected to agree on
   NONE (no counterexample) -- verdict-level agreement only; the compact
   layer is NOT exact in general (see G2), so agreement here does not
   certify the encoding.
G2 exactness refutation exhibits for the C8 layer (fixed graphs):
   (a) the T2 debug graph: no C8 (eg64 DFS), layer says UNSAT;
   (b) a subcubic gap graph and a cubic gap graph from the gap hunt:
       some pair's present 4-paths have hitting number >= 2 with no two
       disjoint (mechanism of the incompleteness), checked directly.
"""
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


def g1():
    print("== G1: general-lane verdict agreement, forbid {4,8}, min_deg=3 ==")
    for n in (8, 9, 10, 11):
        fb = {4, 8}
        t0 = time.time()
        new_adj, _ = satenc2.solve_compact(n, fb, min_deg=3)
        t_new = time.time() - t0
        t0 = time.time()
        sub_adj, _ = satenc.solve_subset(n, fb, min_deg=3)
        t_sub = time.time() - t0
        t0 = time.time()
        ceg_adj, info = satenc.solve_cegar(n, fb, min_deg=3)
        t_ceg = time.time() - t0
        bt_txt = "n/a"
        bt_adj = None
        if n <= 9:
            t0 = time.time()
            bt_adj, nodes = eg64.search_bruteforce(n, fb, min_deg=3)
            bt_txt = f"bt NONE {time.time() - t0:.1f}s nodes={nodes}"
        agree = (new_adj is None and sub_adj is None and ceg_adj is None
                 and (n > 9 or bt_adj is None))
        check(f"G1 n={n}: new/subset/CEGAR(/backtrack) verdicts agree NONE",
              agree,
              f"(new {t_new:.1f}s, subset {t_sub:.1f}s, cegar {t_ceg:.1f}s "
              f"rounds={info['rounds']}, {bt_txt})")


def layer_verdict_fixed_graph(adj, n):
    var, nvars = satenc.edge_var_factory(n)
    pool = IDPool(start_from=nvars + 1)
    layer, _ = satenc2.build_c8_layer(n, var, pool)
    units = []
    for i in range(n):
        for j in range(i + 1, n):
            v = var[i][j]
            units.append([v] if (adj[i] >> j) & 1 else [-v])
    with Glucose4(bootstrap_with=layer + units) as g:
        return g.solve()


def paths4(adj, s, t):
    out = []
    def dfs(w, path, mask):
        if len(path) == 4:
            if (adj[w] >> t) & 1:
                out.append(tuple(path[1:4]))
            return
        nbrs = adj[w] & ~mask
        while nbrs:
            b = nbrs & -nbrs
            v = b.bit_length() - 1
            nbrs ^= b
            if v == t:
                continue
            dfs(v, path + [v], mask | b)
    dfs(s, [s], 1 << s)
    return out


def has_gap_pair(adj, n):
    for s in range(n):
        for t in range(s + 1, n):
            ps = [set(p) for p in paths4(adj, s, t)]
            if not ps:
                continue
            if any(not (ps[i] & ps[j])
                   for i in range(len(ps)) for j in range(i + 1, len(ps))):
                continue
            if not set.intersection(*ps):
                return (s, t, len(ps))
    return None


def g2():
    print("== G2: exactness refutation exhibits ==")
    # (a) T2 debug graph, max degree 5
    edges = [(0, 2), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4),
             (2, 5), (3, 4), (4, 5), (4, 6), (4, 7), (5, 6)]
    adj = eg64.adj_from_edges(8, edges)
    truth = not eg64.has_cycle_of_length(adj, 8, 8)
    got = layer_verdict_fixed_graph(adj, 8)
    check("G2a debug graph: truth=no C8, layer=UNSAT (refutes exactness)",
          truth and got is False,
          f"(gap pair {has_gap_pair(adj, 8)}, maxdeg "
          f"{max(eg64.degrees(adj))})")
    # (b) subcubic + cubic gap graphs from the gap hunt (2026-12-01)
    sub = [(0, 5), (0, 8), (1, 2), (1, 3), (1, 7), (2, 4), (2, 6),
           (3, 4), (3, 9), (4, 9), (5, 7), (5, 8), (6, 7), (6, 9)]
    adj = eg64.adj_from_edges(10, sub)
    gp = has_gap_pair(adj, 10)
    check("G2b subcubic graph has a gap pair", gp is not None,
          f"(pair {gp}, maxdeg {max(eg64.degrees(adj))})")
    cub = [(0, 3), (0, 5), (0, 11), (1, 4), (1, 6), (1, 7), (2, 3),
           (2, 5), (2, 9), (3, 15), (4, 6), (4, 14), (5, 6), (7, 10),
           (7, 13), (8, 9), (8, 10), (8, 15), (9, 12), (10, 13),
           (11, 12), (11, 14), (12, 15), (13, 14)]
    adj = eg64.adj_from_edges(16, cub)
    gp = has_gap_pair(adj, 16)
    check("G2c CUBIC graph has a gap pair (kills cubic-lane exactness too)",
          gp is not None and max(eg64.degrees(adj)) == 3,
          f"(pair {gp})")


if __name__ == "__main__":
    which = sys.argv[1:] or ["G1", "G2"]
    if "G2" in which: g2()
    if "G1" in which: g1()
    print("=" * 60)
    if FAILURES:
        print(f"RESULT: {len(FAILURES)} FAILURES: {FAILURES}")
        sys.exit(1)
    print("RESULT: ALL CHECKS PASSED")
