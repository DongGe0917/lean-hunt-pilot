"""Regression battery for the Erdos #64 prototype.

Sections:
  A  cycle-length implementations cross-validated (DFS vs subset-DP vs permutations)
  B  fixed-graph verdicts with hand-known expectations (Petersen, K4, Q3, K3,3, K5)
  C  search agreement: exhaustive count / backtracking / SAT-subset / SAT-CEGAR
  D  positive controls (relaxed forbids / lower min-degree): all methods must FIND
  E  CNF size measurements for the design table

Every check prints PASS/FAIL; the script exits nonzero if anything fails.
"""
import random
import sys
import time
from itertools import combinations, permutations

import eg64
import satenc

FAILURES = []


def check(name, cond, detail=""):
    tag = "PASS" if cond else "FAIL"
    print(f"[{tag}] {name} {detail}", flush=True)
    if not cond:
        FAILURES.append(name)


def timed(name, fn):
    t0 = time.time()
    out = fn()
    print(f"       ({name}: {time.time() - t0:.2f}s)", flush=True)
    return out


# --------------------------------------------------------------- section A
def cycle_lengths_perm(adj, n):
    """Implementation C: raw permutation enumeration (independent code path)."""
    out = set()
    for L in range(3, n + 1):
        for S in combinations(range(n), L):
            s = S[0]
            for perm in permutations(S[1:]):
                if perm[0] > perm[-1]:
                    continue
                cyc = (s,) + perm
                if all((adj[cyc[i]] >> cyc[(i + 1) % L]) & 1 for i in range(L)):
                    out.add(L)
                    break
            else:
                continue
            break
    return out


def section_A():
    print("== A: cycle-length implementations cross-validation ==")
    rng = random.Random(64)
    # A1: ALL graphs on n=5 and n=6: DFS vs DP vs PERM
    for n in (5, 6):
        E = [(i, j) for i in range(n) for j in range(i + 1, n)]
        bad = 0
        for bits in range(1 << len(E)):
            adj = eg64.adj_from_edges(n, [E[i] for i in range(len(E)) if (bits >> i) & 1])
            a = eg64.cycle_lengths_dfs(adj, n)
            b = eg64.cycle_lengths_dp(adj, n)
            c = cycle_lengths_perm(adj, n)
            if not (a == b == c):
                bad += 1
        check(f"A1 all graphs n={n} DFS==DP==PERM", bad == 0, f"({1 << len(E)} graphs, {bad} mismatches)")
    # A2: random graphs, DFS vs DP. NOTE: the DFS length-set enumerator is only
    # path-bounded on sparse graphs (on dense graphs an ABSENT long length forces
    # full simple-path exhaustion), so dense densities are used only up to n=10.
    # Production code never calls it that way: is_counterexample checks only the
    # forbidden lengths with early exit, and CEGAR candidates are sparse.
    for n, ps, trials in ((8, [0.15, 0.3, 0.5], 300), (9, [0.15, 0.3, 0.5], 300),
                          (10, [0.15, 0.3, 0.5], 300), (11, [0.15, 0.25], 200),
                          (12, [0.15, 0.25], 200)):
        bad = 0
        for _ in range(trials):
            p = rng.choice(ps)
            edges = [(i, j) for i in range(n) for j in range(i + 1, n) if rng.random() < p]
            adj = eg64.adj_from_edges(n, edges)
            if eg64.cycle_lengths_dfs(adj, n) != eg64.cycle_lengths_dp(adj, n):
                bad += 1
        check(f"A2 random n={n} DFS==DP", bad == 0, f"({trials} graphs, {bad} mismatches)")


# --------------------------------------------------------------- section B
def petersen():
    edges = [(i, (i + 1) % 5) for i in range(5)]                       # outer C5
    edges += [(5, 7), (7, 9), (9, 6), (6, 8), (8, 5)]                  # inner star
    edges += [(i, i + 5) for i in range(5)]                            # spokes
    return eg64.adj_from_edges(10, edges)


def section_B():
    print("== B: fixed-graph verdicts ==")
    k4 = eg64.adj_from_edges(4, list(combinations(range(4), 2)))
    k5 = eg64.adj_from_edges(5, list(combinations(range(5), 2)))
    q3 = eg64.adj_from_edges(8, [(i, j) for i in range(8) for j in range(i + 1, 8)
                                 if bin(i ^ j).count("1") == 1])
    k33 = eg64.adj_from_edges(6, [(i, j) for i in range(3) for j in range(3, 6)])
    pet = petersen()
    check("B1 Petersen cycle lengths == {5,6,8,9}",
          eg64.cycle_lengths_dfs(pet, 10) == {5, 6, 8, 9},
          f"(got {sorted(eg64.cycle_lengths_dfs(pet, 10))})")
    check("B2 Petersen NOT a counterexample (has C8)",
          not eg64.is_counterexample(pet, 10))
    check("B3 Petersen IS a {4}-counterexample (girth 5, cubic)",
          eg64.is_counterexample(pet, 10, forbid={4}))
    check("B4 K4 not CE (has C4); K4 is {8}-CE",
          not eg64.is_counterexample(k4, 4) and eg64.is_counterexample(k4, 4, forbid={8}))
    check("B5 K5, Q3, K3,3 not CE (all contain C4)",
          not eg64.is_counterexample(k5, 5) and not eg64.is_counterexample(q3, 8)
          and not eg64.is_counterexample(k33, 6))


# --------------------------------------------------------------- section C
def section_C():
    print("== C: search agreement, full forbid {4,8,...} ==")
    for n in range(4, 8):
        cnt = timed(f"exhaustive n={n}", lambda n=n: eg64.count_counterexamples_exhaustive(n))
        check(f"C1 exhaustive n={n}: 0 counterexamples", cnt == 0, f"(count={cnt})")
    # Method envelopes (all measured 2026-11-30, see 进展-01 §4):
    #   backtracking: n=9 took 11.5s / 2.4M nodes; n=10 did not finish in ~8 min
    #                 -> battery uses it up to n=9 (it carries NO symmetry
    #                 breaking, so it independently validates the SAT symbreak).
    #   CEGAR: converges n<=11 (n=11: 2031 rounds / 22s); n>=12 impractical.
    #   subset-SAT: used through n=12.
    for n in range(8, 13):
        fb = eg64.POW2(n)
        if n == 12:
            # Measured 2026-11-30: subset CNF builds in 3.2s (1,249,404 clauses)
            # but Glucose3 produced no verdict within 12 min on this 1.5-core
            # VM. Recorded as a probe result in 进展-01 §4, not a check; the
            # truth at n=12 is covered by literature (Royle <=15, DD2026 <=40)
            # and our implementations are cross-validated up to n=11.
            print("       (probe n=12: subset-SAT solve >12min, no verdict; skipped)")
            continue
        sat, _ = timed(f"sat-subset n={n}", lambda n=n, fb=fb: satenc.solve_subset(n, fb))
        if n <= 9:
            bt, nodes = timed(f"backtrack n={n}", lambda n=n, fb=fb: eg64.search_bruteforce(n, fb))
            ceg, info = timed(f"cegar n={n}", lambda n=n, fb=fb: satenc.solve_cegar(n, fb))
            check(f"C2 n={n}: backtrack/SAT/CEGAR all say NONE",
                  bt is None and sat is None and ceg is None,
                  f"(bt nodes={nodes}, cegar rounds={info['rounds']}, cegar clauses=+{info['cycle_clauses_added']})")
        else:
            ceg, info = timed(f"cegar n={n}", lambda n=n, fb=fb: satenc.solve_cegar(n, fb))
            check(f"C2 n={n}: SAT/CEGAR both say NONE",
                  sat is None and ceg is None,
                  f"(cegar rounds={info['rounds']}, cegar clauses=+{info['cycle_clauses_added']})")
    # cubic backtracking envelope (measured): n=10 -> 8.74M nodes / 58.8s;
    # n=12 exceeded ~5 min (node growth ~x200 per +2 vertices) -> bt only to 10.
    for n in (6, 8, 10, 12, 14):
        fb = eg64.POW2(n)
        if n == 14:
            # probe only: n=14 subset CNF carries 7,567,560 C8 clauses and
            # produced no verdict within ~9 min on this VM (measured
            # 2026-11-30). Documentation, not a check.
            print("       (probe cubic n=14: subset-SAT no verdict in ~9min; skipped)")
            continue
        sat, _ = timed(f"sat cubic n={n}", lambda n=n, fb=fb: satenc.solve_subset(n, fb, regular=3))
        if n <= 10:
            bt, nodes = timed(f"backtrack cubic n={n}",
                              lambda n=n, fb=fb: eg64.search_bruteforce(n, fb, regular=3))
            check(f"C3 cubic n={n}: backtrack/SAT both NONE",
                  bt is None and sat is None, f"(bt nodes={nodes})")
        elif n == 12:
            check(f"C3 cubic n={n}: SAT says NONE", sat is None)


# --------------------------------------------------------------- section D
def section_D():
    print("== D: positive controls (solutions exist; every method must find one) ==")
    # D1: min degree 2, forbid {4,8}, n=12: a plain C12 qualifies
    bt, _ = timed("backtrack D1", lambda: eg64.search_bruteforce(12, {4, 8}, min_deg=2))
    sat, _ = timed("sat D1", lambda: satenc.solve_subset(12, {4, 8}, min_deg=2))
    ok = bt is not None and sat is not None \
        and eg64.is_counterexample(bt, 12, {4, 8}, min_deg=2) \
        and eg64.is_counterexample(sat, 12, {4, 8}, min_deg=2)
    check("D1 min_deg=2 forbid{4,8} n=12: both find, both verify", ok)
    # D2: forbid {4} only, n=10 (Petersen class): SAT and backtracking find, checker verifies
    bt, _ = timed("backtrack D2", lambda: eg64.search_bruteforce(10, {4}))
    sat, _ = timed("sat D2", lambda: satenc.solve_subset(10, {4}))
    ceg, _ = timed("cegar D2", lambda: satenc.solve_cegar(10, {4}))
    ok = all(g is not None and eg64.is_counterexample(g, 10, {4}) for g in (bt, sat, ceg))
    check("D2 forbid{4} n=10: all three find + verify", ok)
    # D3: forbid {8} only, n=4: K4 qualifies
    sat, _ = timed("sat D3", lambda: satenc.solve_subset(4, {8}))
    check("D3 forbid{8} n=4: SAT finds + verifies",
          sat is not None and eg64.is_counterexample(sat, 4, {8}))


# --------------------------------------------------------------- section E
def section_E():
    print("== E: CNF size measurements ==")
    from math import comb, factorial
    for n in (8, 10, 12):
        clauses, var, stats = timed(f"build subset CNF n={n}",
                                    lambda n=n: satenc.build_subset_cnf(n, eg64.POW2(n)))
        formula = {L: comb(n, L) * factorial(L - 1) // 2 for L in eg64.POW2(n)}
        check(f"E1 n={n} cycle-clause counts match C(n,L)*(L-1)!/2",
              stats["cycles"] == formula, f"(measured {stats['cycles']}, total clauses {stats['clauses_total']})")
    # C4-only counts at frontier orders (generator count, no storage)
    for n in (16, 20, 24, 32, 40, 48, 50):
        c = sum(1 for _ in satenc.all_cycles_kn(n, 4))
        check(f"E2 n={n} C4 clauses == 3*C(n,4)", c == 3 * comb(n, 4), f"({c})")
    # C8 formula values (counted at n=12 in E1; extrapolated by the exact formula)
    for n in (14, 16, 20):
        print(f"       C8 clauses at n={n} by formula: {comb(n, 8) * 2520:,}")
    # E3: naive-CEGAR scaling probe. Measured 2026-11-30: CEGAR converges at
    # n=10 (455 rounds, 0.6s) and n=11 (2031 rounds, 22s), does not finish
    # n=12 within ~4 min, and at n=14 exceeds a 3000-round cap in seconds
    # (orbit expansion x16 does not rescue it). This check pins the n=14
    # behaviour: capped CEGAR must NOT produce a verdict (it raises).
    try:
        ceg, info = timed("cegar n=14 capped", lambda: satenc.solve_cegar(
            14, eg64.POW2(14), max_rounds=3000))
        check("E3 naive CEGAR n=14 within 3000 rounds: no verdict (scaling wall)",
              False, f"(unexpectedly returned: adj={ceg is not None}, info={info})")
    except RuntimeError:
        check("E3 naive CEGAR n=14 within 3000 rounds: no verdict (scaling wall)", True,
              "(hit round cap as measured)")


if __name__ == "__main__":
    which = sys.argv[1:] or ["A", "B", "C", "D", "E"]
    if "A" in which: section_A()
    if "B" in which: section_B()
    if "C" in which: section_C()
    if "D" in which: section_D()
    if "E" in which: section_E()
    print("=" * 60)
    if FAILURES:
        print(f"RESULT: {len(FAILURES)} FAILURES: {FAILURES}")
        sys.exit(1)
    print("RESULT: ALL CHECKS PASSED")
