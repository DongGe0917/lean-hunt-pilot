#!/usr/bin/env python3
"""
Phase-5, third attack on the leaves still open after certvariant_plus
(N = 11486475 and 12837825): JOINT product-set weights on A^(3) x A^(5).

Why this is stronger: certvariant_plus used product weights
w_3(z mod 3^e) * w_5(z mod 5^2) (rank-1 across the (3,5) pair).  Here,
after the same case split at prime 5 (modulus 25 unused or canonical
class r in [0,5), which makes A^(5) explicit), the weight is an
ARBITRARY rational table w(z3, z5) on A^(3) x A^(5).  For a patch d,
CRT makes the class choices at 3 and 5 independent, so

    max_a sum_{z in A, z = a (mod d)} w(z)
      = M[v_3(d)][v_5(d)] * prod_{p not in {3,5}} rho_p(v_p(d)),

where M[f][g] = max over (a mod 3^f, b mod 5^g) of the fibre sum of w.
The bound sum_d M[v_3(d)][v_5(d)] * prod_other rho_p is LINEAR in the
M's, and each M[f][g] is a max of linear functions of w, so minimising
the true bound over w is a single LP (z3 Optimize over the rationals).
Only the exact Fraction recomputation from the returned weights is
used for the verdict (heuristics propose, exact arithmetic disposes).

The four states 25class1..4 form one orbit under multiplication by
units mod 25 (which fixes the multiples-of-5 blocked class and permutes
level-1/level-2 bins); weights for one representative are transported
to the others by the unit map and each transported certificate is
re-verified exactly before being recorded.

Usage:  python3 certvariant_joint.py N [N ...]
Reads:  results/certvariant_plus_N<N>.json (to find the open leaves)
Writes: results/certvariant_joint_N<N>.json per N.
"""

import json
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
RESULTS = Path(__file__).resolve().parent / "results"

from certvariant_generic import (factorize, divisors_gt1, vp,  # noqa: E402
                                 local_rho, rho_prime_state)

LP_TIMEOUT_MS = 300_000


def regenerate_open_leaves(N, FAC, PRIMES, PATCHES):
    """Same stage-1 + 3-tower regeneration as certvariant_plus:
    returns list of (U, rho_other, A3, label) for pre-LP open leaves."""
    p_star, e_star = 3, FAC[3]
    q_star = 3 ** e_star

    def case_sum(rho_by_prime):
        total = Fraction(0)
        for d in PATCHES:
            term = Fraction(1)
            for p in PRIMES:
                term *= rho_by_prime[p][vp(d, p)]
            total += term
        return total

    rho_state = {p: {st: rho_prime_state(p, FAC[p], st)
                     for st in ("used0", "unused")} for p in PRIMES}
    open_cases = []
    for mask in range(1 << len(PRIMES)):
        U = [PRIMES[i] for i in range(len(PRIMES)) if mask >> i & 1]
        rho = {p: rho_state[p]["used0" if p in U else "unused"]
               for p in PRIMES}
        if case_sum(rho) >= 1:
            open_cases.append((U, rho))
    open_leaves = []

    def refine(U, rho_other, base, k, label):
        states = [("unused", base)]
        mod_k = p_star ** k
        for r in range(p_star ** (k - 1)):
            states.append((f"class{r}",
                           base | {x for x in range(q_star)
                                   if x % mod_k == r}))
        for (lab, base_k) in states:
            rho_star = local_rho(p_star, e_star, base_k,
                                 list(range(k + 1, e_star + 1)))
            s = case_sum({**rho_other, p_star: rho_star})
            if s >= 1:
                if k == e_star:
                    A = [x for x in range(q_star) if x not in base_k]
                    open_leaves.append((U, rho_other, A,
                                        {**label, f"state{k}": lab}))
                else:
                    refine(U, rho_other, base_k, k + 1,
                           {**label, f"state{k}": lab})

    for (U, rho1) in open_cases:
        rho_other = {p: rho1[p] for p in PRIMES if p != p_star}
        base0 = ({x for x in range(q_star) if x % p_star == 0}
                 if p_star in U else set())
        refine(U, rho_other, base0, 2, {})
    return open_leaves


def joint_lp(A3, A5, e3, C):
    """
    Minimise sum_d C[d] * M[v_3(d)][v_5(d)] over rational tables
    w(z3, z5) >= 0 on A3 x A5 with total weight 1, where
    M[f][g] >= every (f, g)-fibre sum of w.  C: dict d -> Fraction for
    patches (already folded with the other primes' rho factors).
    Returns (w dict {(z3,z5): Fraction}, M dict {(f,g): Fraction},
             exact_total Fraction) or None on solver timeout/unknown.
    """
    import z3

    pairs = [(x, y) for x in A3 for y in A5]
    # fibre index: for each (f, g), map (a, b) -> list of pair indices
    levels = [(f, g) for f in range(e3 + 1) for g in range(3)]
    fibres = {}
    for (f, g) in levels:
        m3, m5 = 3 ** f, 5 ** g
        dmap = {}
        for i, (x, y) in enumerate(pairs):
            dmap.setdefault((x % m3, y % m5), []).append(i)
        fibres[(f, g)] = dmap
    # objective coefficients per level
    Clev = {}
    for d, c in C.items():
        key = (vp(d, 3), vp(d, 5))
        Clev[key] = Clev.get(key, Fraction(0)) + c

    opt = z3.Optimize()
    opt.set(timeout=LP_TIMEOUT_MS)
    w = [z3.Real(f"w_{i}") for i in range(len(pairs))]
    M = {lev: z3.Real(f"M_{lev[0]}_{lev[1]}") for lev in levels}
    for wi in w:
        opt.add(wi >= 0)
    opt.add(z3.Sum(w) == 1)
    for lev, dmap in fibres.items():
        if lev == (0, 0):
            continue
        for idxs in dmap.values():
            opt.add(M[lev] >= z3.Sum([w[i] for i in idxs]))
    obj = z3.Sum([z3.Q(c.numerator, c.denominator) * M[lev]
                  for lev, c in Clev.items() if lev != (0, 0) and c])
    opt.minimize(obj)
    if opt.check() != z3.sat:
        return None
    model = opt.model()

    def to_frac(v):
        v = model.eval(v, model_completion=True)
        return Fraction(v.numerator_as_long(), v.denominator_as_long())

    wex = {}
    for i, pr in enumerate(pairs):
        val = to_frac(w[i])
        if val > 0:
            wex[pr] = val
    assert sum(wex.values()) == 1, "joint weights do not sum to 1"
    # exact M and total from the weights alone
    Mex = {}
    for lev, dmap in fibres.items():
        if lev == (0, 0):
            Mex[lev] = Fraction(1)
            continue
        Mex[lev] = max(sum(wex.get(pairs[i], Fraction(0)) for i in idxs)
                       for idxs in dmap.values())
    total = Fraction(0)
    for d, c in C.items():
        total += c * Mex[(vp(d, 3), vp(d, 5))]
    return wex, Mex, total


def run_one(N):
    t0 = time.time()
    FAC = factorize(N)
    PRIMES = sorted(FAC)
    POOL = divisors_gt1(N)
    FSET = sorted(p ** f for p, e in FAC.items() for f in range(1, e + 1))
    PATCHES = [d for d in POOL if d not in set(FSET)]
    e3 = FAC[3]
    others = [p for p in PRIMES if p not in (3, 5)]

    plus = json.loads((RESULTS / f"certvariant_plus_N{N}.json").read_text())
    plus_open = {}
    for e in plus["leaves"]:
        if not e["closed_by"]:
            key = (tuple(e["U"]), e.get("state2"), e.get("state3"))
            plus_open[key] = e
    leaves = regenerate_open_leaves(N, FAC, PRIMES, PATCHES)
    targets = []
    for (U, rho_other, A3, label) in leaves:
        key = (tuple(U), label.get("state2"), label.get("state3"))
        if key in plus_open:
            targets.append((U, rho_other, A3, label))
    print(f"N={N}: {len(targets)} leaves still open after plus "
          f"(regenerated {len(leaves)})", flush=True)

    results = []
    n_closed = 0
    for (U, rho_other, A3, label) in targets:
        entry = {"U": U, **label, "A3_size": len(A3)}
        # folded coefficients C_d = prod_{p not in {3,5}} rho_p(v_p(d))
        C = {}
        for d in PATCHES:
            term = Fraction(1)
            for p in others:
                term *= rho_other[p][vp(d, p)]
            C[d] = term
        base5 = ({x for x in range(25) if x % 5 == 0}
                 if 5 in U else set())
        # 25-states in orbits: [unused], [class0], [class1..4 via unit 1]
        orbits = [("25unused", base5, None),
                  ("25class0", base5 | {x for x in range(25)
                                        if x % 25 == 0}, None),
                  ("25class1", base5 | {x for x in range(25)
                                        if x % 25 == 1}, [1, 2, 3, 4])]
        state_results = {}
        all_states_closed = True
        for (lab5, base5k, orbit_targets) in orbits:
            A5 = [x for x in range(25) if x not in base5k]
            sol = joint_lp(A3, A5, e3, C)
            if sol is None:
                state_results[lab5] = {"solver": "timeout_or_unknown"}
                all_states_closed = False
                continue
            wex, Mex, total = sol
            rec = {"A5_size": len(A5), "joint_sum": str(total),
                   "excluded": bool(total < 1),
                   "weights_nonzero": {f"{x},{y}": str(v)
                                       for (x, y), v in wex.items()},
                   "M": {f"{f},{g}": str(v) for (f, g), v in Mex.items()
                         if (f, g) != (0, 0)}}
            state_results[lab5] = rec
            if total >= 1:
                all_states_closed = False
                continue
            if orbit_targets:
                # transport weights by unit u = r (maps class 1 -> class r)
                for r in orbit_targets[1:]:
                    A5r = [x for x in range(25)
                           if x not in (base5 | {x for x in range(25)
                                                 if x % 25 == r})]
                    wr = {}
                    for (x, y), v in wex.items():
                        wr[(x, (r * y) % 25)] = v
                    assert all(y in A5r for (_x, y) in wr), \
                        "transported weight leaves A5(r)"
                    # exact M and total for the transported table
                    pairs_r = [(x, y) for x in A3 for y in A5r]
                    Mr = {}
                    for f in range(e3 + 1):
                        for g in range(3):
                            m3, m5 = 3 ** f, 5 ** g
                            dmap = {}
                            for pr in pairs_r:
                                dmap.setdefault((pr[0] % m3, pr[1] % m5),
                                                []).append(pr)
                            if (f, g) == (0, 0):
                                Mr[(f, g)] = Fraction(1)
                            else:
                                Mr[(f, g)] = max(
                                    sum(wr.get(pr, Fraction(0))
                                        for pr in idxs)
                                    for idxs in dmap.values())
                    totr = Fraction(0)
                    for d, c in C.items():
                        totr += c * Mr[(vp(d, 3), vp(d, 5))]
                    assert totr == total, \
                        f"transport changed the sum: {totr} vs {total}"
                    state_results[f"25class{r}"] = {
                        "A5_size": len(A5r), "joint_sum": str(totr),
                        "excluded": bool(totr < 1),
                        "transported_from": "25class1",
                        "weights_nonzero": {f"{x},{y}": str(v)
                                            for (x, y), v in wr.items()},
                        "M": {f"{f},{g}": str(v)
                              for (f, g), v in Mr.items()
                              if (f, g) != (0, 0)}}
        entry["states25"] = state_results
        entry["closed_by"] = ("joint_weights" if all_states_closed
                              and len(state_results) == 6 else None)
        if entry["closed_by"]:
            n_closed += 1
        results.append(entry)
        print(f"  leaf U={U} {label}: closed={entry['closed_by']} "
              f"({time.time()-t0:.0f}s)", flush=True)

    all_closed = n_closed == len(targets)
    out = {"N": N, "factorization": {str(p): e for p, e in FAC.items()},
           "method": "certvariant_joint: arbitrary joint weights on "
                     "A^(3) x A^(5) after the modulus-25 case split; "
                     "single LP minimising the true bound",
           "evidence_grade": "Python exact rational arithmetic (Fraction); "
                             "LP weights from z3 Optimize re-verified "
                             "exactly; NOT a Lean kernel certificate, "
                             "NOT a z3 SAT verdict",
           "target_leaves": len(targets), "leaves_closed": n_closed,
           "all_leaves_excluded": all_closed,
           "verdict": ("EXCLUDED_BY_CASE_SPLIT_CERTIFICATE_JOINT"
                       if all_closed else "PARTIAL: some branches open"),
           "leaves": results,
           "elapsed_s": round(time.time() - t0, 2)}
    with open(RESULTS / f"certvariant_joint_N{N}.json", "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    print(f"N={N}: joint closed {n_closed}/{len(targets)}; "
          f"VERDICT {out['verdict']} ({out['elapsed_s']} s)", flush=True)
    return out


def main():
    ns = [int(x) for x in sys.argv[1:]]
    if not ns:
        print("usage: certvariant_joint.py N [N ...]")
        return 2
    for n in ns:
        run_one(n)
    return 0


if __name__ == "__main__":
    sys.exit(main())
