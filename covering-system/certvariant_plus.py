#!/usr/bin/env python3
"""
Phase-5, second attack on the two residuals left PARTIAL by
certvariant_generic.py (N = 11486475 and 12837825; both have 5^2 | N).

certvariant_generic closed every stage-1 case except some tower leaves
at p* = 3 where the LP product weights (proxy objective sum_f M_f) left
weighted sums in [1.002, 1.042].  This script regenerates exactly those
open leaves (same stage-1 + 3-tower computation, deterministic) and
attacks each with three successively stronger closers:

  step 0  LP product weights at 3 with the TRUE weighted-sum objective
          (minimise sum_d c_d * M_{v_3(d)} directly, an LP since the
          weighted sum is a sum of maxima of linear functions of w;
          strictly stronger than the proxy objective sum_f M_f).
  step 1  Case split at prime 5 (modulus 25 unused, or canonical class
          r in [0,5) -- orbit under the shifts preserving all earlier
          normal forms, CRT-independent of the 3-tower).  A^(5) becomes
          explicit; unweighted sum with the state-specialised rho_5.
  step 2  Step-1 split + step-0 LP weights at 3.
  step 3  Step-1 split + product weights at BOTH 3 and 5, found by
          alternating exact LPs (each half-step is an LP minimising the
          true weighted sum with the other prime's weights fixed).

Soundness: heuristics (LP objectives, alternation) only PROPOSE
weights; every verdict is the exact Fraction recomputation of the
weighted sum from the final rational weights, as in
sat6891885_certvariant.py.  Evidence grade: Python exact rational
arithmetic; NOT a Lean kernel certificate, NOT a z3 SAT verdict.

Usage:  python3 certvariant_plus.py N [N ...]
Writes: results/certvariant_plus_N<N>.json per N.
"""

import json
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
RESULTS = Path(__file__).resolve().parent / "results"

from certvariant_generic import (factorize, divisors_gt1, vp,  # noqa: E402
                                 local_rho, rho_prime_state, fracs)


def bins_of(A, p, e):
    bins = {}
    for f in range(1, e + 1):
        mod = p ** f
        b = {}
        for x in A:
            b.setdefault(x % mod, []).append(x)
        bins[f] = b
    return bins


def exact_M(w, bins, e):
    return {f: max(sum(w[x] for x in pts) for pts in bins[f].values())
            for f in range(1, e + 1)}


def lp_min_weighted_sum(A, p, e, C):
    """
    Minimise sum_{f>=1} C[f] * M_f over rational weights w on A
    (sum w = 1, w >= 0, M_f >= every level-f bin sum).  C: dict f ->
    Fraction (the folded coefficients of the true weighted sum).
    Returns exact (w dict, M dict).  z3 only proposes; caller re-verifies.
    """
    import z3

    bins = bins_of(A, p, e)
    opt = z3.Optimize()
    w = {x: z3.Real(f"w_{x}") for x in A}
    M = {f: z3.Real(f"M_{f}") for f in range(1, e + 1)}
    for x in A:
        opt.add(w[x] >= 0)
    opt.add(z3.Sum([w[x] for x in A]) == 1)
    for f in range(1, e + 1):
        for pts in bins[f].values():
            opt.add(M[f] >= z3.Sum([w[x] for x in pts]))
    obj = z3.Sum([z3.Q(C[f].numerator, C[f].denominator) * M[f]
                  for f in range(1, e + 1) if C.get(f)])
    opt.minimize(obj)
    assert opt.check() == z3.sat, "LP infeasible"
    model = opt.model()

    def to_frac(v):
        v = model.eval(v, model_completion=True)
        return Fraction(v.numerator_as_long(), v.denominator_as_long())

    wex = {x: to_frac(w[x]) for x in A}
    assert sum(wex.values()) == 1
    return wex, exact_M(wex, bins, e)


def run_one(N):
    t0 = time.time()
    FAC = factorize(N)
    PRIMES = sorted(FAC)
    POOL = divisors_gt1(N)
    FSET = sorted(p ** f for p, e in FAC.items() for f in range(1, e + 1))
    PATCHES = [d for d in POOL if d not in set(FSET)]
    assert FAC.get(5) == 2, "certvariant_plus expects 5^2 | N"
    p_star, e_star = 3, FAC[3]
    q_star = 3 ** e_star
    assert e_star >= 2

    def case_sum(rho_by_prime):
        total = Fraction(0)
        for d in PATCHES:
            term = Fraction(1)
            for p in PRIMES:
                term *= rho_by_prime[p][vp(d, p)]
            total += term
        return total

    # ---- regenerate stage 1 + tower refinement (as certvariant_generic)
    rho_state = {p: {st: rho_prime_state(p, FAC[p], st)
                     for st in ("used0", "unused")} for p in PRIMES}
    open_cases = []
    for mask in range(1 << len(PRIMES)):
        U = [PRIMES[i] for i in range(len(PRIMES)) if mask >> i & 1]
        rho = {p: rho_state[p]["used0" if p in U else "unused"]
               for p in PRIMES}
        if case_sum(rho) >= 1:
            open_cases.append((U, rho))

    open_leaves = []  # (U, rho_other, A3, label)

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

    # The generic run's LP (proxy objective) already closed some leaves;
    # here we only need leaves whose BEST possible status is open.  We
    # re-derive openness with the stronger step 0 directly: a leaf is a
    # target iff step 0 fails on it.  (Leaves closed by the weaker proxy
    # LP are certainly closed by step 0's LP?  Not formally identical,
    # but step 0 minimises the true sum over the same feasible set, so
    # its optimum is <= the proxy run's achieved sum.  Hence step 0
    # closes every leaf the generic run closed, and possibly more.)

    others = [p for p in PRIMES if p not in (3, 5)]

    def coeff_C(rho5w, rho3w_fixed=None, at=3):
        """Folded LP coefficients: for LP at prime `at`, C[f] = sum over
        patches with v_at(d) = f of the product of all other factors."""
        C = {}
        for d in PATCHES:
            term = Fraction(1)
            for p in others:
                term *= rho_other_global[p][vp(d, p)]
            if at == 3:
                term *= rho5w[vp(d, 5)]
                f = vp(d, 3)
            else:
                term *= rho3w_fixed[vp(d, 3)]
                f = vp(d, 5)
            C[f] = C.get(f, Fraction(0)) + term
        return C

    def total_weighted(rho3w, rho5w):
        total = Fraction(0)
        for d in PATCHES:
            term = rho3w[vp(d, 3)] * rho5w[vp(d, 5)]
            for p in others:
                term *= rho_other_global[p][vp(d, p)]
            total += term
        return total

    results = []
    n_closed = 0
    for (U, rho_other, A3, label) in open_leaves:
        rho_other_global = rho_other
        rho5_stage1 = rho_other[5]
        entry = {"U": U, **label, "A3_size": len(A3)}
        closed_by = None

        # ---- step 0: true-sum LP at 3, stage-1 rho_5
        C = coeff_C(rho5_stage1, at=3)
        w3, M3 = lp_min_weighted_sum(A3, 3, e_star, C)
        rho3w = [Fraction(1)] + [M3[f] for f in range(1, e_star + 1)]
        s0 = total_weighted(rho3w, rho5_stage1)
        entry["step0_sum"] = str(s0)
        if s0 < 1:
            closed_by = "step0_lp3_true_sum"
            entry["weights3_nonzero"] = {str(x): str(w3[x])
                                         for x in A3 if w3[x] > 0}
            entry["M3"] = {str(f): str(M3[f]) for f in M3}
        else:
            # ---- steps 1-3: split at prime 5
            base5 = ({x for x in range(25) if x % 5 == 0}
                     if 5 in U else set())
            states5 = [("25unused", base5)]
            for r in range(5):
                states5.append((f"25class{r}",
                                base5 | {x for x in range(25)
                                         if x % 25 == r}))
            sub_results = []
            for (lab5, base5k) in states5:
                A5 = [x for x in range(25) if x not in base5k]
                # unweighted rho_5 of the explicit set
                cnt5 = len(A5)
                rho5_state = [Fraction(1)]
                for f in (1, 2):
                    mod = 5 ** f
                    bins = [0] * mod
                    for x in A5:
                        bins[x % mod] += 1
                    rho5_state.append(Fraction(max(bins), cnt5))
                sub = {"state5": lab5, "A5_size": cnt5}
                # step 1: unweighted at both primes (rho_3 unweighted
                # from explicit A3)
                cnt3 = len(A3)
                rho3_unw = [Fraction(1)]
                for f in range(1, e_star + 1):
                    mod = 3 ** f
                    bins = [0] * mod
                    for x in A3:
                        bins[x % mod] += 1
                    rho3_unw.append(Fraction(max(bins), cnt3))
                s1 = total_weighted(rho3_unw, rho5_state)
                sub["step1_sum"] = str(s1)
                if s1 < 1:
                    sub["closed_by"] = "step1_split5_unweighted"
                    sub_results.append(sub)
                    continue
                # step 2: LP at 3 with this state's rho_5
                C = coeff_C(rho5_state, at=3)
                w3, M3 = lp_min_weighted_sum(A3, 3, e_star, C)
                rho3w = [Fraction(1)] + [M3[f]
                                         for f in range(1, e_star + 1)]
                s2 = total_weighted(rho3w, rho5_state)
                sub["step2_sum"] = str(s2)
                if s2 < 1:
                    sub["closed_by"] = "step2_split5_lp3"
                    sub["weights3_nonzero"] = {
                        str(x): str(w3[x]) for x in A3 if w3[x] > 0}
                    sub["M3"] = {str(f): str(M3[f]) for f in M3}
                    sub_results.append(sub)
                    continue
                # step 3: alternating two-prime product weights
                w5 = {x: Fraction(1, cnt5) for x in A5}
                bins5 = bins_of(A5, 5, 2)
                M5 = exact_M(w5, bins5, 2)
                best = None
                for _round in range(3):
                    rho5w = [Fraction(1), M5[1], M5[2]]
                    C = coeff_C(rho5w, at=3)
                    w3, M3 = lp_min_weighted_sum(A3, 3, e_star, C)
                    rho3w = [Fraction(1)] + [M3[f]
                                             for f in range(1, e_star + 1)]
                    C5 = coeff_C(None, rho3w_fixed=rho3w, at=5)
                    w5, M5 = lp_min_weighted_sum(A5, 5, 2, C5)
                    rho5w = [Fraction(1), M5[1], M5[2]]
                    s3 = total_weighted(rho3w, rho5w)
                    if best is None or s3 < best[0]:
                        best = (s3, w3, M3, w5, M5)
                s3, w3, M3, w5, M5 = best
                sub["step3_sum"] = str(s3)
                if s3 < 1:
                    sub["closed_by"] = "step3_split5_two_prime_weights"
                    sub["weights3_nonzero"] = {
                        str(x): str(w3[x]) for x in A3 if w3[x] > 0}
                    sub["M3"] = {str(f): str(M3[f]) for f in M3}
                    sub["weights5_nonzero"] = {
                        str(x): str(w5[x]) for x in A5 if w5[x] > 0}
                    sub["M5"] = {str(f): str(M5[f]) for f in M5}
                sub_results.append(sub)
            entry["split5"] = sub_results
            if all("closed_by" in sr for sr in sub_results):
                closed_by = "split5_family"
        entry["closed_by"] = closed_by
        if closed_by:
            n_closed += 1
        results.append(entry)

    all_closed = n_closed == len(open_leaves)
    out = {"N": N, "factorization": {str(p): e for p, e in FAC.items()},
           "method": "certvariant_plus: true-sum LP at 3; case split at "
                     "prime 5 (modulus 25); two-prime product weights",
           "evidence_grade": "Python exact rational arithmetic (Fraction); "
                             "LP weights from z3 Optimize re-verified "
                             "exactly; NOT a Lean kernel certificate, "
                             "NOT a z3 SAT verdict",
           "open_leaves_from_generic_tree": len(open_leaves),
           "leaves_closed": n_closed,
           "all_leaves_excluded": all_closed,
           "verdict": ("EXCLUDED_BY_CASE_SPLIT_CERTIFICATE_PLUS"
                       if all_closed else "PARTIAL: some branches open"),
           "leaves": results,
           "elapsed_s": round(time.time() - t0, 2)}
    with open(RESULTS / f"certvariant_plus_N{N}.json", "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    print(f"N={N}: generic-tree open leaves {len(open_leaves)}, "
          f"closed by plus stages {n_closed}; "
          f"VERDICT {out['verdict']} ({out['elapsed_s']} s)", flush=True)
    return out


def main():
    ns = [int(x) for x in sys.argv[1:]]
    if not ns:
        print("usage: certvariant_plus.py N [N ...]")
        return 2
    for n in ns:
        run_one(n)
    return 0


if __name__ == "__main__":
    sys.exit(main())
