#!/usr/bin/env python3
"""
Dual-certificate extraction for the phase-4 joint LP (certvariant_joint).

For the all-prime leaf (U = all primes, tower path state2=class1,
state3=class4) of each breakpoint N and for each 25-state whose joint-LP
optimum is > 1, this script:

  * rebuilds the exact leaf data (A3, A5, folded patch coefficients C_d)
    using the phase-4 code paths (heuristics may propose),
  * re-solves the PRIMAL joint LP with z3 Optimize and recomputes its
    optimum exactly with Fractions (must match the phase-4 value),
  * solves the DUAL LP with z3 Optimize over the rationals:

        maximise  mu
        s.t.  y_{l,phi} >= 0,
              sum_phi y_{l,phi} <= Clev[l]          for every level l != (0,0),
              sum_{(l,phi) ni i} y_{l,phi} >= mu     for every pair i in A3 x A5,

    where Clev[l] aggregates C_d over patches with (v3(d), v5(d)) = l,
    and phi ranges over the (f,g)-fibres of A3 x A5.  Weak duality gives
    total(w) >= Clev[(0,0)] + mu for EVERY admissible weight table w, so
    Clev[(0,0)] + mu = primal optimum is an exact-rational proof that
    the joint LP optimum is > 1 (the leaf state cannot be closed by
    joint (3,5) weights; by the symmetrisation argument of 进展-06 §4,
    not by any weights of the case-split + weighted-counting framework),
  * writes a self-contained certificate JSON (primal weights + dual
    variables, all exact fraction strings) for the independent verifier
    dualcert_verify.py, which shares no code with this generator.

Usage:  python3 dualcert_gen.py
Writes: dualcert/cert_N<N>_<state>.json
"""

import json
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent
sys.path.insert(0, str(PARENT))

from certvariant_generic import factorize, divisors_gt1, vp  # noqa: E402
from certvariant_joint import regenerate_open_leaves, joint_lp  # noqa: E402

LP_TIMEOUT_MS = 300_000

# (N, state25, expected phase-4 joint optimum)
TARGETS = [
    (11486475, "25unused", Fraction(12449, 12288)),
    (11486475, "25class0", Fraction(12449, 12288)),
    (11486475, "25class1", Fraction(169611, 163840)),
    (12837825, "25class1", Fraction(20857, 20480)),
]
LEAF_LABEL = {"state2": "class1", "state3": "class4"}


def build_leaf(N):
    """Rebuild the all-prime leaf (class1, class4) exactly as phase 4."""
    FAC = factorize(N)
    PRIMES = sorted(FAC)
    POOL = divisors_gt1(N)
    FSET = sorted(p ** f for p, e in FAC.items() for f in range(1, e + 1))
    PATCHES = [d for d in POOL if d not in set(FSET)]
    leaves = regenerate_open_leaves(N, FAC, PRIMES, PATCHES)
    for (U, rho_other, A3, label) in leaves:
        if U == PRIMES and label == LEAF_LABEL:
            return FAC, PRIMES, PATCHES, rho_other, A3
    raise RuntimeError(f"target leaf not regenerated for N={N}")


def state_A5(N_state, five_in_U=True):
    base5 = {x for x in range(25) if x % 5 == 0} if five_in_U else set()
    if N_state == "25unused":
        blocked = base5
    elif N_state == "25class0":
        blocked = base5 | {x for x in range(25) if x % 25 == 0}
    elif N_state == "25class1":
        blocked = base5 | {x for x in range(25) if x % 25 == 1}
    else:
        raise ValueError(N_state)
    return [x for x in range(25) if x not in blocked]


def fibres_of(A3, A5, e3):
    """levels (f,g) != (0,0) -> {(a,b): [pair indices]} (nonempty only)."""
    pairs = [(x, y) for x in A3 for y in A5]
    levels = [(f, g) for f in range(e3 + 1) for g in range(3)
              if (f, g) != (0, 0)]
    fibres = {}
    for (f, g) in levels:
        m3, m5 = 3 ** f, 5 ** g
        dmap = {}
        for i, (x, y) in enumerate(pairs):
            dmap.setdefault((x % m3, y % m5), []).append(i)
        fibres[(f, g)] = dmap
    return pairs, levels, fibres


def dual_lp(A3, A5, e3, Clev):
    """Solve the dual LP exactly (z3 rational simplex); return
    (mu Fraction, y dict {(f,g,a,b): Fraction} sparse)."""
    import z3

    pairs, levels, fibres = fibres_of(A3, A5, e3)
    # pair -> list of (level, fibre key) containing it
    cover = [[] for _ in pairs]
    yvars = {}
    opt = z3.Optimize()
    opt.set(timeout=LP_TIMEOUT_MS)
    for lev in levels:
        for (a, b), idxs in fibres[lev].items():
            v = z3.Real(f"y_{lev[0]}_{lev[1]}_{a}_{b}")
            yvars[(lev, (a, b))] = v
            opt.add(v >= 0)
            for i in idxs:
                cover[i].append(v)
    for lev in levels:
        c = Clev[lev]
        opt.add(z3.Sum([yvars[(lev, fb)] for fb in fibres[lev]])
                <= z3.Q(c.numerator, c.denominator))
    mu = z3.Real("mu")
    for i in range(len(pairs)):
        opt.add(z3.Sum(cover[i]) >= mu)
    opt.maximize(mu)
    if opt.check() != z3.sat:
        return None
    model = opt.model()

    def to_frac(v):
        v = model.eval(v, model_completion=True)
        return Fraction(v.numerator_as_long(), v.denominator_as_long())

    yex = {}
    for (lev, (a, b)), v in yvars.items():
        val = to_frac(v)
        if val > 0:
            yex[(lev[0], lev[1], a, b)] = val
    return to_frac(mu), yex


def exact_selfcheck(A3, A5, e3, Clev, wex, yex, mu, V):
    """Pure-Fraction check of both sides (generator-side; the real
    acceptance test is the independent verifier)."""
    pairs, levels, fibres = fibres_of(A3, A5, e3)
    assert sum(wex.values()) == 1
    tot = Fraction(0)
    for lev in [(f, g) for f in range(e3 + 1) for g in range(3)]:
        if lev == (0, 0):
            tot += Clev[lev] * 1
            continue
        M = max(sum(wex.get(pairs[i], Fraction(0)) for i in idxs)
                for idxs in fibres[lev].values())
        tot += Clev[lev] * M
    assert tot == V, f"primal total {tot} != {V}"
    for lev in levels:
        s = sum(v for (f, g, a, b), v in yex.items() if (f, g) == lev)
        assert s <= Clev[lev], f"dual level sum violated at {lev}"
    for pr in pairs:
        x, yv = pr
        cov = Fraction(0)
        for (f, g, a, b), v in yex.items():
            if x % 3 ** f == a and yv % 5 ** g == b:
                cov += v
        assert cov >= mu, f"dual coverage violated at pair {pr}"
    assert Clev[(0, 0)] + mu == V, "strong duality gap"


def run_target(N, state, expected_V, leaf_cache):
    if N not in leaf_cache:
        leaf_cache[N] = build_leaf(N)
    FAC, PRIMES, PATCHES, rho_other, A3 = leaf_cache[N]
    e3 = FAC[3]
    others = [p for p in PRIMES if p not in (3, 5)]
    C = {}
    for d in PATCHES:
        term = Fraction(1)
        for p in others:
            term *= rho_other[p][vp(d, p)]
        C[d] = term
    Clev = {}
    for d, c in C.items():
        key = (vp(d, 3), vp(d, 5))
        Clev[key] = Clev.get(key, Fraction(0)) + c
    A5 = state_A5(state)

    # primal: same solver entry point as phase 4
    sol = joint_lp(A3, A5, e3, C)
    assert sol is not None, f"primal LP failed for N={N} {state}"
    wex, _Mex, total = sol
    assert total == expected_V, \
        f"N={N} {state}: primal total {total} != phase-4 {expected_V}"

    # dual
    got = dual_lp(A3, A5, e3, Clev)
    assert got is not None, f"dual LP failed for N={N} {state}"
    mu, yex = got
    V = Clev[(0, 0)] + mu
    assert V == total, f"N={N} {state}: dual value {V} != primal {total}"
    exact_selfcheck(A3, A5, e3, Clev, wex, yex, mu, V)
    assert V > 1

    cert = {
        "kind": "exact-rational dual certificate for the phase-4 joint LP "
                "(certvariant_joint) optimum",
        "N": N,
        "factorization": {str(p): e for p, e in FAC.items()},
        "leaf": {"U": PRIMES, **LEAF_LABEL},
        "state25": state,
        "A3": A3,
        "A5": A5,
        "Clev": {f"{f},{g}": str(c) for (f, g), c in sorted(Clev.items())},
        "primal": {
            "weights_nonzero": {f"{x},{y}": str(v)
                                for (x, y), v in sorted(wex.items())},
            "total": str(total),
        },
        "dual": {
            "mu": str(mu),
            "y_nonzero": {f"{f},{g},{a},{b}": str(v)
                          for (f, g, a, b), v in sorted(yex.items())},
        },
        "V": str(V),
        "claim": "For this leaf and 25-state, every admissible joint "
                 "weight table w on A3 x A5 (total weight 1) has "
                 "weighted-counting bound >= V > 1; and V is attained, "
                 "so the joint LP optimum is exactly V.  Hence this "
                 "state cannot be closed inside the case-split + "
                 "weighted-counting framework.",
        "evidence_grade": "Python exact rational arithmetic (Fraction); "
                          "LP optima proposed by z3 Optimize (rational "
                          "simplex) and disposed by exact primal + dual "
                          "feasibility with equal objectives; NOT a Lean "
                          "kernel certificate, NOT a z3 SAT verdict.",
    }
    out = HERE / f"cert_N{N}_{state}.json"
    out.write_text(json.dumps(cert, indent=1, ensure_ascii=False))
    print(f"N={N} {state}: V = {V} (~{float(V):.6f}); "
          f"|A3|={len(A3)}, |A5|={len(A5)}, pairs={len(A3) * len(A5)}, "
          f"primal nnz={len(wex)}, dual nnz={len(yex)} -> {out.name}",
          flush=True)
    return cert


def main():
    t0 = time.time()
    cache = {}
    for (N, state, V) in TARGETS:
        run_target(N, state, V, cache)
    print(f"all {len(TARGETS)} dual certificates generated and "
          f"self-checked ({time.time() - t0:.1f}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
