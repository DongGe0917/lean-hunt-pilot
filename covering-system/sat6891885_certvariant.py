#!/usr/bin/env python3
"""
Line-1, phase 3: case-split level-3 certificate for the breakpoint N = 6891885.

Result (see results/sat_N6891885_certvariant.json): N = 6891885 is EXCLUDED
by an exact rational certificate -- a case-split refinement of the level-3
(per-prime CRT capacity) framework of crt3_capacity.py / crt3x_exact.py,
which on its own cannot exclude this N (exact max sum 211973/209920 > 1,
see 进展-04.md SS3).  Evidence grade: Python exact rational arithmetic
(fractions.Fraction) + one z3 *linear-real-arithmetic* LP per terminal
branch whose rational solution is re-verified exactly in this script.
This is NOT a Lean kernel certificate and NOT a z3 SAT verdict.

Mathematical outline
--------------------
Pool P = {d : d | N, d > 1} (159 moduli), forcer family F = prime powers
{3,9,27,81,5,7,11,13,17}.  For a hypothetical covering S and U = S cap F,
A_U = points of Z/NZ avoiding every class of U factorises over primes
(CRT).  A point of A_U can only be covered by a patch d in P \\ F, and
    max_a |A_U cap (a mod d)| / |A_U| <= prod_p rho_p(v_p(d)),
where rho_p(f) is the worst case over local configurations at p of
(max bin of A^(p) in a class mod p^f) / |A^(p)|.  Hence
    sum_{d in P\\F} prod_p rho_p(v_p(d)) < 1
excludes the (sub)case.  This is exactly the level-3 theorem; the case
splits below only *specialise the local data* rho_p:

Stage 1 (primes).  Covering systems are invariant under a global shift
z -> z + t.  By CRT, t mod p can be prescribed independently for each
distinct prime p | N, so for every prime that IS used we may shift its
class to 0 -- simultaneously for all primes.  Case split over
U subseteq {3,5,7,11,13,17} = set of primes used:
  * p in U:     local configs at p have the fixed forbidden class 0 mod p
                plus arbitrary subsets/classes of the higher powers p^f.
  * p notin U:  modulus p is forbidden entirely; local configs at p use
                only the higher powers p^f (f >= 2).
rho_p is recomputed per state by brute force over Z/p^{e_p}Z.
62 of 64 cases have sum < 1; the open ones are U = all primes and
U = all primes except 17.

Stage 2 (modulus 9).  In the open cases 3 in U.  Shifts preserving the
stage-1 normal form satisfy t = 0 (mod 3), so t mod 9 in {0,3,6} permutes
the three classes mod 9 above a fixed class mod 3; rho is invariant
under this translation (it permutes bins and bijects the still-free
configurations of 27 and 81).  Split on modulus 9: unused, or used with
canonical class r = a_9 mod 3 in {0,1,2} (representative class r mod 9).
r = 0 is redundant (subset of the 0 mod 3 class) and coincides with
unused; both are excluded.  Open: r in {1,2}.

Stage 3 (modulus 27).  Shifts preserving stages 1-2 have t = 0 (mod 9);
the relative invariant of (a_9, a_27) is delta = (a_27 - a_9) mod 9.
Representatives: a_9 = r (mod 9), a_27 = s (mod 27), s in 0..8 (delta
ranges over all residues as s varies; rho depends only on the orbit,
by the same translation argument).  Split: 27 unused, or class s.
Open: 8 (U, r, s) branches -- exactly the "tower" configurations where
the 9- and 27-classes stack disjointly inside one nonzero mod-3 class,
reproducing the level-3 worst signature.

Stage 4 (modulus 81).  Shifts preserving stages 1-3 have t = 0 (mod 27);
relative invariant delta' = (a_81 - a_27) mod 27.  Representatives:
a_81 = u in 0..26, or 81 unused.  The local set A^(3) is then a single
explicit 41-point set (no configuration maximum left).  204 of 224
subcases are excluded by the exact unweighted bound; the 40 open ones
are precisely those with the full worst signature
|A| = 41, g = (41, 27, 9, 3, 1).

Stage 5 (weighted counting for the tower branches).  For an open tower
branch the local set A^(3) is explicit, so we may use non-uniform
product weights: w(z) = w_3(z mod 81) * prod_{p != 3} 1_{A^(p)}}(z mod p).
With W_3 = sum w_3 and M_f = max bin weight of w_3 at level f, the same
CRT factorisation gives the sufficient condition
    sum_{d in P\\F} [ prod_{p != 3} rho_p(v_p(d)) ] * (M_{v_3(d)} / W_3) < 1
(rho_p for p != 3 as in stage 1; M_0 / W_3 = 1).  Weights are found by an
LP (minimise sum_{f>=1} M_f subject to W_3 = 1, M_f >= every bin sum,
w >= 0) solved with z3 Optimize over the rationals, then RE-VERIFIED
exactly with Fractions in this script: only the exact recomputation is
used for the verdict.  All 40 tower branches close (worst LP value
11/12 = 0.9166.. against thresholds 0.9640.. / 0.9746..).

Every leaf of the case tree is closed, and the cases are exhaustive
(every covering system, after the WLOG shift, lies in exactly one leaf),
so no covering system with distinct odd moduli has lcm 6891885.

Usage:  ~/workspace/lean-hunt-pilot/shared/venv/bin/python sat6891885_certvariant.py
Writes: results/sat_N6891885_certvariant.json
"""

import itertools
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

N = 6891885
RESULTS = Path(__file__).resolve().parent / "results"


# ---------------------------------------------------------------- basics

def factorize(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors_gt1(n):
    divs = set()
    i = 1
    while i * i <= n:
        if n % i == 0:
            divs.add(i)
            divs.add(n // i)
        i += 1
    return sorted(d for d in divs if d > 1)


def vp(d, p):
    f = 0
    while d % p == 0:
        d //= p
        f += 1
    return f


FAC = factorize(N)                       # {3:4, 5:1, 7:1, 11:1, 13:1, 17:1}
PRIMES = sorted(FAC)                     # [3, 5, 7, 11, 13, 17]
POOL = divisors_gt1(N)                   # 159 moduli
FSET = sorted(p ** f for p, e in FAC.items() for f in range(1, e + 1))
PATCHES = [d for d in POOL if d not in set(FSET)]


# ---------------------------------------------------------------- rho tables

def local_rho(p, e, base_blocked, parts):
    """
    rho[f] (f = 0..e) = max over local configurations of g[f] / |A|,
    where A = Z/p^eZ avoiding `base_blocked` (a set of residues) and one
    chosen class for each prime power p^f, f in `parts` (each part may
    also be unused).  g[f] = max over classes c mod p^f of |A cap c|.
    Exact Fractions, brute force.
    """
    q = p ** e
    options = []
    for f in parts:
        mod = p ** f
        options.append([None] + list(range(mod)))
    sigs = set()
    for combo in itertools.product(*options):
        blocked = bytearray(q)
        for x in base_blocked:
            blocked[x] = 1
        for f, a in zip(parts, combo):
            if a is None:
                continue
            mod = p ** f
            for x in range(a, q, mod):
                blocked[x] = 1
        A = [x for x in range(q) if not blocked[x]]
        assert A, f"empty local A at p={p}"
        g = [0] * (e + 1)
        g[0] = len(A)
        for f in range(1, e + 1):
            mod = p ** f
            bins = [0] * mod
            for x in A:
                bins[x % mod] += 1
            g[f] = max(bins)
        sigs.add((len(A), tuple(g)))
    return [max(Fraction(g[f], cnt) for (cnt, g) in sigs) for f in range(e + 1)]


def rho_prime_state(p, e, state):
    """Stage-1 rho for one prime: state in {'used0', 'unused'}."""
    q = p ** e
    if state == "used0":
        base = {x for x in range(q) if x % p == 0}
    else:
        base = set()
    return local_rho(p, e, base, list(range(2, e + 1)))


def case_sum(rho_by_prime):
    """sum_{d in PATCHES} prod_p rho_p[v_p(d)], exact."""
    total = Fraction(0)
    for d in PATCHES:
        term = Fraction(1)
        for p in PRIMES:
            term *= rho_by_prime[p][vp(d, p)]
        total += term
    return total


def fracs(xs):
    return [str(x) for x in xs]


# ---------------------------------------------------------------- LP weights

def lp_weights(A3):
    """
    A3: explicit local set at p=3 (list of residues mod 81).
    Returns (w, M, sumM): exact rational weights w (dict residue->Fraction,
    sum 1), M[f] = max bin weight at level f (f=1..4), sumM = sum M[f].
    LP solved by z3 Optimize; M recomputed exactly from w.
    """
    import z3

    bins = {}
    for f in range(1, 5):
        mod = 3 ** f
        b = {}
        for x in A3:
            b.setdefault(x % mod, []).append(x)
        bins[f] = b
    opt = z3.Optimize()
    w = {x: z3.Real(f"w_{x}") for x in A3}
    M = {f: z3.Real(f"M_{f}") for f in range(1, 5)}
    for x in A3:
        opt.add(w[x] >= 0)
    opt.add(z3.Sum([w[x] for x in A3]) == 1)
    for f in range(1, 5):
        for pts in bins[f].values():
            opt.add(M[f] >= z3.Sum([w[x] for x in pts]))
    h = opt.minimize(z3.Sum([M[f] for f in range(1, 5)]))
    assert opt.check() == z3.sat, "LP infeasible"
    model = opt.model()

    def to_frac(v):
        v = model.eval(v, model_completion=True)
        return Fraction(v.numerator_as_long(), v.denominator_as_long())

    wex = {x: to_frac(w[x]) for x in A3}
    assert sum(wex.values()) == 1, "LP weights do not sum to 1"
    Mex = {}
    for f in range(1, 5):
        Mex[f] = max(sum(wex[x] for x in pts) for pts in bins[f].values())
    return wex, Mex, sum(Mex.values())


def weighted_sum(rho_by_prime_other, Mex, W3):
    """Stage-5 sum: patches factorised with weighted rho at p=3."""
    rho3w = [Fraction(1)] + [Mex[f] / W3 for f in range(1, 5)]
    total = Fraction(0)
    for d in PATCHES:
        term = rho3w[vp(d, 3)]
        for p in PRIMES:
            if p != 3:
                term *= rho_by_prime_other[p][vp(d, p)]
        total += term
    return total


# ---------------------------------------------------------------- main

def main():
    t0 = time.time()
    out = {"N": N, "factorization": {str(p): e for p, e in FAC.items()},
           "pool_size": len(POOL), "F": FSET, "n_patches": len(PATCHES),
           "method": "case-split level-3 CRT capacity certificate + LP product weights (tower leaves)",
           "evidence_grade": "Python exact rational arithmetic (Fraction); LP weights from z3 "
                             "Optimize (linear real arithmetic) re-verified exactly; "
                             "NOT a Lean kernel certificate, NOT a z3 SAT verdict"}

    # cross-check: normal level-3 rho at p=3 must match crt3x record
    crt3x = json.loads((RESULTS / "crt3x_N6891885.json").read_text())
    rho3_normal = local_rho(3, 4, set(), [1, 2, 3, 4])
    assert fracs(rho3_normal) == crt3x["rho_bar"]["3"], "rho_3 cross-check failed"
    out["cross_check_rho3_normal"] = fracs(rho3_normal)

    # ---------------- stage 1: prime cases
    stage1 = []
    open_cases = []
    rho_state = {}
    for p in PRIMES:
        e = FAC[p]
        rho_state[p] = {st: rho_prime_state(p, e, st) for st in ("used0", "unused")}
    out["rho_prime_states"] = {
        str(p): {st: fracs(rho_state[p][st]) for st in rho_state[p]} for p in PRIMES}
    # sanity: used0 at p=3 equals the normal level-3 rho (worst config attains it)
    assert rho_state[3]["used0"] == rho3_normal
    for mask in range(1 << len(PRIMES)):
        U = [PRIMES[i] for i in range(len(PRIMES)) if mask >> i & 1]
        rho = {p: rho_state[p]["used0" if p in U else "unused"] for p in PRIMES}
        s = case_sum(rho)
        entry = {"U": U, "sum": str(s), "margin": str(1 - s),
                 "excluded": bool(s < 1)}
        stage1.append(entry)
        if s >= 1:
            open_cases.append((U, rho))
    out["stage1_prime_cases"] = stage1
    out["stage1_open"] = [U for (U, _rho) in open_cases]
    assert len(open_cases) == 2, f"expected 2 open prime cases, got {len(open_cases)}"
    # sanity: U = all primes reproduces the crt3x exact max sum
    s_all = [e["sum"] for e in stage1 if e["U"] == PRIMES][0]
    assert s_all == crt3x["max_sum"], "stage-1 all-used sum != crt3x max_sum"

    # ---------------- stages 2-4: refine p=3 in the open cases
    base0 = {x for x in range(81) if x % 3 == 0}   # class 0 mod 3 (3 in U)
    tree = {"stage2": [], "stage3": [], "stage4": [], "stage5": []}
    tower_branches = []   # (U, rho_other, A3, label)
    for (U, rho1) in open_cases:
        assert 3 in U
        rho_other = {p: rho1[p] for p in PRIMES if p != 3}
        states9 = [("9unused", base0, [3, 4])]
        for r in (0, 1, 2):
            states9.append((f"9class{r}",
                            base0 | {x for x in range(81) if x % 9 == r}, [3, 4]))
        for (lab9, base9, parts9) in states9:
            rho3 = local_rho(3, 4, base9, parts9)
            s = case_sum({**rho_other, 3: rho3})
            e2 = {"U": U, "state9": lab9, "sum": str(s), "margin": str(1 - s),
                  "excluded": bool(s < 1)}
            tree["stage2"].append(e2)
            if s >= 1:
                r = int(lab9[-1])
                states27 = [("27unused", base9, [4])]
                for sv in range(9):
                    states27.append((f"27class{sv}",
                                     base9 | {x for x in range(81) if x % 27 == sv}, [4]))
                for (lab27, base27, parts27) in states27:
                    rho3 = local_rho(3, 4, base27, parts27)
                    s = case_sum({**rho_other, 3: rho3})
                    e3 = {"U": U, "state9": lab9, "state27": lab27, "sum": str(s),
                          "margin": str(1 - s), "excluded": bool(s < 1)}
                    tree["stage3"].append(e3)
                    if s >= 1:
                        states81 = [("81unused", base27)]
                        for u in range(27):
                            states81.append((f"81point{u}", base27 | {u}))
                        for (lab81, base81) in states81:
                            rho3 = local_rho(3, 4, base81, [])
                            s = case_sum({**rho_other, 3: rho3})
                            e4 = {"U": U, "state9": lab9, "state27": lab27,
                                  "state81": lab81, "sum": str(s),
                                  "margin": str(1 - s), "excluded": bool(s < 1)}
                            tree["stage4"].append(e4)
                            if s >= 1:
                                A3 = [x for x in range(81) if x not in base81]
                                tower_branches.append(
                                    (U, rho_other, A3,
                                     {"state9": lab9, "state27": lab27, "state81": lab81}))
    out["tree_counts"] = {
        "stage2_nodes": len(tree["stage2"]),
        "stage3_nodes": len(tree["stage3"]),
        "stage4_nodes": len(tree["stage4"]),
        "tower_branches": len(tower_branches)}
    assert len(tower_branches) == 40, f"expected 40 tower branches, got {len(tower_branches)}"

    # ---------------- stage 5: LP product weights on tower branches
    all_closed = True
    for (U, rho_other, A3, label) in tower_branches:
        assert len(A3) == 41
        wex, Mex, sumM = lp_weights(A3)
        s = weighted_sum(rho_other, Mex, sum(wex.values()))
        e5 = {"U": U, **label, "A3_size": len(A3),
              "weights_nonzero": {str(x): str(wex[x]) for x in A3 if wex[x] > 0},
              "M": {str(f): str(Mex[f]) for f in Mex},
              "sum_M": str(sumM), "weighted_sum": str(s),
              "margin": str(1 - s), "excluded": bool(s < 1)}
        tree["stage5"].append(e5)
        all_closed &= s < 1
    out["tree"] = tree
    out["all_leaves_excluded"] = bool(all_closed)
    out["verdict"] = ("EXCLUDED_BY_CASE_SPLIT_CERTIFICATE" if all_closed
                      else "PARTIAL: some tower branches open")
    out["elapsed_s"] = round(time.time() - t0, 2)

    RESULTS.mkdir(exist_ok=True)
    with open(RESULTS / "sat_N6891885_certvariant.json", "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    print(f"stage1: 64 prime cases, open = {out['stage1_open']}")
    print(f"tree counts: {out['tree_counts']}")
    print(f"stage5: {len(tree['stage5'])} tower branches, "
          f"all excluded = {all_closed}")
    worst = max(tree["stage5"], key=lambda e: Fraction(e["weighted_sum"]))
    print(f"worst tower weighted sum = {worst['weighted_sum']} "
          f"(~{float(Fraction(worst['weighted_sum'])):.6f}), margin = {worst['margin']}")
    print(f"VERDICT: {out['verdict']}  (elapsed {out['elapsed_s']} s)")
    return 0 if all_closed else 1


if __name__ == "__main__":
    sys.exit(main())
