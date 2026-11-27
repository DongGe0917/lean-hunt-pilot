#!/usr/bin/env python3
"""
Phase-5: generalised case-split certificate for one stubborn N
(the method that closed the phase-3 breakpoint 6891885 in
sat6891885_certvariant.py, parameterised by N).

Method (identical mathematics to sat6891885_certvariant.py):
  Stage 1: case split over U = set of primes used by a hypothetical
    covering.  By CRT the global shift can normalise the class of every
    used prime modulus to 0 simultaneously; rho_p is recomputed per
    state ('used0' / 'unused') by brute force over Z/p^eZ.
  Stages 2..e*: refine the tower prime p* (the prime with the largest
    exponent in N, ties -> smallest prime) level by level: at level k
    the modulus p*^k is either unused or used with canonical class
    rep r in [0, p*^(k-1)) (orbit under the shifts preserving the
    earlier normal forms).  Remaining higher levels stay free.
  Final stage: leaves still open have an explicit local set A^(p*);
    close them by non-uniform product weights (LP over the rationals
    via z3 Optimize, then EXACT re-verification with Fractions -- only
    the exact recomputation decides the verdict).

Evidence grade: Python exact rational arithmetic (Fraction); NOT a Lean
kernel certificate, NOT a z3 SAT verdict.  Every number in the output
JSON is an exact fraction string, independently re-checkable (and is
re-checked by verify20m/).

Usage:  python3 certvariant_generic.py N [N ...]
Writes: results/certvariant_N<N>.json per N.
"""

import itertools
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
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


# ---------------------------------------------------------------- rho

def local_rho(p, e, base_blocked, parts):
    """
    rho[f] (f = 0..e) = max over local configurations of g[f] / |A|,
    where A = Z/p^eZ avoiding `base_blocked` (a set of residues) and one
    chosen class for each prime power p^f, f in `parts` (each part may
    also be unused).  g[f] = max over classes c mod p^f of |A cap c|.
    Exact Fractions, brute force.  (Same code as the 6891885 script.)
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
    return [max(Fraction(g[f], cnt) for (cnt, g) in sigs)
            for f in range(e + 1)]


def rho_prime_state(p, e, state):
    """Stage-1 rho for one prime: state in {'used0', 'unused'}."""
    q = p ** e
    if state == "used0":
        base = {x for x in range(q) if x % p == 0}
    else:
        base = set()
    return local_rho(p, e, base, list(range(2, e + 1)))


def fracs(xs):
    return [str(x) for x in xs]


# ---------------------------------------------------------------- LP

def lp_weights(A, p, e):
    """
    A: explicit local set at p (list of residues mod p^e).
    Returns (w, M, sumM): exact rational weights w (dict residue ->
    Fraction, sum 1), M[f] = max bin weight at level f (f = 1..e),
    sumM = sum M[f].  LP solved by z3 Optimize; M recomputed exactly.
    """
    import z3

    bins = {}
    for f in range(1, e + 1):
        mod = p ** f
        b = {}
        for x in A:
            b.setdefault(x % mod, []).append(x)
        bins[f] = b
    opt = z3.Optimize()
    w = {x: z3.Real(f"w_{x}") for x in A}
    M = {f: z3.Real(f"M_{f}") for f in range(1, e + 1)}
    for x in A:
        opt.add(w[x] >= 0)
    opt.add(z3.Sum([w[x] for x in A]) == 1)
    for f in range(1, e + 1):
        for pts in bins[f].values():
            opt.add(M[f] >= z3.Sum([w[x] for x in pts]))
    opt.minimize(z3.Sum([M[f] for f in range(1, e + 1)]))
    assert opt.check() == z3.sat, "LP infeasible"
    model = opt.model()

    def to_frac(v):
        v = model.eval(v, model_completion=True)
        return Fraction(v.numerator_as_long(), v.denominator_as_long())

    wex = {x: to_frac(w[x]) for x in A}
    assert sum(wex.values()) == 1, "LP weights do not sum to 1"
    Mex = {}
    for f in range(1, e + 1):
        Mex[f] = max(sum(wex[x] for x in pts) for pts in bins[f].values())
    return wex, Mex, sum(Mex.values())


# ---------------------------------------------------------------- per-N

def run_one(N):
    t0 = time.time()
    FAC = factorize(N)
    PRIMES = sorted(FAC)
    POOL = divisors_gt1(N)
    FSET = sorted(p ** f for p, e in FAC.items() for f in range(1, e + 1))
    PATCHES = [d for d in POOL if d not in set(FSET)]
    # tower prime: largest exponent, ties -> smallest prime
    p_star = max(PRIMES, key=lambda p: (FAC[p], -p))
    e_star = FAC[p_star]
    q_star = p_star ** e_star

    def case_sum(rho_by_prime):
        total = Fraction(0)
        for d in PATCHES:
            term = Fraction(1)
            for p in PRIMES:
                term *= rho_by_prime[p][vp(d, p)]
            total += term
        return total

    out = {"N": N, "factorization": {str(p): e for p, e in FAC.items()},
           "pool_size": len(POOL), "F": FSET, "n_patches": len(PATCHES),
           "tower_prime": p_star, "tower_exponent": e_star,
           "method": "case-split level-3 CRT capacity certificate + LP "
                     "product weights (tower leaves); generalised from "
                     "sat6891885_certvariant.py",
           "evidence_grade": "Python exact rational arithmetic (Fraction); "
                             "LP weights from z3 Optimize (linear real "
                             "arithmetic) re-verified exactly; NOT a Lean "
                             "kernel certificate, NOT a z3 SAT verdict"}

    # ---------------- stage 1: prime cases
    rho_state = {}
    for p in PRIMES:
        e = FAC[p]
        rho_state[p] = {st: rho_prime_state(p, e, st)
                        for st in ("used0", "unused")}
    out["rho_prime_states"] = {
        str(p): {st: fracs(rho_state[p][st]) for st in rho_state[p]}
        for p in PRIMES}
    stage1 = []
    open_cases = []
    for mask in range(1 << len(PRIMES)):
        U = [PRIMES[i] for i in range(len(PRIMES)) if mask >> i & 1]
        rho = {p: rho_state[p]["used0" if p in U else "unused"]
               for p in PRIMES}
        s = case_sum(rho)
        stage1.append({"U": U, "sum": str(s), "margin": str(1 - s),
                       "excluded": bool(s < 1)})
        if s >= 1:
            open_cases.append((U, rho))
    out["stage1_prime_cases"] = stage1
    out["stage1_open"] = [U for (U, _rho) in open_cases]

    # ---------------- stages 2..e*: tower refinement at p*
    tree = {"refine_nodes": [], "lp_leaves": []}
    open_leaves = []

    def refine(U, rho_other, base, k, label):
        """Decide level k of the tower prime.  base: blocked residues
        mod q_star from levels < k (and stage 1).  Levels > k free."""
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
            entry = {"U": U, "level": k, "state": lab, "sum": str(s),
                     "margin": str(1 - s), "excluded": bool(s < 1),
                     **label}
            tree["refine_nodes"].append(entry)
            if s >= 1:
                if k == e_star:
                    A = [x for x in range(q_star) if x not in base_k]
                    open_leaves.append((U, rho_other, A,
                                        {**label, f"state{k}": lab}))
                else:
                    refine(U, rho_other, base_k, k + 1,
                           {**label, f"state{k}": lab})

    if e_star >= 2:
        for (U, rho1) in open_cases:
            rho_other = {p: rho1[p] for p in PRIMES if p != p_star}
            if p_star in U:
                base0 = {x for x in range(q_star) if x % p_star == 0}
            else:
                base0 = set()
            refine(U, rho_other, base0, 2, {})
    out["tree_counts"] = {"refine_nodes": len(tree["refine_nodes"]),
                          "lp_leaves_open": len(open_leaves)}

    # ---------------- final stage: LP weights on open leaves
    all_closed = True
    for (U, rho_other, A, label) in open_leaves:
        wex, Mex, sumM = lp_weights(A, p_star, e_star)
        W = sum(wex.values())
        rho_w = [Fraction(1)] + [Mex[f] / W for f in range(1, e_star + 1)]
        total = Fraction(0)
        for d in PATCHES:
            term = rho_w[vp(d, p_star)]
            for p in PRIMES:
                if p != p_star:
                    term *= rho_other[p][vp(d, p)]
            total += term
        entry = {"U": U, **label, "A_size": len(A),
                 "weights_nonzero": {str(x): str(wex[x])
                                     for x in A if wex[x] > 0},
                 "M": {str(f): str(Mex[f]) for f in Mex},
                 "sum_M": str(sumM), "weighted_sum": str(total),
                 "margin": str(1 - total), "excluded": bool(total < 1)}
        tree["lp_leaves"].append(entry)
        all_closed &= total < 1
    out["tree"] = tree
    out["all_leaves_excluded"] = bool(all_closed and not
                                     (open_cases and e_star < 2))
    out["verdict"] = ("EXCLUDED_BY_CASE_SPLIT_CERTIFICATE"
                      if out["all_leaves_excluded"] else
                      "PARTIAL: some branches open")
    out["elapsed_s"] = round(time.time() - t0, 2)

    with open(RESULTS / f"certvariant_N{N}.json", "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    print(f"N={N}: stage1 open {len(open_cases)} "
          f"({out['stage1_open']}); refine nodes "
          f"{out['tree_counts']['refine_nodes']}; LP leaves "
          f"{len(open_leaves)}, all closed = {out['all_leaves_excluded']}; "
          f"VERDICT {out['verdict']} ({out['elapsed_s']} s)", flush=True)
    if tree["lp_leaves"]:
        worst = max(tree["lp_leaves"],
                    key=lambda e: Fraction(e["weighted_sum"]))
        print(f"  worst LP leaf sum = {worst['weighted_sum']} "
              f"(~{float(Fraction(worst['weighted_sum'])):.6f}), "
              f"margin = {worst['margin']}", flush=True)
    return out


def main():
    ns = [int(x) for x in sys.argv[1:]]
    if not ns:
        print("usage: certvariant_generic.py N [N ...]")
        return 2
    for n in ns:
        run_one(n)
    return 0


if __name__ == "__main__":
    sys.exit(main())
