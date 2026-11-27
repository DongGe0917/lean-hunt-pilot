#!/usr/bin/env python3
"""
Independent check of the phase-4 breakpoint N = 6891885: recompute, from
scratch (bitmask local enumeration, own formulas), the EXACT worst case
of the level-3 patch sum over all local configurations at p = 3, with
rho_bar at the other primes (exact there: exponent 1).  The breakpoint
claim is that this exact maximum is 211973/209920 >= 1, i.e. no level-3
certificate with the full prime-power forcer family excludes N, matching
results/crt3x_N6891885.json.  Also recomputes the plain level-3 (rho_bar)
sum for the full family and for the runner-up family without 81.
"""
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESULTS = HERE.parent / "results"
sys.path.insert(0, str(HERE))
from vfy_common import divisors_of, factorize, primes_upto  # noqa: E402
from vfy_certs10m import margin3, rho_bar_for_prime  # noqa: E402

PRIMES = primes_upto(100000)
N = 6891885
F_FULL = [3, 5, 7, 9, 11, 13, 17, 27, 81]


def signatures_at(p, e, Fp):
    """Set of (cnt, g_tuple) over all local configurations, bitmask style."""
    mod = p ** e
    full = (1 << mod) - 1

    def class_mask(f, a):
        m = 0
        step = p ** f
        for x in range(a, mod, step):
            m |= 1 << x
        return m

    masks = {f: [class_mask(f, a) for a in range(p ** f)]
             for f in range(e + 1)}
    sigs = set()
    visited = set()
    stack = [(0, 0)]
    while stack:
        i, forb = stack.pop()
        if (i, forb) in visited:
            continue
        visited.add((i, forb))
        if i == len(Fp):
            A = full ^ forb
            cnt = bin(A).count("1")
            assert cnt > 0
            g = [cnt]
            for f in range(1, e + 1):
                g.append(max(bin(A & masks[f][c]).count("1")
                             for c in range(p ** f)))
            sigs.add((cnt, tuple(g)))
            continue
        f = Fp[i]
        stack.append((i + 1, forb))
        for a in range(p ** f):
            stack.append((i + 1, forb | masks[f][a]))
    return sigs


def main():
    t0 = time.time()
    fac = factorize(N, PRIMES)
    print(f"N={N} factorisation {fac}")
    assert fac == {3: 4, 5: 1, 7: 1, 11: 1, 13: 1, 17: 1}

    # plain level-3 (rho_bar relaxation), my own margin3
    m_full, rho = margin3(N, F_FULL)
    print(f"level-3 margin (full F, relaxed) = {m_full} "
          f"(~{float(m_full):.6f}); sum = {1 - m_full}")
    m_no81, _ = margin3(N, [f for f in F_FULL if f != 81])
    print(f"level-3 margin (F without 81)   = {m_no81} "
          f"(~{float(m_no81):.6f})")

    # exact worst case at p=3
    sigs = signatures_at(3, 4, [1, 2, 3, 4])
    print(f"{len(sigs)} distinct signatures at p=3")
    pool = [d for d in divisors_of(fac) if d > 1]
    w = [Fraction(0)] * 5
    for d in pool:
        if d in F_FULL:
            continue
        term = Fraction(1)
        f3 = 0
        dd = d
        for p, e in sorted(fac.items()):
            f = 0
            while dd % p == 0:
                dd //= p
                f += 1
            if p == 3:
                f3 = f
            elif f:
                term *= rho[p][f]
        w[f3] += term
    print(f"w(f) = {[str(x) for x in w]}")
    best = None
    for (cnt, g) in sigs:
        s = sum(w[f] * Fraction(g[f], cnt) for f in range(5))
        if best is None or s > best[0]:
            best = (s, cnt, g)
    print(f"exact max sum = {best[0]} (~{float(best[0]):.6f}) "
          f"at |A|={best[1]}, g={list(best[2])}")
    recorded = json.loads(open(RESULTS / "crt3x_N6891885.json").read())
    agree = (best[0] == Fraction(recorded["max_sum"])
             and str(1 - best[0]) == recorded["margin"])
    print(f"agrees with executor's crt3x record: {agree}; "
          f"max sum >= 1 (not excluded): {best[0] >= 1}")
    out = {"N": N, "level3_margin_full_relaxed": str(m_full),
           "level3_margin_no81_relaxed": str(m_no81),
           "n_signatures_p3": len(sigs),
           "exact_max_sum": str(best[0]),
           "argmax": {"A_count": best[1], "g": list(best[2])},
           "w": [str(x) for x in w],
           "agrees_with_executor_record": agree,
           "not_excluded_by_level3_exact": bool(best[0] >= 1),
           "seconds": round(time.time() - t0, 1)}
    with open(HERE / "crt3x_6891885_check.json", "w") as fh:
        json.dump(out, fh, indent=1)
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
