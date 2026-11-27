#!/usr/bin/env python3
"""
Level-3x: exact worst case over local configurations at the primes where
level 3's rho_bar relaxation actually loses something (phase 4 target:
N = 6891885 = 3^4 * 5 * 7 * 11 * 13 * 17, level-3 margin -2053/209920).

Background.  Level 3 bounds a patch term by prod_p rho_bar_p(v_p(d)) with
rho_bar_p(f) = max over local configurations gamma_p of
g_p^gamma(f)/|A_p^gamma|, maximised INDEPENDENTLY for each (p, f).  The
true term for a global configuration (gamma_p)_p is
prod_p r_p^{gamma_p}(v_p(d)) with r = g/|A|, and exclusion follows if the
sum over patches is < 1 for EVERY configuration tuple.  Level 3 replaces
each factor by its max -- an upper bound, hence sound, but lossy when one
gamma_p cannot attain the maxima at several f simultaneously.

Where is the loss?  At a prime with e = 1 (single forcer part), the two
signatures have ratios r(1) = 1/p (forcer unused) and r(1) = 1/(p-1)
(used); every patch term with v_p(d) >= 1 is multiplied by r(1), so the
sum is maximised by the larger ratio for all terms at once: rho_bar is
already exact.  Loss is possible only at primes with e >= 2.  For
6891885 the only such prime is 3.

Level-3x therefore computes, exactly,
    S(gamma_3) = sum_{d notin F} r_3^{gamma_3}(v_3(d))
                                 * prod_{p != 3} rho_bar_p(v_p(d))
               = sum_{f=0..4} w(f) * r_3^{gamma_3}(f),
    w(f) := sum_{d notin F, v_3(d) = f} prod_{p != 3} rho_bar_p(v_p(d)),
for EVERY local signature gamma_3 at p = 3 (enumerated by
crt3_capacity._local_configs, the same brute force level 3 uses), and
takes the maximum.  For every global configuration the true patch sum is
<= S(gamma_3) <= max S, so max S < 1 excludes N.  All arithmetic exact
(Fraction).  The maximising signature and the w(f) are recorded so the
finite check is auditable; verify10m re-derives both independently.
"""

import json
import sys
import time
from fractions import Fraction

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from search import divisors_gt1  # noqa: E402
from crt_capacity import prime_power_components  # noqa: E402
from crt3_capacity import _local_configs, certificate3, prime_power_family  # noqa: E402


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6891885
    t0 = time.perf_counter()
    F = prime_power_family(n)
    Fset = set(F)
    comps = prime_power_components(n)
    pool = divisors_gt1(n, odd_only=False)

    # primes where level-3 relaxation can lose: exponent >= 2 in N
    rich = [p for (p, e, _q) in comps if e >= 2]
    print(f"N={n} F={F}; primes with e>=2: {rich}")
    if len(rich) != 1:
        print("this script handles exactly one rich prime; aborting")
        return 1
    rp = rich[0]
    re_ = next(e for (p, e, _q) in comps if p == rp)

    # rho_bar for all primes from the plain level-3 run (cross-checked
    # below against the signature enumeration at the rich prime)
    res3 = certificate3(n, F=F)
    rb = res3["rho_bar"]
    print(f"level-3 sum={res3['sum']} margin={res3['margin']}")

    # weights w(f) for f = v_rp(d)
    w = [Fraction(0)] * (re_ + 1)
    for d in pool:
        if d in Fset:
            continue
        term = Fraction(1)
        f_rp = 0
        m = d
        for (p, e, _q) in comps:
            f = 0
            while m % p == 0:
                m //= p
                f += 1
            if p == rp:
                f_rp = f
            else:
                term *= rb[p][f]
        w[f_rp] += term
    print(f"w(f) at p={rp}: {[str(x) for x in w]}")

    # all local signatures at the rich prime
    parts = [f for f in range(1, re_ + 1) if rp ** f in Fset]
    sigs = _local_configs(rp, re_, parts)
    print(f"{len(sigs)} distinct signatures at p={rp} (parts {parts})")

    # consistency: componentwise max of signature ratios must equal rho_bar
    for f in range(re_ + 1):
        mx = max(Fraction(g[f], cnt) for (cnt, g) in sigs)
        assert mx == rb[rp][f], (f, mx, rb[rp][f])
    print("signature ratios reproduce rho_bar at rich prime: OK")

    best = None
    for (cnt, g) in sigs:
        s = sum(w[f] * Fraction(g[f], cnt) for f in range(re_ + 1))
        if best is None or s > best[0]:
            best = (s, cnt, g)
    max_sum, bcnt, bg = best
    margin = 1 - max_sum
    print(f"max over signatures of S(gamma) = {max_sum} "
          f"(~{float(max_sum):.6f}); margin = {margin} "
          f"(~{float(margin):.6f})")
    print(f"argmax signature: |A|={bcnt}, g={list(bg)}")
    verdict = "EXCLUDED_BY_CRT3X" if margin > 0 else "PASS"
    print(f"verdict: {verdict}  ({time.perf_counter() - t0:.1f} s)")
    detail = {"N": n, "verdict": verdict, "F": F,
              "rich_prime": rp,
              "rho_bar": {str(p): [str(x) for x in rb[p]] for p in rb},
              "w": [str(x) for x in w],
              "n_signatures": len(sigs),
              "argmax_signature": {"A_count": bcnt, "g": list(bg)},
              "max_sum": str(max_sum), "margin": str(margin),
              "level3_sum": str(res3["sum"]),
              "level3_margin": str(res3["margin"]),
              "note": "level-3x: exact maximum over local configurations "
                      "at the unique prime with exponent >= 2 (rho_bar is "
                      "exact at exponent-1 primes); exact Fractions",
              "elapsed_s": round(time.perf_counter() - t0, 3)}
    with open(f"results/crt3x_N{n}.json", "w") as fh:
        json.dump(detail, fh, indent=1)
    print(f"detail written to results/crt3x_N{n}.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
