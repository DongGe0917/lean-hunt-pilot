#!/usr/bin/env python3
"""
Strengthened level-3 attempt for one stubborn N (phase 4: N = 6891885).

The level-3 theorem (see crt3_capacity.py) holds for ANY forcer family F
of prime powers dividing N; the default F = all prime powers is a choice,
not a requirement, and the resulting sum is not monotone in F (shrinking F
adds patch terms but can also lower the per-prime rho_bar factors).  This
script sweeps ALL subsets F of the prime-power family, reusing cached
per-prime rho_bar tables (keyed by the parts of F at that prime, computed
by crt3_capacity._local_configs), and reports the best margin found.
All arithmetic exact (Fraction).  Any positive-margin F is a complete,
exactly checkable level-3 certificate (and will be re-verified by the
independent verify10m path before the bound is claimed).
"""

import itertools
import json
import sys
import time
from fractions import Fraction

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from search import divisors_gt1  # noqa: E402
from crt_capacity import prime_power_components  # noqa: E402
from crt3_capacity import _local_configs, prime_power_family  # noqa: E402


def rho_bar_cached(cache, p, e, parts):
    key = (p, tuple(parts))
    if key not in cache:
        sigs = _local_configs(p, e, list(parts))
        rb = []
        for f in range(e + 1):
            rb.append(max(Fraction(g[f], cnt) for (cnt, g) in sigs))
        cache[key] = rb
    return cache[key]


def sum_for_F(n, F, comps, pool, cache):
    Fset = set(F)
    rb = {}
    for (p, e, _q) in comps:
        parts = tuple(f for f in range(1, e + 1) if p ** f in Fset)
        rb[p] = rho_bar_cached(cache, p, e, parts)
    total = Fraction(0)
    for d in pool:
        if d in Fset:
            continue
        term = Fraction(1)
        m = d
        for (p, e, _q) in comps:
            f = 0
            while m % p == 0:
                m //= p
                f += 1
            term *= rb[p][f]
        total += term
    return total, rb


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6891885
    t0 = time.perf_counter()
    comps = prime_power_components(n)
    pool = divisors_gt1(n, odd_only=False)
    fam = prime_power_family(n)
    print(f"N={n} prime-power family ({len(fam)}): {fam}; "
          f"pool size {len(pool)}")
    cache = {}
    best = None
    tried = 0
    for r in range(len(fam) + 1):
        for F in itertools.combinations(fam, r):
            if not F:
                continue
            tried += 1
            total, rb = sum_for_F(n, list(F), comps, pool, cache)
            margin = 1 - total
            if best is None or margin > best[0]:
                best = (margin, list(F), total, rb)
                print(f"  new best margin {margin} "
                      f"(~{float(margin):.6f}) F={list(F)} "
                      f"({time.perf_counter() - t0:.1f} s)", flush=True)
            if margin > 0:
                print(f"EXCLUDED_BY_CRT3_FLEX N={n} F={list(F)} "
                      f"sum={total} margin={margin}")
                detail = {"N": n, "verdict": "EXCLUDED_BY_CRT3",
                          "F": list(F), "sum": str(total),
                          "margin": str(margin),
                          "rho_bar": {str(p): [str(x) for x in rb[p]]
                                      for p in rb},
                          "note": "level-3 certificate with non-default "
                                  "forcer family (subset sweep, exact "
                                  "Fractions); see crt3_flex.py",
                          "elapsed_s": round(time.perf_counter() - t0, 3)}
                with open(f"results/crt3_N{n}.json", "w") as fh:
                    json.dump(detail, fh, indent=1)
                print(f"detail written to results/crt3_N{n}.json; "
                      f"{tried} subsets tried, "
                      f"{time.perf_counter() - t0:.1f} s")
                return 0
    print(f"no subset excluded {n}: best margin {best[0]} "
          f"(~{float(best[0]):.6f}) at F={best[1]}; {tried} subsets tried, "
          f"{time.perf_counter() - t0:.1f} s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
