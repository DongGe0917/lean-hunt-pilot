#!/usr/bin/env python3
"""
Exhaustive exact level-3 sweep for N = 6891885: for EVERY subset F of the
prime-power family, compute the EXACT worst case over local configurations
at p = 3 (the only prime with exponent >= 2 in N; at exponent-1 primes
rho_bar is attained simultaneously for all patch terms, so it is exact --
see crt3x_exact.py).  If the minimum over F of that exact maximum is
still >= 1, the level-3 framework in its strongest form (any forcer
family, no rho_bar relaxation) cannot exclude N.

All arithmetic exact (Fraction).  Signature sets at p=3 are enumerated
once per parts-subset via crt3_capacity._local_configs and cached.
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

RP = 3  # rich prime for 6891885


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6891885
    t0 = time.perf_counter()
    comps = prime_power_components(n)
    assert [p for (p, e, _q) in comps if e >= 2] == [RP]
    e_rp = next(e for (p, e, _q) in comps if p == RP)
    pool = divisors_gt1(n, odd_only=False)
    fam = prime_power_family(n)

    # factor each pool element once: (d, {p: v_p(d)})
    facs = []
    for d in pool:
        exps = {}
        m = d
        for (p, e, _q) in comps:
            f = 0
            while m % p == 0:
                m //= p
                f += 1
            exps[p] = f
        facs.append((d, exps))

    # signature sets at RP per parts-tuple, and rho_bar per (p, parts)
    sig_cache = {}
    rb_cache = {}

    def sigs_at_rp(parts):
        if parts not in sig_cache:
            sig_cache[parts] = _local_configs(RP, e_rp, list(parts))
        return sig_cache[parts]

    def rho_bar(p, e, parts):
        key = (p, parts)
        if key not in rb_cache:
            sigs = _local_configs(p, e, list(parts))
            rb_cache[key] = [max(Fraction(g[f], cnt) for (cnt, g) in sigs)
                             for f in range(e + 1)]
        return rb_cache[key]

    best = None  # (exact_max_sum, F)
    tried = 0
    for r in range(1, len(fam) + 1):
        for F in itertools.combinations(fam, r):
            tried += 1
            Fset = set(F)
            # rho_bar at primes != RP under this F
            rb = {}
            for (p, e, _q) in comps:
                if p == RP:
                    continue
                parts = tuple(f for f in range(1, e + 1) if p ** f in Fset)
                rb[p] = rho_bar(p, e, parts)
            # weights w(f) at RP
            w = [Fraction(0)] * (e_rp + 1)
            for d, exps in facs:
                if d in Fset:
                    continue
                term = Fraction(1)
                for (p, e, _q) in comps:
                    if p != RP:
                        term *= rb[p][exps[p]]
                w[exps[RP]] += term
            parts_rp = tuple(f for f in range(1, e_rp + 1)
                             if RP ** f in Fset)
            mx = None
            for (cnt, g) in sigs_at_rp(parts_rp):
                s = sum(w[f] * Fraction(g[f], cnt)
                        for f in range(e_rp + 1))
                if mx is None or s > mx:
                    mx = s
            if best is None or mx < best[0]:
                best = (mx, list(F))
                print(f"  new best exact max sum {mx} "
                      f"(~{float(mx):.6f}, margin {1 - mx}) F={list(F)} "
                      f"({time.perf_counter() - t0:.1f} s)", flush=True)
            if mx < 1:
                print(f"EXCLUDED_BY_CRT3X N={n} F={list(F)} "
                      f"exact max sum={mx} margin={1 - mx}")
                return 0
    print(f"no F excludes {n} even exactly: best (smallest) exact max sum "
          f"= {best[0]} (~{float(best[0]):.6f}) at F={best[1]}, "
          f"margin {1 - best[0]}; {tried} subsets, "
          f"{time.perf_counter() - t0:.1f} s")
    with open(f"results/crt3x_sweep_{n}.json", "w") as fh:
        json.dump({"N": n, "verdict": "PASS",
                   "best_exact_max_sum": str(best[0]),
                   "best_F": best[1],
                   "best_margin": str(1 - best[0]),
                   "subsets_tried": tried,
                   "note": "exact worst case over local configurations "
                           "at p=3 for every prime-power forcer family F; "
                           "level-3 framework exhausted for this N",
                   "elapsed_s": round(time.perf_counter() - t0, 3)}, fh,
                  indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
