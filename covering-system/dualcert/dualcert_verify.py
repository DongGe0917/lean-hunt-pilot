#!/usr/bin/env python3
"""
INDEPENDENT verifier for the joint-LP dual certificates in this
directory.  Written from the mathematical definitions only: it imports
nothing from dualcert_gen.py or from the phase-4 certvariant_* code,
and re-derives every piece of problem data from N and the leaf spec
stored in the certificate:

  * factorisation, divisors, patch set (divisors > 1, not prime powers);
  * rho_p for p not in {3,5} in the 'used0' state, by the defining
    brute force over local configurations (local_rho below);
  * the folded coefficients Clev[f,g] = sum of prod_p rho_p[v_p(d)]
    over patches d with (v_3(d), v_5(d)) = (f, g);
  * A3 from the tower path (base: multiples of 3 mod 27; state2 class r
    blocks {x = r mod 9}; state3 class r blocks {x = r mod 27});
  * A5 from the 25-state (base: multiples of 5 mod 25; class r blocks
    {x = r mod 25} additionally).

Checks, all in exact Fraction arithmetic:
  (P) primal weights: supported on A3 x A5, >= 0, sum = 1, and the
      fibre-max weighted total equals V exactly;
  (D) dual variables: y >= 0 on genuine fibres; per-level sums
      sum_phi y_{l,phi} <= Clev[l]; per-pair coverage
      sum_{(l,phi) ni pair} y_{l,phi} >= mu for EVERY pair of A3 x A5;
      and Clev[(0,0)] + mu = V exactly, with V > 1.
(P)+(D) together prove the joint LP optimum is exactly V > 1: (D) is
weak duality (every admissible weight table has bound >= V), (P) is
attainment.

Usage:  python3 dualcert_verify.py [cert.json ...]
        (default: all cert_N*.json in this directory)
Exit code 0 iff every check of every certificate passes.
"""

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent


# ------------------------------------------------------------ own basics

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


def vp(d, p):
    f = 0
    while d % p == 0:
        d //= p
        f += 1
    return f


def divisors_gt1(n):
    divs = set()
    i = 1
    while i * i <= n:
        if n % i == 0:
            divs.add(i)
            divs.add(n // i)
        i += 1
    return sorted(d for d in divs if d > 1)


def local_rho(p, e, base_blocked, parts):
    """rho[f] = max over local configurations of g[f]/|A| (definition):
    A = Z/p^eZ minus base_blocked minus one chosen class per part f
    (each part may be unused); g[f] = max class size of A mod p^f."""
    q = p ** e
    options = []
    for f in parts:
        options.append([None] + list(range(p ** f)))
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
        assert A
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


def rho_used0(p, e):
    base = {x for x in range(p ** e) if x % p == 0}
    return local_rho(p, e, base, list(range(2, e + 1)))


# ------------------------------------------------------------ derivation

def derive_problem(cert):
    """Re-derive (A3, A5, Clev) from N + leaf spec; raise on mismatch
    with the certificate's stored copies."""
    N = cert["N"]
    FAC = factorize(N)
    prod = 1
    for p, e in FAC.items():
        prod *= p ** e
    assert prod == N, "factorization does not multiply back to N"
    assert {str(p): e for p, e in FAC.items()} == cert["factorization"]
    PRIMES = sorted(FAC)
    leaf = cert["leaf"]
    assert leaf["U"] == PRIMES, "leaf is not the all-prime leaf"

    # A3: tower prime 3, exponent 3
    q3 = 27
    base = {x for x in range(q3) if x % 3 == 0}
    r2 = int(leaf["state2"].removeprefix("class"))
    base |= {x for x in range(q3) if x % 9 == r2}
    r3 = int(leaf["state3"].removeprefix("class"))
    base |= {x for x in range(q3) if x % 27 == r3}
    A3 = sorted(x for x in range(q3) if x not in base)
    assert A3 == cert["A3"], "A3 mismatch"

    # A5 from the 25-state
    base5 = {x for x in range(25) if x % 5 == 0}
    st = cert["state25"]
    if st == "25unused":
        blocked5 = base5
    elif st.startswith("25class"):
        r = int(st.removeprefix("25class"))
        blocked5 = base5 | {x for x in range(25) if x % 25 == r}
    else:
        raise ValueError(st)
    A5 = sorted(x for x in range(25) if x not in blocked5)
    assert A5 == cert["A5"], "A5 mismatch"

    # patches and folded coefficients
    FSET = {p ** f for p, e in FAC.items() for f in range(1, e + 1)}
    PATCHES = [d for d in divisors_gt1(N) if d not in FSET]
    rho = {p: rho_used0(p, FAC[p]) for p in PRIMES if p not in (3, 5)}
    Clev = {}
    for d in PATCHES:
        c = Fraction(1)
        for p, rp in rho.items():
            c *= rp[vp(d, p)]
        key = (vp(d, 3), vp(d, 5))
        Clev[key] = Clev.get(key, Fraction(0)) + c
    stored = {tuple(int(t) for t in k.split(",")): Fraction(v)
              for k, v in cert["Clev"].items()}
    assert Clev == stored, "Clev mismatch"
    return A3, A5, Clev


# ------------------------------------------------------------ checking

def check_cert(path):
    cert = json.loads(path.read_text())
    A3, A5, Clev = derive_problem(cert)
    e3 = 3
    pairs = [(x, y) for x in A3 for y in A5]
    pairset = set(pairs)
    V = Fraction(cert["V"])
    stats = {}

    # ---- primal
    w = {}
    for k, v in cert["primal"]["weights_nonzero"].items():
        x, y = (int(t) for t in k.split(","))
        fv = Fraction(v)
        assert fv > 0 and (x, y) in pairset, f"bad primal entry {k}"
        w[(x, y)] = fv
    assert sum(w.values()) == 1, "primal weights do not sum to 1"
    total = Fraction(0)
    n_fibres = 0
    for f in range(e3 + 1):
        for g in range(3):
            m3, m5 = 3 ** f, 5 ** g
            dmap = {}
            for pr in pairs:
                dmap.setdefault((pr[0] % m3, pr[1] % m5), []).append(pr)
            n_fibres += len(dmap)
            M = max(sum(w.get(pr, Fraction(0)) for pr in idxs)
                    for idxs in dmap.values())
            if (f, g) == (0, 0):
                assert M == 1
            total += Clev[(f, g)] * M
    assert total == V, f"primal total {total} != V {V}"
    assert Fraction(cert["primal"]["total"]) == V
    stats["primal_nnz"] = len(w)
    stats["fibres_total"] = n_fibres

    # ---- dual
    mu = Fraction(cert["dual"]["mu"])
    y = {}
    for k, v in cert["dual"]["y_nonzero"].items():
        f, g, a, b = (int(t) for t in k.split(","))
        fv = Fraction(v)
        assert fv > 0, f"nonpositive dual entry {k}"
        assert 0 <= a < 3 ** f and 0 <= b < 5 ** g, f"bad fibre {k}"
        # fibre must be genuine (nonempty on A3 x A5)
        assert any(x % 3 ** f == a and yy % 5 ** g == b
                   for (x, yy) in pairs), f"empty fibre {k}"
        y[(f, g, a, b)] = fv
    levels = [(f, g) for f in range(e3 + 1) for g in range(3)
              if (f, g) != (0, 0)]
    n_level_checks = 0
    for lev in levels:
        s = sum(v for (f, g, a, b), v in y.items() if (f, g) == lev)
        assert s <= Clev[lev], f"dual level sum violated at {lev}"
        n_level_checks += 1
    n_cov = 0
    for (x, yy) in pairs:
        cov = Fraction(0)
        for (f, g, a, b), v in y.items():
            if x % 3 ** f == a and yy % 5 ** g == b:
                cov += v
        assert cov >= mu, f"dual coverage violated at pair {(x, yy)}"
        n_cov += 1
    assert Clev[(0, 0)] + mu == V, "Clev00 + mu != V"
    assert V > 1, "V is not > 1"
    stats["dual_nnz"] = len(y)
    stats["level_checks"] = n_level_checks
    stats["coverage_checks"] = n_cov
    return cert, V, stats


def main():
    paths = [Path(p) for p in sys.argv[1:]] or \
        sorted(HERE.glob("cert_N*.json"))
    assert paths, "no certificates found"
    ok = True
    for path in paths:
        try:
            cert, V, stats = check_cert(path)
            print(f"PASS {path.name}: N={cert['N']} "
                  f"{cert['state25']}  V = {V} (~{float(V):.6f}) > 1; "
                  f"pairs={stats['coverage_checks']}, "
                  f"fibres={stats['fibres_total']}, "
                  f"primal nnz={stats['primal_nnz']}, "
                  f"dual nnz={stats['dual_nnz']}, "
                  f"level caps checked={stats['level_checks']}, "
                  f"coverage checked={stats['coverage_checks']}")
        except AssertionError as ex:
            ok = False
            print(f"FAIL {path.name}: {ex}")
    print("ALL CERTIFICATES VERIFIED" if ok else "VERIFICATION FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
