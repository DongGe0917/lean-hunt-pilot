#!/usr/bin/env python3
"""
Independent verification of the case-split certificate for N = 6891885
(results/sat_N6891885_certvariant.json, produced by sat6891885_certvariant.py).

Independent code path: local sets at p = 3 are manipulated as 81-bit
integer masks (popcount bin counts), divisors / factorisation / case sums
are recomputed here from scratch, and the stage-5 LP weights recorded in
the certificate JSON are re-verified by exact rational bin sums (the LP
itself is NOT trusted).  Small-N controls: the same stage-1 machinery
(generic in N) must exclude every prime case of 945 (level-3 already
excludes 945, and case rho <= normal rho componentwise) and must NOT
exclude the prime case U = {2,3} of N = 12, which contains the classic
covering {(0,2),(0,3),(1,4),(5,6),(7,12)} -- a covering in a case forces
that case's sum >= 1 by the capacity theorem.

Writes verify-sat/cert6891885_check.json and prints a summary.
"""

import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CERT = json.loads((ROOT / "results" / "sat_N6891885_certvariant.json").read_text())
N = 6891885


# ------------------------------------------------------------ own basics

def factorize(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors_gt1(n):
    s = set()
    i = 1
    while i * i <= n:
        if n % i == 0:
            s.add(i); s.add(n // i)
        i += 1
    return sorted(d for d in s if d > 1)


def vp(d, p):
    f = 0
    while d % p == 0:
        d //= p; f += 1
    return f


# ------------------------------------------------- bitmask local rho (p=3)

MASKS = {}   # (f, a) -> 81-bit mask of class a mod 3^f


def class_mask(f, a):
    if (f, a) not in MASKS:
        m = 0
        for x in range(a, 81, 3 ** f):
            m |= 1 << x
        MASKS[(f, a)] = m
    return MASKS[(f, a)]


FULL81 = (1 << 81) - 1


def rho3_mask(base_mask, parts):
    """rho[f] = max over configs (subsets/classes of parts) of g[f]/|A|,
    A = complement of base_mask + chosen classes, all as bit masks."""
    options = []
    for f in parts:
        options.append([0] + [class_mask(f, a) for a in range(3 ** f)])
    sigs = set()
    for combo in itertools.product(*options):
        blocked = base_mask
        for cm in combo:
            blocked |= cm
        A = FULL81 & ~blocked
        cnt = A.bit_count()
        assert cnt > 0
        g = [cnt]
        for f in range(1, 5):
            mod = 3 ** f
            g.append(max((A & class_mask(f, a)).bit_count() for a in range(mod)))
        sigs.add((cnt, tuple(g)))
    return [max(Fraction(g[f], cnt) for (cnt, g) in sigs) for f in range(5)]


def rho_small_prime(p, state):
    """e = 1 primes, direct set brute force over Z/p."""
    if state == "used0":
        A = [x for x in range(p) if x != 0]
    else:
        A = list(range(p))
    return [Fraction(1), Fraction(max(
        sum(1 for x in A if x % p == a) for a in range(p)), len(A))]


def stage1_tables():
    tabs = {}
    base_used0 = 0
    for x in range(0, 81, 3):
        base_used0 |= 1 << x
    tabs[3] = {"used0": rho3_mask(base_used0, [2, 3, 4]),
               "unused": rho3_mask(0, [2, 3, 4])}
    for p in (5, 7, 11, 13, 17):
        tabs[p] = {st: rho_small_prime(p, st) for st in ("used0", "unused")}
    return tabs


FAC = factorize(N)
PRIMES = sorted(FAC)
POOL = divisors_gt1(N)
FSET = set(p ** f for p, e in FAC.items() for f in range(1, e + 1))
PATCHES = [d for d in POOL if d not in FSET]


def case_sum(rho):
    tot = Fraction(0)
    for d in PATCHES:
        t = Fraction(1)
        for p in PRIMES:
            t *= rho[p][vp(d, p)]
        tot += t
    return tot


def main():
    checks = []
    def ck(name, ok, detail=""):
        checks.append({"check": name, "ok": bool(ok), "detail": detail})
        print(f"{'OK ' if ok else 'FAIL'} {name} {detail}")

    tabs = stage1_tables()
    # rho tables agree with the certificate's recorded tables
    rec = CERT["rho_prime_states"]
    agree = all([str(x) for x in tabs[p][st]] == rec[str(p)][st]
                for p in PRIMES for st in ("used0", "unused"))
    ck("rho tables (bitmask path) == certificate JSON", agree)

    # stage 1: all 64 sums recomputed and compared
    s1 = {tuple(e["U"]): e for e in CERT["stage1_prime_cases"]}
    ok = len(s1) == 64
    open_mine = []
    for mask in range(64):
        U = tuple(PRIMES[i] for i in range(6) if mask >> i & 1)
        rho = {p: tabs[p]["used0" if p in U else "unused"] for p in PRIMES}
        s = case_sum(rho)
        e = s1[U]
        ok &= (str(s) == e["sum"]) and (bool(s < 1) == e["excluded"])
        if s >= 1:
            open_mine.append(list(U))
    ck("stage1: 64 case sums identical, open set identical",
       ok and open_mine == CERT["stage1_open"], f"open={open_mine}")

    rho_by_U = {}
    for U in open_mine:
        rho_by_U[tuple(U)] = {p: tabs[p]["used0" if p in U else "unused"]
                              for p in PRIMES}

    # stages 2-4: recompute every recorded node's sum (bitmask rho at 3)
    base0 = 0
    for x in range(0, 81, 3):
        base0 |= 1 << x

    def mask_of(base_set):
        m = 0
        for x in base_set:
            m |= 1 << x
        return m

    def rho3_for(label9, label27, label81):
        base = {x for x in range(81) if x % 3 == 0}
        parts = [3, 4]
        if label9 != "9unused":
            r = int(label9[-1])
            base |= {x for x in range(81) if x % 9 == r}
            parts = [3, 4]
        if label27 is not None:
            parts = [4]
            if label27 != "27unused":
                sv = int(label27.replace("27class", ""))
                base |= {x for x in range(81) if x % 27 == sv}
        if label81 is not None:
            parts = []
            if label81 != "81unused":
                u = int(label81.replace("81point", ""))
                base |= {u}
        return rho3_mask(mask_of(base), parts), base

    for stage, key in (("stage2", "stage2"), ("stage3", "stage3"), ("stage4", "stage4")):
        entries = CERT["tree"][key]
        ok = True
        for e in entries:
            U = tuple(e["U"])
            rho3, _base = rho3_for(e["state9"], e.get("state27"),
                                   e.get("state81"))
            rho = dict(rho_by_U[U]); rho[3] = rho3
            s = case_sum(rho)
            ok &= (str(s) == e["sum"]) and (bool(s < 1) == e["excluded"])
        ck(f"{stage}: {len(entries)} node sums identical", ok)

    # stage 5: re-verify recorded LP weights exactly
    entries = CERT["tree"]["stage5"]
    ok = len(entries) == 40
    worst = Fraction(0)
    for e in entries:
        U = tuple(e["U"])
        r = int(e["state9"][-1]); sv = int(e["state27"].replace("27class", ""))
        u = int(e["state81"].replace("81point", ""))
        A3 = [x for x in range(81)
              if x % 3 != 0 and x % 9 != r and x % 27 != sv and x != u]
        w = {int(x): Fraction(v) for x, v in e["weights_nonzero"].items()}
        ok &= len(A3) == 41 and all(x in A3 for x in w) and all(v > 0 for v in w.values())
        ok &= sum(w.values()) == 1
        Mex = {}
        for f in range(1, 5):
            mod = 3 ** f
            bins = {}
            for x in A3:
                bins[x % mod] = bins.get(x % mod, Fraction(0)) + w.get(x, Fraction(0))
            Mex[f] = max(bins.values())
        ok &= all(str(Mex[f]) == e["M"][str(f)] for f in range(1, 5))
        rho3w = [Fraction(1)] + [Mex[f] for f in range(1, 5)]
        tot = Fraction(0)
        for d in PATCHES:
            t = rho3w[vp(d, 3)]
            for p in PRIMES:
                if p != 3:
                    t *= rho_by_U[U][p][vp(d, p)]
            tot += t
        ok &= str(tot) == e["weighted_sum"] and tot < 1
        worst = max(worst, tot)
    ck("stage5: 40 tower branches, weights exact, all weighted sums < 1",
       ok, f"worst={worst} ~{float(worst):.6f}")

    # ---------------- small-N controls for the stage-1 machinery
    def stage1_generic(n):
        fac = factorize(n)
        primes = sorted(fac)
        pool = divisors_gt1(n)
        fset = set(p ** f for p, e in fac.items() for f in range(1, e + 1))
        patches = [d for d in pool if d not in fset]
        # local rho via the certificate's own set-based routine, re-derived here
        def local_rho(p, e, base, parts):
            q = p ** e
            opts = [[None] + list(range(p ** f)) for f in parts]
            sigs = set()
            for combo in itertools.product(*opts):
                blocked = [False] * q
                for x in base:
                    blocked[x] = True
                for f, a in zip(parts, combo):
                    if a is not None:
                        for x in range(a, q, p ** f):
                            blocked[x] = True
                A = [x for x in range(q) if not blocked[x]]
                if not A:
                    continue
                g = [len(A)]
                for f in range(1, e + 1):
                    bins = [0] * (p ** f)
                    for x in A:
                        bins[x % (p ** f)] += 1
                    g.append(max(bins))
                sigs.add((len(A), tuple(g)))
            return [max(Fraction(g[f], c) for (c, g) in sigs) for f in range(e + 1)]
        tabs = {}
        for p in primes:
            e = fac[p]
            q = p ** e
            tabs[p] = {
                "used0": local_rho(p, e, {x for x in range(q) if x % p == 0},
                                   list(range(2, e + 1))),
                "unused": local_rho(p, e, set(), list(range(2, e + 1)))}
        sums = {}
        for mask in range(1 << len(primes)):
            U = tuple(primes[i] for i in range(len(primes)) if mask >> i & 1)
            tot = Fraction(0)
            for d in patches:
                t = Fraction(1)
                for p in primes:
                    t *= tabs[p]["used0" if p in U else "unused"][vp(d, p)]
                tot += t
            sums[U] = tot
        return sums

    s945 = stage1_generic(945)
    ck("control 945: all prime cases excluded",
       all(v < 1 for v in s945.values()),
       f"max sum={max(s945.values())} ~{float(max(s945.values())):.4f}")
    s12 = stage1_generic(12)
    ck("control 12: classic-cover case U={2,3} NOT excluded (sum >= 1)",
       s12[(2, 3)] >= 1, f"sum={s12[(2, 3)]} ~{float(s12[(2, 3)]):.4f}")

    allok = all(c["ok"] for c in checks)
    out = {"target": N, "all_checks_ok": allok, "checks": checks,
           "worst_tower_weighted_sum": str(worst)}
    with open(HERE / "cert6891885_check.json", "w") as f:
        json.dump(out, f, indent=1, ensure_ascii=False)
    print("INDEPENDENT VERIFICATION:", "ALL OK" if allok else "FAILED")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
