#!/usr/bin/env python3
"""
Independent certificate re-verification for the phase-5 interval
(10_000_000, 20_000_000].  Adapted from verify10m/vfy_certs10m.py (the
original is untouched) and extended with an independent verifier for
the case-split certificates (certvariant_generic / certvariant_plus /
certvariant_joint), following the bitmask approach of
verify-sat/vfy_cert6891885.py generalised to arbitrary N.

Level 2 / Level 3 formulas are the verifier's own implementations
(same mathematics as vfy_certs10m.py):

    margin2(N,T) = 1 - sum_{d in pool, d notin T} (1/d)
                       * prod_{t in T, gcd(d,t) > 1} t/(t-1)
    margin3(N,F) = 1 - sum_{d in pool, d notin F} prod_p rho_bar_p(v_p(d))

Case-split certificates: the verifier recomputes, with its OWN bitmask
local-rho implementation, (i) all stage-1 prime-case sums, (ii) the
entire tower-refinement tree (node set and sums -- this checks the
case split's exhaustiveness structurally), and (iii) every recorded
LP / joint weight table exactly (weights are data: support, positivity,
sum = 1, bin maxima M, and the resulting weighted sum are all
recomputed from the recorded rationals; the LP solver is NOT trusted).
A candidate counts as verified-excluded by the case-split chain iff
every stage-1 case is closed in the recomputation and every recorded
closure artefact verifies.

Final coverage: every candidate from my own sieve
(my_candidates_20m.txt) must own at least one verified exclusion
(level 2, level 3, or the case-split chain).
"""
import glob
import itertools
import json
import sys
import time
from fractions import Fraction
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
RESULTS = HERE.parent / "results"
sys.path.insert(0, str(HERE))
from vfy_common import divisors_of, factorize, primes_upto  # noqa: E402

PRIMES = primes_upto(100000)


# ------------------------------------------------------- L2 / L3 formulas
def margin2(n, T):
    fac = factorize(n, PRIMES)
    pool = [d for d in divisors_of(fac) if d > 1]
    total = Fraction(0)
    for d in pool:
        if d in T:
            continue
        term = Fraction(1, d)
        for t in T:
            if gcd(d, t) > 1:
                term *= Fraction(t, t - 1)
        total += term
    return 1 - total


def rho_bar_for_prime(p, e, Fp):
    """rho_bar_p(f), f = 0..e, by brute-force local configuration search
    (bitmask recursion with visited-state pruning; see vfy_certs10m)."""
    mod = p ** e
    full = (1 << mod) - 1

    def class_mask(f, a):
        m = 0
        step = p ** f
        for x in range(a, mod, step):
            m |= 1 << x
        return m

    masks = {f: [class_mask(f, a) for a in range(p ** f)] for f in range(e + 1)}
    rho = [Fraction(1)] + [Fraction(0)] * e
    seen_A = set()
    visited = set()
    stack = [(0, 0)]
    while stack:
        i, forb = stack.pop()
        if (i, forb) in visited:
            continue
        visited.add((i, forb))
        if i == len(Fp):
            A = full ^ forb
            if A in seen_A:
                continue
            seen_A.add(A)
            cnt = bin(A).count("1")
            assert cnt > 0, f"empty A_gamma for p={p}, e={e}, Fp={Fp}"
            for f in range(1, e + 1):
                g = 0
                for c in range(p ** f):
                    v = bin(A & masks[f][c]).count("1")
                    if v > g:
                        g = v
                r = Fraction(g, cnt)
                if r > rho[f]:
                    rho[f] = r
            continue
        f = Fp[i]
        stack.append((i + 1, forb))
        for a in range(p ** f):
            stack.append((i + 1, forb | masks[f][a]))
    return rho


def margin3(n, F):
    fac = factorize(n, PRIMES)
    rho = {}
    for p, e in fac.items():
        Fp = [f for f in range(1, e + 1) if p ** f in F]
        rho[p] = rho_bar_for_prime(p, e, Fp)
    total = Fraction(0)
    items = sorted(fac.items())

    def gen(i, d, exps):
        if i == len(items):
            yield d, exps
            return
        p, e = items[i]
        pw = 1
        for f in range(e + 1):
            yield from gen(i + 1, d * pw, exps + [(p, f)])
            pw *= p

    for d, exps in gen(0, 1, []):
        if d == 1 or d in F:
            continue
        term = Fraction(1)
        for p, f in exps:
            if f:
                term *= rho[p][f]
        total += term
    return 1 - total, rho


def check_T(n, T):
    fac = factorize(n, PRIMES)
    divs = set(divisors_of(fac))
    if any(t not in divs or t <= 1 for t in T):
        return "T element not a divisor > 1 of N"
    for i in range(len(T)):
        for j in range(i + 1, len(T)):
            if gcd(T[i], T[j]) != 1:
                return "T not pairwise coprime"
    return None


def check_F(n, F):
    fac = factorize(n, PRIMES)
    for q in F:
        fq = factorize(q, PRIMES)
        if len(fq) != 1:
            return f"F element {q} not a prime power"
        p, f = next(iter(fq.items()))
        if fac.get(p, 0) < f:
            return f"F element {q} does not divide N"
    return None


# ------------------------------------------- case-split certificate audit
def vp(d, p):
    f = 0
    while d % p == 0:
        d //= p
        f += 1
    return f


def local_rho_mask(p, e, base_mask, parts):
    """Verifier's own local rho: bitmask signatures over Z/p^eZ.
    base_mask: int bitmask of blocked residues.  parts: free levels."""
    q = p ** e
    full = (1 << q) - 1

    def class_mask(f, a):
        m = 0
        for x in range(a, q, p ** f):
            m |= 1 << x
        return m

    options = []
    for f in parts:
        options.append([0] + [class_mask(f, a) for a in range(p ** f)])
    sigs = set()
    for combo in itertools.product(*options):
        blocked = base_mask
        for cm in combo:
            blocked |= cm
        A = full & ~blocked
        cnt = A.bit_count()
        assert cnt > 0, f"empty local A at p={p}"
        g = [cnt]
        for f in range(1, e + 1):
            mod = p ** f
            g.append(max((A & class_mask(f, a)).bit_count()
                         for a in range(mod)))
        sigs.add((cnt, tuple(g)))
    return [max(Fraction(g[f], cnt) for (cnt, g) in sigs)
            for f in range(e + 1)]


class CaseSplitAudit:
    """Recomputes one N's whole case-split tree independently."""

    def __init__(self, n):
        self.n = n
        self.fac = factorize(n, PRIMES)
        self.primes = sorted(self.fac)
        self.pool = [d for d in divisors_of(self.fac) if d > 1]
        fset = {p ** f for p, e in self.fac.items()
                for f in range(1, e + 1)}
        self.patches = [d for d in self.pool if d not in fset]
        self.p_star = max(self.primes, key=lambda p: (self.fac[p], -p))
        self.e_star = self.fac[self.p_star]
        self.q_star = self.p_star ** self.e_star
        self.rho_state = {}
        for p in self.primes:
            e = self.fac[p]
            q = p ** e
            base_used0 = 0
            for x in range(0, q, p):
                base_used0 |= 1 << x
            self.rho_state[p] = {
                "used0": local_rho_mask(p, e, base_used0,
                                        list(range(2, e + 1))),
                "unused": local_rho_mask(p, e, 0, list(range(2, e + 1)))}

    def case_sum(self, rho_by_prime):
        total = Fraction(0)
        for d in self.patches:
            term = Fraction(1)
            for p in self.primes:
                term *= rho_by_prime[p][vp(d, p)]
            total += term
        return total

    def stage1(self):
        """Returns (cases dict U-tuple -> (sum, excluded), open list)."""
        cases = {}
        open_cases = []
        for mask in range(1 << len(self.primes)):
            U = tuple(self.primes[i] for i in range(len(self.primes))
                      if mask >> i & 1)
            rho = {p: self.rho_state[p]["used0" if p in U else "unused"]
                   for p in self.primes}
            s = self.case_sum(rho)
            cases[U] = (s, s < 1)
            if s >= 1:
                open_cases.append((U, rho))
        return cases, open_cases

    def base0_mask(self, U):
        if self.p_star in U:
            m = 0
            for x in range(0, self.q_star, self.p_star):
                m |= 1 << x
            return m
        return 0

    def tree(self, open_cases):
        """Verifier's own refinement tree.  Returns (nodes, leaves):
        nodes: dict (U, path) -> (sum, excluded) for every refine node;
        leaves: dict (U, path) -> A (frozenset of residues) for the
        pre-LP open leaves at level e_star.  path = tuple of state
        labels for levels 2..k in order."""
        nodes = {}
        leaves = {}

        def refine(U, rho_other, base_mask, k, path):
            states = [("unused", base_mask)]
            mod_k = self.p_star ** k
            for r in range(self.p_star ** (k - 1)):
                cm = 0
                for x in range(r, self.q_star, mod_k):
                    cm |= 1 << x
                states.append((f"class{r}", base_mask | cm))
            for (lab, base_k) in states:
                rho_star = local_rho_mask(
                    self.p_star, self.e_star, base_k,
                    list(range(k + 1, self.e_star + 1)))
                s = self.case_sum({**rho_other, self.p_star: rho_star})
                nodes[(U, path + (lab,))] = (s, s < 1)
                if s >= 1:
                    if k == self.e_star:
                        A = frozenset(
                            x for x in range(self.q_star)
                            if not (base_k >> x) & 1)
                        leaves[(U, path + (lab,))] = A
                    else:
                        refine(U, rho_other, base_k, k + 1, path + (lab,))

        for (U, rho1) in open_cases:
            rho_other = {p: rho1[p] for p in self.primes
                         if p != self.p_star}
            refine(U, rho_other, self.base0_mask(U), 2, ())
        return nodes, leaves

    def A_of_path(self, U, path):
        """Reconstruct the explicit local set at p_star for a leaf path."""
        base = set()
        if self.p_star in U:
            base |= {x for x in range(self.q_star)
                     if x % self.p_star == 0}
        for i, lab in enumerate(path):
            k = i + 2
            if lab.startswith("class"):
                r = int(lab[len("class"):])
                base |= {x for x in range(self.q_star)
                         if x % (self.p_star ** k) == r}
        return frozenset(x for x in range(self.q_star) if x not in base)

    def rho_other(self, U):
        return {p: self.rho_state[p]["used0" if p in U else "unused"]
                for p in self.primes if p != self.p_star}

    def weighted_sum(self, rho_star_w, rho_by_prime_other):
        total = Fraction(0)
        for d in self.patches:
            term = rho_star_w[vp(d, self.p_star)]
            for p, rho in rho_by_prime_other.items():
                term *= rho[vp(d, p)]
            total += term
        return total


def verify_weights(weights_nonzero, A, p, e):
    """Check a recorded weight table on explicit set A (residues mod
    p^e): support, positivity, sum == 1; return (w dict, M dict, ok)."""
    w = {}
    ok = True
    for xs, vs in weights_nonzero.items():
        x = int(xs)
        v = Fraction(vs)
        if x not in A or v <= 0:
            ok = False
        w[x] = v
    if sum(w.values()) != 1:
        ok = False
    M = {}
    for f in range(1, e + 1):
        mod = p ** f
        bins = {}
        for x in A:
            bins[x % mod] = bins.get(x % mod, Fraction(0)) + w.get(
                x, Fraction(0))
        M[f] = max(bins.values())
    return w, M, ok


def unweighted_rho(A, p, e):
    cnt = len(A)
    rho = [Fraction(1)]
    for f in range(1, e + 1):
        mod = p ** f
        bins = [0] * mod
        for x in A:
            bins[x % mod] += 1
        rho.append(Fraction(max(bins), cnt))
    return rho


def audit_generic(n, audit, problems):
    """Verify results/certvariant_N<n>.json.  Returns True iff the file
    verifies AND its verdict is EXCLUDED (fully closed)."""
    path = RESULTS / f"certvariant_N{n}.json"
    if not path.exists():
        return False
    cert = json.loads(path.read_text())
    tag = f"CV N={n}"
    ok = True
    # rho tables
    rec = cert["rho_prime_states"]
    for p in audit.primes:
        for st in ("used0", "unused"):
            mine = [str(x) for x in audit.rho_state[p][st]]
            if mine != [str(Fraction(v)) for v in rec[str(p)][st]]:
                ok = False
                problems.append(f"{tag}: rho table mismatch p={p} {st}")
    # stage 1
    cases, open_cases = audit.stage1()
    rec_cases = {tuple(e["U"]): e for e in cert["stage1_prime_cases"]}
    if set(rec_cases) != set(cases):
        ok = False
        problems.append(f"{tag}: stage1 case set mismatch")
    for U, (s, excl) in cases.items():
        e = rec_cases.get(U)
        if e is None or str(s) != e["sum"] or excl != e["excluded"]:
            ok = False
            problems.append(f"{tag}: stage1 U={U} recomputed {s} vs "
                            f"recorded {e and e['sum']}")
    if [list(U) for (U, _r) in open_cases] != cert["stage1_open"]:
        ok = False
        problems.append(f"{tag}: stage1 open set mismatch")
    # tree
    nodes, leaves = audit.tree(open_cases)
    rec_nodes = {}
    for e in cert["tree"]["refine_nodes"]:
        path = tuple([e.get(f"state{k}")
                      for k in range(2, e["level"])] + [e["state"]])
        rec_nodes[(tuple(e["U"]), path)] = e
    if set(rec_nodes) != set(nodes):
        ok = False
        problems.append(f"{tag}: refine node set mismatch "
                        f"(mine {len(nodes)}, recorded {len(rec_nodes)})")
    for key, (s, excl) in nodes.items():
        e = rec_nodes.get(key)
        if e is None or str(s) != e["sum"] or excl != e["excluded"]:
            ok = False
            problems.append(f"{tag}: refine node {key} recomputed {s} "
                            f"vs recorded {e and e['sum']}")
    # LP leaves
    rec_leaves = {}
    for e in cert["tree"]["lp_leaves"]:
        path = tuple(e.get(f"state{k}")
                     for k in range(2, audit.e_star + 1))
        rec_leaves[(tuple(e["U"]), path)] = e
    if set(rec_leaves) != set(leaves):
        ok = False
        problems.append(f"{tag}: LP leaf set mismatch "
                        f"(mine {len(leaves)}, recorded {len(rec_leaves)})")
    for key, A in leaves.items():
        e = rec_leaves.get(key)
        if e is None:
            continue
        U = key[0]
        w, M, wok = verify_weights(e["weights_nonzero"], A,
                                   audit.p_star, audit.e_star)
        Mok = all(str(M[f]) == e["M"][str(f)]
                  for f in range(1, audit.e_star + 1))
        rho_w = [Fraction(1)] + [M[f] for f in range(1, audit.e_star + 1)]
        tot = audit.weighted_sum(rho_w, audit.rho_other(U))
        if not (wok and Mok and str(tot) == e["weighted_sum"]
                and (tot < 1) == e["excluded"]):
            ok = False
            problems.append(f"{tag}: LP leaf {key} recomputed {tot} vs "
                            f"recorded {e['weighted_sum']}")
    closed = ok and cert["verdict"] == "EXCLUDED_BY_CASE_SPLIT_CERTIFICATE"
    return closed


def audit_plus(n, audit, problems):
    """Verify results/certvariant_plus_N<n>.json (needs the generic
    audit's tree for the leaf set).  Returns True iff fully closed and
    verified."""
    path = RESULTS / f"certvariant_plus_N{n}.json"
    if not path.exists():
        return False
    cert = json.loads(path.read_text())
    tag = f"CV+ N={n}"
    _cases, open_cases = audit.stage1()
    _nodes, leaves = audit.tree(open_cases)
    rec_leaves = {}
    for e in cert["leaves"]:
        pth = tuple(e.get(f"state{k}")
                    for k in range(2, audit.e_star + 1))
        rec_leaves[(tuple(e["U"]), pth)] = e
    ok = set(rec_leaves) == set(leaves)
    if not ok:
        problems.append(f"{tag}: leaf set mismatch vs recomputed tree")
    all_closed = ok
    for key, A3 in leaves.items():
        e = rec_leaves.get(key)
        if e is None:
            all_closed = False
            continue
        U = key[0]
        rho_other = audit.rho_other(U)
        leaf_closed = False
        if e.get("closed_by") == "step0_lp3_true_sum":
            w, M, wok = verify_weights(e["weights3_nonzero"], A3, 3,
                                       audit.e_star)
            rho_w = [Fraction(1)] + [M[f]
                                     for f in range(1, audit.e_star + 1)]
            tot = audit.weighted_sum(rho_w, rho_other)
            leaf_closed = (wok and str(tot) == e["step0_sum"] and tot < 1)
            if not leaf_closed:
                problems.append(f"{tag}: step0 leaf {key} recomputed "
                                f"{tot} vs recorded {e['step0_sum']}")
        elif e.get("closed_by") == "split5_family":
            subs = {sr["state5"]: sr for sr in e["split5"]}
            expect = {"25unused"} | {f"25class{r}" for r in range(5)}
            if set(subs) != expect:
                leaf_closed = False
                problems.append(f"{tag}: leaf {key} split5 state set "
                                f"{sorted(subs)}")
            else:
                leaf_closed = True
                for lab5, sr in subs.items():
                    A5 = A5_of_state(U, lab5)
                    sub_ok = verify_plus_sub(audit, sr, U, A3, A5,
                                             rho_other)
                    if not sub_ok:
                        leaf_closed = False
                        problems.append(f"{tag}: leaf {key} sub {lab5} "
                                        f"failed verification")
        else:
            leaf_closed = False
        all_closed &= leaf_closed
    return all_closed and cert["verdict"] == \
        "EXCLUDED_BY_CASE_SPLIT_CERTIFICATE_PLUS"


def A5_of_state(U, lab5):
    base = set()
    if 5 in U:
        base |= {x for x in range(25) if x % 5 == 0}
    if lab5.startswith("25class"):
        r = int(lab5[len("25class"):])
        base |= {x for x in range(25) if x % 25 == r}
    return frozenset(x for x in range(25) if x not in base)


def verify_plus_sub(audit, sr, U, A3, A5, rho_other):
    """Verify one split5 sub-state record of certvariant_plus."""
    cb = sr.get("closed_by")
    if cb is None:
        return False
    rho5_state = unweighted_rho(A5, 5, 2)
    others = {p: rho for p, rho in rho_other.items() if p != 5}

    def tot(rho3w, rho5w):
        total = Fraction(0)
        for d in audit.patches:
            term = rho3w[vp(d, 3)] * rho5w[vp(d, 5)]
            for p, rho in others.items():
                term *= rho[vp(d, p)]
            total += term
        return total

    if cb == "step1_split5_unweighted":
        rho3_unw = unweighted_rho(A3, 3, audit.e_star)
        s = tot(rho3_unw, rho5_state)
        return str(s) == sr["step1_sum"] and s < 1
    if cb == "step2_split5_lp3":
        w, M, wok = verify_weights(sr["weights3_nonzero"], A3, 3,
                                   audit.e_star)
        rho3w = [Fraction(1)] + [M[f] for f in range(1, audit.e_star + 1)]
        s = tot(rho3w, rho5_state)
        return wok and str(s) == sr["step2_sum"] and s < 1
    if cb == "step3_split5_two_prime_weights":
        w3, M3, ok3 = verify_weights(sr["weights3_nonzero"], A3, 3,
                                     audit.e_star)
        w5, M5, ok5 = verify_weights(sr["weights5_nonzero"], A5, 5, 2)
        rho3w = [Fraction(1)] + [M3[f] for f in range(1, audit.e_star + 1)]
        rho5w = [Fraction(1), M5[1], M5[2]]
        s = tot(rho3w, rho5w)
        return ok3 and ok5 and str(s) == sr["step3_sum"] and s < 1
    return False


def audit_joint(n, audit, problems):
    """Verify results/certvariant_joint_N<n>.json.  Returns True iff
    fully closed and verified."""
    path = RESULTS / f"certvariant_joint_N{n}.json"
    if not path.exists():
        return False
    cert = json.loads(path.read_text())
    tag = f"CVJ N={n}"
    plus = json.loads((RESULTS / f"certvariant_plus_N{n}.json").read_text())
    target_keys = set()
    for e in plus["leaves"]:
        if not e["closed_by"]:
            pth = tuple(e.get(f"state{k}")
                        for k in range(2, audit.e_star + 1))
            target_keys.add((tuple(e["U"]), pth))
    _cases, open_cases = audit.stage1()
    _nodes, leaves = audit.tree(open_cases)
    ok = True
    all_closed = True
    rec = {}
    for e in cert["leaves"]:
        pth = tuple(e.get(f"state{k}")
                    for k in range(2, audit.e_star + 1))
        rec[(tuple(e["U"]), pth)] = e
    if set(rec) != target_keys:
        ok = False
        problems.append(f"{tag}: target leaf set mismatch")
    for key in target_keys:
        e = rec.get(key)
        if e is None:
            all_closed = False
            continue
        U, pth = key
        A3 = leaves[key]
        rho_other = audit.rho_other(U)
        others = {p: rho for p, rho in rho_other.items() if p != 5}
        C = {}
        for d in audit.patches:
            term = Fraction(1)
            for p, rho in others.items():
                term *= rho[vp(d, p)]
            C[d] = term
        states = e["states25"]
        expect = {"25unused"} | {f"25class{r}" for r in range(5)}
        claims_excluded = cert["verdict"].startswith("EXCLUDED")
        if set(states) != expect:
            # In a PARTIAL file the executor skips transporting weights
            # for orbit states whose representative already failed --
            # expected, not a verification problem.  Only a file that
            # claims EXCLUDED must be complete.
            all_closed = False
            if claims_excluded:
                problems.append(f"{tag}: leaf {key} states25 set "
                                f"{sorted(states)}")
            continue
        leaf_ok = True
        for lab5, sr in states.items():
            if "weights_nonzero" not in sr:
                leaf_ok = False
                if claims_excluded:
                    problems.append(f"{tag}: leaf {key} state {lab5} "
                                    f"has no weights (solver failure "
                                    f"recorded)")
                continue
            A5 = A5_of_state(U, lab5)
            w = {}
            wok = True
            for ks, vs in sr["weights_nonzero"].items():
                xs, ys = ks.split(",")
                pt = (int(xs), int(ys))
                v = Fraction(vs)
                if pt[0] not in A3 or pt[1] not in A5 or v <= 0:
                    wok = False
                w[pt] = v
            if sum(w.values()) != 1:
                wok = False
            tot = Fraction(0)
            Mrec = {}
            for f in range(0, audit.e_star + 1):
                for g in range(0, 3):
                    if (f, g) == (0, 0):
                        Mrec[(f, g)] = Fraction(1)
                        continue
                    m3, m5 = 3 ** f, 5 ** g
                    bins = {}
                    for (x, y), v in w.items():
                        kk = (x % m3, y % m5)
                        bins[kk] = bins.get(kk, Fraction(0)) + v
                    Mrec[(f, g)] = max(bins.values())
                    if str(Mrec[(f, g)]) != sr["M"][f"{f},{g}"]:
                        wok = False
            for d, c in C.items():
                tot += c * Mrec[(vp(d, 3), vp(d, 5))]
            consistent = (wok and str(tot) == sr["joint_sum"]
                          and (tot < 1) == sr["excluded"])
            if not consistent:
                leaf_ok = False
                problems.append(f"{tag}: leaf {key} state {lab5} "
                                f"recomputed {tot} vs recorded "
                                f"{sr['joint_sum']}")
            elif tot >= 1:
                leaf_ok = False  # accurately recorded as open
        all_closed &= leaf_ok
    return ok and all_closed and cert["verdict"] == \
        "EXCLUDED_BY_CASE_SPLIT_CERTIFICATE_JOINT"


# ---------------------------------------------------------------- driver
def load_jsonl(name):
    out = []
    for line in open(RESULTS / name):
        line = line.strip()
        if line:
            out.append(json.loads(line))
    return out


def stage1_controls(problems):
    """Small-N controls for the verifier's stage-1 machinery (same as
    verify-sat): 945 must have every prime case excluded; N = 12 must
    NOT have its classic-cover case U = {2,3} excluded."""
    ok = True
    a945 = CaseSplitAudit(945)
    cases945, _ = a945.stage1()
    mx = max(s for (s, _e) in cases945.values())
    if not all(ex for (_s, ex) in cases945.values()):
        ok = False
        problems.append(f"control 945: some prime case not excluded, "
                        f"max sum {mx}")
    a12 = CaseSplitAudit(12)
    cases12, _ = a12.stage1()
    s23, _e = cases12[(2, 3)]
    if s23 < 1:
        ok = False
        problems.append(f"control 12: case U=(2,3) wrongly excluded, "
                        f"sum {s23}")
    print(f"controls: 945 max stage1 sum {mx} (~{float(mx):.4f}); "
          f"12 case (2,3) sum {s23} (~{float(s23):.4f}); ok={ok}",
          flush=True)
    return ok


def main():
    t0 = time.time()
    problems = []
    stats = {"L2_checked": 0, "L2_match": 0, "L3_checked": 0, "L3_match": 0,
             "CV_checked": 0, "CV_closed": 0}
    verified_exclusion = {}
    detail = open(HERE / "cert_recheck20m_detail.jsonl", "w")

    def note(N, level, ok, extra=""):
        detail.write(json.dumps({"N": N, "level": level, "ok": ok,
                                 "extra": extra}) + "\n")

    # ---- level 2
    for r in load_jsonl("crt2_batch_10000001_20000000.jsonl"):
        n, T = r["N"], r["T"]
        err = check_T(n, T)
        m = margin2(n, T)
        recorded = Fraction(r["margin"])
        stats["L2_checked"] += 1
        ok = (err is None and m == recorded
              and (m > 0) == (r["verdict"] == "EXCLUDED_BY_CRT2"))
        if ok:
            stats["L2_match"] += 1
        else:
            problems.append(f"L2 N={n} T={T}: recomputed {m} vs recorded "
                            f"{recorded}, verdict {r['verdict']}, err={err}")
        note(n, 2, ok, f"margin={m}")
        if r["verdict"] == "EXCLUDED_BY_CRT2" and m > 0 and err is None:
            verified_exclusion.setdefault(n, []).append(2)
    print(f"L2 done ({time.time()-t0:.0f}s): {stats}", flush=True)

    # ---- level 3
    for r in load_jsonl("crt3_batch_pass20m.jsonl"):
        n, F = r["N"], r["F"]
        err = check_F(n, F)
        m, rho = margin3(n, F)
        recorded_m = Fraction(r["margin"])
        recorded_s = Fraction(r["sum"])
        stats["L3_checked"] += 1
        ok = (err is None and m == recorded_m and (1 - m) == recorded_s
              and m > 0 and r["verdict"] == "EXCLUDED_BY_CRT3")
        if "rho_bar" in r:
            for p, vec in r["rho_bar"].items():
                mine = [str(x) for x in rho[int(p)]]
                if mine != [str(Fraction(v)) for v in vec]:
                    ok = False
                    problems.append(f"L3 N={n} rho_bar[{p}]: mine {mine} "
                                    f"vs recorded {vec}")
        if ok:
            stats["L3_match"] += 1
        else:
            problems.append(f"L3 N={n} F={F}: recomputed margin {m} vs "
                            f"recorded {recorded_m}, err={err}")
        note(n, 3, ok, f"margin={m}")
        if m > 0 and err is None:
            verified_exclusion.setdefault(n, []).append(3)
    print(f"L3 done ({time.time()-t0:.0f}s): {stats}", flush=True)

    # ---- case-split certificates (generic / plus / joint chain)
    cv_ns = sorted(
        int(Path(p).stem.split("_N")[1])
        for p in glob.glob(str(RESULTS / "certvariant_N*.json")))
    for n in cv_ns:
        audit = CaseSplitAudit(n)
        closed = audit_generic(n, audit, problems)
        stats["CV_checked"] += 1
        if not closed:
            if audit_plus(n, audit, problems):
                closed = True
            elif audit_joint(n, audit, problems):
                closed = True
        if closed:
            stats["CV_closed"] += 1
            verified_exclusion.setdefault(n, []).append("certvariant")
        note(n, "certvariant", closed, "")
        print(f"CV N={n}: closed&verified = {closed} "
              f"({time.time()-t0:.0f}s)", flush=True)
    print(f"CV done ({time.time()-t0:.0f}s): {stats}", flush=True)

    # ---- small-N controls
    if not stage1_controls(problems):
        problems.append("stage-1 machinery controls FAILED")

    detail.close()

    # ---- final coverage against my own candidate list
    my_cands = [int(x) for x in
                open(HERE / "my_candidates_20m.txt").read().split()]
    uncovered = [n for n in my_cands if n not in verified_exclusion]
    stray = [n for n in verified_exclusion if n not in set(my_cands)]
    print(f"coverage: {len(my_cands)} candidates, "
          f"{len(verified_exclusion)} with verified exclusion, "
          f"uncovered {len(uncovered)}, stray {len(stray)}")
    if stray:
        problems.append(f"exclusions for non-candidates: {stray[:20]}")

    summary = {"stats": stats, "candidates": len(my_cands),
               "verified_excluded_N": len(verified_exclusion),
               "uncovered": uncovered, "stray": stray,
               "problems": problems, "seconds": round(time.time() - t0, 1)}
    with open(HERE / "cert_recheck20m_summary.json", "w") as f:
        json.dump(summary, f, indent=1)
    print(json.dumps(summary, indent=1)[:4000])


if __name__ == "__main__":
    main()
