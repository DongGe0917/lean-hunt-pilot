#!/usr/bin/env python3
"""
E-CEGAR: counterexample-guided (lazy-clause) encoding for the odd covering
decision problem, built for the breakpoint N = 11486475 where both previous
encodings die before solving starts:

  * E-BOOL (sat_search.py): sigma(N)-1 ~ 30M Bool variables.
  * E-INT  (sat6891885.py):  N covering clauses built as z3 ASTs at
    ~82 leaves/s -> the 6891885 main run died in the *building* phase
    (575000 / 6891885 leaves in 7031 s).  A full CNF materialisation is
    ~2.2e9 literal occurrences for the target N: no solver loads that.

E-CEGAR never materialises the leaf clauses.  The master problem contains
only CRT-projection variables (the same B[m][p][s] projections as E-INT,
~1e4 variables) plus:

  * consistency: per (m, p) exactly one B[..][s] holds iff y_m holds;
  * downward-closure implications y_m -> y_d (normal-form lemma, see
    sat6891885_encoding.md SS4: decision-preserving).

  NOTE (bug found by the N=12 control, 2026-11-28): prime-power
  "projection clauses" (Or over m with p | m of B[m][p][s]) are NOT valid
  consequences of the leaf clauses -- a leaf can be covered by a modulus
  not divisible by p.  An early version of this file included them and
  wrongly refuted the classic N=12 covering.  They were removed; the
  master contains only the two sound families above.

A candidate (classes read off the B variables) is checked *exactly* with
integer bitsets over Z/NZ.  If some leaf z is uncovered, the leaf clause
Or_m t[z][m] is generated on demand, with polarity auxiliaries
t[z][m] -> B[m][p][z mod p^{v_p(m)}] for each p | m.

Soundness/completeness of the lazy scheme:
  * Original SAT => master SAT at every stage: extend the covering's
    assignment by t[z][m] = [m covers z]; every generated clause holds.
    Hence master UNSAT => original UNSAT.
  * Master SAT + checker finds no uncovered leaf => the read-off classes
    are a genuine covering (checker is direct arithmetic, independent of
    the CRT/B machinery; any SAT result is additionally re-verified with
    search.verify).
  * An added leaf can never be uncovered again: its clause forces some
    t[z][m], whose implications force the B components of m to agree
    with z at every prime power, i.e. m's class covers z.

Translation symmetry breaking on modulus 3 (as in E-INT): case A assumes
B[3][3][0] (modulus 3 used with class 0), case B assumes -y_3.  The two
cases are exhaustive for 3 | N; both run on the same incremental solver,
sharing all generated clauses (they are case-independent).

Usage (shared venv python):
    sat_cegar.py one --n 12 --pool all --budget 120
    sat_cegar.py one --n 945 --budget 900
    sat_cegar.py one --n 6891885 --budget 2700 --status results/sat_6891885_cegar_status.json
    sat_cegar.py one --n 11486475 --budget 10800 --status results/sat_11486475_status.json
"""

import argparse
import json
import sys
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from search import divisors_gt1, verify  # noqa: E402

RESULTS_DIR = Path(__file__).resolve().parent / "results"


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


def write_status(path, **kw):
    if path is None:
        return
    kw["pid"] = __import__("os").getpid()
    kw["updated"] = time.strftime("%Y-%m-%dT%H:%M:%S%z")
    tmp = Path(str(path) + ".tmp")
    with open(tmp, "w") as f:
        json.dump(kw, f, indent=1)
    tmp.replace(path)


class VarAlloc:
    def __init__(self):
        self.ids = {}
        self.next_id = 1

    def get(self, key):
        v = self.ids.get(key)
        if v is None:
            v = self.next_id
            self.ids[key] = v
            self.next_id += 1
        return v


class CegarSolver:
    def __init__(self, N, pool_mode="odd", batch=256, pairs=True,
                 solver_name="Glucose4"):
        from pysat.solvers import Glucose4, Glucose3, Minisat22
        self.solvers = {"Glucose4": Glucose4, "Glucose3": Glucose3,
                        "Minisat22": Minisat22}
        self.solver_name = solver_name
        self.N = N
        self.batch = batch
        self.pool = divisors_gt1(N, odd_only=(pool_mode == "odd"))
        self.poolset = set(self.pool)
        self.fac = factorize(N)
        self.parts = {}          # m -> [(p, q)]
        for m in self.pool:
            ps = []
            for p in self.fac:
                f, mm = 0, m
                while mm % p == 0:
                    mm //= p
                    f += 1
                if f:
                    ps.append((p, p ** f))
            self.parts[m] = ps
        self.va = VarAlloc()
        self.clauses = []        # every clause ever added (for DIMACS dump)
        self.s = self.solvers[solver_name](use_timer=True)
        self.leaves_added = 0
        self.iterations = 0
        self.checks = 0
        self._rep = {}           # m -> bitset of multiples of m in [0, N)
        self._pat = {}           # (a, m) -> bitset of class a mod m
        self._build_master(pairs)

    # ---------------------------------------------------------- encoding
    def _add(self, clause):
        self.clauses.append(clause)
        self.s.add_clause(clause)

    def y(self, m):
        return self.va.get(("y", m))

    def B(self, m, p, s):
        return self.va.get(("B", m, p, s))

    def _build_master(self, pairs):
        pool, parts = self.pool, self.parts
        for m in pool:
            ym = self.y(m)
            for (p, q) in parts[m]:
                bs = [self.B(m, p, s) for s in range(q)]
                self._add([-ym] + bs)                      # y -> some B
                for b in bs:
                    self._add([-b, ym])                    # B -> y
                for i in range(q):                         # at most one
                    for j in range(i + 1, q):
                        self._add([-bs[i], -bs[j]])
            for d in divisors_gt1(m):                      # downward closure
                if d in self.poolset and d < m:
                    self._add([-ym, self.y(d)])
        self.master_clauses = len(self.clauses)
        self.master_vars = self.va.next_id - 1

    # ---------------------------------------------------------- checking
    def _repunit(self, m):
        """Bits {0, m, 2m, ..., < N} by repeated doubling.

        NOTE: the naive formula ((1<<N)-1) // ((1<<m)-1) is a CPython
        big-int division -- quadratic in the bit length -- and hangs for
        large m (this froze the first 6891885 regression run inside the
        checker).  Doubling needs O(log(N/m)) shifts of <= N-bit ints."""
        r = self._rep.get(m)
        if r is None:
            N = self.N
            r, block = 1, m
            while block < N:
                r |= r << block
                block <<= 1
            r &= (1 << N) - 1
            self._rep[m] = r
        return r

    def _pattern(self, a, m):
        key = (a, m)
        pat = self._pat.get(key)
        if pat is None:
            pat = self._repunit(m) << a if a else self._repunit(m)
            # cache capped by bytes (~512 MB), not by entry count
            if len(self._pat) * (self.N // 8 + 1) < 512 * 1024 * 1024:
                self._pat[key] = pat
        return pat

    def classes_from_model(self, model):
        pos = set(v for v in model if v > 0)
        classes = []
        for m in self.pool:
            if self.y(m) not in pos:
                continue
            comps = []
            ok = True
            for (p, q) in self.parts[m]:
                chosen = [s for s in range(q) if self.B(m, p, s) in pos]
                if len(chosen) != 1:
                    ok = False
                    break
                comps.append((q, chosen[0]))
            if not ok:
                continue
            a, M = 0, 1
            for (q, s) in comps:                 # CRT, pairwise coprime
                t = ((s - a) * pow(M, -1, q)) % q
                a = a + M * t
                M *= q
            assert all(a % q == s for (q, s) in comps)
            classes.append((a, m))
        return classes

    def uncovered(self, classes):
        full = (1 << self.N) - 1
        covered = 0
        for (a, m) in classes:
            covered |= self._pattern(a, m)
        return full & ~covered

    @staticmethod
    def sample_uncovered(U, N, batch):
        out, seen = [], set()
        for j in range(batch):
            target = (j * N) // batch
            shifted = U >> target
            if not shifted:
                break
            z = target + ((shifted & -shifted).bit_length() - 1)
            if z not in seen:
                seen.add(z)
                out.append(z)
        return out

    # ---------------------------------------------------------- leaf gen
    def add_leaf(self, z):
        lits = []
        for m in self.pool:
            t = self.va.get(("t", z, m))
            for (p, q) in self.parts[m]:
                self._add([-t, self.B(m, p, z % q)])
            lits.append(t)
        self._add(lits)
        self.leaves_added += 1

    # ---------------------------------------------------------- main loop
    def _solve(self, assumptions, budget_s):
        timer = threading.Timer(budget_s, self.s.interrupt)
        timer.start()
        try:
            res = self.s.solve_limited(assumptions=assumptions,
                                       expect_interrupt=True)
        finally:
            timer.cancel()
        return res   # True / False / None (interrupted)

    def run_case(self, case_name, assumptions, deadline, solve_budget=180,
                 status_path=None, t0=None):
        while time.time() < deadline:
            self.iterations += 1
            write_status(status_path, N=self.N, phase="solving",
                         case=case_name, iterations=self.iterations,
                         leaves_added=self.leaves_added,
                         clauses=len(self.clauses),
                         vars=self.va.next_id - 1,
                         elapsed_s=round(time.time() - (t0 or deadline), 1)
                         if t0 else None)
            # every solve budget is capped by the remaining run time:
            # an uncapped retry chain overran the 2700 s regression
            # budget on 6891885 (killed at 2712 s inside a 2400 s retry)
            cap = max(1, int(deadline - time.time()))
            res = self._solve(assumptions, min(solve_budget, cap))
            tries = 0
            while res is None and tries < 3 and time.time() < deadline:
                # interrupted: the incremental solver keeps its learned
                # clauses, so retrying the same assumptions with a doubled
                # budget is not wasted work -- but PySAT requires
                # clear_interrupt() first, else the retry returns None
                # instantly (this bug fake-killed the Glucose3 945 audit
                # run at exactly its first 180 s budget).
                tries += 1
                self.s.clear_interrupt()
                cap = max(1, int(deadline - time.time()))
                res = self._solve(assumptions,
                                  min(solve_budget << tries, cap))
            if res is None:
                return "UNKNOWN", "solve interrupted (per-solve budget hit)"
            if res is False:
                return "UNSAT", None
            model = self.s.get_model()
            classes = self.classes_from_model(model)
            self.checks += 1
            U = self.uncovered(classes)
            if U == 0:
                return "SAT", classes
            for z in self.sample_uncovered(U, self.N, self.batch):
                self.add_leaf(z)
        return "UNKNOWN", "total budget exhausted"

    def dump_case_cnf(self, path, assumptions):
        """Master clauses + case assumptions as unit clauses: a standalone
        CNF whose UNSAT is exactly this case's UNSAT, re-checkable by any
        independent solver."""
        with open(path, "w") as f:
            f.write(f"p cnf {self.va.next_id - 1} "
                    f"{len(self.clauses) + len(assumptions)}\n")
            for cl in self.clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
            for a in assumptions:
                f.write(f"{a} 0\n")

    def run(self, budget_s, status_path=None, cases=("A", "B"),
            dump_dir=None, tag="cegar"):
        t0 = time.time()
        deadline = t0 + budget_s
        case_defs = {}
        if 3 in self.poolset:
            case_defs["A"] = [self.B(3, 3, 0)]
            case_defs["B"] = [-self.y(3)]
        else:
            case_defs["plain"] = []
        overall, found, detail = "UNSAT", None, {}
        for name in cases:
            if name not in case_defs:
                continue
            write_status(status_path, N=self.N, phase="solving", case=name,
                         pool_size=len(self.pool),
                         master_vars=self.master_vars,
                         master_clauses=self.master_clauses,
                         iterations=self.iterations,
                         leaves_added=self.leaves_added,
                         clauses=len(self.clauses),
                         elapsed_s=round(time.time() - t0, 1))
            verdict, payload = self.run_case(name, case_defs[name], deadline,
                                             status_path=status_path, t0=t0)
            detail[name] = verdict if payload is None or verdict != "SAT" \
                else "SAT (classes in record)"
            write_status(status_path, N=self.N, phase="case-done", case=name,
                         verdict=verdict, iterations=self.iterations,
                         leaves_added=self.leaves_added,
                         clauses=len(self.clauses),
                         elapsed_s=round(time.time() - t0, 1))
            if verdict == "UNSAT" and dump_dir is not None:
                self.dump_case_cnf(
                    Path(dump_dir) / f"sat_N{self.N}_{tag}_case{name}.cnf",
                    case_defs[name])
            if verdict == "SAT":
                overall, found = "SAT", payload
                break
            if verdict == "UNKNOWN":
                overall = "UNKNOWN"
                break
        rec = {"N": self.N, "encoding": "E-CEGAR lazy-clause (sat_cegar.py)",
               "solver": self.solver_name, "pool_size": len(self.pool),
               "master_vars": self.master_vars,
               "master_clauses": self.master_clauses,
               "iterations": self.iterations, "checks": self.checks,
               "leaves_added": self.leaves_added,
               "total_clauses": len(self.clauses),
               "total_vars": self.va.next_id - 1,
               "verdict": overall, "cases": detail,
               "seconds_total": round(time.time() - t0, 2),
               "started": time.strftime("%Y-%m-%dT%H:%M:%S%z")}
        if found is not None:
            ok, info = verify(found)
            rec["found_classes"] = found
            rec["verify_ok"] = ok
            rec["verify_info"] = info
        return rec


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("one")
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--budget", type=int, default=600)
    p.add_argument("--pool", choices=["odd", "all"], default="odd")
    p.add_argument("--batch", type=int, default=256)
    p.add_argument("--pairs", type=int, default=1)
    p.add_argument("--solver", default="Glucose4")
    p.add_argument("--solve-budget", type=int, default=180)
    p.add_argument("--status", default=None)
    p.add_argument("--tag", default="cegar")
    p.add_argument("--dump-cnf", action="store_true")
    args = ap.parse_args(argv)

    cs = CegarSolver(args.n, pool_mode=args.pool, batch=args.batch,
                     pairs=bool(args.pairs), solver_name=args.solver)
    status = Path(args.status) if args.status else None
    rec = cs.run(args.budget, status_path=status,
                 dump_dir=RESULTS_DIR if args.dump_cnf else None,
                 tag=args.tag)
    rec["pool_mode"] = args.pool
    rec["batch"] = args.batch
    RESULTS_DIR.mkdir(exist_ok=True)
    fname = RESULTS_DIR / f"sat_N{args.n}_{args.tag}.json"
    with open(fname, "w") as f:
        json.dump(rec, f, indent=1, ensure_ascii=False)
    if args.dump_cnf and rec["verdict"] == "UNSAT":
        cnf_path = RESULTS_DIR / f"sat_N{args.n}_{args.tag}_master.cnf"
        with open(cnf_path, "w") as f:
            f.write(f"p cnf {cs.va.next_id - 1} {len(cs.clauses)}\n")
            for cl in cs.clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        rec["master_cnf"] = str(cnf_path)
        with open(fname, "w") as f:
            json.dump(rec, f, indent=1, ensure_ascii=False)
    print(json.dumps({k: rec[k] for k in
                      ("N", "pool_size", "master_vars", "iterations",
                       "leaves_added", "total_clauses", "verdict",
                       "seconds_total")}, ensure_ascii=False))
    if rec["verdict"] == "SAT":
        print(f"  verify -> {rec.get('verify_ok')}: {rec.get('verify_info')}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
