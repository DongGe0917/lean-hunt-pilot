#!/usr/bin/env python3
"""
Factored integer encoding (E-INT) for the odd covering decision problem,
designed for the breakpoint N = 6891885 where the naive Bool encoding of
sat_search.py needs sigma(N) ~ 17.56M variables and N covering clauses
over 159 literals each.  See sat6891885_encoding.md for the soundness /
completeness argument and the scale analysis.

Encoding (per candidate N, pool = divisors of N greater than 1):
  * One Int variable c_m in [-1, m) per modulus m (159 variables for the
    target N, vs 17.56M Bools in the naive encoding).  c_m = -1 means
    "modulus m unused"; otherwise the chosen class is c_m mod m.
    At-most-one-class-per-modulus is automatic.
  * Projection Bools B[m][p][s] <-> (c_m >= 0 and c_m mod p^{v_p(m)} = s)
    for each prime p | m and s in [0, p^{v_p(m)}).  Total count is
    sum_m sum_{p|m} p^{v_p(m)} (a few thousand for the target N).
  * Covering: for every leaf z in [0, N):
        Or_m  And_{p|m} B[m][p][z mod p^{v_p(m)}]
    A class mod m covers z iff it agrees with z at every prime-power
    component of m (CRT), which is exactly the And term.
  * Redundant counting constraint: sum_{m used} N/m >= N (PbGe on y_m).
  * Downward-closure implications y_m -> y_d for every proper divisor
    d > 1 of m: decision-preserving by the normal-form lemma proved in
    sat6891885_encoding.md (any covering can be transformed into one
    whose used-modulus set is downward closed).
  * Optional translation symmetry breaking on modulus 3 (same argument
    as sat_search.py): case A c_3 = 0, case B c_3 = -1.

The covering clauses still number N; building them is streamed with
periodic status writes (results/sat_6891885_status.json) so a detached
run remains auditable even if it is killed by the outer timeout.

Usage (shared venv python):
    sat6891885.py one --n 12 --pool all --timeout 120
    sat6891885.py one --n 945 --timeout 900
    sat6891885.py one --n 6891885 --timeout 6900   (detached, outer timeout 7200)
"""

import argparse
import json
import os
import sys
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
    kw["pid"] = os.getpid()
    kw["updated"] = time.strftime("%Y-%m-%dT%H:%M:%S%z")
    tmp = Path(str(path) + ".tmp")
    with open(tmp, "w") as f:
        json.dump(kw, f, indent=1)
    tmp.replace(path)


def build_and_solve(N, timeout_s, symbreak=False, pool_mode="odd",
                    status_path=None, tag="factored"):
    import z3

    t0 = time.time()
    pool = divisors_gt1(N, odd_only=(pool_mode == "odd"))
    fac = factorize(N)
    parts = {}   # m -> [(p, p**vp)]
    for m in pool:
        ps = []
        for p in fac:
            f = 0
            mm = m
            while mm % p == 0:
                mm //= p
                f += 1
            if f:
                ps.append((p, p ** f))
        parts[m] = ps

    cases = [("plain", None)]
    if symbreak and 3 in pool:
        cases = [("A: c_3 = 0", 0), ("B: c_3 = -1 (modulus 3 unused)", -1)]

    overall = "UNSAT"
    found = None
    case_results = []
    for case_name, case_val in cases:
        write_status(status_path, N=N, phase="building", case=case_name,
                     pool_size=len(pool), elapsed_s=round(time.time() - t0, 1))
        s = z3.Solver()
        c = {}
        y = {}
        for m in pool:
            c[m] = z3.Int(f"c_{m}")
            s.add(c[m] >= -1, c[m] < m)
            y[m] = z3.Bool(f"y_{m}")
            s.add(y[m] == (c[m] >= 0))
        # projection bools
        B = {}
        nB = 0
        for m in pool:
            for (p, q) in parts[m]:
                for r in range(q):
                    b = z3.Bool(f"B_{m}_{p}_{r}")
                    s.add(b == z3.And(c[m] >= 0, c[m] % q == r))
                    B[(m, p, r)] = b
                    nB += 1
        # downward closure (normal form) + counting
        poolset = set(pool)
        for m in pool:
            for d in divisors_gt1(m):
                if d in poolset and d < m:
                    s.add(z3.Implies(y[m], y[d]))
        s.add(z3.PbGe([(y[m], N // m) for m in pool], N))
        if case_val is not None:
            s.add(c[3] == case_val)
        # covering clauses, streamed
        for z in range(N):
            terms = []
            for m in pool:
                conj = [B[(m, p, z % q)] for (p, q) in parts[m]]
                terms.append(conj[0] if len(conj) == 1 else z3.And(conj))
            s.add(z3.Or(terms))
            if z % 25000 == 0:
                write_status(status_path, N=N, phase="building", case=case_name,
                             pool_size=len(pool), n_projection_bools=nB,
                             leaves_done=z, leaves_total=N,
                             elapsed_s=round(time.time() - t0, 1))
        write_status(status_path, N=N, phase="solving", case=case_name,
                     pool_size=len(pool), n_projection_bools=nB,
                     leaves_done=N, leaves_total=N,
                     elapsed_s=round(time.time() - t0, 1))
        s.set(timeout=int(timeout_s * 1000))
        ct0 = time.time()
        verdict = s.check()
        cdt = time.time() - ct0
        stats = {}
        try:
            st = s.statistics()
            stats = {k: str(st.get_key_value(k)) for k in st.keys()}
        except Exception:
            pass
        entry = {"case": case_name, "verdict": str(verdict),
                 "seconds": round(cdt, 3), "stats": stats}
        if verdict == z3.sat:
            model = s.model()
            found = [(model.eval(c[m]).as_long(), m) for m in pool
                     if model.eval(c[m]).as_long() >= 0]
            found = [(a, m) for (a, m) in found]
            entry["classes"] = found
            overall = "SAT"
            case_results.append(entry)
            break
        if verdict == z3.unknown:
            entry["reason"] = str(s.reason_unknown())
            overall = "UNKNOWN"
            case_results.append(entry)
            break
        case_results.append(entry)

    record = {"N": N, "encoding": "E-INT factored integer (sat6891885.py)",
              "pool_mode": pool_mode, "pool_size": len(pool),
              "timeout_s": timeout_s, "symbreak": symbreak,
              "verdict": overall, "seconds_total": round(time.time() - t0, 3),
              "cases": case_results,
              "started": time.strftime("%Y-%m-%dT%H:%M:%S%z")}
    if found is not None:
        ok, info = verify(found)
        record["found_classes"] = found
        record["verify_ok"] = ok
        record["verify_info"] = info
    RESULTS_DIR.mkdir(exist_ok=True)
    fname = RESULTS_DIR / f"sat_N{N}_{tag}.json"
    with open(fname, "w") as f:
        json.dump(record, f, indent=1, ensure_ascii=False)
    record["record_file"] = str(fname)
    write_status(status_path, N=N, phase="done", verdict=overall,
                 record_file=str(fname),
                 elapsed_s=round(time.time() - t0, 1))
    return record


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("one")
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--timeout", type=int, default=300)
    p.add_argument("--symbreak", action="store_true")
    p.add_argument("--pool", choices=["odd", "all"], default="odd")
    p.add_argument("--status", default=None)
    p.add_argument("--tag", default="factored")
    args = ap.parse_args(argv)
    status = Path(args.status) if args.status else None
    rec = build_and_solve(args.n, timeout_s=args.timeout,
                          symbreak=args.symbreak, pool_mode=args.pool,
                          status_path=status, tag=args.tag)
    print(json.dumps({k: rec[k] for k in
                      ("N", "pool_size", "verdict", "seconds_total")},
                     ensure_ascii=False))
    if rec["verdict"] == "SAT":
        print(f"  classes={rec.get('found_classes')}")
        print(f"  verify -> {rec.get('verify_ok')}: {rec.get('verify_info')}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
