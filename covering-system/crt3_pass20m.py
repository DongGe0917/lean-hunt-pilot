#!/usr/bin/env python3
"""
Phase-5 level-3 mop-up: run the level-3 certificate (crt3_capacity.
certificate3) on every PASS candidate in
results/crt2_batch_10000001_20000000.jsonl, writing rows in the exact
format of results/crt3_batch_pass10m.jsonl:
    {"N", "verdict", "F", "sum", "margin", "elapsed_s"}

Forcer-family ladder identical to crt3_pass10m.py: the full prime-power
family is tried first whenever its per-prime local-configuration count
prod_f (1 + p^f) is <= COMBO_CAP; otherwise the largest prime powers at
the offending prime are dropped (the level-3 theorem holds for ANY
prime-power forcer family F | N); the F actually used is recorded in the
row, so every certificate remains exactly checkable as stated.  Attempts
stop at the first EXCLUDED_BY_CRT3.
"""

import json
import os
import sys
import time
from math import prod

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
os.chdir(HERE)

from crt_capacity import prime_power_components  # noqa: E402
from crt3_capacity import certificate3, prime_power_family  # noqa: E402

SRC = "results/crt2_batch_10000001_20000000.jsonl"
OUT = "results/crt3_batch_pass20m.jsonl"
COMBO_CAP = 300_000


def combo_count(n, F):
    """Max over primes p|n of prod_{p^f in F} (1 + p^f)."""
    worst = 1
    for (p, _e, _q) in prime_power_components(n):
        parts = [f for f in range(1, 20) if p ** f in F]
        c = prod(1 + p ** f for f in parts)
        worst = max(worst, c)
    return worst


def ladder(n):
    """Forcer families to try, strongest first.

    Phase-5 fix versus crt3_pass10m.py: intermediate families above
    COMBO_CAP are NOT tried.  The phase-4 ladder appended every
    successive drop, including still-infeasible ones; for N = 18243225
    (3^6 | N) that meant enumerating (1+3)(1+9)(1+27)(1+81)(1+243)
    = 22.4M local configurations over Z/729Z -- a multi-hour hang.
    Here we drop largest prime powers until the family is under the cap,
    then also try up to two further drops (the level-3 sum is not
    monotone in F, so a smaller family can occasionally fire when the
    largest feasible one does not).
    """
    F = prime_power_family(n)
    cur = list(F)
    while combo_count(n, set(cur)) > COMBO_CAP and len(cur) > 1:
        cur = cur[:-1]  # drop largest prime power (family is sorted)
    seen, out = set(), []
    for _ in range(3):
        t = tuple(cur)
        if t not in seen:
            seen.add(t)
            out.append(list(cur))
        if len(cur) <= 1:
            break
        cur = cur[:-1]
    return out


def main():
    if os.path.exists(OUT):
        print(f"ABORT: {OUT} already exists; refusing to overwrite.")
        return 1
    passes = []
    with open(SRC) as fh:
        for line in fh:
            line = line.strip()
            if line:
                r = json.loads(line)
                if r["verdict"] == "PASS":
                    passes.append(r["N"])
    print(f"{len(passes)} PASS candidates to try at level 3: {passes}",
          flush=True)
    t0 = time.perf_counter()
    excluded, failed, errored = [], [], []
    slowest_n, slowest_s = None, 0.0
    with open(OUT, "w") as fh:
        for n in passes:
            done = False
            for F in ladder(n):
                ts = time.perf_counter()
                try:
                    res = certificate3(n, F=F)
                except Exception as exc:  # noqa: BLE001 - recorded
                    errored.append(n)
                    print(f"  CRT3_ERROR N={n} F={F}: "
                          f"{type(exc).__name__}: {exc}", flush=True)
                    done = True
                    break
                dt = time.perf_counter() - ts
                if dt > slowest_s:
                    slowest_n, slowest_s = n, dt
                print(f"  N={n} F={F}: {res['verdict']} "
                      f"margin={res['margin']} "
                      f"(~{float(res['margin']):.6f}) ({dt:.2f} s)",
                      flush=True)
                if res["verdict"] == "EXCLUDED_BY_CRT3":
                    row = {"N": n, "verdict": res["verdict"], "F": res["F"],
                           "sum": str(res["sum"]),
                           "margin": str(res["margin"]),
                           "elapsed_s": round(res["elapsed_s"], 3)}
                    fh.write(json.dumps(row) + "\n")
                    fh.flush()
                    excluded.append(n)
                    done = True
                    break
            if not done:
                failed.append(n)
    print(f"done: {len(excluded)} excluded by CRT3 {excluded}; "
          f"still PASS {failed}; errors {errored}; "
          f"slowest attempt N={slowest_n} ({slowest_s:.2f} s); "
          f"total {time.perf_counter() - t0:.1f} s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
