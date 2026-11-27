#!/usr/bin/env python3
"""
Phase-5 push (fourth period): extend the continuous lower bound from
10,000,000 toward 20,000,000 with the level-2 certificate (same pipeline
as push10m.py / crt2_push.py).

Differences from push10m.py are purely organisational:
  * only candidates in (10_000_000, LIMIT] are processed (everything
    <= 1e7 is already fully recorded and must not be rewritten);
  * gates before any new verdict is used:
      (gate 1) candidates <= 100000 == the 210 recorded in crt_batch_*.jsonl;
      (gate 2) candidates <= 10000000 == the union of all N recorded in
               the existing result files (20661 distinct N, phases 1-4).

Output row format is identical to results/crt2_batch_5000001_10000000.jsonl.
All verdict arithmetic is exact (fractions.Fraction via crt2_capacity).
"""

import json
import os
import sys
import time
from array import array

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
os.chdir(HERE)

from crt2_push import certificate2_fast  # noqa: E402

LO = 10_000_000
LIMIT = 20_000_000
OUT = "results/crt2_batch_10000001_20000000.jsonl"


def odd_sigma_sieve(limit):
    """Odd n <= limit with sigma(n) >= 2n; exact integer sieve.

    sigma array is zero-filled int64; only odd d are iterated and only odd
    multiples m are touched, which leaves sigma at odd n unchanged versus
    the full sieve (even d divides no odd m).
    """
    sigma = array("q", bytes(8 * (limit + 1)))
    for d in range(1, limit + 1, 2):
        step = 2 * d
        for m in range(d, limit + 1, step):
            sigma[m] += d
    return [n for n in range(3, limit + 1, 2) if sigma[n] >= 2 * n]


def recorded_union():
    """All distinct N in existing result files (the <= 1e7 record)."""
    union = set()
    names = ["crt_batch_le10000.jsonl", "crt_batch_10001_30000.jsonl",
             "crt_batch_30001_100000.jsonl", "crt2_batch_unresolved.jsonl",
             "crt2_batch_100001_1000000.jsonl",
             "crt2_batch_100001_5000000.jsonl", "crt3_batch_pass5m.jsonl",
             "crt2_batch_5000001_10000000.jsonl",
             "crt3_batch_pass10m.jsonl"]
    for name in names:
        with open(os.path.join("results", name)) as fh:
            for line in fh:
                line = line.strip()
                if line:
                    union.add(json.loads(line)["N"])
    with open(os.path.join("results", "crt3_N675675.json")) as fh:
        union.add(json.load(fh)["N"])
    # breakpoint 6891885 certvariant record (N already in crt2 batch rows,
    # added here for completeness of the union definition)
    with open(os.path.join("results", "sat_N6891885_certvariant.json")) as fh:
        union.add(json.load(fh)["N"])
    return union


def main():
    if os.path.exists(OUT):
        print(f"ABORT: {OUT} already exists; refusing to overwrite.")
        return 1
    t0 = time.perf_counter()
    cands = odd_sigma_sieve(LIMIT)
    t_sieve = time.perf_counter() - t0
    print(f"sieve to {LIMIT}: {len(cands)} odd abundant candidates "
          f"({t_sieve:.1f} s)", flush=True)

    union = recorded_union()
    known_le100k = {n for n in union if n <= 100_000}
    mine_le100k = {n for n in cands if n <= 100_000}
    print(f"gate1 <=100000: sieve {len(mine_le100k)} vs recorded "
          f"{len(known_le100k)}, identical = {mine_le100k == known_le100k}",
          flush=True)
    if mine_le100k != known_le100k:
        print("GATE1 MISMATCH -- aborting.")
        return 1
    mine_le10m = {n for n in cands if n <= LO}
    print(f"gate2 <=10000000: sieve {len(mine_le10m)} vs recorded union "
          f"{len(union)}, identical = {mine_le10m == union}", flush=True)
    if mine_le10m != union:
        print("GATE2 MISMATCH -- aborting.")
        return 1

    new = [n for n in cands if n > LO]
    print(f"new candidates in ({LO}, {LIMIT}]: {len(new)}", flush=True)
    excluded = 0
    passes = []
    slowest_n, slowest_s = None, 0.0
    with open(OUT, "w") as fh:
        for i, n in enumerate(new):
            ts = time.perf_counter()
            res = certificate2_fast(n)
            dt = time.perf_counter() - ts
            if dt > slowest_s:
                slowest_n, slowest_s = n, dt
            row = {"N": n, "verdict": res["verdict"],
                   "T": list(res["T"]) if res["T"] else None,
                   "margin": str(res["margin"]),
                   "families_checked": res["families_checked"],
                   "search_completed": res["search_completed"]}
            fh.write(json.dumps(row) + "\n")
            fh.flush()
            if res["verdict"] == "EXCLUDED_BY_CRT2":
                excluded += 1
            else:
                passes.append(n)
                print(f"  PASS at N={n}: best margin {res['margin']} "
                      f"(~{float(res['margin']):.6f}), T={res['T']}, "
                      f"completed={res['search_completed']}", flush=True)
            if (i + 1) % 250 == 0:
                print(f"  ... {i + 1}/{len(new)} processed, {excluded} "
                      f"excluded, {len(passes)} pass, "
                      f"{time.perf_counter() - t0:.0f} s elapsed", flush=True)
    total = time.perf_counter() - t0
    print(f"done: {excluded}/{len(new)} new candidates excluded by CRT2; "
          f"PASS list = {passes}; slowest N={slowest_n} ({slowest_s:.2f} s); "
          f"sieve {t_sieve:.1f} s; total {total:.1f} s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
