#!/usr/bin/env python3
"""
Independent candidate enumeration audit for the phase-5 interval
(10_000_000, 20_000_000].  Adapted copy of verify10m/vfy_sieve10m.py
(the original is untouched); same independent code paths:

  (A) Per-number factorisation -> multiplicative sigma, applied to the
      full subrange (1e7, 1.02e7] and to a deterministic random sample
      of 3000 odd n in (1e7, 2e7] (cross-validating the bulk sieve).
  (B) Full range <= 20,000,000: numpy divisor-sum sieve.

The candidate set in (1e7, 2e7] is compared, as a set, against the union
of N in the executor's NEW files (crt2_batch_10000001_20000000.jsonl,
crt3_batch_pass20m.jsonl, certvariant_N*.json and
certvariant_plus_N*.json for N in the interval), and the <= 1e7
candidate count is re-checked against the phase-4 total 20661.
"""
import glob
import json
import random
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
RESULTS = HERE.parent / "results"
sys.path.insert(0, str(HERE))
from vfy_common import factorize, primes_upto, sigma_of  # noqa: E402

LO = 10_000_000
LIMIT = 20_000_000
PRIMES = primes_upto(100000)


def candidates_by_numpy_sieve(limit):
    sigma = np.zeros(limit + 1, dtype=np.int64)
    for d in range(1, limit + 1):
        sigma[d::d] += d
    idx = np.arange(3, limit + 1, 2)
    return idx[sigma[idx] >= 2 * idx].tolist(), sigma


def executor_new_union():
    union = set()
    per_file = {}
    for name in ["crt2_batch_10000001_20000000.jsonl",
                 "crt3_batch_pass20m.jsonl"]:
        ns = set()
        for line in open(RESULTS / name):
            line = line.strip()
            if line:
                ns.add(json.loads(line)["N"])
        per_file[name] = len(ns)
        union |= ns
    for pat in ["certvariant_N*.json", "certvariant_plus_N*.json"]:
        for path in glob.glob(str(RESULTS / pat)):
            d = json.loads(Path(path).read_text())
            if LO < d["N"] <= LIMIT:
                per_file[Path(path).name] = 1
                union.add(d["N"])
    return union, per_file


def main():
    t0 = time.time()
    cand_b, sigma = candidates_by_numpy_sieve(LIMIT)
    print(f"[B] numpy sieve <={LIMIT}: {len(cand_b)} candidates "
          f"({time.time()-t0:.1f}s)", flush=True)
    le10m = [n for n in cand_b if n <= LO]
    new = [n for n in cand_b if n > LO]
    print(f"[B] <=1e7: {len(le10m)} (phase-4 total was 20661); "
          f"new interval: {len(new)}", flush=True)

    # (A1) factorisation cross-check of sigma on a random sample
    rng = random.Random(20261127)
    sample = rng.sample(range(LO + 1, LIMIT + 1, 2), 3000)
    bad = [n for n in sample if int(sigma[n]) != sigma_of(factorize(n, PRIMES))]
    print(f"[A1] 3000 random odd n in (1e7,2e7]: sigma mismatches = {len(bad)}",
          flush=True)

    # (A2) full factorisation enumeration on the subrange (1e7, 1.02e7]
    t1 = time.time()
    sub = [n for n in range(LO + 1, 10_200_001, 2)
           if sigma_of(factorize(n, PRIMES)) >= 2 * n]
    sub_b = [n for n in new if n <= 10_200_000]
    print(f"[A2] factorisation (1e7,1.02e7]: {len(sub)} candidates vs "
          f"sieve {len(sub_b)}, identical = {sub == sub_b} "
          f"({time.time()-t1:.1f}s)", flush=True)

    union, per_file = executor_new_union()
    mine = set(new)
    only_mine = sorted(mine - union)
    only_theirs = sorted(union - mine)
    print(f"[union] executor new files cover {len(union)} distinct N; "
          f"mine {len(mine)}; only-mine {len(only_mine)}; "
          f"only-theirs {len(only_theirs)}", flush=True)
    if only_mine:
        print("  only-mine (first 20):", only_mine[:20])
    if only_theirs:
        print("  only-theirs (first 20):", only_theirs[:20])

    report = {
        "lo": LO, "limit": LIMIT,
        "my_candidate_count_le_limit": len(cand_b),
        "my_candidate_count_le_10m": len(le10m),
        "my_new_interval_count": len(new),
        "executor_new_union_count": len(union),
        "executor_per_file_distinct": per_file,
        "sieve_sample_sigma_mismatches": len(bad),
        "subrange_factorisation_count": len(sub),
        "subrange_agrees": sub == sub_b,
        "only_mine": only_mine,
        "only_theirs": only_theirs,
        "sets_equal": not only_mine and not only_theirs,
    }
    with open(HERE / "sieve_diff20m.json", "w") as f:
        json.dump(report, f, indent=1)
    with open(HERE / "my_candidates_20m.txt", "w") as f:
        f.write("\n".join(map(str, new)))
    print(json.dumps(report, indent=1))


if __name__ == "__main__":
    main()
