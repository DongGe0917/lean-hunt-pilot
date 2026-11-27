#!/usr/bin/env python3
"""
Independent candidate enumeration audit for the phase-4 interval
(5_000_000, 10_000_000].  Adapted copy of verify5m/vfy_sieve.py (the
original is untouched); same independent code paths:

  (A) Per-number factorisation -> multiplicative sigma, applied to the
      full subrange (5e6, 5.2e6] and to a deterministic random sample of
      3000 odd n in (5e6, 1e7] (cross-validating the bulk sieve).
  (B) Full range <= 10,000,000: numpy divisor-sum sieve.

The candidate set in (5e6, 1e7] is compared, as a set, against the union
of N in the executor's NEW files (crt2_batch_5000001_10000000.jsonl and
crt3_batch_pass10m.jsonl), and the <= 5e6 candidate count is re-checked
against the phase-3 total 10175.
"""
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

LO = 5_000_000
LIMIT = 10_000_000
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
    for name in ["crt2_batch_5000001_10000000.jsonl",
                 "crt3_batch_pass10m.jsonl"]:
        ns = set()
        for line in open(RESULTS / name):
            line = line.strip()
            if line:
                ns.add(json.loads(line)["N"])
        per_file[name] = len(ns)
        union |= ns
    return union, per_file


def main():
    t0 = time.time()
    cand_b, sigma = candidates_by_numpy_sieve(LIMIT)
    print(f"[B] numpy sieve <={LIMIT}: {len(cand_b)} candidates "
          f"({time.time()-t0:.1f}s)", flush=True)
    le5m = [n for n in cand_b if n <= LO]
    new = [n for n in cand_b if n > LO]
    print(f"[B] <=5e6: {len(le5m)} (phase-3 total was 10175); "
          f"new interval: {len(new)}", flush=True)

    # (A1) factorisation cross-check of sigma on a random sample
    rng = random.Random(20261127)
    sample = rng.sample(range(LO + 1, LIMIT + 1, 2), 3000)
    bad = [n for n in sample if int(sigma[n]) != sigma_of(factorize(n, PRIMES))]
    print(f"[A1] 3000 random odd n in (5e6,1e7]: sigma mismatches = {len(bad)}",
          flush=True)

    # (A2) full factorisation enumeration on the subrange (5e6, 5.2e6]
    t1 = time.time()
    sub = [n for n in range(LO + 1, 5_200_001, 2)
           if sigma_of(factorize(n, PRIMES)) >= 2 * n]
    sub_b = [n for n in new if n <= 5_200_000]
    print(f"[A2] factorisation (5e6,5.2e6]: {len(sub)} candidates vs "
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
        "my_candidate_count_le_5m": len(le5m),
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
    with open(HERE / "sieve_diff10m.json", "w") as f:
        json.dump(report, f, indent=1)
    with open(HERE / "my_candidates_10m.txt", "w") as f:
        f.write("\n".join(map(str, new)))
    print(json.dumps(report, indent=1))


if __name__ == "__main__":
    sys.exit(main())
