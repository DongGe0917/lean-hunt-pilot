#!/usr/bin/env python3
"""finalize22.py -- gate-1 order-22 reconciliation closer (M4c task 1).

Run when BOTH l1_22e ledgers are complete (box chunks 0..104 in
~/eg64run/m4b2/runs/l1_22e on insta-inlid, local chunks 105..173 in
m4b/runs/l1_22e).  Steps:

  1. Collect all 174 chunk JSONs (box side fetched via ibx3 exec cat of a
     tar of the JSONs only -- small) and verify: every chunk present,
     sum(leaves) == 7319447 (A002851), sum(nodes) recorded.
  2. Fingerprint equality: box-leaves fingerprint (computed ON the box:
     gen --canon6 over box leaves_*.g6 | fingerprint.py) plus local-leaves
     fingerprint (same pipeline locally), added mod 2^128, must equal the
     geng-side fingerprint22.json produced by followup22.sh.
  3. gcheck verdicts: gcheck22.txt (geng stream, box, auto) and gcheck
     over the generator leaves (both machines) must agree (expect: no
     counterexample).

This script performs step 1 from already-fetched JSON dirs and the
arithmetic of step 2; the per-machine canon/fingerprint/gcheck runs are
one-liners recorded in 进展-06 (kept manual so each is eyeballed).
"""
import json, sys, os, glob

M = 1 << 128
EXPECT_LEAVES = 7319447
EXPECT_CHUNKS = 174

def load_chunks(d):
    out = {}
    for p in glob.glob(os.path.join(d, "chunk_*.json")):
        idx = int(os.path.basename(p)[6:9])
        out[idx] = json.load(open(p))
    return out

def main(box_dir, local_dir, fp_box, fp_local, fp_geng):
    box = load_chunks(box_dir); local = load_chunks(local_dir)
    allc = dict(box); allc.update(local)
    missing = [i for i in range(EXPECT_CHUNKS) if i not in allc]
    overlap = set(box) & set(local)
    leaves = sum(c["leaves"] for c in allc.values())
    nodes = sum(c["nodes"] for c in allc.values())
    print("chunks: box=%d local=%d total=%d missing=%s overlap=%s"
          % (len(box), len(local), len(allc), missing, sorted(overlap)))
    print("leaves sum = %d (expect %d) %s" % (leaves, EXPECT_LEAVES,
          "OK" if leaves == EXPECT_LEAVES else "MISMATCH"))
    print("nodes sum (excl. frontier above-split) = %d" % nodes)
    def add_fp(a, b):
        return {"count": a["count"] + b["count"],
                "sum_h": str((int(a["sum_h"]) + int(b["sum_h"])) % M),
                "sum_h2": str((int(a["sum_h2"]) + int(b["sum_h2"])) % M)}
    fb = json.load(open(fp_box)); fl = json.load(open(fp_local))
    fg = json.load(open(fp_geng))
    gen_fp = add_fp(fb, fl)
    print("generator fingerprint:", gen_fp)
    print("geng      fingerprint:", fg)
    print("FINGERPRINTS EQUAL" if gen_fp == fg else "FINGERPRINTS DIFFER")

if __name__ == "__main__":
    main(*sys.argv[1:6])
