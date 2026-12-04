#!/usr/bin/env python3
"""frontier_measure.py -- frontier-only measurement for a gen.c pruned run.

Runs gen with --split S --frontier-out (the exact argument pattern drive.py
uses for its frontier step) and records: frontier line count, frontier.json
payload, wall time, and the MD5 of frontier.g6.  It NEVER starts chunk
drives; chunking is plan_shards.py + launch28.sh territory.

Usage:
  frontier_measure.py GEN N MASK SPLIT OUTDIR
    GEN    path to gen binary
    N      target order (e.g. 28)
    MASK   prune mask (15 = production chain L1+L2+L3+F5-partial)
    SPLIT  split depth (17 for order 28)
    OUTDIR directory for frontier.g6 / frontier.json / measure.json

Gate: for N >= 28 the environment variable GATE28_OK=1 is required
(the order-28 frontier is step 1 of the gated launch, not a casual probe).
Small orders (regression) need no gate.
"""
import hashlib, json, os, subprocess, sys, time

def main():
    gen, n, mask, split, outdir = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), sys.argv[5]
    if n >= 28 and os.environ.get("GATE28_OK") != "1":
        sys.stderr.write("REFUSED: N>=28 requires GATE28_OK=1 (see gate checklist in the M5 report)\n")
        return 2
    os.makedirs(outdir, exist_ok=True)
    fpath = os.path.join(outdir, "frontier.g6")
    fjpath = os.path.join(outdir, "frontier.json")
    if os.path.exists(fjpath):
        sys.stderr.write("frontier already measured in %s; not re-running\n" % outdir)
        return 1
    t0 = time.time()
    r = subprocess.run([gen, "--n", str(n), "--mode", "pruned", "--prune-mask", mask,
                        "--trust-orbits", "--split", str(split), "--frontier-out", fpath],
                       capture_output=True, text=True)
    wall = time.time() - t0
    if r.returncode != 0:
        sys.stderr.write("gen FAILED rc=%d\n%s\n" % (r.returncode, r.stderr))
        return 1
    with open(fjpath, "w") as f:
        f.write(r.stdout.strip() + "\n")
    h = hashlib.md5()
    lines = 0
    with open(fpath, "rb") as f:
        for ln in f:
            if ln.strip():
                lines += 1
            h.update(ln)
    meta = {"n": n, "prune_mask": mask, "split": split, "frontier_lines": lines,
            "frontier_md5": h.hexdigest(), "measure_wall_s": round(wall, 2),
            "frontier_json": json.loads(r.stdout)}
    with open(os.path.join(outdir, "measure.json"), "w") as f:
        json.dump(meta, f, indent=1)
    print(json.dumps(meta))
    return 0

if __name__ == "__main__":
    sys.exit(main())
