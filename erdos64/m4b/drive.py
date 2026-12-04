#!/usr/bin/env python3
"""drive.py -- sharded, resumable runner for gen.c frontier runs.

Usage: drive.py TAG N MASK SPLIT CHUNK [emit]

Workdir runs/TAG/: frontier.g6 + frontier.json (created once), chunk
files chunk_XXX.g6, per-chunk results chunk_XXX.json (+ leaves_XXX.g6
when emit=1).  Chunks whose JSON already exists are skipped, so the
driver can be relaunched after a VM replacement and picks up where it
stopped.  When all chunks are done it writes totals.json:

  total nodes  = frontier.nodes_above_split + sum(chunk.nodes)
  total leaves = sum(chunk.leaves)          (frontier leaves are 0)
  prune counts = frontier.pruned_* + sum(chunk.pruned_*)
  (children at depth <= SPLIT are tested by the frontier run itself;
   children below it by the chunk runs -- no double counting.)
"""
import json, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.path.join(HERE, "gen")

def run(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write("FAILED %s\n%s\n" % (" ".join(cmd), r.stderr))
        raise SystemExit(1)
    return r.stdout.strip()

def main():
    tag, n, mask, split, chunk = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4]), int(sys.argv[5])
    emit = len(sys.argv) > 6 and sys.argv[6] == "emit"
    wd = os.path.join(HERE, "runs", tag)
    os.makedirs(wd, exist_ok=True)
    fpath = os.path.join(wd, "frontier.g6")
    fjpath = os.path.join(wd, "frontier.json")
    if not os.path.exists(fjpath):
        out = run([GEN, "--n", str(n), "--mode", "pruned", "--prune-mask", mask,
                   "--trust-orbits", "--split", str(split), "--frontier-out", fpath])
        with open(fjpath, "w") as f:
            f.write(out + "\n")
    with open(fpath) as f:
        lines = [ln for ln in f if ln.strip()]
    chunks = [lines[i:i + chunk] for i in range(0, len(lines), chunk)]
    print("%s: %d frontier nodes, %d chunks" % (tag, len(lines), len(chunks)), flush=True)
    skip = int(os.environ.get("DRIVE_SKIP", "0"))
    maxc = int(os.environ.get("DRIVE_MAX", "0"))
    for i, ch in enumerate(chunks):
        if i < skip or (maxc and i >= skip + maxc):
            continue
        cj = os.path.join(wd, "chunk_%03d.json" % i)
        if os.path.exists(cj):
            continue
        cf = os.path.join(wd, "chunk_%03d.g6" % i)
        if not os.path.exists(cf):
            with open(cf, "w") as f:
                f.writelines(ch)
        cmd = [GEN, "--n", str(n), "--mode", "pruned", "--prune-mask", mask,
               "--trust-orbits", "--frontier-in", cf]
        if emit:
            cmd += ["--emit", os.path.join(wd, "leaves_%03d.g6" % i)]
        out = run(cmd)
        with open(cj, "w") as f:
            f.write(out + "\n")
        print("%s: chunk %d/%d done" % (tag, i + 1, len(chunks)), flush=True)
    # aggregate (only when every chunk result is present)
    if any(not os.path.exists(os.path.join(wd, "chunk_%03d.json" % i))
           for i in range(len(chunks))):
        print("%s: partial (some chunks missing), totals deferred" % tag, flush=True)
        return
    with open(fjpath) as f:
        tot = json.load(f)
    keys = ["nodes", "leaves", "children_tested", "children_accepted",
            "pruned_l1", "pruned_l2", "pruned_l3", "pruned_f5",
            "dups_found", "fallback_calls"]
    agg = {k: 0 for k in keys}
    wall = tot["wall_s"]
    for i in range(len(chunks)):
        with open(os.path.join(wd, "chunk_%03d.json" % i)) as f:
            r = json.load(f)
        for k in keys:
            agg[k] += r[k]
        wall += r["wall_s"]
    agg["nodes"] += tot["nodes_above_split"]
    for k in ["pruned_l1", "pruned_l2", "pruned_l3", "pruned_f5",
              "children_tested", "children_accepted"]:
        agg[k] += tot[k]
    agg["wall_s"] = round(wall, 2)
    agg["n"] = n
    agg["prune_mask"] = int(mask, 0)
    agg["tag"] = tag
    agg["frontier_nodes"] = len(lines)
    with open(os.path.join(wd, "totals.json"), "w") as f:
        json.dump(agg, f, indent=1)
    print(json.dumps(agg), flush=True)

if __name__ == "__main__":
    main()
