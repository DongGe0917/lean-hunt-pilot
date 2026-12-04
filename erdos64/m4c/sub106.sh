#!/bin/bash
# M4c: split local l1_22e chunk_106 (400 frontier lines, subtree too big to
# survive between VM replacements as one gen run) into 8 sub-runs of 50
# frontier lines each.  Each sub-run is resumable (its JSON on disk = done).
# On completion, aggregate the 8 sub-JSONs into chunk_106.json (all stat
# fields are additive; depth_hist elementwise) and concatenate sub-leaves
# into leaves_106.g6, then launch the l1_22e local-share drive, which will
# skip chunks 105 and 106 and proceed from 107.
cd ~/workspace/lean-hunt-pilot/06-erdos64/m4b || exit 1
exec >> sub106.log 2>&1
echo "=== sub106 start $(date) ==="
WD=runs/l1_22e
mkdir -p $WD/sub106
if [ ! -f $WD/sub106/part_00.g6 ]; then
  split -l 50 -d $WD/chunk_106.g6 $WD/sub106/part_
  for f in $WD/sub106/part_*; do mv "$f" "$f.g6"; done
fi
for p in $WD/sub106/part_*.g6; do
  b=$(basename "$p" .g6)
  if [ ! -f "$WD/sub106/$b.json" ]; then
    echo "--- sub $b $(date)"
    ./gen --n 22 --mode pruned --prune-mask 1 --trust-orbits \
          --frontier-in "$p" --emit "$WD/sub106/$b.leaves.g6" > "$WD/sub106/$b.json.tmp" \
      && mv "$WD/sub106/$b.json.tmp" "$WD/sub106/$b.json"
  fi
done
python3 - <<'EOF'
import json, glob
subs = sorted(glob.glob("runs/l1_22e/sub106/part_*.json"))
assert len(subs) == 8, subs
tot = None
for s in subs:
    d = json.load(open(s))
    if tot is None:
        tot = dict(d)
    else:
        for k, v in d.items():
            if isinstance(v, list):
                tot[k] = [a + b for a, b in zip(tot[k], v)]
            elif isinstance(v, int):
                tot[k] = tot.get(k, 0) + v
# nodes_in_shard should be the frontier-line count of the whole chunk
tot["nodes_in_shard"] = 400
json.dump(tot, open("runs/l1_22e/chunk_106.json", "w"), indent=1)
with open("runs/l1_22e/leaves_106.g6", "wb") as out:
    for s in sorted(glob.glob("runs/l1_22e/sub106/part_*.leaves.g6")):
        out.write(open(s, "rb").read())
print("chunk_106 aggregated: nodes=%d leaves=%d" % (tot["nodes"], tot["leaves"]))
EOF
echo "=== sub106 done $(date); launching l1_22e drive ==="
DRIVE_SKIP=105 python3 drive.py l1_22e 22 1 13 400 emit >> drive_local22.log 2>&1
echo "=== l1_22e local drive finished $(date) ==="
