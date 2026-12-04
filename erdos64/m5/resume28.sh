#!/bin/bash
# resume28.sh -- recovery procedure after a VM replacement / driver death.
#
# drive.py skips chunks whose chunk_XXX.json already exists, and each
# drive28_i{k}.sh carries its own DRIVE_SKIP/DRIVE_MAX, so recovery is
# just: verify no stale driver is alive, relaunch the interval scripts,
# then CHECK THE PROCESS TABLE (exactly one gen per interval, chunk
# indices inside that interval's range).  Never launch a second driver
# for an interval that already has one -- that was the M4e/M4f accident.
set -eu
: "${M4B_DIR:?set M4B_DIR to the m4b directory on this machine}"

if pgrep -af "drive.py pruned_28" >/dev/null; then
  echo "drivers still alive -- NOT relaunching:" >&2
  pgrep -af "drive.py pruned_28" >&2
  exit 1
fi
for k in 0 1 2 3; do
  setsid nohup bash "$M4B_DIR/drive28_i$k.sh" >/dev/null 2>&1 &
done
sleep 5
echo "=== pruned_28 processes after resume (expect 4 drivers, one gen each) ==="
pgrep -af "drive.py pruned_28" || true
pgrep -af "gen --n 28" || true
echo "=== ledger progress ==="
python3 - "$M4B_DIR/runs/pruned_28" <<'EOF'
import glob, json, os, sys
d = sys.argv[1]
js = glob.glob(os.path.join(d, "chunk_*.json"))
plan = os.path.join(os.path.dirname(os.path.abspath(__file__)), "plan", "shard_plan.json")
tot = None
if os.path.exists(plan):
    tot = json.load(open(plan))["total_chunks"]
nodes = sum(json.load(open(f))["nodes"] for f in js)
leaves = sum(json.load(open(f))["leaves"] for f in js)
print("chunks done: %d%s   nodes: %d   leaves: %d" % (len(js), "/%d" % tot if tot else "", nodes, leaves))
EOF
