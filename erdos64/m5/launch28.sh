#!/bin/bash
# launch28.sh -- ONE-COMMAND launch of the order-28 pruned full flow.
#
# DO NOT RUN until every item of the gate checklist in the M5 report
# (进展-10.md) is satisfied and recorded.  This script enforces the
# machine-checkable parts:
#   * GATE28_OK=1 must be exported (commander confirmation of the gate);
#   * no pruned_28 driver may already be running (single-driver rule);
#   * M4B_DIR must point at the m4b dir holding gen + drive.py on THIS
#     machine (on insta-inlid: /data/home/eg64run/m4b2).
#
# Steps: (1) frontier measurement at split 17 (skipped if already done);
# (2) shard plan (4 intervals, DRIVE_SKIP/MAX baked into scripts);
# (3) launch the 4 interval drivers detached; (4) print the process
# table so the operator can verify exactly one gen per interval.
set -eu
: "${GATE28_OK:?export GATE28_OK=1 after the gate checklist is signed off}"
: "${M4B_DIR:?set M4B_DIR to the m4b directory on this machine}"
M5_DIR="$(cd "$(dirname "$0")" && pwd)"
RUN_DIR="$M4B_DIR/runs/pruned_28"

if pgrep -af "drive.py pruned_28" >/dev/null; then
  echo "REFUSED: a pruned_28 driver is already running:" >&2
  pgrep -af "drive.py pruned_28" >&2
  exit 1
fi

# (1) frontier measurement (idempotent: frontier_measure.py refuses to redo)
if [ ! -f "$RUN_DIR/measure.json" ]; then
  mkdir -p "$RUN_DIR"
  GATE28_OK=1 python3 "$M5_DIR/frontier_measure.py" "$M4B_DIR/gen" 28 15 17 "$RUN_DIR"
fi

# (2) shard plan (idempotent: skip if a plan already exists)
if [ ! -f "$M5_DIR/plan/shard_plan.json" ]; then
  python3 "$M5_DIR/plan_shards.py" "$RUN_DIR/measure.json" "$M5_DIR/plan"
fi
cp "$M5_DIR"/plan/drive28_i*.sh "$M4B_DIR/"

# (3) launch intervals detached (survive session end / VM tool timeouts)
for k in 0 1 2 3; do
  setsid nohup bash "$M4B_DIR/drive28_i$k.sh" >/dev/null 2>&1 &
done
sleep 5

# (4) verification snapshot for the operator
echo "=== pruned_28 processes (expect 4 drivers, one gen each) ==="
pgrep -af "drive.py pruned_28" || true
pgrep -af "gen --n 28" || true
echo "=== plan ==="
cat "$M5_DIR/plan/shard_plan.json"
