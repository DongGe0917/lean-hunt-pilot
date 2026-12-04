#!/bin/bash
# Continuation: once the pipeline's l1_20 drive lands (totals.json),
# take the local share (chunks 105..173) of the gate-1 order-22
# reconciliation drive.  The frontier is regenerated locally -- the
# generator is deterministic and both machines run the same gen.c
# (v2, MD5 f383adce087eda5ffcc5f33e24a1355d), so the frontier and the
# chunk numbering are identical to the box side (~/eg64run/m4b2).
cd ~/workspace/lean-hunt-pilot/06-erdos64/m4b || exit 1
exec >> continue.log 2>&1
echo "=== continue_m4b armed $(date) ==="
while [ ! -f runs/l1_20/totals.json ]; do
  pgrep -f run_pipeline.sh > /dev/null || break
  sleep 60
done
echo "--- local l1_22e share start $(date)"
mkdir -p runs/l1_22e
if [ ! -f runs/l1_22e/frontier.json ]; then
  ./gen --n 22 --mode pruned --prune-mask 1 --trust-orbits --split 13 \
        --frontier-out runs/l1_22e/frontier.g6 > runs/l1_22e/frontier.json
fi
DRIVE_SKIP=105 python3 drive.py l1_22e 22 1 13 400 emit
echo "=== local l1_22e share done $(date) ==="
