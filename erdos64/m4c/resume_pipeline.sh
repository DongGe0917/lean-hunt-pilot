#!/bin/bash
# M4c resume script (created 2026-12-01 after a local VM replacement killed
# run_pipeline.sh mid single-24).  Remaining pipeline work, reordered by
# M4c task priority: l1_18 drive (small) -> pruned_26 drive (task 2, emit
# on so any leaf is captured) -> l1_20 drive (R-table leftover).
# The order-24 pruned run is handled separately as the resumable drive
# pruned_24 (see drive_p24.log); the non-checkpointed single-24 is NOT
# relaunched.  All drives are resumable: chunk JSONs already on disk are
# skipped.
cd ~/workspace/lean-hunt-pilot/06-erdos64/m4b || exit 1
exec >> resume_pipeline.log 2>&1
echo "=== resume_pipeline start $(date) ==="
echo "--- drive l1_18 $(date)"
python3 drive.py l1_18 18 1 13 25
echo "--- drive pruned_26 $(date)"
python3 drive.py pruned_26 26 15 16 25 emit
echo "--- drive l1_20 $(date)"
python3 drive.py l1_20 20 1 13 25
echo "=== resume_pipeline done $(date) ==="
