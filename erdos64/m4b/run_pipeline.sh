#!/bin/bash
# M4b pipeline v2 (detached, resumable).  Note: the n=18 mask=3 single
# runs as an orphan from pipeline v1 and appends to calib2.log itself;
# it is intentionally not repeated here.
cd ~/workspace/lean-hunt-pilot/06-erdos64/m4b || exit 1
exec >> pipeline.log 2>&1
echo "=== pipeline v2 start $(date) ==="

single() {  # single n mask
  local n=$1 mask=$2
  if grep -q "\"n\":$n,\"mode\":\"pruned\",\"prune_mask\":$mask," calib2.log 2>/dev/null; then
    echo "skip single n=$n mask=$mask"; return
  fi
  echo "--- single n=$n mask=$mask $(date)"
  ./gen --n "$n" --mode pruned --prune-mask "$mask" --trust-orbits >> calib2.log
}

single 16 3
single 16 5
single 16 9
single 18 5
single 20 15
single 22 15
single 24 15

echo "--- drive l1_18 $(date)"
python3 drive.py l1_18 18 1 13 25
echo "--- drive l1_20 $(date)"
python3 drive.py l1_20 20 1 13 25
echo "--- drive pruned_26 $(date)"
python3 drive.py pruned_26 26 15 16 25
echo "=== pipeline v2 done $(date) ==="
