#!/bin/bash
# n=9 witness run: 8 shards, 4 at a time; then n=10 counts (block-driven).
cd /data/home/efl19 || exit 1
mkdir -p run9 counts
echo "driver start $(date -Is)" > run9/status.txt
run_shard() {
  s=$1
  if [ -f run9/shard$s.result ]; then echo "shard$s already done" >> run9/status.txt; return; fi
  ./efl 9 witness --shard $s 8 --out run9/w9_s$s.txt \
      --progress-every 2000000 --progress-file run9/shard$s.progress \
      > run9/shard$s.log 2>&1
  tail -2 run9/shard$s.log > run9/shard$s.result
  echo "shard$s done $(date -Is)" >> run9/status.txt
}
for s in 0 1 2 3; do run_shard $s & done
wait
for s in 4 5 6 7; do run_shard $s & done
wait
echo "n9 shards all done $(date -Is)" >> run9/status.txt
./efl 10 count > counts/n10_count.log 2>&1
echo "n10 block count done $(date -Is)" >> run9/status.txt
./efl_count2 10 > counts/n10_count2.log 2>&1
echo "n10 pair count done $(date -Is)" >> run9/status.txt
echo DRIVER_DONE >> run9/status.txt
