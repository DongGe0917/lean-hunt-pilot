#!/bin/bash
# n=10 full check: 32 shards, 4 at a time, sample witnesses every
# 100000th system per shard. Checkpointed: shards with a .result file
# are skipped, so the driver can be relaunched after a box stop.
cd /data/home/efl19 || exit 1
mkdir -p run10
echo "driver10 start $(date -Is)" >> run10/status.txt
run_shard() {
  s=$1
  if [ -f run10/shard$s.result ]; then echo "shard$s already done" >> run10/status.txt; return; fi
  ./efl 10 sample --shard $s 32 \
      --sample-period 100000 --sample-out run10/sample_s$s.txt \
      --progress-every 20000000 --progress-file run10/shard$s.progress \
      > run10/shard$s.log 2>&1
  tail -2 run10/shard$s.log > run10/shard$s.result
  echo "shard$s done $(date -Is)" >> run10/status.txt
}
for wave in "0 1 2 3" "4 5 6 7" "8 9 10 11" "12 13 14 15" "16 17 18 19" "20 21 22 23" "24 25 26 27" "28 29 30 31"; do
  for s in $wave; do run_shard $s & done
  wait
done
awk '{for(i=1;i<=NF;i++){if($i~/^systems=/){split($i,a,"="); S+=a[2]} if($i~/^failures=/){split($i,a,"="); F+=a[2]} if($i~/^color_nodes=/){split($i,a,"="); C+=a[2]}}} END{print "TOTAL systems="S" failures="F" color_nodes="C}' run10/shard*.result > run10/total.txt
echo "DRIVER10_DONE $(date -Is)" >> run10/status.txt
