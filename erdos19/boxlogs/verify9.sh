#!/bin/bash
# n=9 witness verification: streaming legality per shard (4 parallel),
# then completeness: pair-driven family list vs witness family list.
cd /data/home/efl19 || exit 1
echo "verify start $(date -Is)" > run9/vstatus.txt
ver() { python3 efl_verify.py verify run9/w9_s$1.txt > run9/verify$1.log 2>&1; echo "verify$1 done $(date -Is)" >> run9/vstatus.txt; }
for s in 0 1 2 3; do ver $s & done
wait
for s in 4 5 6 7; do ver $s & done
wait
echo "legality all done $(date -Is)" >> run9/vstatus.txt
./efl_count2 9 --emit run9/families_pair_raw.txt > run9/count2_emit9.log 2>&1
for s in 0 1 2 3 4 5 6 7; do tail -n +2 run9/w9_s$s.txt | cut -d: -f1; done > run9/families_witness_raw.txt
LC_ALL=C sort -S 3G run9/families_pair_raw.txt > run9/families_pair_sorted.txt
LC_ALL=C sort -S 3G run9/families_witness_raw.txt > run9/families_witness_sorted.txt
if cmp -s run9/families_pair_sorted.txt run9/families_witness_sorted.txt; then
  echo "COMPLETENESS_MATCH" >> run9/vstatus.txt
else
  echo "COMPLETENESS_MISMATCH" >> run9/vstatus.txt
fi
wc -l run9/families_pair_sorted.txt run9/families_witness_sorted.txt >> run9/vstatus.txt
gzip run9/w9_s*.txt
echo "VERIFY_DRIVER_DONE $(date -Is)" >> run9/vstatus.txt
