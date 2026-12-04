#!/bin/bash
set -e
cd "$(dirname "$0")"
mkdir -p witnesses logs
for n in 1 2 3 4 5 6 7 8; do
  python3 efl_gen.py $n witnesses/w$n.txt > logs/gen$n.log 2>&1
  python3 efl_verify.py verify witnesses/w$n.txt --enum-check > logs/verify$n.log 2>&1
  echo "n=$n done $(date -Is)" >> logs/witness_progress.log
done
echo ALL_DONE >> logs/witness_progress.log
