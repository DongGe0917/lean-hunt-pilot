#!/bin/bash
# SMS/EFL smoke tests (box: insta-new109). Toolchain: SMS v1.0.0 (KPS artifact).
#
# Ground truth from this line's milestones 1-2 (independent exhaustive
# enumeration + witness verification): EFL holds for n<=10; in particular
# there is NO hypergraph on n points (n=5,6,8) whose intersection graph
# needs n+1 colors. Every "counterexample search" case below must
# therefore report 0 solutions. The two (5,10) discrimination cases check
# that the chromatic-index propagator actually discriminates: the unique
# (up to iso) all-pairs hypergraph on 5 points has chromatic index 5.
#
# Usage: bash smoke_efl.sh [timeout_per_case_seconds]
set -u
export PATH="$HOME/.local/bin:$PATH"
PY=/data/home/smsvenv100/bin/python
REPO=/data/home/sms/sat-modulo-symmetries-v100
T=${1:-900}
cd "$REPO" || exit 1

run_case() {
  local tag="$1"; shift
  echo "=== CASE $tag : efl_run.py * ==="
  local out
  out=$(timeout "$T" env SMS_SRC=$REPO $PY /data/home/sms/efl_run.py "$@" 2>&1)
  local rc=$?
  echo "$out" | tail -6
  local nsol
  nsol=$(echo "$out" | grep -c '^\[')
  echo "--- CASE $tag rc=$rc solutions=$nsol"
}

# propagator discrimination on the all-pairs hypergraph of K5 (chi' = 5)
run_case "5,10,chi>=5"  --n1 5 --n2 10 --args-SMS "--min-chromatic-index-hypergraph 5"
run_case "5,10,chi>=6"  --n1 5 --n2 10 --args-SMS "--min-chromatic-index-hypergraph 6"
# reduced counterexample searches (KPS form): expect 0 solutions
run_case "5,6,scs6"     --n1 5 --n2 6  --selectCriticalSubgraph 6 --args-SMS "--min-chromatic-index-hypergraph 6"
run_case "5,8,scs6"     --n1 5 --n2 8  --selectCriticalSubgraph 6 --args-SMS "--min-chromatic-index-hypergraph 6"
run_case "6,9,scs7"     --n1 6 --n2 9  --selectCriticalSubgraph 7 --args-SMS "--min-chromatic-index-hypergraph 7"
run_case "8,12,scs9"    --n1 8 --n2 12 --selectCriticalSubgraph 9 --args-SMS "--min-chromatic-index-hypergraph 9"
echo "SMOKE_DONE"
