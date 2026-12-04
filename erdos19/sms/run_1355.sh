#!/bin/bash
# =====================================================================
# (13,55) CALIBRATION RUNBOOK -- executable form.
# Bucket (n=13, m=55) is ALREADY SOLVED by KPS (SAT 2023, Thm 14:
# m in [55,78] covered). This run calibrates OUR pipeline on this box:
# SMS throughput, sym-clause log volume, DRAT volume pilot.
# DO NOT launch the full run while the n=10 driver owns the box, unless
# headquarters schedules it. Expected budget: see 进展-03.md §3
# (multi-day wall-clock on insta-new109; KPS spent <=3 CPU-days on a
# 2023 cluster core for solved buckets; this box has ~1 effective core).
#
# Usage:
#   bash run_1355.sh stage0     # generate formula + stats (minutes)
#   bash run_1355.sh stageA     # launch SMS run DETACHED (the long one)
#   bash run_1355.sh status     # poll stage A
#   bash run_1355.sh stageB     # after stage A ends with 0 solutions:
#                               # combined-formula CaDiCaL DRAT (see notes)
# =====================================================================
set -u
export PATH="$HOME/.local/bin:$PATH"
PY=/data/home/smsvenv100/bin/python
REPO=/data/home/sms/sat-modulo-symmetries-v100
export SMS_SRC=$REPO
WORK=/data/home/sms/work/calib_13_55
mkdir -p "$WORK"

case "${1:-}" in
stage0)
  cd "$WORK"
  # Formula generated through the SAME builder path as encodings/efl.py
  # (our driver imports upstream as a library; upstream code unmodified).
  # Expected (master-builder count): vars=77738 clauses=399130; the v1.0.0
  # builder count is authoritative and is recorded in formula_stats.txt.
  $PY /data/home/sms/formula_stats.py --n1 13 --n2 55 \
      --extra "--selectCriticalSubgraph 14" \
      --dimacs "$WORK/L_13_55.cnf" | tee "$WORK/formula_stats.txt"
  ls -la "$WORK"
  ;;
stageA)
  cd "$REPO"
  # Stage A: SMS generation+coloring loop (single smsg process under the
  # pysms driver). Logs kept for the two-stage certificate:
  #   --symClauses        : every symmetry-breaking clause + witness data
  #   --print-added-clauses: every propagator-learned (coloring) clause
  #   --proof             : CaDiCaL DRAT trace of the internal solver
  #                         (auxiliary artifact; checkability TBD in pilot)
  setsid nohup env SMS_SRC=$REPO $PY /data/home/sms/efl_run.py --n1 13 --n2 55 \
      --selectCriticalSubgraph 14 \
      --args-SMS "--min-chromatic-index-hypergraph 14 --symClauses $WORK/sb_13_55.txt --print-added-clauses $WORK/added_13_55.txt --proof $WORK/stageA_13_55.drat" \
      > "$WORK/stageA_13_55.log" 2>&1 < /dev/null &
  echo "STAGE_A_LAUNCHED pid=$! at $(date -u +%FT%TZ)" | tee "$WORK/stageA.status"
  ;;
status)
  echo "--- stageA.status:"; cat "$WORK/stageA.status" 2>/dev/null
  echo "--- processes:"; pgrep -af "efl.py|smsg" | head -5
  echo "--- log tail:"; tail -5 "$WORK/stageA_13_55.log" 2>/dev/null
  echo "--- artifact sizes:"; ls -la "$WORK" 2>/dev/null
  echo "--- driver10 (must stay untouched):"; pgrep -af driver10 | head -2
  ;;
stageB)
  # PRECONDITION: stage A finished with 0 solutions (bucket UNSAT).
  # Two-stage DRAT (KPS §certificate): plain CaDiCaL proves
  #   L(13,55) + (symmetry-breaking clauses) + (added coloring clauses)
  # UNSAT, emitting a standard DRAT proof. The breaking clauses then act
  # as INPUT clauses (axioms), so the DRAT is valid; their own correctness
  # is certified separately by the permutation argument (stage C).
  #
  # Converter spec (formats verified on the 2026-11-30 observation run,
  # see 进展-03.md §3.4):
  #   sb_13_55.txt    : one clause per line =
  #     signed bipartite-edge pairs "-(0,13) (0,61)" then ";" then the
  #     witnessing permutation (vertex sequence over 0..67). Convert each
  #     pair (i,j) via the builder's var_incident map (dump it with a
  #     formula_stats.py extension) to a DIMACS clause.
  #   added_13_55.txt : already DIMACS literal lines ending in 0 --
  #     append verbatim.
  #   The permutation side is certified by a sym-clause checker
  #   (upstream master's pysms/sym_clause_checker.py parses this exact
  #   "clause ; permutation" format; validate on a small bucket first,
  #   e.g. (8,12), before trusting it on (13,55)).
  CADICAL=$REPO/cadical/build/cadical
  echo "stage B is a documented procedure, not yet one-click:"
  echo "  1. python3 convert_sb.py sb_13_55.txt added_13_55.txt > extra_clauses.cnf   # TODO"
  echo "  2. cat L_13_55.cnf extra_clauses.cnf > combined_13_55.cnf  (fix p cnf header counts)"
  echo "  3. $CADICAL combined_13_55.cnf proof_13_55.drat"
  echo "  4. verify proof_13_55.drat with an independent DRAT checker (drat-trim; external dep)"
  ;;
*)
  echo "usage: bash run_1355.sh stage0|stageA|status|stageB"; exit 2;;
esac
