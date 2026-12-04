#!/bin/bash
# Second-cut orchestrator: inlid is in free-plan cooldown until 2026-12-02T06:45:07Z.
# Wait for cooldown -> resume box -> wait for first-cut driver (142-173) to exit
# with chunk_173.json present -> launch second-cut inlid slice 127-141 -> verify.
LOG=/home/hatch/workspace/lean-hunt-pilot/06-erdos64/m4b/share2_orch.log
IBX="python3 /home/hatch/workspace/custom-connectors/custom.instabox3/bin/ibx3.py"
MID=m_agq4jchujcioq7mjy6rg5rqnm4
BOXWD=/data/home/eg64run/m4b2
say(){ echo "[$(date -u +%Y-%m-%dT%H:%M:%SZ)] $*" | tee -a "$LOG"; }

say "orchestrator start; waiting for cooldown end 06:45Z"
while [ "$(date -u +%s)" -lt "$(date -u -d '2026-12-02 06:46:00' +%s)" ]; do sleep 120; done

say "resuming box"
UP=0
for i in $(seq 1 40); do
  if $IBX exec $MID "echo UP" >>"$LOG" 2>&1; then UP=1; break; fi
  python3 /tmp/ibx3_resume.py >>"$LOG" 2>&1
  sleep 60
done
[ "$UP" = 1 ] || { say "FATAL: box did not come up"; exit 1; }
say "box up"

# Wait for the first-cut driver to finish block 173 and exit.
DEADLINE=$(( $(date -u +%s) + 3*3600 ))
while :; do
  OUT=$($IBX exec $MID "pgrep -f 'python3 drive[.]py l1_22e' | head -1; ls $BOXWD/runs/l1_22e/chunk_173.json 2>/dev/null && echo J173 || echo NOJ173" 2>/dev/null)
  DRVPID=$(echo "$OUT" | grep -E '^[0-9]+$' | head -1)
  if echo "$OUT" | grep -q J173 && [ -z "$DRVPID" ]; then
    say "old driver gone, chunk_173.json present"
    break
  fi
  if [ -z "$DRVPID" ] && ! echo "$OUT" | grep -q J173; then
    say "no driver and no chunk_173.json; relaunching old range 142-173 (only 173 will redo)"
    $IBX exec $MID "cd $BOXWD && setsid nohup env DRIVE_SKIP=142 DRIVE_MAX=32 python3 drive.py l1_22e 22 1 13 400 emit > drive_local22_share_retry.log 2>&1 & sleep 5; echo LAUNCHED" >>"$LOG" 2>&1
  fi
  if [ "$(date -u +%s)" -gt "$DEADLINE" ]; then say "FATAL: timeout waiting for block 173"; exit 1; fi
  sleep 60
done

# Launch second-cut inlid slice: 127-141.
say "launching second-cut inlid driver DRIVE_SKIP=127 DRIVE_MAX=15"
$IBX exec $MID "cd $BOXWD && setsid nohup env DRIVE_SKIP=127 DRIVE_MAX=15 python3 drive.py l1_22e 22 1 13 400 emit > drive_local22_share2.log 2>&1 & sleep 12; NEWPID=\$(pgrep -f 'python3 drive[.]py l1_22e' | head -1); echo \"inlid share2 driver pid=\$NEWPID\"; tr '\0' '\n' < /proc/\$NEWPID/environ | grep -E '^DRIVE'; ps aux | grep 'm4b2/gen' | grep -v grep | grep -oE 'chunk_[0-9]+' | head -2; cat $BOXWD/drive_local22_share2.log" 2>&1 | tee -a "$LOG"
say "orchestrator done"
