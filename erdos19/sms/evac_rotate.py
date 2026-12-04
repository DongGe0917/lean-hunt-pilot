#!/usr/bin/env python3
"""evac_rotate.py -- keep insta-new109 disk bounded during a long SMS stageA run.

Loop per round:
  1. delta-pull every tracked artifact to the local workspace (evac_pull.py);
  2. for each artifact, punch-hole the already-pulled prefix on the box
     (fallocate --punch-hole), keeping the newest TAIL_KEEP bytes on disk.
     The file's logical size and the writer's offsets are untouched; the
     punched region reads back as zeros on the box and is fully preserved
     in the local copy. Reassembly = local file (authoritative, sha-sealed
     at stage end).

Hard bound (per tracked file): physical box usage <=
    TAIL_KEEP + growth_rate * round_interval + one pull chunk.
With TAIL_KEEP = 256 MiB, interval = 600 s and the measured combined growth
~8.7 MB/min (worst single file: DRAT ~5.5 MB/min), that is <= ~320 MiB per
file, <= ~1 GiB for all three -- against ~11 GiB free. The pull channel
(~16.8 MB/min sustained, measured) exceeds the combined growth rate, so the
pulled offset converges to the writer offset every round; if a round ever
fails to converge, this script exits non-zero instead of punching.

Usage: evac_rotate.py once | loop [rounds] [interval_s]
Punch state: sms/evac/.punch_state.json (name -> punched_bytes).
SAFETY: never punches beyond pulled_bytes - TAIL_KEEP; never touches any
file outside evac_pull.TRACKED.

Fix applied 2026-12-01 (进展-04.md §1, F4): before punching, the range that
would be NEWLY punched, [punched_so_far, target), is sha256-compared
box-side vs the local copy; any mismatch aborts the round before any hole
is punched. (Whole-prefix comparison is impossible after the first punch
-- the already-punched prefix reads back as zeros on the box -- so the
sound invariant is per-round range verification, chained from offset 0.)
"""
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import evac_pull as ep  # noqa: E402

TAIL_KEEP = 256 * 1024 * 1024
PUNCH_STATE = ep.DEST / ".punch_state.json"


def load_punch() -> dict:
    return json.loads(PUNCH_STATE.read_text()) if PUNCH_STATE.exists() else {}


def rotate_once() -> None:
    ep.pull_once()
    st = ep.load_state()
    punch = load_punch()
    for name, bpath in ep.TRACKED.items():
        pulled = st[name]["pulled"]
        target = max(0, pulled - TAIL_KEEP)
        done = punch.get(name, 0)
        if target > done:
            # F4: verify the newly-punched range before destroying the
            # box-side copy of it.
            n = target - done
            hb = ep.sha256_box_range(bpath, done, n)
            hl = ep.sha256_local_range(ep.DEST / name, done, n)
            if hb != hl:
                raise RuntimeError(
                    f"{name}: range [{done},{target}) hash mismatch "
                    f"box={hb} local={hl}; refusing to punch"
                )
            print(f"{name}: range [{done},{target}) verified", flush=True)
            ep.box_exec(
                f"fallocate --punch-hole --keep-size --offset 0 "
                f"--length {target} {bpath}"
            )
            punch[name] = target
            print(f"{name}: punched to {target} B", flush=True)
        else:
            print(f"{name}: punch unchanged at {done} B", flush=True)
    PUNCH_STATE.write_text(json.dumps(punch, indent=1))
    print("ROTATE_ROUND_DONE")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "once"
    if mode == "once":
        rotate_once()
    elif mode == "loop":
        rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 1000000
        interval = int(sys.argv[3]) if len(sys.argv) > 3 else 600
        for i in range(rounds):
            print(f"--- round {i} {time.strftime('%FT%T%z')}", flush=True)
            rotate_once()
            if i + 1 < rounds:
                time.sleep(interval)
    else:
        print(__doc__)
        sys.exit(2)
