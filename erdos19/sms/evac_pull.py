#!/usr/bin/env python3
"""evac_pull.py -- delta-pull SMS stageA artifacts off insta-new109 via the
InstaBox exec channel (ibx2.py), with per-file offset state + sha256 sealing.

Why: the box has ~11 GB free while a full SMS bucket run produces ~10^2 GB of
certificate artifacts (see 进展-04.md). The exec API caps stdout at exactly
1,048,576 base64 chars = 786,432 raw bytes per call, so we pull in 768 KiB
raw chunks. Files written by smsg are append-only, so a byte-offset delta
pull is sound: round k pulls bytes [offset_k, size_k).

Usage:
  evac_pull.py pull-once   # one delta round for all tracked files
  evac_pull.py seal <name> # after the writer is done: final round + sha256
                           # compare against box-side sha256sum; prints SEALED
State: <dest>/.evac_state.json  (name -> {box_path, pulled_bytes, sha256})
The box-side file is NEVER modified by this script. Freeing box disk is a
separate, explicit step (evac_rotate.py punch-hole mode, see 进展-04.md §3).

Fixes applied 2026-12-01 (storage-side closeout, 进展-04.md §1):
  F1 box_exec now parses the trailing "[exitCode=N timedOut=B]" status line
     and raises on N != 0 or a timeout -- previously the remote exit code
     was never checked, so a failed dd/fallocate could pass silently.
  F2 pull_once persists state after every chunk, so a mid-file kill leaves
     local size == state (previously state was saved only per completed
     file; a kill forced manual reconciliation).
  F3 seal() hashes by streaming, not read_bytes() (100 GB artifacts).
"""
import base64
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

IBX = str(Path.home() / "workspace/custom-connectors/custom.instabox2/bin/ibx2.py")
MACHINE = "m_agq4jccqeyy5k34l6dzvdqebke"
CHUNK = 768 * 1024  # raw bytes per exec call; b64 = 1,048,576 chars = API cap

TRACKED = {
    "sb_13_55.txt": "/data/home/sms/work/calib_13_55/sb_13_55.txt",
    "added_13_55.txt": "/data/home/sms/work/calib_13_55/added_13_55.txt",
    "stageA_13_55.drat": "/data/home/sms/work/calib_13_55/stageA_13_55.drat",
}
DEST = Path.home() / "workspace/lean-hunt-pilot/08-erdos19/sms/evac"


def box_exec(cmd: str) -> str:
    out = subprocess.run(
        [sys.executable, IBX, "exec", MACHINE, cmd],
        capture_output=True, text=True, timeout=120,
    )
    body = out.stdout
    # strip the trailing "[exitCode=...]" status line printed by ibx2.py,
    # and (F1) actually check it: a remote failure must not pass silently.
    lines = body.rstrip("\n").split("\n")
    if lines and lines[-1].startswith("[exitCode="):
        status = lines.pop()
        m = re.search(r"exitCode=(-?\d+)\s+timedOut=(\w+)", status)
        if m and (m.group(1) != "0" or m.group(2) == "True"):
            raise RuntimeError(f"box command failed: {status}: {cmd[:80]}")
    if out.returncode != 0:
        raise RuntimeError(f"box exec failed rc={out.returncode}: {out.stderr[:200]}")
    return "\n".join(lines)


def box_size(path: str) -> int:
    return int(box_exec(f"stat -c %s {path}").strip())


def box_sha256(path: str) -> str:
    return box_exec(f"sha256sum {path}").split()[0]


def pull_chunk(path: str, offset: int, length: int) -> bytes:
    b64 = box_exec(
        f"dd if={path} bs=1M iflag=skip_bytes,count_bytes "
        f"skip={offset} count={length} 2>/dev/null | base64 -w0"
    ).strip()
    data = base64.b64decode(b64)
    if len(data) != length:
        raise RuntimeError(f"short chunk: got {len(data)} want {length}")
    return data


def load_state() -> dict:
    f = DEST / ".evac_state.json"
    return json.loads(f.read_text()) if f.exists() else {}


def save_state(st: dict) -> None:
    (DEST / ".evac_state.json").write_text(json.dumps(st, indent=1))


def pull_once() -> None:
    DEST.mkdir(parents=True, exist_ok=True)
    st = load_state()
    for name, bpath in TRACKED.items():
        ent = st.setdefault(name, {"box_path": bpath, "pulled": 0})
        size = box_size(bpath)
        local = DEST / name
        have = local.stat().st_size if local.exists() else 0
        if have != ent["pulled"]:
            raise RuntimeError(f"{name}: local size {have} != state {ent['pulled']}; refusing")
        t0 = time.time()
        n0 = ent["pulled"]
        with open(local, "ab") as fh:
            while ent["pulled"] < size:
                n = min(CHUNK, size - ent["pulled"])
                fh.write(pull_chunk(bpath, ent["pulled"], n))
                fh.flush()
                ent["pulled"] += n
                save_state(st)  # F2: per-chunk state, kill-safe
        dt = time.time() - t0
        got = ent["pulled"] - n0
        rate = f"{got/dt/1e6:.2f} MB/s" if dt > 0 and got else "-"
        print(f"{name}: +{got} B -> {ent['pulled']}/{size} B in {dt:.1f}s ({rate})", flush=True)
    print("PULL_ROUND_DONE")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for blk in iter(lambda: fh.read(8 * 1024 * 1024), b""):
            h.update(blk)
    return h.hexdigest()


def sha256_local_range(path: Path, offset: int, length: int) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        fh.seek(offset)
        left = length
        while left > 0:
            blk = fh.read(min(8 * 1024 * 1024, left))
            if not blk:
                raise RuntimeError(f"short local read on {path}")
            h.update(blk)
            left -= len(blk)
    return h.hexdigest()


def sha256_box_range(path: str, offset: int, length: int) -> str:
    return box_exec(
        f"dd if={path} bs=1M iflag=skip_bytes,count_bytes "
        f"skip={offset} count={length} 2>/dev/null | sha256sum"
    ).split()[0]


def seal(name: str) -> None:
    pull_once()
    st = load_state()
    local = DEST / name
    h = sha256_file(local)  # F3: streamed, safe for 100 GB artifacts
    remote = box_sha256(TRACKED[name])
    st[name]["sha256"] = h
    save_state(st)
    ok = h == remote
    print(f"{name}: local={h}\n{name}: box  ={remote}\n{'SEALED_OK' if ok else 'SEAL_MISMATCH'}")
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    if len(sys.argv) >= 2 and sys.argv[1] == "pull-once":
        pull_once()
    elif len(sys.argv) >= 3 and sys.argv[1] == "seal":
        seal(sys.argv[2])
    else:
        print(__doc__)
        sys.exit(2)
