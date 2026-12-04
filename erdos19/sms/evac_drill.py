#!/usr/bin/env python3
"""evac_drill.py -- one rotate cycle against the sacrificial drill file
drill_punch.bin on insta-new109, with TAIL_KEEP shrunk to 8 MiB so the
punch branch actually fires on a 49 MB file. Uses the production code
path (evac_rotate.rotate_once) with evac_pull.TRACKED restricted to the
drill file. See 进展-04.md §2. NOT for production use.
"""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import evac_pull as ep  # noqa: E402
import evac_rotate as er  # noqa: E402

ep.TRACKED = {
    "drill_punch.bin": "/data/home/sms/work/calib_13_55/drill_punch.bin",
}
er.TAIL_KEEP = 8 * 1024 * 1024

if __name__ == "__main__":
    er.rotate_once()
    print("DRILL_ROTATE_DONE")
