#!/usr/bin/env python3
"""M4f probe: decompose per-round cost of hybrid.solve_instance WITHOUT
modifying hybrid.py (monkeypatch timing wrappers only).

Variant A: stock behaviour (fsync per round for journal + status).
Variant B: os.fsync replaced by a counting no-op -> ceiling of what
journal/status batching could ever save on the fsync component.

Instance: hybrid_runs/bench18/instances/inst_00000.json (recorded by
M4e bench: 167 rounds, 15,131 added clauses, wall 11.578 s on the
then-contended local box).  Fresh workdirs per variant; verdict and
round count must match the recorded row exactly (deterministic CEGAR).
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
M4C = os.path.dirname(HERE)
sys.path.insert(0, M4C)

import hybrid  # noqa: E402  (inserts ROOT into sys.path)
import eg64  # noqa: E402
from pysat.solvers import Glucose4  # noqa: E402

T = {"solve": 0.0, "enum": 0.0, "fsync": 0.0, "fsync_calls": 0}

_orig_enum = eg64.find_cycles_of_length


def timed_enum(*a, **k):
    t = time.perf_counter()
    r = _orig_enum(*a, **k)
    T["enum"] += time.perf_counter() - t
    return r


eg64.find_cycles_of_length = timed_enum

_orig_solve = Glucose4.solve_limited


def timed_solve(self, *a, **k):
    t = time.perf_counter()
    r = _orig_solve(self, *a, **k)
    T["solve"] += time.perf_counter() - t
    return r


Glucose4.solve_limited = timed_solve

_orig_fsync = os.fsync


def timed_fsync(fd):
    t = time.perf_counter()
    r = _orig_fsync(fd)
    T["fsync"] += time.perf_counter() - t
    T["fsync_calls"] += 1
    return r


def noop_fsync(fd):
    T["fsync_calls"] += 1
    return None


def run(variant, inst_rel=None, cap_s=900.0, tag=""):
    for k in T:
        T[k] = 0.0 if k != "fsync_calls" else 0
    os.fsync = timed_fsync if variant == "A" else noop_fsync
    inst = json.load(open(os.path.join(M4C, inst_rel or os.path.join(
        "hybrid_runs", "bench18", "instances", "inst_00000.json"))))
    wd = os.path.join(HERE, "work_" + variant + tag)
    os.makedirs(wd, exist_ok=True)
    t0 = time.perf_counter()
    res = hybrid.solve_instance(inst, wd, cap_s=cap_s)
    wall = time.perf_counter() - t0
    out = {"variant": variant, "verdict": res["verdict"],
           "rounds": res["rounds"], "added": res["added_clauses"],
           "wall_s": round(wall, 3), "res_wall_s": res["wall_s"],
           "t_solve": round(T["solve"], 3), "t_enum": round(T["enum"], 3),
           "t_fsync": round(T["fsync"], 3), "fsync_calls": T["fsync_calls"],
           "residual_s": round(wall - T["solve"] - T["enum"] - T["fsync"], 3)}
    print(json.dumps(out, sort_keys=True), flush=True)
    with open(os.path.join(HERE, "result_%s%s.json" % (variant, tag)), "w") as f:
        json.dump(out, f, indent=1, sort_keys=True)


if __name__ == "__main__":
    if len(sys.argv) > 2:
        run(sys.argv[1], sys.argv[2], float(sys.argv[3]), sys.argv[4])
    else:
        run(sys.argv[1])
