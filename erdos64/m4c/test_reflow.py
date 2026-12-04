#!/usr/bin/env python3
"""test_reflow.py -- standalone C3b: full reflow path with real children.

Parent = reg16/f982, the frontier instance with the largest pure
subtree at n=16 (384 generator nodes; direct solve 391 rounds / 20.4 s
in the regression).  Its first solve is monkeypatch-forced to TIMEOUT;
solve_with_reflow must expand one level, decide every child for real,
and aggregate the parent verdict from the children (all UNSAT ->
parent UNSAT).

(First attempt used the n=12 root instance as parent: its depth-2
children are near-whole-graph instances and do not converge -- the
degenerate root shape again, cf. C2b.  The preserved attempt lives in
hybrid_runs/regress/c3b/.)
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))

import hybrid

PARENT_IDX = 982


def main():
    wd16 = os.path.join(HERE, "hybrid_runs", "reg16")
    inst = json.load(open(os.path.join(
        wd16, "instances", f"inst_{PARENT_IDX:05d}.json")))
    with open(os.path.join(wd16, "frontier.g6")) as f:
        line = [ln for ln in f if ln.strip()][PARENT_IDX]
    real_solve = hybrid.solve_instance
    state = {"forced": False}

    def forcing_solve(inst_, workdir, **kw):
        if inst_["instance_id"] == inst["instance_id"] \
                and not state["forced"]:
            state["forced"] = True
            return {"instance_id": inst_["instance_id"],
                    "verdict": "TIMEOUT", "rounds": 0, "clauses": 0,
                    "wall_s": 0.01, "solver_versions": "forced-for-test"}
        return real_solve(inst_, workdir, **kw)

    hybrid.solve_instance = forcing_solve
    try:
        res = hybrid.solve_with_reflow(
            inst, line, os.path.join(HERE, "hybrid_runs", "regress", "c3b2"),
            16, cap_s=600, round_budget_s=300)
    finally:
        hybrid.solve_instance = real_solve
    out = {"parent": inst["instance_id"], "verdict": res["verdict"],
           "child_verdicts": res.get("child_verdicts"),
           "n_children": len(res.get("child_verdicts") or []),
           "method": res.get("method"), "wall_s": res["wall_s"],
           "pass": res["verdict"] == "UNSAT"
           and bool(res.get("child_verdicts"))
           and all(v == "UNSAT" for v in res["child_verdicts"])}
    print(json.dumps(out, indent=1), flush=True)
    with open(os.path.join(HERE, "hybrid_runs", "regress",
                           "c3b_result.json"), "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
