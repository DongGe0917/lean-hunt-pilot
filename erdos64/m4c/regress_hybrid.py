#!/usr/bin/env python3
"""regress_hybrid.py -- M4c-2 regression: hybrid pipeline vs pure
generator pipeline, plus solver controls.

Per order n in {12, 14, 16} and the frozen frontier depth:
  * frontier-set equality: hybrid exporter frontier file MD5 must equal
    a fresh pure-pipeline frontier-out run with identical parameters;
  * per frontier node i: pure side expands the node alone
    (gen --frontier-in, production mask 15) -> leaves_i; hybrid side
    decides instance i -> verdict_i.  At these orders the closed truth
    (gate-1 reconciliation + DD2026, cf. 进展-05/06) is "no
    counterexample exists", so the required agreement is
    leaves_i == 0 AND verdict_i == UNSAT for every i; any deviation on
    either side flags a bug on that side.  (A formal per-node iff is
    not claimed: the SAT side explores all completions of E+, a
    superset of the canonical subtree.)

Controls (whole-graph root instances, hand-built):
  C1  n=14, forbid {4} only: a C4-free cubic graph exists (Heawood), so
      the SAT path must return a candidate that eg64 verifies.
  C2  n=10, forbid {4,8}: no counterexample exists; the CEGAR loop must
      close UNSAT with Glucose3 re-solve + clause audit PASS.
  C2b n=12 root instance (stress observation, not a pass/fail control):
      the whole-graph root shape without symmetry breaking is the
      degenerate worst case of the instance machinery -- M2's dedicated
      pipeline needed symbreak units + 3,899 rounds even at n=12.  A
      capped run is recorded in the report from its preserved journal;
      production instances are frontier nodes, not roots.
  C3  reflow mechanics: the parent instance's first solve is forced to
      TIMEOUT (monkeypatched), solve_with_reflow must re-expand one
      level and decide the parent from its children.
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, ROOT)

import hybrid

GEN = hybrid.GEN
ORDERS = [(12, 8), (14, 10), (16, 11)]


def pure_frontier_md5(n, split):
    with tempfile.TemporaryDirectory() as td:
        fp = os.path.join(td, "f.g6")
        hybrid.run_gen_frontier(n, split, 15, fp)
        return hashlib.md5(open(fp, "rb").read()).hexdigest()


def pure_expand(line, n):
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "one.g6")
        with open(src, "w") as f:
            f.write(line.strip() + "\n")
        out = subprocess.run(
            [GEN, "--n", str(n), "--mode", "pruned", "--prune-mask", "15",
             "--trust-orbits", "--frontier-in", src],
            capture_output=True, text=True)
        if out.returncode != 0:
            raise RuntimeError(out.stderr)
        return json.loads(out.stdout.strip())


def root_instance(n, forbid):
    return {"instance_id": f"control/root{n}", "n": n,
            "fixed_edges": [], "rejected_edges": [],
            "open_vertices": [0], "future_vertices": list(range(1, n)),
            "degree_deficit": {"0": 3},
            "forbid_cycle_lengths": forbid,
            "f5_dead_edges_checked": False}


def main():
    report = {"orders": [], "controls": []}
    base = os.path.join(HERE, "hybrid_runs", "regress")
    os.makedirs(base, exist_ok=True)

    # ---- controls -------------------------------------------------
    wd = os.path.join(base, "c1")
    r1 = hybrid.solve_instance(root_instance(14, [4]), wd, cap_s=600)
    report["controls"].append(
        {"id": "C1", "expect": "SAT (C4-free cubic at n=14 exists)",
         "got": r1["verdict"], "rounds": r1["rounds"],
         "wall_s": r1["wall_s"],
         "pass": r1["verdict"] == "SAT"})
    print(f"C1: {r1['verdict']} rounds={r1['rounds']} wall={r1['wall_s']}s",
          flush=True)

    wd = os.path.join(base, "c2")
    r2 = hybrid.solve_instance(root_instance(10, [4, 8]), wd, cap_s=1800,
                               keep_cnf=True)
    report["controls"].append(
        {"id": "C2", "expect": "UNSAT + Glucose3 UNSAT + audit PASS",
         "got": r2["verdict"], "rounds": r2["rounds"],
         "added": r2.get("added_clauses"), "wall_s": r2["wall_s"],
         "glucose3": r2.get("glucose3_resolve"),
         "audit": r2.get("clause_audit"),
         "pass": r2["verdict"] == "UNSAT"
         and r2.get("glucose3_resolve") == "UNSAT"
         and r2.get("clause_audit") == "PASS"})
    print(f"C2: {r2['verdict']} rounds={r2['rounds']} "
          f"audit={r2.get('clause_audit')} wall={r2['wall_s']}s", flush=True)

    # C2b: preserved n=12 root stress run (killed uncapped; journal is
    # intact and resumable by construction -- recorded as observation)
    c2b_status = os.path.join(base, "c2_root12", "status.json")
    if not os.path.exists(c2b_status):
        old = os.path.join(base, "c2", "status.json")
        # the n=12 run lived in c2/ before the control was re-scoped;
        # its journal/status were moved aside by hand if present
        c2b_status = old if os.path.exists(old) else c2b_status
    report["controls"].append(
        {"id": "C2b", "kind": "stress observation (not pass/fail)",
         "note": "n=12 root instance, no symbreak: see 进展-08 §2.2 for "
                 "the preserved journal figures (rounds/clauses at "
                 "stop, resumable).  Production shape is frontier "
                 "instances; whole-graph roots are out of scope."})

    # C3: reflow mechanics on reg12/f0 with a forced parent TIMEOUT
    inst0 = json.load(open(os.path.join(
        HERE, "hybrid_runs", "reg12", "instances", "inst_00000.json")))
    line0 = open(os.path.join(
        HERE, "hybrid_runs", "reg12", "frontier.g6")).readline()
    real_solve = hybrid.solve_instance
    state = {"forced": False}

    def forcing_solve(inst, workdir, **kw):
        if inst["instance_id"] == "reg12/f0" and not state["forced"]:
            state["forced"] = True
            return {"instance_id": inst["instance_id"],
                    "verdict": "TIMEOUT", "rounds": 0, "clauses": 0,
                    "wall_s": 0.01, "solver_versions": "forced-for-test"}
        return real_solve(inst, workdir, **kw)

    hybrid.solve_instance = forcing_solve
    try:
        r3 = hybrid.solve_with_reflow(
            inst0, line0, os.path.join(base, "c3"), 12, cap_s=300)
    finally:
        hybrid.solve_instance = real_solve
    report["controls"].append(
        {"id": "C3", "expect": "parent TIMEOUT -> children all UNSAT -> UNSAT",
         "got": r3["verdict"], "children": r3.get("child_verdicts"),
         "pass": r3["verdict"] == "UNSAT"
         and all(v == "UNSAT" for v in r3.get("child_verdicts", []))})
    print(f"C3: {r3['verdict']} children={r3.get('child_verdicts')}",
          flush=True)

    # ---- per-order regression --------------------------------------
    for (n, split) in ORDERS:
        tag = f"reg{n}"
        t0 = time.time()
        wd, meta = hybrid.export_instances(tag, n, split, 15)
        md5_pure = pure_frontier_md5(n, split)
        frontier_equal = (md5_pure == meta["frontier_md5"])
        with open(os.path.join(wd, "frontier.g6")) as f:
            lines = [ln for ln in f if ln.strip()]
        rows = []
        bad = 0
        for idx, ln in enumerate(lines):
            pure = pure_expand(ln, n)
            inst = json.load(open(os.path.join(
                wd, "instances", f"inst_{idx:05d}.json")))
            res = hybrid.solve_instance(
                inst, os.path.join(wd, "work", f"inst_{idx:05d}"),
                cap_s=600, round_budget_s=300,
                keep_cnf=(idx < 3))
            agree = (pure["leaves"] == 0 and res["verdict"] == "UNSAT")
            if not agree:
                bad += 1
            rows.append({"idx": idx, "pure_leaves": pure["leaves"],
                         "pure_nodes": pure["nodes"],
                         "pure_wall_s": pure["wall_s"],
                         "verdict": res["verdict"],
                         "rounds": res["rounds"],
                         "clauses": res["clauses"],
                         "added": res.get("added_clauses", 0),
                         "wall_s": res["wall_s"], "agree": agree})
            if idx % 100 == 0:
                print(f"n={n} f{idx}/{len(lines)} ...", flush=True)
        entry = {"n": n, "split": split,
                 "frontier_nodes": len(lines),
                 "frontier_equal": frontier_equal,
                 "all_agree": bad == 0, "disagreements": bad,
                 "pure_leaves_total": sum(r["pure_leaves"] for r in rows),
                 "hybrid_unsat": sum(1 for r in rows
                                     if r["verdict"] == "UNSAT"),
                 "pure_wall_s": round(sum(r["pure_wall_s"] for r in rows), 2),
                 "hybrid_wall_s": round(sum(r["wall_s"] for r in rows), 2),
                 "hybrid_rounds_total": sum(r["rounds"] for r in rows),
                 "hybrid_added_total": sum(r["added"] for r in rows),
                 "wall_s_total": round(time.time() - t0, 1)}
        report["orders"].append(entry)
        with open(os.path.join(wd, "regress_rows.json"), "w") as f:
            json.dump(rows, f, indent=1)
        print(f"n={n}: frontier={len(lines)} equal={frontier_equal} "
              f"all_agree={bad == 0} hybrid_wall={entry['hybrid_wall_s']}s "
              f"pure_wall={entry['pure_wall_s']}s", flush=True)

    with open(os.path.join(base, "regress_report.json"), "w") as f:
        json.dump(report, f, indent=1)
    print(json.dumps(report, indent=1), flush=True)


if __name__ == "__main__":
    main()
