#!/usr/bin/env python3
"""bench_hybrid.py -- M4c-2 benefit measurement at n = 18 / 20.

Paired sampling: for an evenly strided sample of frontier nodes, run
BOTH sides on the same node -- pure generator expansion of the subtree
(gen --frontier-in, mask 15) and the hybrid SAT decision of the exported
instance -- and record nodes/wall on each side.  Full-order figures are
extrapolated from the sample means x frontier count, and the pure side
is anchored to the known full-tree totals (进展-07 A/B: mask 15 nodes
49,997 @18 and 351,815 @20, leaves 0).

With --full, after sampling, every remaining instance of the order is
solved as well, closing the order on the hybrid side (totals.json).
"""
import argparse
import json
import os
import statistics
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.dirname(HERE))

import hybrid
from regress_hybrid import pure_expand

CONFIG = [(18, 12, 49997), (20, 13, 351815)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--sample", type=int, default=32)
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--cap", type=float, default=900.0)
    args = ap.parse_args()
    out = {}
    for (n, split, pure_nodes_total) in CONFIG:
        tag = f"bench{n}"
        wd = os.path.join(HERE, "hybrid_runs", tag)
        if not os.path.exists(os.path.join(wd, "frontier.json")):
            wd, meta = hybrid.export_instances(tag, n, split, 15)
        else:
            meta = json.load(open(os.path.join(wd, "frontier.json")))
        count = meta["frontier_nodes"]
        with open(os.path.join(wd, "frontier.g6")) as f:
            lines = [ln for ln in f if ln.strip()]
        stride = max(1, count // args.sample)
        sample_idx = list(range(0, count, stride))[:args.sample]
        rows = []
        for idx in sample_idx:
            pure = pure_expand(lines[idx], n)
            inst = json.load(open(os.path.join(
                wd, "instances", f"inst_{idx:05d}.json")))
            res = hybrid.solve_instance(
                inst, os.path.join(wd, "work", f"inst_{idx:05d}"),
                cap_s=args.cap, round_budget_s=300)
            rows.append({"idx": idx, "pure_nodes": pure["nodes"],
                         "pure_wall_s": pure["wall_s"],
                         "pure_leaves": pure["leaves"],
                         "verdict": res["verdict"], "rounds": res["rounds"],
                         "added": res.get("added_clauses", 0),
                         "clauses": res["clauses"], "wall_s": res["wall_s"]})
            print(f"n={n} f{idx}: pure {pure['nodes']} nodes/"
                  f"{pure['wall_s']}s | hybrid {res['verdict']} "
                  f"{res['rounds']} rounds/{res['wall_s']}s", flush=True)
        pw = [r["pure_wall_s"] for r in rows]
        hw = [r["wall_s"] for r in rows]
        pn = [r["pure_nodes"] for r in rows]
        entry = {
            "n": n, "split": split, "frontier_nodes": count,
            "gen_frontier_wall_s": meta["gen_stats"]["wall_s"],
            "gen_nodes_to_frontier": meta["gen_stats"]["nodes"],
            "sample_size": len(rows),
            "sample_pure_nodes_mean": round(statistics.mean(pn), 1),
            "sample_pure_nodes_median": statistics.median(pn),
            "sample_pure_wall_mean_s": round(statistics.mean(pw), 3),
            "sample_hybrid_wall_mean_s": round(statistics.mean(hw), 3),
            "sample_hybrid_wall_median_s": round(statistics.median(hw), 3),
            "sample_hybrid_wall_max_s": max(hw),
            "sample_hybrid_rounds_mean": round(
                statistics.mean(r["rounds"] for r in rows), 1),
            "sample_timeouts": sum(1 for r in rows
                                   if r["verdict"] == "TIMEOUT"),
            "sample_verdicts": {v: sum(1 for r in rows
                                       if r["verdict"] == v)
                                for v in {r["verdict"] for r in rows}},
            "pure_full_nodes_known": pure_nodes_total,
            "extrap_pure_wall_s": round(statistics.mean(pw) * count, 1),
            "extrap_hybrid_wall_s": round(
                meta["gen_stats"]["wall_s"]
                + statistics.mean(hw) * count, 1),
        }
        out[tag] = entry
        with open(os.path.join(wd, "bench_rows.json"), "w") as f:
            json.dump(rows, f, indent=1)
        print(json.dumps(entry, indent=1), flush=True)
        if args.full:
            totals = hybrid.solve_tag(tag, cap_s=args.cap,
                                      round_budget_s=300, reflow=True)
            entry["full_totals"] = totals
            print(f"n={n} FULL: {json.dumps(totals)}", flush=True)
    with open(os.path.join(HERE, "hybrid_runs", "bench_report.json"),
              "w") as f:
        json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
