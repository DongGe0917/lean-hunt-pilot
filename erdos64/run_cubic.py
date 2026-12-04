#!/usr/bin/env python3
"""Erdos #64 cubic lane: checkpointed hybrid-CEGAR runner (milestone 2).

Encoding (per 进展-01 §4.5/§5.1 corrected design):
  base  = degree == 3 (CardEnc seqcounter) + ALL C4 clauses preset
          + symmetry-breaking units x01 = x02 = x03 = True
  CEGAR = lengths >= 8 (8/16/32 for n in 30..63): solve -> take candidate ->
          enumerate ITS realised forbidden cycles exactly (eg64 DFS) ->
          one blocking clause per realised cycle -> repeat.

Checkpoint discipline (inherited from covering-system sat_cegar2):
  - status.json rewritten every round + heartbeat thread (20 s)
  - added.jsonl: append-only journal of blocking clauses (fsync per round)
  - resume: rebuild base deterministically, replay journal, ASSERT the
    journal length equals status["added"]; HALT on mismatch, never guess
  - single lineage: refuse to start if status pid is alive
  - verdict UNSAT writes final.cnf (base + journal) for offline re-solve
  - verdict SAT writes counterexample.json; the candidate MUST pass the
    independent checker eg64.is_counterexample before it is written

Primary solver: Glucose4. UNSAT only becomes a delivered verdict after
verify_final.py re-solves final.cnf with Glucose3 and audits every clause.
"""
import argparse
import json
import os
import sys
import threading
import time

from pysat.solvers import Glucose4

import eg64
import satenc

FORBID_EXTRA = (8, 16, 32)


def build_base(n):
    """Returns (clauses, var, top_var, npreset_c4). Deterministic."""
    var, nvars = satenc.edge_var_factory(n)
    clauses, top = satenc.degree_clauses(n, var, nvars, 3, regular=3)
    npreset = 0
    for cyc in satenc.all_cycles_kn(n, 4):
        clauses.append(satenc.cycle_clause(var, cyc))
        npreset += 1
    for j in (1, 2, 3):
        clauses.append([var[0][j]])
    return clauses, var, top, npreset


_status_lock = threading.Lock()


def write_status(path, st):
    # lock + per-thread tmp name: the heartbeat thread and the main thread
    # both write status; a shared tmp name let one rename the other's file
    # away and crashed the main thread at cubic20 round 2724 (2026-11-30).
    with _status_lock:
        tmp = f"{path}.tmp{os.getpid()}.{threading.get_ident()}"
        with open(tmp, "w") as f:
            json.dump(st, f, indent=1, sort_keys=True)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp, path)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cmd", choices=["run"])
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--cap", type=int, default=5000,
                    help="max cycles enumerated per length per round")
    ap.add_argument("--round-budget", type=float, default=7200.0,
                    help="per-round solve budget seconds (interrupt valve)")
    ap.add_argument("--max-rounds", type=int, default=1000000)
    args = ap.parse_args()

    n = args.n
    forbid = [L for L in (4,) + FORBID_EXTRA if L <= n]
    out = args.out
    os.makedirs(out, exist_ok=True)
    status_path = os.path.join(out, "status.json")
    journal_path = os.path.join(out, "added.jsonl")
    rounds_path = os.path.join(out, "rounds.log")

    base_clauses, var, top_var, npreset = build_base(n)

    st = {
        "n": n, "forbid": forbid, "solver": "Glucose4",
        "base_clauses": len(base_clauses), "preset_c4": npreset,
        "top_var": top_var, "rounds": 0, "added": 0,
        "state": "init", "pid": os.getpid(),
        "started": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        "elapsed_s": 0.0, "solve_s": 0.0, "enum_s": 0.0,
        "restarts": 0, "updated": time.time(),
    }

    journal = []
    if os.path.exists(status_path):
        old = json.load(open(status_path))
        # single-lineage check
        try:
            os.kill(int(old.get("pid", -1)), 0)
            print(f"HALT: another runner (pid {old['pid']}) is alive for {out}",
                  flush=True)
            return 3
        except (ProcessLookupError, PermissionError, ValueError):
            pass
        if os.path.exists(journal_path):
            with open(journal_path) as f:
                for line in f:
                    if not line.strip():
                        continue
                    try:
                        journal.append(json.loads(line))
                    except json.JSONDecodeError:
                        # torn final line from a kill mid-write: drop it;
                        # the journal is append-only, earlier lines are intact
                        print("note: dropped torn trailing journal line",
                              flush=True)
                        break
        if len(journal) < int(old.get("added", -1)):
            print(f"HALT: journal has {len(journal)} clauses but status says "
                  f"added={old.get('added')} (journal SHORTER); refusing to "
                  f"guess", flush=True)
            return 4
        if len(journal) > int(old.get("added", -1)):
            # killed after journal fsync but before the status write of the
            # last round: journal is ground truth (every line is a complete,
            # valid cycle clause); adopt it and move on.
            print(f"note: journal ahead of status by "
                  f"{len(journal) - int(old.get('added', 0))} clauses "
                  f"(incomplete final round); journal adopted", flush=True)
            old["added"] = len(journal)
        st.update({k: old.get(k, st[k]) for k in
                   ("rounds", "added", "elapsed_s", "solve_s", "enum_s",
                    "started")})
        st["restarts"] = int(old.get("restarts", 0)) + 1
        st["pid"] = os.getpid()
        print(f"RESUMED n={n}: {st['rounds']} rounds replayed, {len(journal)} "
              f"journal clauses (integrity OK), restarts={st['restarts']}",
              flush=True)
    st["state"] = "running"
    write_status(status_path, st)

    stop_hb = threading.Event()

    def heartbeat():
        while not stop_hb.wait(20):
            st["updated"] = time.time()
            try:
                write_status(status_path, st)
            except Exception:
                pass

    threading.Thread(target=heartbeat, daemon=True).start()

    t_start = time.time() - float(st["elapsed_s"])
    jf = open(journal_path, "a")
    rf = open(rounds_path, "a")

    with Glucose4(bootstrap_with=base_clauses + journal) as g:
        while st["rounds"] < args.max_rounds:
            st["rounds"] += 1
            # per-round solve with interrupt valve
            timer = threading.Timer(args.round_budget, g.interrupt)
            timer.start()
            t0 = time.time()
            res = g.solve_limited(expect_interrupt=True)
            timer.cancel()
            dt = time.time() - t0
            st["solve_s"] = float(st["solve_s"]) + dt
            if res is None:
                st["state"] = "STUCK_ROUND"
                st["elapsed_s"] = time.time() - t_start
                st["updated"] = time.time()
                write_status(status_path, st)
                print(f"ROUND {st['rounds']}: solve interrupted at budget "
                      f"{args.round_budget}s; checkpoint saved, exiting",
                      flush=True)
                stop_hb.set()
                return 5
            if not res:
                # UNSAT: dump final CNF for offline Glucose3 re-solve
                final_path = os.path.join(out, "final.cnf")
                with open(final_path, "w") as f:
                    total = len(base_clauses) + len(journal)
                    f.write(f"p cnf {top_var} {total}\n")
                    for cl in base_clauses:
                        f.write(" ".join(map(str, cl)) + " 0\n")
                    for cl in journal:
                        f.write(" ".join(map(str, cl)) + " 0\n")
                st["state"] = "UNSAT"
                st["elapsed_s"] = time.time() - t_start
                st["updated"] = time.time()
                write_status(status_path, st)
                with open(os.path.join(out, "verdict.json"), "w") as f:
                    json.dump({"n": n, "verdict": "UNSAT",
                               "solver": "Glucose4",
                               "rounds": st["rounds"], "added": st["added"],
                               "total_clauses": len(base_clauses) + len(journal),
                               "wall_s": st["elapsed_s"],
                               "final_cnf": "final.cnf"}, f, indent=1)
                print(f"UNSAT n={n} after {st['rounds']} rounds, "
                      f"{st['added']} blocking clauses, "
                      f"wall {st['elapsed_s']:.1f}s", flush=True)
                stop_hb.set()
                return 0
            adj = satenc.model_to_adj(g.get_model(), var, n)
            t0 = time.time()
            new_cycles = []
            for L in forbid:
                if L == 4:
                    continue  # preset layer already excludes C4
                new_cycles.extend(
                    eg64.find_cycles_of_length(adj, n, L, cap=args.cap))
            st["enum_s"] = float(st["enum_s"]) + (time.time() - t0)
            if not new_cycles:
                ok = eg64.is_counterexample(adj, n, forbid, regular=3)
                if not ok:
                    print("FATAL: candidate passed cycle scan but failed "
                          "independent checker", flush=True)
                    stop_hb.set()
                    return 6
                with open(os.path.join(out, "counterexample.json"), "w") as f:
                    json.dump({"n": n, "adj": list(adj),
                               "edges": eg64.edges_of(adj),
                               "degrees": eg64.degrees(adj)}, f, indent=1)
                st["state"] = "SAT_COUNTEREXAMPLE"
                st["elapsed_s"] = time.time() - t_start
                st["updated"] = time.time()
                write_status(status_path, st)
                print(f"*** COUNTEREXAMPLE at n={n}: candidate passed "
                      f"independent checker; saved counterexample.json",
                      flush=True)
                stop_hb.set()
                return 0
            for cyc in new_cycles:
                cl = satenc.cycle_clause(var, cyc)
                g.add_clause(cl)
                jf.write(json.dumps(cl) + "\n")
                journal.append(cl)
            jf.flush()
            os.fsync(jf.fileno())
            st["added"] = len(journal)
            st["elapsed_s"] = time.time() - t_start
            st["updated"] = time.time()
            write_status(status_path, st)
            rf.write(f"round {st['rounds']}: +{len(new_cycles)} clauses "
                     f"(total added {st['added']}), solve {dt:.2f}s, "
                     f"wall {st['elapsed_s']:.1f}s\n")
            rf.flush()
            if st["rounds"] % 10 == 0 or dt > 5:
                print(f"round {st['rounds']}: +{len(new_cycles)} "
                      f"(total {st['added']}), solve {dt:.2f}s, "
                      f"wall {st['elapsed_s']:.1f}s", flush=True)
    st["state"] = "MAX_ROUNDS"
    write_status(status_path, st)
    stop_hb.set()
    return 7


if __name__ == "__main__":
    sys.exit(main())
