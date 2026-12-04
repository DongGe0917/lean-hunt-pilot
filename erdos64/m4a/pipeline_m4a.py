"""pipeline_m4a.py -- M4a validation pipeline:
geng stream -> structural filters (structfilt) -> checker (eg64 + gcheck).

For each stream reports:
  * total graphs, standalone kill count per filter, sequential survivors
  * checker verdict on survivors (eg64; cubic survivors also via gcheck)
  * checker verdict on the UNFILTERED stream (eg64) -- the two verdicts
    must agree ("no counterexample" at these orders, per literature)
  * stage timings (per-graph costs feed the M4b budget extrapolation)

Writes m4a/results_m4a.json. Exact integer work only.
"""
import json, subprocess, sys, time, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.dirname(__file__))
import eg64
import structfilt as sf

HERE = os.path.dirname(__file__)
STREAMS = os.path.join(HERE, "streams")


def encode_graph6(adj):
    n = len(adj)
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append((adj[i] >> j) & 1)
    while len(bits) % 6:
        bits.append(0)
    out = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k + 6]:
            v = (v << 1) | b
        out.append(chr(v + 63))
    return "".join(out)


def run_stream(name, fname, filters, cubic=False):
    path = os.path.join(STREAMS, fname)
    graphs = list(sf.read_stream(path))
    total = len(graphs)
    rep = {"stream": fname, "total": total, "cubic": cubic}

    # encoder round-trip on the whole stream (validates encode/decode pair)
    rt_ok = all(sf.decode_graph6(encode_graph6(g)) == g for g in graphs)
    rep["graph6_roundtrip_ok"] = rt_ok

    # standalone kills
    rep["standalone_kills"] = {}
    for fname_f, fn in filters:
        rep["standalone_kills"][fname_f] = sum(1 for g in graphs if not fn(g))
    # F3 recorded additionally on the cubic line (Thm 2.5 relaxes it)
    if cubic:
        rep["standalone_kills"]["F3_2edge_conn(reference)"] = \
            sum(1 for g in graphs if not sf.f3_two_edge_conn(g))

    # sequential application in listed order (cheap -> expensive)
    rep["sequential"] = []
    survivors = graphs
    for fname_f, fn in filters:
        t0 = time.perf_counter()
        nxt = [g for g in survivors if fn(g)]
        dt = time.perf_counter() - t0
        rep["sequential"].append({
            "filter": fname_f, "in": len(survivors), "out": len(nxt),
            "killed": len(survivors) - len(nxt), "seconds": round(dt, 3),
            "us_per_graph_in": round(1e6 * dt / max(1, len(survivors)), 1)})
        survivors = nxt
    rep["survivors"] = len(survivors)

    # checker verdicts: filtered survivors vs unfiltered stream (eg64)
    def verdict(gs):
        return sum(1 for g in gs if eg64.is_counterexample(g, len(g)))
    t0 = time.perf_counter()
    rep["ce_in_survivors_eg64"] = verdict(survivors)
    rep["check_survivors_s"] = round(time.perf_counter() - t0, 3)
    t0 = time.perf_counter()
    rep["ce_in_stream_eg64"] = verdict(graphs)
    rep["check_stream_s"] = round(time.perf_counter() - t0, 3)
    rep["verdicts_agree"] = (rep["ce_in_survivors_eg64"] == 0) == \
                            (rep["ce_in_stream_eg64"] == 0)

    # cubic survivors also through gcheck (C checker, M2's code path)
    if cubic:
        surv_g6 = os.path.join(HERE, "survivors_tmp.g6")
        with open(surv_g6, "w") as f:
            for g in survivors:
                f.write(encode_graph6(g) + "\n")
        t0 = time.perf_counter()
        r = subprocess.run([os.path.join(HERE, "gcheck"),
                            os.path.join(HERE, "ce_tmp.g6"), "100000000"],
                           stdin=open(surv_g6), capture_output=True, text=True)
        rep["gcheck_survivors_s"] = round(time.perf_counter() - t0, 3)
        rep["gcheck_exit"] = r.returncode   # 0 = none found, 42 = CE found
        rep["gcheck_tail"] = r.stderr.strip().splitlines()[-1] if r.stderr else ""
        os.remove(surv_g6)
    return rep


def main():
    subprocess.run(["gcc", "-O2", "-o", os.path.join(HERE, "gcheck"),
                    os.path.join(HERE, "..", "gcheck.c")], check=True)
    results = []
    for n in (12, 14, 16):
        results.append(run_stream(f"cubic{n}", f"cubic{n}.g6",
                                  sf.FILTERS_CUBIC, cubic=True))
    for tag in ("gen9s", "gen10s"):
        results.append(run_stream(tag, f"{tag}.g6", sf.FILTERS_GENERAL))
    with open(os.path.join(HERE, "results_m4a.json"), "w") as f:
        json.dump(results, f, indent=1, ensure_ascii=False)
    for r in results:
        print(json.dumps(r, ensure_ascii=False))


if __name__ == "__main__":
    main()
