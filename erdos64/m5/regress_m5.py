#!/usr/bin/env python3
"""regress_m5.py -- regression for the order-28 launch package (m5/).

Checks:
  R1 frontier MD5: frontier_measure.py at mask 15, (n, split) in
     {(12,8), (14,10), (16,11)} must reproduce the pure-pipeline
     frontier MD5s archived by the M4e hybrid regression
     (m4c/hybrid_runs/reg{12,14,16}/frontier.g6).
  R2 plan_shards smoke test: intervals are contiguous, non-overlapping,
     and cover the whole chunk range; driver scripts carry baked-in
     DRIVE_SKIP/DRIVE_MAX matching the plan.
  R3 verify_leaves28 unit tests: graph6 decode (Petersen, K4, C8, a real
     order-22 leaf), cubic/forbidden-cycle verdict paths.
  R4 verify_leaves28 against the live pruned_26 run dir: calibers agree,
     leaves == 0 (read-only; the driver keeps writing meanwhile).

Writes regress_m5_result.json next to this script; exit 0 iff all PASS.
"""
import hashlib, json, os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
GEN = os.path.join(ROOT, "m4b", "gen")
REF = {(12, 8): "a951bd929e7afb082d04be88be24d141",
       (14, 10): "6a300dd07fbdd4e24d856b145fa5df89",
       (16, 11): "bfadf3db755a7331d2a795ce2313f446"}
results = {}

def check(name, ok, detail=""):
    results[name] = {"pass": bool(ok), "detail": detail}
    print("%s %s %s" % ("PASS" if ok else "FAIL", name, detail))

# R1
for (n, split), ref_md5 in sorted(REF.items()):
    outdir = os.path.join(HERE, "regress", "reg%d" % n)
    r = subprocess.run([sys.executable, os.path.join(HERE, "frontier_measure.py"),
                        GEN, str(n), "15", str(split), outdir],
                       capture_output=True, text=True)
    if r.returncode != 0 and "already measured" not in r.stderr:
        check("R1_frontier_md5_n%d" % n, False, r.stderr.strip()[:200])
        continue
    with open(os.path.join(outdir, "measure.json")) as f:
        md5 = json.load(f)["frontier_md5"]
    check("R1_frontier_md5_n%d" % n, md5 == ref_md5, md5)

# R2
plan_dir = os.path.join(HERE, "regress", "plan16")
r = subprocess.run([sys.executable, os.path.join(HERE, "plan_shards.py"),
                    os.path.join(HERE, "regress", "reg16", "measure.json"), plan_dir],
                   capture_output=True, text=True)
if r.returncode != 0:
    check("R2_plan_shards", False, r.stderr.strip()[:200])
else:
    plan = json.load(open(os.path.join(plan_dir, "shard_plan.json")))
    iv = plan["intervals"]
    cover_ok = (iv[0]["chunk_range"][0] == 0
                and iv[-1]["chunk_range"][1] == plan["total_chunks"]
                and all(iv[k]["chunk_range"][1] == iv[k + 1]["chunk_range"][0]
                        for k in range(len(iv) - 1))
                and all(iv[k]["drive_skip"] == iv[k]["chunk_range"][0]
                        and iv[k]["drive_max"] == iv[k]["chunk_range"][1] - iv[k]["chunk_range"][0]
                        for k in range(len(iv))))
    script_ok = all(("DRIVE_SKIP=%d" % iv[k]["drive_skip"]) in open(
        os.path.join(plan_dir, "drive28_i%d.sh" % k)).read() for k in range(len(iv)))
    check("R2_plan_shards", cover_ok and script_ok,
          "chunks=%d intervals=%d" % (plan["total_chunks"], len(iv)))

# R3
sys.path.insert(0, HERE)
import verify_leaves28 as V
pet = V.decode_g6("IheA@GUAo")   # Petersen graph
check("R3_decode_petersen", len(pet) == 10 and sum(len(a) for a in pet) == 30
      and all(len(a) == 3 for a in pet), "n=10 edges=15 cubic")
check("R3_petersen_no_C4", not V.has_cycle_len(pet, 4), "girth 5")
k4 = V.decode_g6("C~")
check("R3_K4_forbidden", V.check_leaf(k4, 4).startswith("HAS-FORBIDDEN"), V.check_leaf(k4, 4))
def encode_g6(adj):
    n = len(adj)
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if j in adj[i] else 0)
    while len(bits) % 6:
        bits.append(0)
    chars = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        v = 0
        for b in bits[k:k + 6]:
            v = (v << 1) | b
        chars.append(chr(v + 63))
    return "".join(chars)

c8adj = [set() for _ in range(8)]
for v in range(8):
    c8adj[v].add((v + 1) % 8)
    c8adj[v].add((v - 1) % 8)
check("R3_C8_cyclelens", V.has_cycle_len(c8adj, 8) and not V.has_cycle_len(c8adj, 4),
      "C8 adjacency: 8-cycle yes, 4-cycle no")
rt = V.decode_g6(encode_g6(c8adj))
check("R3_g6_roundtrip_C8", all(rt[v] == c8adj[v] for v in range(8)), "encode->decode identity")
check("R3_C8_notcubic", V.check_leaf(c8adj, 8).startswith("NOT-CUBIC"), V.check_leaf(c8adj, 8))
leaf22 = None
for f in sorted(os.listdir(os.path.join(ROOT, "m4b", "runs", "l1_22e"))):
    p = os.path.join(ROOT, "m4b", "runs", "l1_22e", f)
    if f.startswith("leaves_") and os.path.getsize(p) > 0:
        leaf22 = open(p).readline().strip()
        break
if leaf22:
    adj22 = V.decode_g6(leaf22)
    check("R3_real_leaf22_decode", len(adj22) == 22 and all(len(a) == 3 for a in adj22),
          "n=22 cubic")
else:
    check("R3_real_leaf22_decode", False, "no local leaf file found")

# R4 (read-only against the live 26 run; tolerate a chunk JSON being mid-write)
try:
    r = subprocess.run([sys.executable, os.path.join(HERE, "verify_leaves28.py"),
                        os.path.join(ROOT, "m4b", "runs", "pruned_26"), "26"],
                       capture_output=True, text=True)
    check("R4_live_pruned26_audit", r.returncode == 0 and "calibers agree: True" in r.stdout,
          r.stdout.strip().replace("\n", " | ")[:200])
except Exception as e:
    check("R4_live_pruned26_audit", False, str(e)[:200])

allpass = all(v["pass"] for v in results.values())
with open(os.path.join(HERE, "regress_m5_result.json"), "w") as f:
    json.dump({"all_pass": allpass, "results": results}, f, indent=1)
print("ALL PASS" if allpass else "SOME FAILED")
sys.exit(0 if allpass else 1)
