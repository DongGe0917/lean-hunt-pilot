#!/usr/bin/env python3
"""verify_leaves28.py -- leaf audit protocol for the order-28 full flow.

Two independent calibers, both reported:
  (a) ledger caliber: sum of "leaves" over chunk_*.json in the run dir;
  (b) file caliber:   leaves_*.g6 files that are non-empty, and the total
      number of graph lines in them.
The two must agree (a == number of leaf graphs found by (b)).

Every leaf graph is then verified INDEPENDENTLY of gen.c (pure Python):
  - graph6 decode (implemented here, no external deps);
  - vertex count == N, 3-regular (a complete order-N cubic candidate);
  - NO simple cycle of length 4, 8 or 16 (the 2^k lengths <= 28) --
    a leaf passing all checks is a genuine Erdos-Gyarfas counterexample
    candidate and must be escalated immediately, not filed quietly.

Usage: verify_leaves28.py RUN_DIR [N]     (N defaults to 28)
Exit code 0 = audit consistent; 1 = inconsistency or a verified leaf.
"""
import glob, json, os, sys

def decode_g6(s):
    s = s.strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    data = [ord(c) - 63 for c in s]
    if data[0] < 63:
        n, rest = data[0], data[1:]
    else:
        n = (data[1] << 12) + (data[2] << 6) + data[3]
        rest = data[4:]
    bits = []
    for v in rest:
        bits.extend((v >> k) & 1 for k in (5, 4, 3, 2, 1, 0))
    adj = [set() for _ in range(n)]
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if idx < len(bits) and bits[idx]:
                adj[i].add(j)
                adj[j].add(i)
            idx += 1
    return adj

def has_cycle_len(adj, L):
    """True iff a simple cycle of length exactly L exists (DFS, start-vertex
    canonicalisation keeps this cheap on sparse cubic graphs)."""
    n = len(adj)
    def dfs(start, cur, depth, visited):
        if depth == L:
            return start in adj[cur]
        for w in adj[cur]:
            if w == start or w in visited or w < start:
                continue
            visited.add(w)
            if dfs(start, w, depth + 1, visited):
                return True
            visited.discard(w)
        return False
    for s in range(n):
        if dfs(s, s, 1, {s}):
            return True
    return False

def check_leaf(adj, n):
    if len(adj) != n:
        return "WRONG-ORDER n=%d" % len(adj)
    if any(len(adj[v]) != 3 for v in range(n)):
        return "NOT-CUBIC degrees=%s" % sorted(len(adj[v]) for v in range(n))
    bad = [L for L in (4, 8, 16) if L <= n and has_cycle_len(adj, L)]
    if bad:
        return "HAS-FORBIDDEN-CYCLE %s" % bad
    return "VERIFIED-COUNTEREXAMPLE-CANDIDATE"

def main():
    run_dir = sys.argv[1]
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 28
    leaf_json_sum = 0
    for f in glob.glob(os.path.join(run_dir, "chunk_*.json")):
        with open(f) as fh:
            leaf_json_sum += json.load(fh)["leaves"]
    leaf_graphs = []
    for f in sorted(glob.glob(os.path.join(run_dir, "leaves_*.g6"))):
        if os.path.getsize(f) > 0:
            with open(f) as fh:
                leaf_graphs.extend(ln.strip() for ln in fh if ln.strip())
    print("ledger caliber: leaves sum over chunk JSONs = %d" % leaf_json_sum)
    print("file caliber:   leaf graphs on disk         = %d" % len(leaf_graphs))
    ok = leaf_json_sum == len(leaf_graphs)
    print("calibers agree:", ok)
    verdicts = []
    for g in leaf_graphs:
        v = check_leaf(decode_g6(g), n)
        verdicts.append(v)
        print("leaf %s -> %s" % (g, v))
    if not ok:
        print("AUDIT INCONSISTENT -- do not draw conclusions")
        return 1
    if any(v.startswith("VERIFIED") for v in verdicts):
        print("!! verified counterexample candidate present -- ESCALATE !!")
        return 1
    if verdicts:
        print("leaves present but none verified as counterexamples (see verdicts)")
        return 1
    print("no leaves: audit clean")
    return 0

if __name__ == "__main__":
    sys.exit(main())
