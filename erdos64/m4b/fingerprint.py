import sys, hashlib, json
# order-independent multiset fingerprint of a canonical-form stream:
# (count, sum h, sum h^2) with h = md5(line) as a 128-bit integer.
# IDENTICAL copy of the box-side fingerprint.py (~/eg64run/m4b) so the
# order-22 gate-1 comparison is same-algorithm on both sides.
n = 0; s1 = 0; s2 = 0; M = 1 << 128
for ln in sys.stdin.buffer:
    ln = ln.strip()
    if not ln: continue
    h = int.from_bytes(hashlib.md5(ln).digest(), "little")
    n += 1; s1 = (s1 + h) % M; s2 = (s2 + h * h) % M
print(json.dumps({"count": n, "sum_h": str(s1), "sum_h2": str(s2)}))
