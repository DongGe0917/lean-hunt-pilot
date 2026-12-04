"""structfilt.py -- M4a: DD2026 structural-theorem filters for Erdos #64.

Implements the minimal-counterexample structural properties recorded in
进展-01 §2.3 / 进展-03 §5.2 as executable predicates over bitmask adjacency
(same representation as eg64.py: adj = tuple of n int bitmasks).

Filters (a graph PASSES a filter if it may still be a minimal counterexample
w.r.t. that property; FAIL = provably not a minimal counterexample, safe to
prune ONLY under the increasing-order scan discipline of 进展-03 §5.2 item 5):

  F1 deg3_fraction : #{v : deg(v) = 3} >= floor(2n/3) + 1        (DD2026 §3)
  F2 edge_bound    : |E| <= 2n - 2
  F3 two_edge_conn : bridgeless AND ( biconnected OR exactly one cut vertex
                     whose removal leaves exactly 2 components of equal size )
                     (the "1-clique-sum of two biconnected graphs" case)
  F4 thm25_cubic   : cubic only -- bridgeless OR (exactly one bridge whose
                     removal splits the graph into two equal halves)
                     (DD2026 Thm 2.5 weak form; the "2-degenerate" clause is
                     NOT enforced -- see PENDING NOTES in 进展-04)
  F5 lemma21       : every edge lies on a cycle of length 2^k + 1 (k >= 1,
                     i.e. lengths 3, 5, 9, 17, 33, ... <= n)   (DD2026 Lem 2.1)

PENDING-CONFIRMATION items (flagged, not silently decided; see 进展-04):
  * F5 length set: whether k >= 1 (triangles count) or k >= 2 in DD2026's
    Lemma 2.1 -- parameter kmin, default 1.
  * F4 "2-degenerate" clause of Thm 2.5: not enforced (enforcing an
    unverified clause could over-prune; the enforced form is weaker).
  * F3 "equal sides": implemented as equal component sizes after removing
    the cut vertex; whether DD2026 means |V(G_i)| including the cut vertex
    is immaterial when the two sides are compared (both readings agree on
    equality), but the requirement that each side + cut vertex be
    biconnected is NOT enforced (weaker form).

All arithmetic is exact integer work. No floats.
"""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
import eg64


# ------------------------------------------------------------------ graph6
def decode_graph6(line):
    """graph6 line -> bitmask adjacency tuple (n <= 62). Mirrors gcheck.c."""
    line = line.strip()
    if not line or line.startswith(">"):
        return None
    data = [ord(c) - 63 for c in line]
    if data[0] <= 62:
        n, idx = data[0], 1
    else:
        raise ValueError("extended graph6 header not supported")
    adj = [0] * n
    bits = []
    for val in data[idx:]:
        for k in range(5, -1, -1):
            bits.append((val >> k) & 1)
    p = 0
    for j in range(1, n):
        for i in range(j):
            if bits[p]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            p += 1
    return tuple(adj)


def read_stream(path):
    with open(path) as f:
        for line in f:
            adj = decode_graph6(line)
            if adj is not None:
                yield adj


# ------------------------------------------------------------------ basics
def n_of(adj):
    return len(adj)


def m_of(adj):
    return sum(bin(a).count("1") for a in adj) // 2


def is_cubic(adj):
    return all(bin(a).count("1") == 3 for a in adj)


def components(adj, banned_vertex=-1, banned_edge=None):
    """Connected components of G minus banned_vertex / banned_edge.
    Returns list of vertex-bitmasks."""
    n = len(adj)
    seen = 0
    comps = []
    for s in range(n):
        if s == banned_vertex or (seen >> s) & 1:
            continue
        stack, mask = [s], 0
        while stack:
            w = stack.pop()
            if (mask >> w) & 1 or w == banned_vertex:
                continue
            mask |= 1 << w
            nbrs = adj[w]
            if banned_edge is not None and w in banned_edge:
                other = banned_edge[0] if banned_edge[1] == w else banned_edge[1]
                nbrs &= ~(1 << other)
            nbrs &= ~seen & ~mask
            while nbrs:
                b = nbrs & -nbrs
                stack.append(b.bit_length() - 1)
                nbrs ^= b
        seen |= mask
        comps.append(mask)
    return comps


def bridges(adj):
    """All bridges via brute force (remove edge, count components).
    Exact and implementation-independent -- deliberately NOT Tarjan, so the
    unit tests can cross-check a second, lowlink-based path if needed."""
    n = len(adj)
    base = len(components(adj))
    out = []
    for (u, v) in eg64.edges_of(adj):
        if len(components(adj, banned_edge=(u, v))) > base:
            out.append((u, v))
    return out


def cut_vertices(adj):
    """All cut vertices via brute force (remove vertex, count components)."""
    base = len(components(adj))
    out = []
    for v in range(len(adj)):
        if len(components(adj, banned_vertex=v)) > base:
            out.append(v)
    return out


# ------------------------------------------------------------------ filters
def f1_deg3_fraction(adj):
    n = len(adj)
    cnt = sum(1 for a in adj if bin(a).count("1") == 3)
    return cnt >= (2 * n) // 3 + 1


def f2_edge_bound(adj):
    return m_of(adj) <= 2 * len(adj) - 2


def f3_two_edge_conn(adj):
    if bridges(adj):
        return False
    cuts = cut_vertices(adj)
    if not cuts:
        return True                      # biconnected (and bridgeless)
    if len(cuts) > 1:
        return False
    comps = components(adj, banned_vertex=cuts[0])
    if len(comps) != 2:
        return False
    return bin(comps[0]).count("1") == bin(comps[1]).count("1")


def f4_thm25_cubic(adj):
    """Cubic weak form of Thm 2.5. Returns None for non-cubic graphs
    (filter not applicable). The 2-degeneracy clause is pending
    confirmation and deliberately not enforced."""
    if not is_cubic(adj):
        return None
    br = bridges(adj)
    if not br:
        return True
    if len(br) > 1:
        return False
    comps = components(adj, banned_edge=br[0])
    if len(comps) != 2:
        return False
    return bin(comps[0]).count("1") == bin(comps[1]).count("1")


def _path_exists_len(adj, u, v, length):
    """Simple path of exactly `length` edges from u to v (length >= 2).
    Bounded DFS, early exit."""
    stack = [(u, 1 << u, 0)]
    while stack:
        w, mask, d = stack.pop()
        if d == length:
            if w == v:
                return True
            continue
        if w == v:
            continue
        nbrs = adj[w] & ~mask
        while nbrs:
            b = nbrs & -nbrs
            stack.append((b.bit_length() - 1, mask | b, d + 1))
            nbrs ^= b
    return False


def lemma_lengths(n, kmin=1):
    out, k = [], kmin
    while (1 << k) + 1 <= n:
        out.append((1 << k) + 1)
        k += 1
    return out


def f5_lemma21_failing_edges(adj, kmin=1):
    """Edges lying on NO cycle of length 2^k+1 (k >= kmin). Empty = pass.
    Edge (u,v) is on an L-cycle iff a u-v path of length L-1 exists
    (any such path with L-1 >= 2 together with the edge forms a simple
    L-cycle: the path is simple and does not use the edge itself)."""
    n = len(adj)
    lengths = lemma_lengths(n, kmin)
    failing = []
    for (u, v) in eg64.edges_of(adj):
        ok = False
        for L in lengths:
            if _path_exists_len(adj, u, v, L - 1):
                ok = True
                break
        if not ok:
            failing.append((u, v))
    return failing


def f5_lemma21(adj, kmin=1):
    return not f5_lemma21_failing_edges(adj, kmin)


FILTERS_GENERAL = [
    ("F1_deg3_fraction", lambda adj: f1_deg3_fraction(adj)),
    ("F2_edge_bound",    lambda adj: f2_edge_bound(adj)),
    ("F3_2edge_conn",    lambda adj: f3_two_edge_conn(adj)),
    ("F5_lemma21",       lambda adj: f5_lemma21(adj)),
]

FILTERS_CUBIC = [
    ("F1_deg3_fraction", lambda adj: f1_deg3_fraction(adj)),
    ("F2_edge_bound",    lambda adj: f2_edge_bound(adj)),
    ("F4_thm25_cubic",   lambda adj: f4_thm25_cubic(adj) is True),
    ("F5_lemma21",       lambda adj: f5_lemma21(adj)),
]
