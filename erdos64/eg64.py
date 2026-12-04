"""Erdos #64 (Erdos-Gyarfas) finite-layer counterexample search: brute-force side.

Graph representation: adj = tuple of n int bitmasks, adj[v] = bitmask of neighbours.
All cycle logic is exact integer/bitset work. No floats anywhere.

Three INDEPENDENT cycle-length implementations live here and in regress.py
cross-validate them against each other:
  A) has_cycle_of_length / cycle_lengths_dfs  -- DFS path enumeration (s = min vertex)
  B) cycle_lengths_dp                          -- Held-Karp subset DP
  C) cycle_lengths_perm (in regress.py)        -- raw permutation enumeration
"""
from itertools import combinations

POW2 = lambda n: [1 << k for k in range(2, 30) if (1 << k) <= n]  # 4, 8, 16, ... <= n


def adj_from_edges(n, edges):
    adj = [0] * n
    for (u, v) in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


def edges_of(adj):
    n = len(adj)
    return [(u, v) for u in range(n) for v in range(u + 1, n) if (adj[u] >> v) & 1]


def degrees(adj):
    return [bin(a).count("1") for a in adj]


# ---------------------------------------------------------------- A: DFS check
def has_cycle_of_length(adj, n, L):
    """True iff adj contains a simple cycle of length exactly L (L >= 3).
    DFS over paths whose smallest vertex is the start s (canonicalisation)."""
    if L == 4:
        # C4 <=> some pair of vertices shares >= 2 common neighbours (bitmask test)
        for u in range(n):
            au = adj[u]
            for v in range(u + 1, n):
                if bin(au & adj[v]).count("1") >= 2:
                    return True
        return False
    for s in range(n):
        # iterative DFS: path vertices all > s except s itself
        stack = [(s, 1 << s, 1)]  # (current vertex, visited mask, path vertex count)
        while stack:
            w, mask, d = stack.pop()
            if d == L:
                if (adj[w] >> s) & 1:
                    return True
                continue
            nbrs = adj[w] & ~mask
            # only vertices > s may be added (s stays the unique minimum)
            nbrs &= ~((1 << (s + 1)) - 1)
            while nbrs:
                b = nbrs & -nbrs
                stack.append((b.bit_length() - 1, mask | b, d + 1))
                nbrs ^= b
    return False


def cycle_lengths_dfs(adj, n):
    return {L for L in range(3, n + 1) if has_cycle_of_length(adj, n, L)}


def find_cycles_of_length(adj, n, L, cap=20000):
    """Enumerate simple cycles of length L as vertex tuples (s = min vertex,
    direction fixed by path[1] < path[-1], so each undirected cycle once).
    Stops after `cap` cycles. Used by the CEGAR loop."""
    out = []
    for s in range(n):
        stack = [((s,), 1 << s)]
        while stack:
            path, mask = stack.pop()
            w = path[-1]
            if len(path) == L:
                if (adj[w] >> s) & 1 and path[1] < path[-1]:
                    out.append(path)
                    if len(out) >= cap:
                        return out
                continue
            nbrs = adj[w] & ~mask & ~((1 << (s + 1)) - 1)
            while nbrs:
                b = nbrs & -nbrs
                stack.append((path + (b.bit_length() - 1,), mask | b))
                nbrs ^= b
    return out


# ---------------------------------------------------------------- B: subset DP
def cycle_lengths_dp(adj, n):
    """Held-Karp style: for each start s, dp[mask] = bitmask of endpoints of
    paths from s visiting exactly `mask` (all other vertices > s)."""
    lengths = set()
    for s in range(n):
        higher = [v for v in range(s + 1, n)]
        dp = {1 << s: 1 << s}
        # iterate masks by increasing popcount
        masks = sorted(dp.keys(), key=lambda m: bin(m).count("1"))
        seen = set(dp.keys())
        frontier = list(dp.keys())
        while frontier:
            new_frontier = []
            for mask in frontier:
                ends = dp[mask]
                d = bin(mask).count("1")
                e = ends
                while e:
                    b = e & -e
                    v = b.bit_length() - 1
                    e ^= b
                    if d >= 3 and (adj[v] >> s) & 1:
                        lengths.add(d)
                    if d < n:
                        nbrs = adj[v] & ~mask & ~((1 << (s + 1)) - 1)
                        while nbrs:
                            bb = nbrs & -nbrs
                            nm = mask | bb
                            if nm not in dp:
                                dp[nm] = 0
                                new_frontier.append(nm)
                            dp[nm] |= bb
                            nbrs ^= bb
            frontier = new_frontier
    return lengths


# ------------------------------------------------------------------- checker
def is_counterexample(adj, n, forbid=None, min_deg=3, regular=None):
    """Counterexample = min degree condition holds AND no cycle of any
    forbidden length. forbid defaults to {2^k : 4 <= 2^k <= n}."""
    if forbid is None:
        forbid = POW2(n)
    degs = degrees(adj)
    if regular is not None:
        if any(d != regular for d in degs):
            return False
    elif any(d < min_deg for d in degs):
        return False
    return all(not has_cycle_of_length(adj, n, L) for L in forbid)


# ------------------------------------------------------- backtracking search
def _has_path(adj, u, v, length, n):
    """Simple path of exactly `length` edges from u to v in current partial graph."""
    if length == 0:
        return u == v
    stack = [(u, 1 << u, 0)]
    while stack:
        w, mask, d = stack.pop()
        if d == length:
            if w == v:
                return True
            continue
        nbrs = adj[w] & ~mask
        while nbrs:
            b = nbrs & -nbrs
            stack.append((b.bit_length() - 1, mask | b, d + 1))
            nbrs ^= b
    return False


def search_bruteforce(n, forbid=None, min_deg=3, regular=None, node_cap=200_000_000):
    """Exhaustive backtracking over edges in lex order with pruning:
       - degree feasibility (each vertex must still be able to reach its target)
       - incremental forbidden-cycle check when an edge is added
         (a new cycle of length L through edge (u,v) <=> u-v path of length L-1).
    Returns (adj or None, nodes visited)."""
    if forbid is None:
        forbid = POW2(n)
    E = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(E)
    # remaining incident-edge counts: rem[e_idx][v]
    adj = [0] * n
    deg = [0] * n
    nodes = [0]

    # suffix counts of incident edges per vertex, for feasibility pruning
    suffix = [[0] * n for _ in range(m + 1)]
    for idx in range(m - 1, -1, -1):
        row = suffix[idx + 1][:]
        u, v = E[idx]
        row[u] += 1
        row[v] += 1
        suffix[idx] = row

    target_lo = regular if regular is not None else min_deg
    target_hi = regular if regular is not None else n - 1

    def dfs(idx):
        nodes[0] += 1
        if nodes[0] > node_cap:
            raise TimeoutError("node cap exceeded")
        if idx == m:
            if regular is not None:
                return all(deg[v] == regular for v in range(n))
            return all(deg[v] >= min_deg for v in range(n))
        # feasibility: deg[v] + remaining >= lo and deg[v] <= hi
        rem = suffix[idx]
        for v in range(n):
            if deg[v] > target_hi or deg[v] + rem[v] < target_lo:
                return False
        u, v = E[idx]
        # branch 1: include edge (u,v), if it creates no forbidden cycle
        creates = False
        for L in forbid:
            if _has_path(adj, u, v, L - 1, n):
                creates = True
                break
        if not creates and deg[u] < target_hi and deg[v] < target_hi:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            deg[u] += 1
            deg[v] += 1
            if dfs(idx + 1):
                return True
            adj[u] &= ~(1 << v)
            adj[v] &= ~(1 << u)
            deg[u] -= 1
            deg[v] -= 1
        # branch 2: exclude edge
        return dfs(idx + 1)

    # NOTE: on node-cap overflow dfs raises TimeoutError and it PROPAGATES.
    # It must never be silently converted to "no counterexample": a capped
    # search has produced no verdict at all.
    found = dfs(0)
    return (tuple(adj) if found else None), nodes[0]


def count_counterexamples_exhaustive(n, forbid=None, min_deg=3):
    """Pure brute force: iterate ALL 2^(n choose 2) edge subsets, full check.
    Reference implementation for tiny n only."""
    if forbid is None:
        forbid = POW2(n)
    E = [(i, j) for i in range(n) for j in range(i + 1, n)]
    cnt = 0
    for bits in range(1 << len(E)):
        edges = [E[i] for i in range(len(E)) if (bits >> i) & 1]
        adj = adj_from_edges(n, edges)
        if is_counterexample(adj, n, forbid, min_deg=min_deg):
            cnt += 1
    return cnt
