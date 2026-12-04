"""test_structfilt.py -- M4a unit tests for structfilt.py.

Every filter gets positive and negative fixtures whose properties are
independently known (hand constructions verified against eg64's cycle
machinery). F5's per-edge verdicts and the bridge/cut-vertex routines are
additionally cross-checked against independent brute-force implementations
written separately below (different code path from structfilt's).
"""
import random, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.dirname(__file__))
import eg64
import structfilt as sf

FAILS = []

def check(name, cond):
    print(("PASS " if cond else "FAIL ") + name)
    if not cond:
        FAILS.append(name)

# ------------------------------------------------------------- fixtures
def petersen():
    edges = ([(i, (i + 1) % 5) for i in range(5)]
             + [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
             + [(i, i + 5) for i in range(5)])
    return eg64.adj_from_edges(10, edges)

def heawood():
    edges = ([(i, (i + 1) % 14) for i in range(14)]
             + [(i, (i + 5) % 14) for i in range(0, 14, 2)])
    return eg64.adj_from_edges(14, edges)

def cube():
    edges = set()
    for i in range(8):
        for b in (1, 2, 4):
            j = i ^ b
            if i < j:
                edges.add((i, j))
    return eg64.adj_from_edges(8, sorted(edges))

def complete(n, verts=None):
    vs = verts or list(range(n))
    return [(i, j) for k, i in enumerate(vs) for j in vs[k + 1:]]

def glued(n1_edges, n2_edges, shared=0):
    return eg64.adj_from_edges(100, [])  # placeholder, replaced below

def k4k4_glued():
    e = complete(4, [0, 1, 2, 3]) + complete(4, [0, 4, 5, 6])
    return eg64.adj_from_edges(7, e)

def k4k5_glued():
    e = complete(4, [0, 1, 2, 3]) + complete(5, [0, 4, 5, 6, 7])
    return eg64.adj_from_edges(8, e)

def k4_bridge_k4():
    e = complete(4, [0, 1, 2, 3]) + complete(4, [4, 5, 6, 7]) + [(0, 4)]
    return eg64.adj_from_edges(8, e)

def cubic_bridge_5_5():
    half = [(i, j) for i in range(5) for j in range(i + 1, 5)
            if (i, j) not in {(0, 1), (0, 2), (3, 4)}]
    e = half + [(i + 5, j + 5) for (i, j) in half] + [(0, 5)]
    return eg64.adj_from_edges(10, e)

def chorded_cube():
    e = eg64.edges_of(cube()) + [(0, 3), (5, 6)]
    return eg64.adj_from_edges(8, e)

# ------------------------------------------------- independent brute force
def bf_components(adj, drop_v=-1, drop_e=None):
    """Plain BFS component count, written independently of structfilt."""
    n = len(adj)
    seen = [False] * n
    cnt = 0
    for s in range(n):
        if s == drop_v or seen[s]:
            continue
        cnt += 1
        stack = [s]
        seen[s] = True
        while stack:
            w = stack.pop()
            for v in range(n):
                if not (adj[w] >> v) & 1 or v == drop_v or seen[v]:
                    continue
                if drop_e is not None and {w, v} == set(drop_e):
                    continue
                seen[v] = True
                stack.append(v)
    return cnt

def bf_bridges(adj):
    base = bf_components(adj)
    return [(u, v) for (u, v) in eg64.edges_of(adj)
            if bf_components(adj, drop_e=(u, v)) > base]

def bf_cuts(adj):
    base = bf_components(adj)
    return [v for v in range(len(adj)) if bf_components(adj, drop_v=v) > base]

def bf_f5_failing(adj, kmin=1):
    """Edges covered by NO enumerated (2^k+1)-cycle, using eg64's cycle
    enumerator (a different code path from structfilt's path search)."""
    n = len(adj)
    covered = set()
    for L in sf.lemma_lengths(n, kmin):
        for cyc in eg64.find_cycles_of_length(adj, n, L, cap=100000):
            for i in range(L):
                e = tuple(sorted((cyc[i], cyc[(i + 1) % L])))
                covered.add(e)
    return [e for e in eg64.edges_of(adj) if e not in covered]

# ------------------------------------------------------------- fixture tests
P = petersen()
check("Petersen cubic + spectrum {5,6,8,9}",
      sf.is_cubic(P) and eg64.cycle_lengths_dfs(P, 10) == {5, 6, 8, 9})
check("Petersen passes ALL filters (must-not-kill witness)",
      sf.f1_deg3_fraction(P) and sf.f2_edge_bound(P) and sf.f3_two_edge_conn(P)
      and sf.f4_thm25_cubic(P) is True and sf.f5_lemma21(P))

H = heawood()
check("Heawood cubic + spectrum {6,8,10,12,14}",
      sf.is_cubic(H) and eg64.cycle_lengths_dfs(H, 14) == {6, 8, 10, 12, 14})
check("Heawood passes F1/F2/F3/F4, fails F5 (bipartite => no odd cycle)",
      sf.f1_deg3_fraction(H) and sf.f2_edge_bound(H) and sf.f3_two_edge_conn(H)
      and sf.f4_thm25_cubic(H) is True and not sf.f5_lemma21(H))

Q = cube()
check("Q3 fails F5 only",
      sf.f1_deg3_fraction(Q) and sf.f2_edge_bound(Q) and sf.f3_two_edge_conn(Q)
      and sf.f4_thm25_cubic(Q) is True and not sf.f5_lemma21(Q))

K5 = eg64.adj_from_edges(5, complete(5))
check("K5 fails F1 and F2", not sf.f1_deg3_fraction(K5) and not sf.f2_edge_bound(K5))

CC = chorded_cube()
check("chorded cube fails F1 only (F2 at boundary 14<=14)",
      not sf.f1_deg3_fraction(CC) and sf.f2_edge_bound(CC)
      and sf.f3_two_edge_conn(CC) and sf.f5_lemma21(CC))

G = k4k4_glued()
check("K4+K4 glued: F3 passes via 1-sum clause (1 cut vertex, sides 3=3)",
      sf.cut_vertices(G) == [0] and sf.f3_two_edge_conn(G))

G2 = k4k5_glued()
check("K4+K5 glued: F3 fails on unequal sides despite bridgeless",
      sf.bridges(G2) == [] and sf.cut_vertices(G2) == [0]
      and not sf.f3_two_edge_conn(G2))

G3 = k4_bridge_k4()
check("K4--K4: F3 fails (bridge present)", not sf.f3_two_edge_conn(G3))

CB = cubic_bridge_5_5()
check("cubic 5+5 bridge: F4 passes (Thm 2.5 second disjunct), F3 fails",
      sf.is_cubic(CB) and sf.bridges(CB) == [(0, 5)]
      and sf.f4_thm25_cubic(CB) is True and not sf.f3_two_edge_conn(CB))
check("cubic 5+5 bridge: bridge edge lies on no cycle => F5 fails",
      not sf.f5_lemma21(CB) and (0, 5) in sf.f5_lemma21_failing_edges(CB))

check("F4 returns None on non-cubic", sf.f4_thm25_cubic(K5) is None)

K4 = eg64.adj_from_edges(4, complete(4))
check("K4 passes F5 with kmin=1 (triangles = 2^1+1); fails with kmin=2",
      sf.f5_lemma21(K4, kmin=1) and not sf.f5_lemma21(K4, kmin=2))

# ------------------------------------------------- cross-checks (random)
rng = random.Random(64064)
bad = 0
for trial in range(300):
    n = rng.randint(5, 10)
    p = rng.choice([0.25, 0.4, 0.6])
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)
             if rng.random() < p]
    adj = eg64.adj_from_edges(n, edges)
    if sf.bridges(adj) != bf_bridges(adj) or sf.cut_vertices(adj) != bf_cuts(adj):
        bad += 1
    if sf.f5_lemma21_failing_edges(adj) != bf_f5_failing(adj):
        bad += 1
check("bridges/cuts/F5 agree with independent brute force on 300 random graphs",
      bad == 0)

print("\n%d failures" % len(FAILS))
sys.exit(1 if FAILS else 0)
