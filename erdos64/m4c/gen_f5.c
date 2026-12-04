/* gen.c -- M4b: canonical construction path (CCP) generator for connected
 * cubic graphs with three-layer generation-time pruning, plus a canonical
 * graph6 rewriter mode.  Erdos #64 line; see 进展-04 §4 for the design.
 *
 * Generator core (always on, NOT part of the pruning layers):
 *   - vertex-by-vertex expansion; the parent is always connected; the new
 *     vertex x gets a nonempty neighbour set S (|S| <= 3, S a subset of
 *     the open vertices of the parent).  Candidate sets are pre-filtered
 *     by the orbits of subsets under the automorphism generators found
 *     by the parent's canonical search, then deduplicated EXACTLY by the
 *     canonical form of the pair (child, x): two candidates give the
 *     same tree child iff those canonical forms agree.
 *   - acceptance: let A(C) = {v : C - v is connected} (nonempty for every
 *     connected C with |C| >= 2).  Colour C by A-membership (A last),
 *     take a canonical labelling, let d be its last vertex.  Accept iff
 *     x lies in the Aut(C)-orbit of d.  The orbit test first uses the
 *     generators collected by the canonical search (a subgroup: equality
 *     there is decisive for "yes"); on "no" it falls back to the exact
 *     distinguished-vertex test (canon(C, d coloured) == canon(C, x
 *     coloured)), so acceptance is exact regardless of generator
 *     completeness.
 *   Every connected graph with max degree <= 3 then occurs exactly once
 *   in the tree (its canonical path), so the full-mode leaf multiset at
 *   order n is exactly the geng -c -d3 -D3 stream (gate 1 checks this).
 *
 * Pruning layers (pruned mode only; sound partial forms of the M4a
 * structural filters, cf. 进展-04 §4.2; F4/F5 forms are used under the
 * increasing-order minimal-counterexample scan discipline):
 *   L1 degree feasibility: for every vertex, 3 - deg(v) <= r (r = number
 *      of vertices still to add); total deficit D <= 3r.
 *   L2 bridge feasibility (F4 partial form): a bridge of the partial
 *      graph with one side containing no open vertex is a bridge of
 *      EVERY completion, and that closed side keeps its current size in
 *      every completion.  >= 2 such final bridges prune; exactly 1
 *      prunes unless the closed side has exactly n/2 vertices.
 *   L3 forbidden-cycle closure: adding x creates a cycle of length L
 *      through x iff two neighbours of x are joined by a simple path
 *      of length exactly L-2 in the parent (exact bounded search, NOT
 *      the shortest distance).  A forbidden cycle (L in {4,8,16,32},
 *      L <= n) in any partial graph persists to every completion, so
 *      the child dies.
 *      (Stronger than the 进展-04 wording, which restricted to cycles
 *      inside closed vertices; cycle presence is monotone under
 *      supergraphs, so the stronger form is sound.)
 *   F5 partial form (Lemma 2.1): an edge (u,v) with u,v closed is dead
 *      for length 2^k+1 if the ball of radius 2^k-1 around u in the
 *      partial graph is entirely closed and no u-v path of length 2^k
 *      exists in the partial graph; dead for every k (2^k+1 <= n)
 *      prunes the child.  Checked for edges incident to vertices that
 *      have just closed.  (Documented as the weak/late layer.)
 *
 * Modes:
 *   gen --n N --mode full|pruned [--prune-mask HEX] [--emit FILE]
 *       [--split D (--only-split IDX | --shard K MOD)]
 *       [--frontier-out F] [--frontier-in F] [--quiet]
 *   gen --canon6        (graph6 stdin -> canonical graph6 stdout)
 *   gen --selftest      (canonical-form property tests)
 *
 * Exact integer/bitset work only.  n <= 62; subset tables are sized
 * for n <= 30 (max subsets of open vertices at depth 29 is 4089).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXN 62
#define GENCAP 1024
#define SUBCAP 8192

static double now_s(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec / 1e9;
}

/* ============================================================ canon ====
 * Canonical form via equitable refinement + individualisation search.
 * The canonical form is the lexicographically maximum leaf encoding
 * (adjacency rows in canonical order); the search is exhaustive (no
 * sibling pruning), so it is labelling-invariant by construction.
 * Automorphisms are collected as leaf-to-best labelling maps; they
 * generate a subgroup of Aut(G) (used only where a subgroup suffices,
 * or as a pre-filter with an exact fallback).  Vertex colours (the
 * initial partition) are respected: cells never mix colours and colour
 * classes keep their order.
 */
static int cn;
static const uint64_t *cadj;
static uint64_t best_enc[MAXN];
static int best_lab[MAXN];
static int have_best;
static uint8_t gens[GENCAP][MAXN];
static int ngens, gens_overflow;

static int enc_cmp(const uint64_t *a, const uint64_t *b) {
    for (int i = 0; i < cn; i++)
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}

/* Worklist equitable refinement.  Every cell, on arising (initially or
 * by a split), is enqueued and later used as a splitter; when the queue
 * drains the partition is equitable (any final cell C was, at the moment
 * a final cell W was used as a splitter, contained in a then-cell whose
 * members all had equal counts into W, or was split by W into
 * count-homogeneous pieces).  The final ordered partition is the
 * coarsest equitable refinement of the initial partition, with cells
 * ordered by ancestry and split counts: a labelling-invariant function
 * of the input partition. */
static void refine(int *lab, int *ptn) {
    int queue[MAXN * MAXN + MAXN], qh = 0, qt = 0;
    int starts[MAXN], ends[MAXN];
    int nc = 0;
    for (int i = 0; i < cn; ) {
        int j = i; while (ptn[j] != 0) j++;
        starts[nc] = i; ends[nc] = j; nc++; i = j + 1;
    }
    for (int c = 0; c < nc; c++) queue[qt++] = starts[c];
    while (qh < qt) {
        int ws = queue[qh++];
        /* current range of the cell starting at ws */
        int we = ws; while (ptn[we] != 0) we++;
        uint64_t W = 0;
        for (int i = ws; i <= we; i++) W |= 1ULL << lab[i];
        /* split every cell by counts into W */
        nc = 0;
        for (int i = 0; i < cn; ) {
            int j = i; while (ptn[j] != 0) j++;
            starts[nc] = i; ends[nc] = j; nc++; i = j + 1;
        }
        for (int d = 0; d < nc; d++) {
            int s = starts[d], e = ends[d];
            if (s == e) continue;
            int cnt[MAXN], distinct = 0, first = -1;
            for (int i = s; i <= e; i++) {
                cnt[i] = __builtin_popcountll(cadj[lab[i]] & W);
                if (first < 0) first = cnt[i];
                else if (cnt[i] != first) distinct = 1;
            }
            if (!distinct) continue;
            for (int i = s + 1; i <= e; i++) {
                int v = lab[i], cv = cnt[i], j = i - 1;
                while (j >= s && cnt[j] > cv) {
                    lab[j + 1] = lab[j]; cnt[j + 1] = cnt[j]; j--;
                }
                lab[j + 1] = v; cnt[j + 1] = cv;
            }
            for (int i = s; i <= e; i++)
                ptn[i] = (i == e || cnt[i + 1] != cnt[i]) ? 0 : 1;
            /* enqueue every new subcell (total enqueues are O(n^2):
             * each split raises the cell count, and a split of a cell
             * of size s enqueues at most s subcells) */
            for (int i = s; i <= e; ) {
                int j = i; while (ptn[j] != 0) j++;
                queue[qt++] = i;
                i = j + 1;
            }
        }
    }
}

static void canon_search(int *lab, int *ptn) {
    refine(lab, ptn);
    int s = -1, e = -1;
    for (int i = 0; i < cn; ) {
        int j = i; while (ptn[j] != 0) j++;
        if (j > i) { s = i; e = j; break; }
        i = j + 1;
    }
    if (s < 0) {                                            /* discrete leaf */
        uint64_t enc[MAXN];
        for (int i = 0; i < cn; i++) {
            uint64_t row = 0; int v = lab[i];
            for (int j = 0; j < cn; j++)
                if ((cadj[v] >> lab[j]) & 1ULL) row |= 1ULL << j;
            enc[i] = row;
        }
        if (!have_best || enc_cmp(enc, best_enc) > 0) {
            memcpy(best_enc, enc, sizeof(uint64_t) * cn);
            memcpy(best_lab, lab, sizeof(int) * cn);
            have_best = 1;
        } else if (enc_cmp(enc, best_enc) == 0) {
            if (ngens < GENCAP) {
                uint8_t *p = gens[ngens];
                int ident = 1;
                for (int i = 0; i < cn; i++) {
                    p[lab[i]] = (uint8_t)best_lab[i];
                    if (lab[i] != best_lab[i]) ident = 0;
                }
                if (!ident) ngens++;
            } else gens_overflow = 1;
        }
        return;
    }
    for (int t = s; t <= e; t++) {
        int v = lab[t];
        int lab2[MAXN], ptn2[MAXN];
        memcpy(lab2, lab, sizeof(int) * cn);
        memcpy(ptn2, ptn, sizeof(int) * cn);
        memmove(&lab2[s + 1], &lab[s], sizeof(int) * (t - s));
        lab2[s] = v;
        ptn2[s] = 0;
        for (int i = s + 1; i < e; i++) ptn2[i] = 1;
        ptn2[e] = 0;
        canon_search(lab2, ptn2);
    }
}

/* initial partition (lab, ptn) from vertex colours (NULL = one colour) */
static void build_partition(int n, const int *colors, int *lab, int *ptn) {
    int idx[MAXN];
    for (int i = 0; i < n; i++) idx[i] = i;
    for (int i = 1; i < n; i++) {
        int v = idx[i], cv = colors ? colors[v] : 0, j = i - 1;
        while (j >= 0 && (colors ? colors[idx[j]] : 0) > cv) { idx[j + 1] = idx[j]; j--; }
        idx[j + 1] = v;
    }
    for (int i = 0; i < n; i++) {
        lab[i] = idx[i];
        int c0 = colors ? colors[idx[i]] : 0;
        int c1 = (i + 1 < n) ? (colors ? colors[idx[i + 1]] : 0) : c0;
        ptn[i] = (i == n - 1 || c1 != c0) ? 0 : 1;
    }
}

/* canon: canonical encoding into enc_out (n rows).  colors may be NULL.
 * If orbits_out != NULL, orbits under the collected generators are
 * written there (a subgroup's orbits: they refine the true orbits). */
static void canon(int n, const uint64_t *adj, const int *colors,
                  uint64_t *enc_out, int *orbits_out, int *overflow_out) {
    cn = n; cadj = adj;
    have_best = 0; ngens = 0; gens_overflow = 0;
    int lab[MAXN], ptn[MAXN];
    build_partition(n, colors, lab, ptn);
    canon_search(lab, ptn);
    memcpy(enc_out, best_enc, sizeof(uint64_t) * n);
    if (overflow_out) *overflow_out = gens_overflow;
    if (orbits_out) {
        int par[MAXN];
        for (int i = 0; i < n; i++) par[i] = i;
        for (int g = 0; g < ngens; g++)
            for (int v = 0; v < n; v++) {
                int a = v, b = gens[g][v];
                while (par[a] != a) a = par[a];
                while (par[b] != b) b = par[b];
                if (a != b) par[a] = b;
            }
        for (int i = 0; i < n; i++) {
            int a = i; while (par[a] != a) a = par[a];
            orbits_out[i] = a;
        }
    }
}

/* exact orbit test: is x in the Aut(adj)-orbit of d?  (n = current cn
 * is set by the two canon calls; adj must have n vertices.) */
static int in_same_orbit(int n, const uint64_t *adj, int d, int x) {
    if (d == x) return 1;
    int col[MAXN]; uint64_t e1[MAXN], e2[MAXN];
    for (int v = 0; v < n; v++) col[v] = (v == d) ? 1 : 0;
    canon(n, adj, col, e1, NULL, NULL);
    for (int v = 0; v < n; v++) col[v] = (v == x) ? 1 : 0;
    canon(n, adj, col, e2, NULL, NULL);
    return memcmp(e1, e2, sizeof(uint64_t) * n) == 0;
}

/* ============================================================ graph6 == */
static int decode_graph6(const char *line, uint64_t *adj, int *n_out) {
    const unsigned char *p = (const unsigned char *)line;
    if (*p == '>') return -1;
    int n = *p++ - 63;
    if (n < 0 || n > MAXN) return -1;
    for (int i = 0; i < n; i++) adj[i] = 0;
    unsigned int buf = 0; int buflen = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            if (buflen == 0) {
                if (*p == 0 || *p == '\n') return -2;
                buf = *p++ - 63; buflen = 6;
            }
            buflen--;
            if ((buf >> buflen) & 1) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
        }
    *n_out = n;
    return 0;
}

static void encode_graph6(char *out, int n, const uint64_t *adj) {
    char *o = out;
    *o++ = (char)(n + 63);
    unsigned int acc = 0; int nb = 0;
    for (int j = 1; j < n; j++)
        for (int i = 0; i < j; i++) {
            acc = (acc << 1) | (unsigned int)((adj[i] >> j) & 1ULL);
            if (++nb == 6) { *o++ = (char)(acc + 63); acc = 0; nb = 0; }
        }
    if (nb) { acc <<= (6 - nb); *o++ = (char)(acc + 63); }
    *o++ = '\n'; *o = 0;
}

static void canon_graph6_line(char *out, int n, const uint64_t *adj) {
    uint64_t enc[MAXN];
    canon(n, adj, NULL, enc, NULL, NULL);
    encode_graph6(out, n, enc);
}

/* ============================================================ generator */
static int Ntarget, prune_on, prune_mask = 0xF;   /* L1=1 L2=2 L3=4 F5=8 */
static uint64_t gadj[MAXN];
static int gdeg[MAXN];
static int gm;
static long long nodes_visited, leaves_out, children_tested, children_accepted;
static long long pruned_l1, pruned_l2, pruned_l3, pruned_f5;
static long long pruned_f5f, f5f_checks, f5f_dead, f5f_gate_hits, f5f_steps;
static long long f5_budget = 200000;
static long long dups_found, fallback_calls;
static long long pretest_reject, pretest_decisive, full_canon_calls;
static int trust_orbits = 0;
static long long depth_hist[MAXN + 1];
static FILE *emitf;
static int split_depth = -1;
static long long split_counter, only_split = -1;
static long long shard_k = 0, shard_mod = 1;
static int frontier_out_mode = 0;
static FILE *frontierf;
static long long nodes_above_split, nodes_in_shard;

static int is_open(int v) { return gdeg[v] < 3; }

static int bfs_dist(int src, int dst) {
    if (src == dst) return 0;
    int dist[MAXN]; for (int i = 0; i < gm; i++) dist[i] = -1;
    int q[MAXN], qh = 0, qt = 0;
    dist[src] = 0; q[qt++] = src;
    while (qh < qt) {
        int w = q[qh++];
        uint64_t nb = gadj[w];
        while (nb) {
            uint64_t b = nb & (~nb + 1ULL); int v = __builtin_ctzll(nb);
            nb ^= b;
            if (dist[v] < 0) {
                dist[v] = dist[w] + 1;
                if (v == dst) return dist[v];
                q[qt++] = v;
            }
        }
    }
    return -1;
}

/* ---- L1 ---------------------------------------------------------------- */
static int prune_l1(void) {
    int r = Ntarget - gm, D = 0;
    for (int v = 0; v < gm; v++) {
        int d = 3 - gdeg[v];
        if (d > r) return 1;
        D += d;
    }
    return D > 3 * r;
}

/* ---- L2 (Tarjan lowlink) ----------------------------------------------- */
static int tb_disc[MAXN], tb_low[MAXN], tb_time;
static int tb_sz[MAXN], tb_open[MAXN];
static int fb_count, fb_closed_side;

static void tb_dfs(int u, int parent) {
    tb_disc[u] = tb_low[u] = ++tb_time;
    tb_sz[u] = 1; tb_open[u] = is_open(u) ? 1 : 0;
    uint64_t nb = gadj[u];
    while (nb) {
        uint64_t b = nb & (~nb + 1ULL); int v = __builtin_ctzll(nb); nb ^= b;
        if (v == parent) continue;
        if (!tb_disc[v]) {
            tb_dfs(v, u);
            tb_sz[u] += tb_sz[v]; tb_open[u] += tb_open[v];
            if (tb_low[v] < tb_low[u]) tb_low[u] = tb_low[v];
            if (tb_low[v] > tb_disc[u]) {
                int total_open = 0;
                for (int i = 0; i < gm; i++) total_open += is_open(i) ? 1 : 0;
                int side_open = tb_open[v], other_open = total_open - side_open;
                if (side_open == 0 || other_open == 0) {
                    fb_count++;
                    fb_closed_side = (side_open == 0) ? tb_sz[v] : gm - tb_sz[v];
                }
            }
        } else if (tb_disc[v] < tb_low[u]) tb_low[u] = tb_disc[v];
    }
}

static int prune_l2(void) {
    for (int i = 0; i < gm; i++) tb_disc[i] = 0;
    tb_time = 0; fb_count = 0; fb_closed_side = -1;
    tb_dfs(0, -1);
    if (fb_count >= 2) return 1;
    if (fb_count == 1 && fb_closed_side != Ntarget / 2) return 1;
    return 0;
}

/* ---- exact simple-path test on the current graph (gadj, gm) ---------- */
static int path_exists_len_g(int src, int dst, int len) {
    int stack_v[4096], stack_d[4096]; uint64_t stack_m[4096];
    int sp = 0;
    stack_v[sp] = src; stack_d[sp] = 0; stack_m[sp] = 1ULL << src; sp++;
    while (sp) {
        sp--;
        int w = stack_v[sp], d = stack_d[sp];
        uint64_t mask = stack_m[sp];
        if (d == len) { if (w == dst) return 1; continue; }
        if (w == dst) continue;
        uint64_t nb = gadj[w] & ~mask;
        while (nb) {
            uint64_t b = nb & (~nb + 1ULL); int v = __builtin_ctzll(nb); nb ^= b;
            if (sp >= 4096) return 0;              /* safety valve */
            stack_v[sp] = v; stack_d[sp] = d + 1; stack_m[sp] = mask | b; sp++;
        }
    }
    return 0;
}

/* ---- L3 ------------------------------------------------------------------ */
/* Adding x with neighbours S closes a cycle of length L through x iff
 * two neighbours of x are joined by a simple path of length exactly
 * L-2 in the parent.  (An earlier version of this test used the
 * SHORTEST distance, which is unsound: a longer simple path can exist
 * alongside a shorter one.  Caught by the n=16 pruned run emitting 115
 * leaves where the M4a verdict says no counterexample exists.) */
static const int FORBID_L[4] = {4, 8, 16, 32};
static int prune_l3(uint64_t S) {
    int vs[3], k = 0;
    uint64_t t = S;
    while (t) { uint64_t b = t & (~t + 1ULL); vs[k++] = __builtin_ctzll(t); t ^= b; }
    for (int i = 0; i < k; i++)
        for (int j = i + 1; j < k; j++)
            for (int f = 0; f < 4; f++) {
                int L = FORBID_L[f];
                if (L > Ntarget || L - 2 > gm - 1) continue;
                if (path_exists_len_g(vs[i], vs[j], L - 2)) return 1;
            }
    return 0;
}

/* ---- F5 partial ------------------------------------------------------------ */
static int f5_edge_dead(int u, int v) {
    for (int k = 1; (1 << k) + 1 <= Ntarget; k++) {
        int L = (1 << k) + 1, rad = (1 << k) - 1;
        int dist[MAXN]; for (int i = 0; i < gm; i++) dist[i] = -1;
        int q[MAXN], qh = 0, qt = 0, ball_closed = 1;
        dist[u] = 0; q[qt++] = u;
        while (qh < qt) {
            int w = q[qh++];
            if (is_open(w)) { ball_closed = 0; break; }
            if (dist[w] == rad) continue;
            uint64_t nb = gadj[w];
            while (nb) {
                uint64_t b = nb & (~nb + 1ULL); int x = __builtin_ctzll(nb); nb ^= b;
                if (dist[x] < 0) { dist[x] = dist[w] + 1; q[qt++] = x; }
            }
        }
        if (!ball_closed) return 0;
        if (path_exists_len_g(u, v, L - 1)) return 0;
    }
    return 1;
}

static int prune_f5(const int *closed, int nc) {
    for (int i = 0; i < nc; i++) {
        int v = closed[i];
        uint64_t nb = gadj[v];
        while (nb) {
            uint64_t b = nb & (~nb + 1ULL); int u = __builtin_ctzll(nb); nb ^= b;
            if (!is_open(u) && f5_edge_dead(u, v)) return 1;
        }
    }
    return 0;
}

/* ---- F5 full form (M4c-1, design doc m4c/设计-30阶混合路线.md §1) ------- */
/* Optimistic supergraph O-hat over vertices 0..Ntarget-1:
 *   edges = E+ (gadj) plus every potential completion edge.  In this
 *   generator a completion only ever adds edges incident to a NEW vertex
 *   (expand() attaches the fresh vertex x to a subset of open vertices;
 *   existing--existing non-edges are final), so O-hat neighbours are:
 *     w < gm, closed : gadj[w]
 *     w < gm, open   : gadj[w] + all future vertices
 *     w >= gm (future): all open existing vertices + all future vertices
 * Any completion G satisfies G subseteq O-hat, hence a 2^k-path in G is a
 * 2^k-path in O-hat; absence in O-hat proves the edge dead in every
 * completion (Lemma 2.1 pruning, both endpoints closed).  Degree quotas
 * are vacuous here: a simple path needs <=2 edges at any vertex and every
 * vertex has final degree 3 (endpoints use 1 path edge + the edge e).
 * COST GATE: if the bounded DFS exceeds f5_budget expansions (or its
 * stack cap), the check is ABANDONED and the edge is treated as alive --
 * abandoning only loses pruning power, never soundness. */
static uint64_t f5_open_mask, f5_fut_mask;
static long long f5_steps_left;
static int f5_abandoned;
#define F5_STACK 65536
static int f5_path_exists(int src, int dst, int len) {
    static int sv[F5_STACK]; static int sd[F5_STACK]; static uint64_t sm[F5_STACK];
    int sp = 0;
    sv[sp] = src; sd[sp] = 0; sm[sp] = 1ULL << src; sp++;
    while (sp) {
        sp--;
        int w = sv[sp], d = sd[sp]; uint64_t mask = sm[sp];
        if (d == len) { if (w == dst) return 1; continue; }
        if (w == dst) continue;
        if (--f5_steps_left < 0) { f5_abandoned = 1; return 1; }
        f5f_steps++;
        uint64_t base;
        if (w < gm) { base = gadj[w]; if (is_open(w)) base |= f5_fut_mask; }
        else base = f5_open_mask | f5_fut_mask;
        uint64_t nb = base & ~mask;
        while (nb) {
            uint64_t b = nb & (~nb + 1ULL); int v = __builtin_ctzll(nb); nb ^= b;
            if (sp >= F5_STACK) { f5_abandoned = 1; return 1; }
            sv[sp] = v; sd[sp] = d + 1; sm[sp] = mask | b; sp++;
        }
    }
    return 0;
}

static int f5full_edge_dead(int u, int v) {
    f5_open_mask = 0;
    for (int i = 0; i < gm; i++) if (is_open(i)) f5_open_mask |= 1ULL << i;
    f5_fut_mask = (Ntarget >= 64 ? ~0ULL : ((1ULL << Ntarget) - 1ULL))
                ^ (gm >= 64 ? ~0ULL : ((1ULL << gm) - 1ULL));
    for (int k = 1; (1 << k) + 1 <= Ntarget; k++) {
        f5_steps_left = f5_budget; f5_abandoned = 0;
        if (f5_path_exists(u, v, 1 << k)) {
            if (f5_abandoned) f5f_gate_hits++;
            return 0;
        }
    }
    return 1;
}

static int prune_f5full(const int *closed, int nc) {
    for (int i = 0; i < nc; i++) {
        int v = closed[i];
        uint64_t nb = gadj[v];
        while (nb) {
            uint64_t b = nb & (~nb + 1ULL); int u = __builtin_ctzll(nb); nb ^= b;
            if (!is_open(u)) {
                f5f_checks++;
                if (f5full_edge_dead(u, v)) { f5f_dead++; return 1; }
            }
        }
    }
    return 0;
}

/* ---- acceptance ------------------------------------------------------------ */
/* A(C) = {v : C-v connected} = non-articulation vertices of C.
 * One Tarjan disc/low pass replaces the original n BFS traversals
 * (identical output; this component was a major cost at n >= 18). */
static int art_d[MAXN], art_l[MAXN], art_t, art_is[MAXN];
static void art_dfs(int v, int parent) {
    art_d[v] = art_l[v] = art_t++;
    int children = 0;
    uint64_t nb = gadj[v];
    while (nb) {
        uint64_t b = nb & (~nb + 1ULL); int w = __builtin_ctzll(nb); nb ^= b;
        if (w == parent) continue;
        if (art_d[w] >= 0) {
            if (art_d[w] < art_l[v]) art_l[v] = art_d[w];
        } else {
            children++;
            art_dfs(w, v);
            if (art_l[w] < art_l[v]) art_l[v] = art_l[w];
            if (parent >= 0 && art_l[w] >= art_d[v]) art_is[v] = 1;
        }
    }
    if (parent < 0 && children > 1) art_is[v] = 1;
}

static int accepted(int x) {
    int n = gm;
    int inA[MAXN], colors[MAXN];
    for (int v = 0; v < n; v++) { art_d[v] = -1; art_is[v] = 0; }
    art_t = 0;
    art_dfs(0, -1);
    for (int v = 0; v < n; v++) {
        inA[v] = !art_is[v];
        colors[v] = inA[v] ? 1 : 0;
    }
    if (!inA[x]) return 0;         /* cannot happen: C - x = parent, connected */
    /* Cheap decisive pre-test: in the equitable refinement of the
     * A-coloured partition, the canonical deleted vertex d lies in the
     * LAST cell (canonical labellings list cells in order), and orbits
     * are contained in cells.  If x is outside the last cell it cannot
     * be in d's orbit; if the last cell is a singleton {d}, the orbit
     * of d is {d} itself. */
    {
        int lab[MAXN], ptn[MAXN], pos_of[MAXN];
        cn = n; cadj = gadj;
        build_partition(n, colors, lab, ptn);
        refine(lab, ptn);
        for (int i = 0; i < n; i++) pos_of[lab[i]] = i;
        int ls = 0;
        for (int i = 0; i < n - 1; i++) if (ptn[i] == 0) ls = i + 1;
        if (pos_of[x] < ls) { pretest_reject++; return 0; }
        if (ls == n - 1) { pretest_decisive++; return lab[n - 1] == x; }
    }
    full_canon_calls++;
    uint64_t enc[MAXN]; int orbits[MAXN], ovf = 0;
    canon(n, gadj, colors, enc, orbits, &ovf);
    int d = best_lab[n - 1];
    if (!ovf) {
        /* The exhaustive search collects, for every automorphism pi of
         * C, a leaf pair whose map is pi or pi^{-1}: pi maps the final
         * best labelling to another canonical leaf, and the recorded
         * leaf-to-best map for that leaf is exactly pi^{-1}.  Hence the
         * collected generators enumerate Aut(C) (no overflow assumed),
         * and the orbits computed from them are the true orbits. */
        return orbits[d] == orbits[x];
    }
    /* generator storage overflowed: exact distinguished-vertex test */
    fallback_calls++;
    return in_same_orbit(n, gadj, d, x);
}

/* ---- expansion ------------------------------------------------------------- */
static void visit(void);

/* per-depth scratch (recursion levels have distinct gm) */
static uint64_t subs_pool[MAXN][SUBCAP];
static uint64_t reps_pool[MAXN][SUBCAP];
static int spar_pool[MAXN][SUBCAP];
static unsigned char sseen_pool[MAXN][SUBCAP];
static uint64_t smsk_pool[MAXN][SUBCAP];
static int sidx_pool[MAXN][SUBCAP];

static int cmp_pair(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return x < y ? -1 : x > y ? 1 : 0;
}

static void expand(void) {
    int m = gm;
    uint64_t enc[MAXN]; int ovf = 0;
    canon(m, gadj, NULL, enc, NULL, &ovf);
    int ng = ngens, govf = ovf;
    /* snapshot the generators: later canon calls overwrite the globals */
    static uint8_t mygens[GENCAP][MAXN];
    int myn = ng < GENCAP ? ng : GENCAP;
    memcpy(mygens, gens, sizeof(uint8_t) * MAXN * myn);

    int openv[MAXN], no = 0;
    for (int v = 0; v < m; v++) if (is_open(v)) openv[no++] = v;
    uint64_t *subs = subs_pool[m];
    int nsubs = 0;
    for (int i = 0; i < no; i++) {
        subs[nsubs++] = 1ULL << openv[i];
        for (int j = i + 1; j < no; j++) {
            subs[nsubs++] = (1ULL << openv[i]) | (1ULL << openv[j]);
            for (int k = j + 1; k < no; k++) {
                subs[nsubs++] = (1ULL << openv[i]) | (1ULL << openv[j]) | (1ULL << openv[k]);
                if (nsubs >= SUBCAP) { fprintf(stderr, "subset table overflow\n"); exit(3); }
            }
        }
    }
    /* candidate reps: orbits of subsets under the parent generators
     * (pre-filter only; exact dedupe happens per child below) */
    uint64_t *reps = reps_pool[m];
    int nreps = 0;
    if (!govf && myn > 0) {
        int *par = spar_pool[m];
        unsigned char *seen = sseen_pool[m];
        uint64_t *smsk = smsk_pool[m];
        int *sidx = sidx_pool[m];
        for (int i = 0; i < nsubs; i++) { par[i] = i; smsk[i] = subs[i]; sidx[i] = i; }
        /* sort (mask, idx) pairs by mask for binary search */
        for (int i = 1; i < nsubs; i++) {
            uint64_t mv = smsk[i]; int iv = sidx[i], j = i - 1;
            while (j >= 0 && smsk[j] > mv) { smsk[j + 1] = smsk[j]; sidx[j + 1] = sidx[j]; j--; }
            smsk[j + 1] = mv; sidx[j + 1] = iv;
        }
        for (int g = 0; g < myn; g++)
            for (int i = 0; i < nsubs; i++) {
                uint64_t img = 0, t = subs[i];
                while (t) { uint64_t b = t & (~t + 1ULL); img |= 1ULL << mygens[g][__builtin_ctzll(t)]; t ^= b; }
                int lo = 0, hi = nsubs - 1, j = -1;
                while (lo <= hi) {
                    int mid = (lo + hi) / 2;
                    if (smsk[mid] == img) { j = sidx[mid]; break; }
                    if (smsk[mid] < img) lo = mid + 1; else hi = mid - 1;
                }
                if (j < 0) continue;               /* cannot happen */
                int a = i, b2 = j;
                while (par[a] != a) a = par[a];
                while (par[b2] != b2) b2 = par[b2];
                if (a != b2) par[a] = b2;
            }
        memset(seen, 0, nsubs);
        for (int i = 0; i < nsubs; i++) {
            int a = i; while (par[a] != a) a = par[a];
            if (!seen[a]) { seen[a] = 1; reps[nreps++] = subs[i]; }
        }
    } else {
        for (int i = 0; i < nsubs; i++) reps[nreps++] = subs[i];
    }
    (void)cmp_pair;

    /* (child, x) canonical encodings seen at this node */
    uint64_t *seen_enc = malloc(sizeof(uint64_t) * MAXN * (nreps > 0 ? nreps : 1));
    if (!seen_enc) { fprintf(stderr, "oom\n"); exit(3); }
    int nseen = 0;

    for (int ri = 0; ri < nreps; ri++) {
        uint64_t S = reps[ri];
        children_tested++;
        if (prune_on && (prune_mask & 4) && prune_l3(S)) { pruned_l3++; continue; }
        int x = m;
        gadj[x] = S; gdeg[x] = __builtin_popcountll(S);
        int closed[MAXN], nc = 0;
        uint64_t t = S;
        while (t) {
            uint64_t b = t & (~t + 1ULL); int v = __builtin_ctzll(t); t ^= b;
            gadj[v] |= 1ULL << x; gdeg[v]++;
            if (gdeg[v] == 3) closed[nc++] = v;
        }
        if (gdeg[x] == 3) closed[nc++] = x;
        gm = m + 1;
        int keep = 0;
        /* exact dedupe by the canonical form of (child, x); with
         * --trust-orbits the parent-generator orbit reps are taken as
         * already duplicate-free (validated empirically by gate 1) */
        {
            int dup = 0;
            if (!trust_orbits) {
                int colx[MAXN];
                for (int v = 0; v < gm; v++) colx[v] = (v == x) ? 1 : 0;
                uint64_t cenc[MAXN];
                canon(gm, gadj, colx, cenc, NULL, NULL);
                for (int i = 0; i < nseen; i++)
                    if (memcmp(seen_enc + (size_t)i * MAXN, cenc, sizeof(uint64_t) * gm) == 0) { dup = 1; break; }
                if (dup) dups_found++;
                else {
                    memcpy(seen_enc + (size_t)nseen * MAXN, cenc, sizeof(uint64_t) * MAXN);
                    nseen++;
                }
            }
            if (!dup) {
                if (accepted(x)) {
                    children_accepted++;
                    keep = 1;
                    if (prune_on) {
                        if ((prune_mask & 1) && prune_l1()) { pruned_l1++; keep = 0; }
                        else if ((prune_mask & 2) && prune_l2()) { pruned_l2++; keep = 0; }
                        else if ((prune_mask & 8) && nc > 0 && prune_f5(closed, nc)) { pruned_f5++; keep = 0; }
                        else if ((prune_mask & 16) && nc > 0 && prune_f5full(closed, nc)) { pruned_f5f++; keep = 0; }
                    }
                }
            }
        }
        if (keep) visit();
        gm = m;
        t = S;
        while (t) {
            uint64_t b = t & (~t + 1ULL); int v = __builtin_ctzll(t); t ^= b;
            gadj[v] &= ~(1ULL << x); gdeg[v]--;
        }
        gadj[x] = 0; gdeg[x] = 0;
    }
    free(seen_enc);
}

static void visit(void) {
    nodes_visited++;
    depth_hist[gm]++;
    if (split_depth >= 0 && gm < split_depth) nodes_above_split++;
    if (gm == Ntarget) {
        int cubic = 1;
        for (int v = 0; v < gm; v++) if (gdeg[v] != 3) cubic = 0;
        if (cubic) {
            leaves_out++;
            if (emitf) { char buf[256]; encode_graph6(buf, gm, gadj); fputs(buf, emitf); }
        }
        return;
    }
    if (split_depth >= 0 && gm == split_depth) {
        long long idx = split_counter++;
        if (frontier_out_mode) {
            char buf[256]; encode_graph6(buf, gm, gadj); fputs(buf, frontierf);
            return;
        }
        int owned = (only_split >= 0) ? (idx == only_split)
                                      : (idx % shard_mod == shard_k);
        if (!owned) return;
        nodes_in_shard++;
    }
    expand();
}

/* ============================================================ selftest == */
static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static unsigned rnd_u(void) {
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17;
    return (unsigned)(rng_state >> 32);
}

static int selftest(void) {
    int fails = 0;
    for (int trial = 0; trial < 300; trial++) {
        int n = 4 + (int)(rnd_u() % 14);
        uint64_t adj[MAXN] = {0};
        for (int i = 0; i < n; i++)
            for (int j = i + 1; j < n; j++)
                if (rnd_u() % 3 == 0) { adj[i] |= 1ULL << j; adj[j] |= 1ULL << i; }
        uint64_t e1[MAXN], e2[MAXN];
        canon(n, adj, NULL, e1, NULL, NULL);
        int perm[MAXN];
        for (int i = 0; i < n; i++) perm[i] = i;
        for (int i = n - 1; i > 0; i--) {
            int j = (int)(rnd_u() % (unsigned)(i + 1));
            int t = perm[i]; perm[i] = perm[j]; perm[j] = t;
        }
        uint64_t adj2[MAXN] = {0};
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                if ((adj[i] >> j) & 1ULL) adj2[perm[i]] |= 1ULL << perm[j];
        canon(n, adj2, NULL, e2, NULL, NULL);
        if (memcmp(e1, e2, sizeof(uint64_t) * n) != 0) {
            printf("SELFTEST FAIL relabel trial %d n=%d\n", trial, n);
            fails++;
        }
        /* generators must be genuine automorphisms */
        int orbits[MAXN], ovf = 0;
        canon(n, adj, NULL, e1, orbits, &ovf);
        for (int g = 0; g < ngens; g++)
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (((adj[i] >> j) & 1ULL) != ((adj[gens[g][i]] >> gens[g][j]) & 1ULL)) {
                        printf("SELFTEST FAIL generator trial %d\n", trial);
                        fails++; g = ngens; break;
                    }
    }
    printf(fails ? "SELFTEST FAILED (%d)\n" : "SELFTEST OK\n", fails);
    return fails != 0;
}

/* ============================================================ main ===== */
int main(int argc, char **argv) {
    const char *emit_path = NULL, *frontier_out = NULL, *frontier_in = NULL;
    int do_canon6 = 0, do_selftest = 0, quiet = 0;
    Ntarget = 0; prune_on = 1;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--canon6")) do_canon6 = 1;
        else if (!strcmp(argv[i], "--selftest")) do_selftest = 1;
        else if (!strcmp(argv[i], "--n")) Ntarget = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--mode")) prune_on = !strcmp(argv[++i], "pruned");
        else if (!strcmp(argv[i], "--prune-mask")) prune_mask = (int)strtol(argv[++i], NULL, 0);
        else if (!strcmp(argv[i], "--emit")) emit_path = argv[++i];
        else if (!strcmp(argv[i], "--split")) split_depth = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--only-split")) only_split = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--shard")) { shard_k = atoll(argv[++i]); shard_mod = atoll(argv[++i]); }
        else if (!strcmp(argv[i], "--frontier-out")) frontier_out = argv[++i];
        else if (!strcmp(argv[i], "--frontier-in")) frontier_in = argv[++i];
        else if (!strcmp(argv[i], "--quiet")) quiet = 1;
        else if (!strcmp(argv[i], "--trust-orbits")) trust_orbits = 1;
        else if (!strcmp(argv[i], "--f5-budget")) f5_budget = atoll(argv[++i]);
        else { fprintf(stderr, "unknown arg %s\n", argv[i]); return 2; }
    }
    if (do_selftest) return selftest();
    if (do_canon6) {
        char *line = NULL; size_t cap = 0; ssize_t len;
        while ((len = getline(&line, &cap, stdin)) > 0) {
            if (len == 1) continue;
            uint64_t adj[MAXN]; int n;
            int rc = decode_graph6(line, adj, &n);
            if (rc == -1) continue;
            if (rc != 0) { fprintf(stderr, "decode error\n"); return 2; }
            char out[256]; canon_graph6_line(out, n, adj); fputs(out, stdout);
        }
        return 0;
    }
    if (Ntarget < 4 || Ntarget > 30) { fprintf(stderr, "need --n in [4,30]\n"); return 2; }
    if (emit_path) { emitf = fopen(emit_path, "w"); if (!emitf) { perror("emit"); return 2; } }
    if (frontier_out) {
        frontier_out_mode = 1;
        frontierf = fopen(frontier_out, "w");
        if (!frontierf) { perror("frontier"); return 2; }
    }
    double t0 = now_s();
    if (frontier_in) {
        FILE *f = fopen(frontier_in, "r");
        if (!f) { perror("frontier-in"); return 2; }
        char *line = NULL; size_t cap = 0; ssize_t len;
        long long lineno = 0;
        while ((len = getline(&line, &cap, f)) > 0) {
            if (len == 1) continue;
            uint64_t adj[MAXN]; int n;
            if (decode_graph6(line, adj, &n) != 0) continue;
            int take = 1;
            if (only_split >= 0) take = (lineno == only_split);
            else if (split_depth >= 0) take = (lineno % shard_mod == shard_k);
            lineno++;
            if (!take) continue;
            memset(gadj, 0, sizeof(gadj)); memset(gdeg, 0, sizeof(gdeg));
            gm = n;
            for (int v = 0; v < n; v++) { gadj[v] = adj[v]; gdeg[v] = __builtin_popcountll(adj[v]); }
            nodes_visited++; depth_hist[gm]++; nodes_in_shard++;
            if (gm == Ntarget) {
                int cubic = 1;
                for (int v = 0; v < gm; v++) if (gdeg[v] != 3) cubic = 0;
                if (cubic) {
                    leaves_out++;
                    if (emitf) { char buf[256]; encode_graph6(buf, gm, gadj); fputs(buf, emitf); }
                }
                continue;
            }
            expand();
        }
        fclose(f);
    } else {
        gm = 1; gadj[0] = 0; gdeg[0] = 0;
        visit();
    }
    double dt = now_s() - t0;
    if (emitf) fclose(emitf);
    if (frontierf) fclose(frontierf);
    if (!quiet) {
        printf("{\"n\":%d,\"mode\":\"%s\",\"prune_mask\":%d,\"nodes\":%lld,"
               "\"leaves\":%lld,\"children_tested\":%lld,\"children_accepted\":%lld,"
               "\"pruned_l1\":%lld,\"pruned_l2\":%lld,\"pruned_l3\":%lld,\"pruned_f5\":%lld,\"pruned_f5f\":%lld,\"f5f_checks\":%lld,\"f5f_dead\":%lld,\"f5f_gate_hits\":%lld,\"f5f_steps\":%lld,"
               "\"dups_found\":%lld,\"fallback_calls\":%lld,\"trust_orbits\":%d,"
               "\"pretest_reject\":%lld,\"pretest_decisive\":%lld,\"full_canon_calls\":%lld,"
               "\"nodes_above_split\":%lld,\"nodes_in_shard\":%lld,\"wall_s\":%.2f,"
               "\"depth_hist\":[",
               Ntarget, prune_on ? "pruned" : "full", prune_mask,
               nodes_visited, leaves_out, children_tested, children_accepted,
               pruned_l1, pruned_l2, pruned_l3, pruned_f5, pruned_f5f, f5f_checks, f5f_dead, f5f_gate_hits, f5f_steps,
               dups_found, fallback_calls, trust_orbits,
               pretest_reject, pretest_decisive, full_canon_calls,
               nodes_above_split, nodes_in_shard, dt);
        for (int i = 0; i <= Ntarget; i++) printf("%s%lld", i ? "," : "", depth_hist[i]);
        printf("]}\n");
    }
    return 0;
}
