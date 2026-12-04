/* gcheck.c -- generation-lane checker for the Erdos #64 cubic pilot.
 * Reads graph6 lines (nauty geng output) on stdin; for each graph verifies
 * it is cubic and checks for a simple cycle of length 4, 8, 16 or 32
 * (whichever are <= n). A graph with NONE of them is a counterexample:
 * its line is written to the file named by argv[1] (or stdout marker) and
 * the program exits with code 42.
 * Progress (count, elapsed, rate) goes to stderr every PROGRESS_EVERY graphs.
 * Final tally on stderr; exit 0 = stream exhausted, no counterexample.
 * Exact integer/bitset work only. n <= 62 (uint64_t masks).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

static int n;
static uint64_t adjm[64];
static const int FORBID[4] = {4, 8, 16, 32};
static long long checked = 0;
static long long PROGRESS_EVERY = 5000000;

/* DFS: is there a simple cycle of length L whose smallest vertex is s,
 * for some s? Paths only visit vertices > s (s stays unique minimum). */
static int dfs_cycle(int s, int w, uint64_t mask, int depth, int L) {
    if (depth == L) {
        return (adjm[w] >> s) & 1ULL;
    }
    uint64_t nbrs = adjm[w] & ~mask;
    nbrs &= ~((s + 1 >= 64) ? ~0ULL : ((1ULL << (s + 1)) - 1ULL));
    while (nbrs) {
        uint64_t b = nbrs & (~nbrs + 1ULL);
        int v = __builtin_ctzll(b);
        if (dfs_cycle(s, v, mask | b, depth + 1, L)) return 1;
        nbrs ^= b;
    }
    return 0;
}

static int has_cycle(int L) {
    if (L == 4) {
        /* C4 <=> some pair shares >= 2 common neighbours */
        for (int u = 0; u < n; u++)
            for (int v = u + 1; v < n; v++)
                if (__builtin_popcountll(adjm[u] & adjm[v]) >= 2) return 1;
        return 0;
    }
    for (int s = 0; s < n; s++) {
        if (dfs_cycle(s, s, 1ULL << s, 1, L)) return 1;
    }
    return 0;
}

static int decode_graph6(const char *line) {
    const unsigned char *p = (const unsigned char *)line;
    if (*p == '>') return -1; /* header line: skip */
    n = *p++ - 63;
    if (n < 0 || n > 62) return -1;
    for (int i = 0; i < n; i++) adjm[i] = 0;
    int bitpos = 0;
    unsigned int buf = 0; int buflen = 0;
    for (int j = 1; j < n; j++) {
        for (int i = 0; i < j; i++) {
            if (buflen == 0) {
                if (*p == 0 || *p == '\n') return -2;
                buf = *p++ - 63; buflen = 6;
            }
            buflen--;
            int bit = (buf >> buflen) & 1;
            if (bit) { adjm[i] |= 1ULL << j; adjm[j] |= 1ULL << i; }
            bitpos++;
        }
    }
    (void)bitpos;
    return 0;
}

int main(int argc, char **argv) {
    const char *cefile = argc > 1 ? argv[1] : "counterexample.g6";
    if (argc > 2) PROGRESS_EVERY = atoll(argv[2]);
    char *line = NULL; size_t cap = 0; ssize_t len;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    while ((len = getline(&line, &cap, stdin)) > 0) {
        if (len == 1) continue;
        int rc = decode_graph6(line);
        if (rc == -1) continue;
        if (rc != 0) { fprintf(stderr, "decode error\n"); return 2; }
        /* cubic check */
        int cubic = 1;
        for (int i = 0; i < n; i++)
            if (__builtin_popcountll(adjm[i]) != 3) { cubic = 0; break; }
        if (!cubic) { fprintf(stderr, "non-cubic graph in stream!\n"); return 3; }
        int bad = 0;
        for (int k = 0; k < 4; k++) {
            int L = FORBID[k];
            if (L <= n && has_cycle(L)) { bad = 1; break; }
        }
        checked++;
        if (!bad) {
            FILE *f = fopen(cefile, "w");
            if (f) { fputs(line, f); fclose(f); }
            fprintf(stderr, "COUNTEREXAMPLE after %lld graphs: %s", checked, line);
            return 42;
        }
        if (PROGRESS_EVERY > 0 && checked % PROGRESS_EVERY == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double el = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) / 1e9;
            fprintf(stderr, "checked %lld graphs, %.1fs, %.0f graphs/s\n",
                    checked, el, checked / el);
            fflush(stderr);
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double el = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) / 1e9;
    fprintf(stderr, "DONE checked %lld graphs, %.1fs, %.0f graphs/s, no counterexample\n",
            checked, el, el > 0 ? checked / el : 0);
    return 0;
}
