/* efl_count2.c -- independent counter for EFL maximal systems.
 *
 * DIFFERENT enumeration strategy from efl.c: pair-driven recursion.
 * Decide the smallest undecided label pair p: either p becomes a
 * pair-vertex (decided), or p is covered by one block (size>=3 subset)
 * whose pair-set is disjoint from all used and decided pairs. Every
 * maximal system is generated exactly once (the branch taken at p is
 * forced by the system). Only counting (optionally emitting the
 * canonical family lines) -- no coloring code at all.
 *
 * Usage: efl_count2 N [--emit FILE]
 * Output: n=.. systems=.. enum_nodes=.. time=..s
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int n, pair_count;
static int nblocks;
static int block_label[1024];
static uint64_t block_pairs[1024];
static int blocks_by_pair[45][1024];
static int nbp[45];
static long long systems = 0, enum_nodes = 0;
static int chosen[64], nchosen = 0;
static FILE *emitf = NULL;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static void rec(uint64_t used, uint64_t decided) {
    enum_nodes++;
    uint64_t taken = used | decided;
    int p = 0;
    while (p < pair_count && ((taken >> p) & 1ULL)) p++;
    if (p == pair_count) {
        systems++;
        if (emitf) {
            /* canonical: ascending label masks */
            int tmp[64];
            memcpy(tmp, chosen, sizeof(int) * nchosen);
            for (int i = 1; i < nchosen; i++) {
                int v = tmp[i], j = i - 1;
                while (j >= 0 && tmp[j] > v) { tmp[j + 1] = tmp[j]; j--; }
                tmp[j + 1] = v;
            }
            for (int i = 0; i < nchosen; i++) {
                if (i) fputc(',', emitf);
                fprintf(emitf, "%d", tmp[i]);
            }
            fputc('\n', emitf);
        }
        return;
    }
    uint64_t bit = 1ULL << p;
    rec(used, decided | bit);               /* p becomes a pair-vertex */
    for (int j = 0; j < nbp[p]; j++) {      /* p covered by a block */
        int bi = blocks_by_pair[p][j];
        if (block_pairs[bi] & taken) continue;
        chosen[nchosen++] = block_label[bi];
        rec(used | block_pairs[bi], decided);
        nchosen--;
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: efl_count2 N [--emit FILE]\n"); return 2; }
    n = atoi(argv[1]);
    const char *emitpath = NULL;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "--emit") && i + 1 < argc) emitpath = argv[++i];
        else { fprintf(stderr, "bad arg %s\n", argv[i]); return 2; }
    }
    int pair_id_tab[10][10];
    int idx = 0;
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++) pair_id_tab[a][b] = idx++;
    pair_count = idx;
    nblocks = 0;
    for (int mask = 1; mask < (1 << n); mask++) {
        if (__builtin_popcount((unsigned)mask) < 3) continue;
        uint64_t pm = 0;
        for (int a = 0; a < n; a++) if ((mask >> a) & 1)
            for (int b = a + 1; b < n; b++) if ((mask >> b) & 1)
                pm |= 1ULL << pair_id_tab[a][b];
        block_label[nblocks] = mask;
        block_pairs[nblocks] = pm;
        nblocks++;
    }
    for (int p = 0; p < pair_count; p++) {
        nbp[p] = 0;
        for (int bi = 0; bi < nblocks; bi++)
            if ((block_pairs[bi] >> p) & 1ULL)
                blocks_by_pair[p][nbp[p]++] = bi;
    }
    if (emitpath) {
        emitf = fopen(emitpath, "w");
        if (!emitf) { perror("emit"); return 1; }
    }
    double t0 = now_sec();
    rec(0, 0);
    double dt = now_sec() - t0;
    if (emitf) fclose(emitf);
    printf("n=%d systems=%lld enum_nodes=%lld time=%.2fs\n",
           n, systems, enum_nodes, dt);
    return 0;
}
