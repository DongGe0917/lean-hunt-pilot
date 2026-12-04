/* efl.c -- C implementation of the EFL (Erdos #19) maximal-system check.
 *
 * Same mathematics and the same search algorithm as the Python prototype
 * (efl_check.py / efl_gen.py): block-driven recursion over subsets of
 * size >= 3 with pairwise disjoint pair-sets; every recursion node is a
 * maximal system; coloring by MRV backtracking with forward checking and
 * prefix color symmetry breaking. Written to reproduce the Python
 * counters exactly (systems, failures, color_nodes, block histogram) on
 * n <= 8, then to scale to n = 9, 10.
 *
 * Modes:
 *   count    enumerate only (no coloring)
 *   check    enumerate + color every system
 *   witness  like check, plus write a witness file in the #EFLW1 format
 *            (same format as efl_gen.py)
 *   sample   like check, plus write a witness record for every S-th
 *            system of this shard (S = sample period) to the sample file
 *
 * Sharding: --shard s S restricts the first selected block index to
 * indices i with i % S == s; the empty family belongs to shard 0.
 * The union of shards 0..S-1 is the full enumeration, disjoint.
 *
 * Usage:
 *   efl N MODE [--shard s S] [--out FILE] [--sample-period P]
 *             [--progress-every K] [--progress-file FILE]
 *
 * Result line (stdout):
 *   n=.. mode=.. shard=s/S systems=.. failures=.. color_nodes=..
 *   enum_nodes=.. time=..s
 * plus a histogram line.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int n;
static int pair_count;              /* C(n,2) <= 45 for n <= 10 */
static uint64_t all_pairs_mask;
static int pair_label_mask[45];     /* label mask of pair p */
static int nblocks;
static int block_label[1024];       /* label mask */
static uint64_t block_pairs[1024];  /* pair mask */
static int pair_id_tab[10][10];

static long long systems = 0, failures = 0, color_nodes = 0, enum_nodes = 0;
static long long hist[64];
static int selected[64];
static int nsel = 0;

static int mode_witness = 0, mode_color = 1;
static FILE *outf = NULL;
static long long sample_period = 0;
static FILE *samplef = NULL;
static long long progress_every = 0;
static const char *progress_file = NULL;
static double t_start;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* ---- coloring: exact replica of the Python search ---- */
static int cvars[64];
static int ccolors[64];
static int cused[10];               /* bitmask of colors used at label a */
static int ck;

static int color_rec(int remaining, int in_use) {
    color_nodes++;
    if (remaining == 0) return 1;
    int all_colors = (1 << n) - 1;
    int best = -1, best_avail = 0, best_cnt = n + 1;
    for (int i = 0; i < ck; i++) {
        if (ccolors[i] >= 0) continue;
        int unavail = 0;
        int m = cvars[i];
        for (int a = 0; m; a++, m >>= 1)
            if (m & 1) unavail |= cused[a];
        int avail = all_colors & ~unavail;
        int cnt = __builtin_popcount((unsigned)avail);
        if (cnt == 0) return 0;
        if (cnt < best_cnt) {
            best = i; best_avail = avail; best_cnt = cnt;
            if (cnt == 1) break;
        }
    }
    int unused = all_colors & ~in_use;
    int avail;
    if (unused) {
        int low = unused & (-unused);
        avail = (best_avail & in_use) | (best_avail & low);
    } else {
        avail = best_avail;
    }
    while (avail) {
        int bit = avail & (-avail);
        avail -= bit;
        int c = __builtin_ctz((unsigned)bit);
        ccolors[best] = c;
        int m = cvars[best];
        for (int a = 0; m; a++, m >>= 1)
            if (m & 1) cused[a] |= bit;
        if (color_rec(remaining - 1, in_use | bit)) return 1;
        m = cvars[best];
        for (int a = 0; m; a++, m >>= 1)
            if (m & 1) cused[a] &= ~bit;
        ccolors[best] = -1;
    }
    return 0;
}

/* returns 1 and fills ccolors if colorable, else 0 */
static int colorable(int k) {
    ck = k;
    for (int i = 0; i < k; i++) ccolors[i] = -1;
    for (int a = 0; a < n; a++) cused[a] = 0;
    if (!color_rec(k, 0)) return 0;
    /* re-validate, as the Python code does */
    int seen[10] = {0};
    for (int i = 0; i < k; i++) {
        int c = ccolors[i];
        if (c < 0 || c >= n) return 0;
        int bit = 1 << c;
        int m = cvars[i];
        for (int a = 0; m; a++, m >>= 1) {
            if (m & 1) {
                if (seen[a] & bit) return 0;
                seen[a] |= bit;
            }
        }
    }
    return 1;
}

static int failures_marker = 0;

static void write_record(FILE *f) {
    for (int i = 0; i < nsel; i++) {
        if (i) fputc(',', f);
        fprintf(f, "%d", block_label[selected[i]]);
    }
    fputc(':', f);
    if (failures_marker) {
        fputs("NONE\n", f);
        return;
    }
    for (int i = 0; i < ck; i++) fputc('0' + ccolors[i], f);
    fputc('\n', f);
}

static void check_node(uint64_t used_pairs) {
    systems++;
    hist[nsel]++;
    if (progress_every && progress_file && systems % progress_every == 0) {
        FILE *pf = fopen(progress_file, "w");
        if (pf) {
            fprintf(pf, "systems=%lld failures=%lld color_nodes=%lld elapsed=%.1f\n",
                    systems, failures, color_nodes, now_sec() - t_start);
            fclose(pf);
        }
    }
    if (!mode_color && !mode_witness) return;
    int k = 0;
    for (int i = 0; i < nsel; i++) cvars[k++] = block_label[selected[i]];
    uint64_t unused = all_pairs_mask & ~used_pairs;
    for (int p = 0; p < pair_count; p++)
        if ((unused >> p) & 1ULL) cvars[k++] = pair_label_mask[p];
    int ok = colorable(k);
    failures_marker = !ok;
    if (!ok) failures++;
    if (mode_witness && outf) write_record(outf);
    if (sample_period > 0 && samplef && systems % sample_period == 0)
        write_record(samplef);
}

static int shard_s = 0, shard_S = 1;

static void rec(int start, uint64_t used_pairs) {
    enum_nodes++;
    check_node(used_pairs);
    for (int i = start; i < nblocks; i++) {
        if (nsel == 0 && shard_S > 1 && (i % shard_S) != shard_s) continue;
        if (block_pairs[i] & used_pairs) continue;
        selected[nsel++] = i;
        rec(i + 1, used_pairs | block_pairs[i]);
        nsel--;
    }
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: efl N MODE [--shard s S] [--out FILE] "
                        "[--sample-period P] [--progress-every K] "
                        "[--progress-file FILE]\n");
        return 2;
    }
    n = atoi(argv[1]);
    const char *mode = argv[2];
    const char *outpath = NULL, *samplepath = NULL;
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "--shard") && i + 2 < argc) {
            shard_s = atoi(argv[++i]);
            shard_S = atoi(argv[++i]);
        } else if (!strcmp(argv[i], "--out") && i + 1 < argc) {
            outpath = argv[++i];
        } else if (!strcmp(argv[i], "--sample-period") && i + 1 < argc) {
            sample_period = atoll(argv[++i]);
        } else if (!strcmp(argv[i], "--sample-out") && i + 1 < argc) {
            samplepath = argv[++i];
        } else if (!strcmp(argv[i], "--progress-every") && i + 1 < argc) {
            progress_every = atoll(argv[++i]);
        } else if (!strcmp(argv[i], "--progress-file") && i + 1 < argc) {
            progress_file = argv[++i];
        } else {
            fprintf(stderr, "bad arg: %s\n", argv[i]);
            return 2;
        }
    }
    if (!strcmp(mode, "count")) { mode_color = 0; mode_witness = 0; }
    else if (!strcmp(mode, "check")) { mode_color = 1; mode_witness = 0; }
    else if (!strcmp(mode, "witness")) { mode_color = 1; mode_witness = 1; }
    else if (!strcmp(mode, "sample")) { mode_color = 1; mode_witness = 0; }
    else { fprintf(stderr, "bad mode %s\n", mode); return 2; }

    int idx = 0;
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++) {
            pair_id_tab[a][b] = idx;
            pair_label_mask[idx] = (1 << a) | (1 << b);
            idx++;
        }
    pair_count = idx;
    all_pairs_mask = (pair_count == 64) ? ~0ULL : ((1ULL << pair_count) - 1);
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

    if (mode_witness) {
        outf = outpath ? fopen(outpath, "w") : stdout;
        if (!outf) { perror("out"); return 1; }
        fprintf(outf, "#EFLW1 n=%d\n", n);
    }
    if (sample_period > 0) {
        samplef = samplepath ? fopen(samplepath, "w") : NULL;
        if (!samplef) { perror("sample-out"); return 1; }
        fprintf(samplef, "#EFLW1 n=%d\n", n);
    }

    t_start = now_sec();
    if (shard_S > 1 && shard_s != 0) {
        /* skip the root check_node (empty family belongs to shard 0):
           emulate by running rec's loop body without the root node */
        enum_nodes++;
        for (int i = 0; i < nblocks; i++) {
            if ((i % shard_S) != shard_s) continue;
            selected[nsel++] = i;
            rec(i + 1, block_pairs[i]);
            nsel--;
        }
    } else {
        rec(0, 0);
    }
    double dt = now_sec() - t_start;
    if (outf && outf != stdout) fclose(outf);
    if (samplef) fclose(samplef);
    printf("n=%d mode=%s shard=%d/%d systems=%lld failures=%lld "
           "color_nodes=%lld enum_nodes=%lld time=%.2fs\n",
           n, mode, shard_s, shard_S, systems, failures, color_nodes,
           enum_nodes, dt);
    printf("histogram:");
    for (int i = 0; i < 64; i++) if (hist[i]) printf(" %d:%lld", i, hist[i]);
    printf("\n");
    return 0;
}
