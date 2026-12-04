#!/usr/bin/env python3
"""Independent prototype: exact finite check of the Erdos-Faber-Lovasz
conjecture (Erdos #19) for small n, via maximal clique-incidence systems.

Mathematical setup (see ../进展-01.md for the reduction proof):
  Label the n cliques 0..n-1. A shared vertex is identified with the subset
  B of labels of the cliques containing it; distinct shared vertices have
  pair-disjoint label subsets. It suffices to check MAXIMAL systems:
  choose a family F of subsets of size >= 3 with pairwise disjoint
  pair-sets, then add one vertex for every unused label pair, then fill
  each clique with private vertices up to size n. Every configuration is
  obtained from a maximal one by splitting pair-vertices into privates,
  and an n-coloring of the maximal system induces one of the original.

Coloring check: variables are the nonprivate vertices (blocks of F plus
all unused pairs), viewed as label subsets; two variables conflict iff
their label sets intersect; we ask for a proper coloring with n colors
(exact backtracking, MRV + forward check + color symmetry breaking).
Every found coloring is re-validated from scratch before being counted.

This is an independent reimplementation (Python stdlib only), written to
regress against the published labelled maximal-system counts
n=1..8: 1, 1, 2, 6, 32, 353, 8390, 433039 (Botnet artifact, 2026-11-05).

Usage: python3 efl_check.py N   (checks all n = 1..N)
"""
import sys
import time


def build(n):
    pair_id = {}
    idx = 0
    for a in range(n):
        for b in range(a + 1, n):
            pair_id[(a, b)] = idx
            idx += 1
    pair_count = idx
    blocks = []  # (label_mask, pair_mask) for subsets of size >= 3
    for mask in range(1, 1 << n):
        if bin(mask).count("1") < 3:
            continue
        pm = 0
        for a in range(n):
            if mask >> a & 1:
                for b in range(a + 1, n):
                    if mask >> b & 1:
                        pm |= 1 << pair_id[(a, b)]
        blocks.append((mask, pm))
    pair_blocks = []  # label masks of the pairs, in pair_id order
    for (a, b), pid in sorted(pair_id.items(), key=lambda kv: kv[1]):
        pair_blocks.append((1 << a) | (1 << b))
    return blocks, pair_blocks, pair_count


class Checker:
    def __init__(self, n):
        self.n = n
        self.blocks, self.pair_blocks, self.pair_count = build(n)
        self.all_pairs = (1 << self.pair_count) - 1
        self.systems = 0
        self.failures = 0
        self.color_nodes = 0
        self.histogram = {}
        self.selected = []

    # ---- exact coloring of one maximal system ----
    def colorable(self, variables):
        n = self.n
        k = len(variables)
        colors = [-1] * k
        used_at_label = [0] * n  # bitmask of colors used at each label
        all_colors = (1 << n) - 1

        def rec(remaining, in_use):
            # in_use: bitmask of colors used so far. Invariant: the used
            # colors always form a prefix {0..k-1}, because a new color is
            # only ever introduced as the smallest unused one. Hence trying
            # (available & in_use) plus the single smallest unused color is
            # exhaustive up to color permutation.
            self.color_nodes += 1
            if remaining == 0:
                return True
            best, best_avail, best_cnt = -1, 0, n + 1
            for i in range(k):
                if colors[i] >= 0:
                    continue
                unavail = 0
                m = variables[i]
                a = 0
                while m:
                    if m & 1:
                        unavail |= used_at_label[a]
                    m >>= 1
                    a += 1
                avail = all_colors & ~unavail
                cnt = bin(avail).count("1")
                if cnt == 0:
                    return False
                if cnt < best_cnt:
                    best, best_avail, best_cnt = i, avail, cnt
                    if cnt == 1:
                        break
            unused = all_colors & ~in_use
            if unused:
                avail = (best_avail & in_use) | (best_avail & (unused & (-unused)))
            else:
                avail = best_avail
            while avail:
                bit = avail & (-avail)
                avail -= bit
                colors[best] = bit.bit_length() - 1
                m = variables[best]
                a = 0
                while m:
                    if m & 1:
                        used_at_label[a] |= bit
                    m >>= 1
                    a += 1
                if rec(remaining - 1, in_use | bit):
                    return True
                m = variables[best]
                a = 0
                while m:
                    if m & 1:
                        used_at_label[a] &= ~bit
                    m >>= 1
                    a += 1
                colors[best] = -1
            return False

        if rec(k, 0):
            # independent re-validation of the found coloring
            seen = [0] * n
            for i, c in enumerate(colors):
                if c < 0 or c >= n:
                    return False
                bit = 1 << c
                m = variables[i]
                a = 0
                while m:
                    if m & 1:
                        if seen[a] & bit:
                            return False
                        seen[a] |= bit
                    m >>= 1
                    a += 1
            return True
        return False

    # ---- enumeration of maximal systems ----
    def check_node(self, used_pairs):
        self.systems += 1
        self.histogram[len(self.selected)] = self.histogram.get(len(self.selected), 0) + 1
        variables = [lm for (lm, _) in self.selected]
        unused = self.all_pairs & ~used_pairs
        p = 0
        while unused:
            if unused & 1:
                variables.append(self.pair_blocks[p])
            unused >>= 1
            p += 1
        if not self.colorable(variables):
            self.failures += 1

    def rec(self, start, used_pairs):
        self.check_node(used_pairs)
        for i in range(start, len(self.blocks)):
            lm, pm = self.blocks[i]
            if pm & used_pairs == 0:
                self.selected.append((lm, pm))
                self.rec(i + 1, used_pairs | pm)
                self.selected.pop()

    def run(self):
        self.rec(0, 0)
        return self.systems, self.failures


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    expected = {1: 1, 2: 1, 3: 2, 4: 6, 5: 32, 6: 353, 7: 8390, 8: 433039}
    for n in range(1, N + 1):
        t0 = time.time()
        ck = Checker(n)
        systems, failures = ck.run()
        dt = time.time() - t0
        exp = expected.get(n)
        match = "MATCH" if exp == systems else f"MISMATCH (published {exp})"
        print(f"n={n}: systems={systems} failures={failures} "
              f"color_nodes={ck.color_nodes} time={dt:.2f}s count_vs_published={match}")
        if n == 8:
            print(f"  histogram by #blocks: {dict(sorted(ck.histogram.items()))}")


if __name__ == "__main__":
    main()
