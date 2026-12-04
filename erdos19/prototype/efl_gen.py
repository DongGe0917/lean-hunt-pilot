#!/usr/bin/env python3
"""Witness generator for the EFL (Erdos #19) maximal-system check.

Same enumeration and coloring algorithm as efl_check.py (milestone 1,
regression-matched against the published labelled counts), extended to
archive an explicit coloring witness for every maximal system.

Witness file format (text):
  line 1:  #EFLW1 n=<n>
  record:  <block masks, comma separated, ascending> ':' <colors>
           blocks are label masks (decimal) of the family F (size>=3
           subsets), in ascending order; the empty family has an empty
           block field. <colors> is one digit per variable, variables in
           canonical order: the blocks of F (ascending), then every
           unused label pair in pair_id order ((0,1),(0,2),...).
           Colors are 0..n-1 (n<=10, single digit). 'NONE' instead of a
           color string marks a system with NO n-coloring (a claimed
           counterexample; the verifier re-checks those with its own
           independent search).

Usage: python3 efl_gen.py N OUTFILE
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
    blocks = []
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
    pair_blocks = []
    for (a, b), pid in sorted(pair_id.items(), key=lambda kv: kv[1]):
        pair_blocks.append((1 << a) | (1 << b))
    return blocks, pair_blocks, pair_count


class Generator:
    def __init__(self, n, out):
        self.n = n
        self.blocks, self.pair_blocks, self.pair_count = build(n)
        self.all_pairs = (1 << self.pair_count) - 1
        self.systems = 0
        self.failures = 0
        self.color_nodes = 0
        self.histogram = {}
        self.selected = []
        self.out = out

    def colorable(self, variables):
        """Return the color list (canonical variable order) or None.
        Identical search to efl_check.py: MRV + forward check + prefix
        color symmetry breaking; found colorings re-validated."""
        n = self.n
        k = len(variables)
        colors = [-1] * k
        used_at_label = [0] * n
        all_colors = (1 << n) - 1

        def rec(remaining, in_use):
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
            seen = [0] * n
            for i, c in enumerate(colors):
                if c < 0 or c >= n:
                    return None
                bit = 1 << c
                m = variables[i]
                a = 0
                while m:
                    if m & 1:
                        if seen[a] & bit:
                            return None
                        seen[a] |= bit
                    m >>= 1
                    a += 1
            return colors
        return None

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
        colors = self.colorable(variables)
        blocks_field = ",".join(str(lm) for (lm, _) in self.selected)
        if colors is None:
            self.failures += 1
            self.out.write(f"{blocks_field}:NONE\n")
        else:
            self.out.write(f"{blocks_field}:{''.join(str(c) for c in colors)}\n")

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
    n = int(sys.argv[1])
    path = sys.argv[2]
    t0 = time.time()
    with open(path, "w") as f:
        f.write(f"#EFLW1 n={n}\n")
        gen = Generator(n, f)
        systems, failures = gen.run()
    dt = time.time() - t0
    print(f"n={n}: systems={systems} failures={failures} "
          f"color_nodes={gen.color_nodes} time={dt:.2f}s witness={path}")
    print(f"  histogram by #blocks: {dict(sorted(gen.histogram.items()))}")


if __name__ == "__main__":
    main()
