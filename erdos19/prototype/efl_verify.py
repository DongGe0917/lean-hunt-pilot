#!/usr/bin/env python3
"""Independent verifier for EFL (Erdos #19) witness files.

Deliberately a DIFFERENT code path from efl_gen.py / efl_check.py:
  * enumeration here is PAIR-DRIVEN (decide the smallest undecided label
    pair: it either becomes a pair-vertex, or is covered by one block),
    whereas the generator enumerates block-driven in mask order;
  * the fallback coloring search (for NONE records) is a plain
    variable-order DFS with forward checking -- no MRV, no color-prefix
    symmetry breaking;
  * witness legality is checked from the file alone, from scratch.

Modes:
  verify FILE [--enum-check]
      Stream-check every record: blocks strictly ascending, size>=3,
      pair-disjoint; coloring length and per-label color distinctness.
      Records must appear in strictly increasing lexicographic family
      order (the generator's canonical order). With --enum-check
      (intended for n<=8), additionally build the full family set with
      the pair-driven enumeration and require exact set equality with
      the witness file (completeness, both directions).
  enum-list N OUTFILE
      Write the canonical family lines (comma-joined ascending block
      masks) of all maximal systems from the pair-driven enumeration.
  extract-families FILE OUTFILE
      Write just the family field of every witness record.

Usage: python3 efl_verify.py verify WITNESS [--enum-check]
       python3 efl_verify.py enum-list N OUT
       python3 efl_verify.py extract-families WITNESS OUT
"""
import sys
import time


def pair_tables(n):
    pair_id = {}
    idx = 0
    for a in range(n):
        for b in range(a + 1, n):
            pair_id[(a, b)] = idx
            idx += 1
    pair_count = idx
    pair_masks = [0] * pair_count  # label mask of each pair, by pair_id
    for (a, b), pid in pair_id.items():
        pair_masks[pid] = (1 << a) | (1 << b)
    blocks = []  # (label_mask, pair_mask)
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
    return pair_id, pair_count, pair_masks, blocks


# ---------- pair-driven enumeration (independent path) ----------

def enum_families(n):
    """Yield every maximal-system family as a tuple of ascending block
    label masks, via recursion on the smallest undecided pair."""
    _, pair_count, _, blocks = pair_tables(n)
    blocks_by_pair = [[] for _ in range(pair_count)]
    for bi, (_, pm) in enumerate(blocks):
        m = pm
        p = 0
        while m:
            if m & 1:
                blocks_by_pair[p].append(bi)
            m >>= 1
            p += 1
    chosen = []

    def rec(used, decided):
        taken = used | decided
        p = 0
        while p < pair_count and (taken >> p) & 1:
            p += 1
        if p == pair_count:
            yield tuple(sorted(chosen))
            return
        bit = 1 << p
        # branch A: p becomes a pair-vertex
        yield from rec(used, decided | bit)
        # branch B: cover p with a block disjoint from used and decided
        for bi in blocks_by_pair[p]:
            lm, pm = blocks[bi]
            if pm & taken == 0:
                chosen.append(lm)
                yield from rec(used | pm, decided)
                chosen.pop()

    yield from rec(0, 0)


# ---------- independent coloring search (for NONE records) ----------

def independent_colorable(n, variables):
    """Plain DFS in variable order with forward checking. Returns a
    color list or None. Shares no code with the generator's search."""
    k = len(variables)
    colors = [-1] * k
    label_used = [0] * n  # bitmask of colors present at each label

    def dfs(i):
        if i == k:
            return True
        v = variables[i]
        forbidden = 0
        a = 0
        m = v
        while m:
            if m & 1:
                forbidden |= label_used[a]
            m >>= 1
            a += 1
        for c in range(n):
            bit = 1 << c
            if forbidden & bit:
                continue
            colors[i] = c
            a = 0
            m = v
            while m:
                if m & 1:
                    label_used[a] |= bit
                m >>= 1
                a += 1
            if dfs(i + 1):
                return True
            a = 0
            m = v
            while m:
                if m & 1:
                    label_used[a] &= ~bit
                m >>= 1
                a += 1
            colors[i] = -1
        return False

    return colors if dfs(0) else None


# ---------- witness verification ----------

def verify(path, enum_check):
    t0 = time.time()
    with open(path) as f:
        header = f.readline().strip()
        if not header.startswith("#EFLW1 n="):
            print(f"FAIL: bad header: {header!r}")
            return 1
        n = int(header.split("=")[1])
        _, pair_count, pair_masks, _ = pair_tables(n)
        all_pairs = (1 << pair_count) - 1
        pair_mask_of_block = {}

        def block_pair_mask(mask):
            pm = pair_mask_of_block.get(mask)
            if pm is None:
                pm = 0
                for pid in range(pair_count):
                    lm = pair_masks[pid]
                    if lm & mask == lm:
                        pm |= 1 << pid
                pair_mask_of_block[mask] = pm
            return pm

        records = 0
        none_records = 0
        prev_family = None
        families = set() if enum_check else None
        for line in f:
            line = line.rstrip("\n")
            if not line:
                continue
            blocks_field, sep, colors_field = line.partition(":")
            if not sep:
                print(f"FAIL: record {records}: no ':' separator")
                return 1
            blocks = ([] if blocks_field == "" else
                      [int(x) for x in blocks_field.split(",")])
            # block validity: ascending, size>=3, pair-disjoint
            used = 0
            prev_b = -1
            for b in blocks:
                if b <= prev_b:
                    print(f"FAIL: record {records}: blocks not strictly ascending")
                    return 1
                prev_b = b
                if bin(b).count("1") < 3 or b >= (1 << n):
                    print(f"FAIL: record {records}: bad block {b}")
                    return 1
                pm = block_pair_mask(b)
                if pm & used:
                    print(f"FAIL: record {records}: blocks not pair-disjoint")
                    return 1
                used |= pm
            family = tuple(blocks)
            if prev_family is not None and family <= prev_family:
                print(f"FAIL: record {records}: family order not strictly increasing")
                return 1
            prev_family = family
            if families is not None:
                families.add(family)
            # canonical variables: blocks, then unused pairs ascending
            variables = list(blocks)
            rest = all_pairs & ~used
            p = 0
            while rest:
                if rest & 1:
                    variables.append(pair_masks[p])
                rest >>= 1
                p += 1
            if colors_field == "NONE":
                none_records += 1
                found = independent_colorable(n, variables)
                if found is not None:
                    print(f"FAIL: record {records}: marked NONE but the "
                          f"independent search found a coloring {found}")
                    return 1
                print(f"  record {records}: NONE confirmed uncolorable by "
                      f"independent search (family {blocks})")
            else:
                if len(colors_field) != len(variables):
                    print(f"FAIL: record {records}: coloring length "
                          f"{len(colors_field)} != #variables {len(variables)}")
                    return 1
                seen = [0] * n
                for i, ch in enumerate(colors_field):
                    c = ord(ch) - 48
                    if c < 0 or c >= n:
                        print(f"FAIL: record {records}: color out of range")
                        return 1
                    bit = 1 << c
                    m = variables[i]
                    a = 0
                    while m:
                        if m & 1:
                            if seen[a] & bit:
                                print(f"FAIL: record {records}: color {c} "
                                      f"repeated at label {a}")
                                return 1
                            seen[a] |= bit
                        m >>= 1
                        a += 1
            records += 1
    dt = time.time() - t0
    print(f"legality: {records} records checked, {none_records} NONE, "
          f"all legal ({dt:.1f}s)")
    if enum_check:
        t0 = time.time()
        enum_set = set(enum_families(n))
        dt = time.time() - t0
        print(f"pair-driven enumeration: {len(enum_set)} families ({dt:.1f}s)")
        if enum_set != families:
            only_enum = len(enum_set - families)
            only_wit = len(families - enum_set)
            print(f"FAIL: family sets differ (enum-only {only_enum}, "
                  f"witness-only {only_wit})")
            return 1
        print("completeness: witness family set == independent enumeration set")
    print("VERIFY OK")
    return 0


def main():
    mode = sys.argv[1]
    if mode == "verify":
        return verify(sys.argv[2], "--enum-check" in sys.argv[3:])
    if mode == "enum-list":
        n = int(sys.argv[2])
        with open(sys.argv[3], "w") as f:
            cnt = 0
            for fam in enum_families(n):
                f.write(",".join(str(x) for x in fam) + "\n")
                cnt += 1
        print(f"enum-list n={n}: {cnt} families")
        return 0
    if mode == "extract-families":
        with open(sys.argv[2]) as fin, open(sys.argv[3], "w") as fout:
            fin.readline()
            cnt = 0
            for line in fin:
                fout.write(line.split(":", 1)[0] + "\n")
                cnt += 1
        print(f"extract-families: {cnt} records")
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
