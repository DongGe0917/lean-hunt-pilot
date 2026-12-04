"""Erdos #64: compact C8 encoding (milestone 3) -- antipodal-pair cut.

*** EXACTNESS STATUS: REFUTED (2026-12-01, see 进展-03.md section 2). ***
This encoding is SOUND in one direction only: every satisfying model is
a genuinely C8-free graph (proof below). It is NOT complete: it can be
UNSAT on graphs with no C8, so its UNSAT is NEVER a verdict. Use only as
a heuristic probe whose SAT models (after independent verification) are
meaningful. Do not cite its UNSAT as an exclusion result.

CONSTRUCTION. A simple 8-cycle exists in G iff there is an unordered pair
{s,t} (the antipodal pair) carrying two internally vertex-disjoint paths
of length exactly 4 in G. For each pair {s,t} introduce cut variables
c^{st}_w (w not in {s,t}) with an at-most-one constraint, and for every
undirected length-4 path P = s-a-b-c-t in K_n the clause

    ( -x_sa v -x_ab v -x_bc v -x_ct v c_a v c_b v c_c ).

Soundness (models are C8-free): if G (the model's edge set) had a C8,
its antipodal pair {s,t} has two internally disjoint arcs P,Q fully
present in G; both clauses' edge literals are false, each clause needs a
true cut among its internal vertices, the internal sets are disjoint, so
>= 2 cut variables of the pair are true -- violating at-most-one.

Why completeness FAILS: it would require every family of present
length-4 s-t paths with no two disjoint to have hitting number <= 1.
That packing/hitting equality is FALSE for length-constrained paths
(Menger's theorem does not apply across layer copies of one vertex):
explicit gap instances exist in general graphs, subcubic graphs, and
even cubic graphs (random cubic graphs: 237/5000 contain a gap pair;
see test_c8layer.py T2 failures and agree_m3.py G2 exhibits).

Counts (exact formulas; measured values are asserted in test_c8layer.py):
  pairs            C(n,2)
  cut variables    C(n,2) * (n-2)
  path clauses     C(n,2) * (n-2)(n-3)(n-4)/2
    n=12: 23,760   (naive subset C8 layer: 1,247,400)
    n=20: 465,120  (naive subset C8 layer: 317,521,800)
    n=30: 3,393,000

The layer is purely static. In the full pipeline (run_cubic2.py) the base
is: degree constraints + ALL C4 clauses preset (as in milestone 2) + this
C8 layer + symmetry-breaking units; lengths 16/32 remain with the CEGAR
loop, exactly as before.
"""
from itertools import permutations

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

import eg64
import satenc


def c8_layer_counts(n):
    """Closed-form counts for the compact C8 layer (path clauses exact;
    cut variables exact; AMO clauses depend on the seqcounter encoding)."""
    from math import comb
    pairs = comb(n, 2)
    return {
        "pairs": pairs,
        "cut_vars": pairs * (n - 2),
        "path_clauses": pairs * (n - 2) * (n - 3) * (n - 4) // 2,
    }


def build_c8_layer(n, var, pool):
    """Append the compact C8 layer clauses. `pool` is an IDPool positioned
    after all previously used variables. Returns (clauses, stats) and
    advances the pool. Deterministic: pairs in lex order, internal triples
    in itertools.permutations order with the a<c reversal dedup."""
    clauses = []
    cut_vars_total = 0
    amo_clauses = 0
    path_clauses = 0
    for s in range(n):
        for t in range(s + 1, n):
            W = [w for w in range(n) if w != s and w != t]
            cuts = {}
            for w in W:
                cuts[w] = pool.id()
                cut_vars_total += 1
            amo = CardEnc.atmost(lits=[cuts[w] for w in W], bound=1,
                                 vpool=pool, encoding=EncType.seqcounter)
            clauses.extend(amo.clauses)
            amo_clauses += len(amo.clauses)
            xs = var[s]
            xt = var[t]
            for (a, b, c) in permutations(W, 3):
                if a >= c:
                    continue  # reversal dedup: (a,b,c) ~ (c,b,a)
                clauses.append([-xs[a], -var[a][b], -var[b][c], -xt[c],
                                cuts[a], cuts[b], cuts[c]])
                path_clauses += 1
    stats = {"cut_vars": cut_vars_total, "amo_clauses": amo_clauses,
             "path_clauses": path_clauses,
             "layer_clauses": len(clauses)}
    return clauses, stats


def build_base2(n, min_deg=3, regular=None, with_c4=True, with_c8=True,
                symbreak=True):
    """Full static base for the milestone-3 pipeline. Deterministic order:
    degree clauses, C4 preset, compact C8 layer, symmetry-breaking units.
    The symmetry-breaking units are existence-preserving only when every
    feasible graph has deg(0) >= 3 (min_deg >= 3 or regular == 3); callers
    with min_deg < 3 must pass symbreak=False.
    Returns (clauses, var, top_var, stats)."""
    var, nvars = satenc.edge_var_factory(n)
    clauses, top = satenc.degree_clauses(n, var, nvars, min_deg,
                                         regular=regular)
    stats = {"vars_edge": nvars, "preset_c4": 0}
    if with_c4 and n >= 4:
        c = 0
        for cyc in satenc.all_cycles_kn(n, 4):
            clauses.append(satenc.cycle_clause(var, cyc))
            c += 1
        stats["preset_c4"] = c
    if with_c8 and n >= 8:
        pool = IDPool(start_from=top + 1)
        layer, lstats = build_c8_layer(n, var, pool)
        clauses.extend(layer)
        stats.update(lstats)
        top = pool.top
    if symbreak:
        for j in (1, 2, 3):
            clauses.append([var[0][j]])
    stats["clauses_total"] = len(clauses)
    stats["top_var"] = top
    return clauses, var, top, stats


def solve_compact(n, forbid, min_deg=3, regular=None, solver_cls=None):
    """One-shot solve of degree + (C4 subset preset if 4 in forbid)
    + (compact C8 layer if 8 in forbid). Only for forbid subset of {4,8};
    longer lengths belong to the CEGAR runner. Returns (adj or None,
    stats); a returned model is verified by the independent checker."""
    if solver_cls is None:
        from pysat.solvers import Glucose4
        solver_cls = Glucose4
    assert set(forbid) <= {4, 8}, "solve_compact handles forbid <= {4,8} only"
    clauses, var, top, stats = build_base2(
        n, min_deg=min_deg, regular=regular,
        with_c4=(4 in forbid), with_c8=(8 in forbid),
        symbreak=(regular is not None or min_deg >= 3))
    with solver_cls(bootstrap_with=clauses) as g:
        sat = g.solve()
        if not sat:
            return None, stats
        adj = satenc.model_to_adj(g.get_model(), var, n)
    assert eg64.is_counterexample(adj, n, forbid, min_deg=min_deg,
                                  regular=regular), \
        "compact-encoding model failed independent checker!"
    return adj, stats
