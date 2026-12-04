"""Erdos #64: SAT encodings for the counterexample search.

Two encodings, sharing the same degree-constraint core:
  (S) SUBSET encoding: one clause per potential forbidden cycle of K_n
      (clause = "not all edges of this cycle are present").
      Exact but the C_8 layer explodes combinatorially -> prototype/small n only.
  (C) CEGAR encoding: start from degree constraints only; solve; extract the
      candidate graph; enumerate ITS forbidden cycles exactly (eg64 DFS);
      add one blocking clause per realised cycle; repeat.
      Sound (every added clause excludes only graphs containing that cycle)
      and complete (a returned model is verified by the independent checker).

Symmetry breaking (both): vertex 0 has >= 3 neighbours in any counterexample;
relabel so they are 1,2,3 -> units x01 = x02 = x03 = True. Existence-preserving.
For the regular (cubic) lane the same units apply (deg(0) = 3 then forces
x0j = False for j >= 4 through the equals-3 constraint).
"""
from itertools import combinations, permutations

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose3

import eg64


def edge_var_factory(n):
    var = [[0] * n for _ in range(n)]
    nxt = 1
    for i in range(n):
        for j in range(i + 1, n):
            var[i][j] = var[j][i] = nxt
            nxt += 1
    return var, nxt - 1  # var matrix, number of edge variables


def all_cycles_kn(n, L):
    """All undirected simple cycles of length L in K_n, as vertex tuples:
    smallest vertex first, direction fixed (second < last). Count = C(n,L)*(L-1)!/2."""
    for S in combinations(range(n), L):
        s = S[0]
        rest = S[1:]
        for perm in permutations(rest):
            if perm[0] < perm[-1]:
                yield (s,) + perm


def cycle_clause(var, cyc):
    L = len(cyc)
    return [-var[cyc[i]][cyc[(i + 1) % L]] for i in range(L)]


def degree_clauses(n, var, nvars, min_deg=3, regular=None):
    """Cardinality constraints on incident edge variables per vertex.
    Returns (clauses, new top variable id)."""
    pool = IDPool(start_from=nvars + 1)
    clauses = []
    for v in range(n):
        lits = [var[v][u] for u in range(n) if u != v]
        if regular is not None:
            cnf = CardEnc.equals(lits=lits, bound=regular, vpool=pool,
                                 encoding=EncType.seqcounter)
        else:
            cnf = CardEnc.atleast(lits=lits, bound=min_deg, vpool=pool,
                                  encoding=EncType.seqcounter)
        clauses.extend(cnf.clauses)
    return clauses, pool.top


def build_subset_cnf(n, forbid, min_deg=3, regular=None, symbreak=True):
    var, nvars = edge_var_factory(n)
    clauses, _ = degree_clauses(n, var, nvars, min_deg, regular)
    ncyc = {}
    for L in forbid:
        c = 0
        for cyc in all_cycles_kn(n, L):
            clauses.append(cycle_clause(var, cyc))
            c += 1
        ncyc[L] = c
    if symbreak:
        for j in (1, 2, 3):
            clauses.append([var[0][j]])
    stats = {"vars_edge": nvars, "clauses_total": len(clauses), "cycles": ncyc}
    return clauses, var, stats


def model_to_adj(model, var, n):
    pos = set(l for l in model if l > 0)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if var[i][j] in pos:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return tuple(adj)


def solve_subset(n, forbid, min_deg=3, regular=None):
    clauses, var, stats = build_subset_cnf(n, forbid, min_deg, regular)
    with Glucose3(bootstrap_with=clauses) as g:
        sat = g.solve()
        if not sat:
            return None, stats
        adj = model_to_adj(g.get_model(), var, n)
    assert eg64.is_counterexample(adj, n, forbid, min_deg=min_deg, regular=regular), \
        "SAT model failed independent checker!"
    return adj, stats


def solve_cegar(n, forbid, min_deg=3, regular=None, max_rounds=100000,
                per_round_cap=20000, verbose=False, preset_c4=True, orbit=0,
                seed=64):
    """CEGAR loop. Returns (adj or None, info dict). Every SAT model is
    verified by the independent brute-force checker before being returned.
    preset_c4: pre-place ALL C4 clauses (cheap: 3*C(n,4)) as designed in
    进展-01 §3.2; the CEGAR loop then only handles lengths >= 8. Without the
    preset layer the loop wastes many rounds re-deriving C4 exclusions and
    candidate graphs stay dense (measured: n=14 did not finish in minutes)."""
    var, nvars = edge_var_factory(n)
    clauses, _ = degree_clauses(n, var, nvars, min_deg, regular)
    npreset = 0
    if preset_c4 and 4 in forbid:
        for cyc in all_cycles_kn(n, 4):
            clauses.append(cycle_clause(var, cyc))
            npreset += 1
    if True:  # symmetry breaking units
        for j in (1, 2, 3):
            clauses.append([var[0][j]])
    added = 0
    rounds = 0
    with Glucose3(bootstrap_with=clauses) as g:
        while rounds < max_rounds:
            rounds += 1
            if not g.solve():
                return None, {"rounds": rounds, "cycle_clauses_added": added, "preset_c4_clauses": npreset}
            adj = model_to_adj(g.get_model(), var, n)
            base_cycles = []
            for L in sorted(forbid):
                base_cycles.extend(eg64.find_cycles_of_length(adj, n, L, cap=per_round_cap))
            new_clauses = [cycle_clause(var, c) for c in base_cycles]
            if orbit > 0 and base_cycles:
                # The constraint set is closed under vertex relabelling: images of
                # a realised cycle under any permutation are equally valid clauses.
                # Adding random orbit images attacks the solver's habit of finding
                # near-isomorphic candidates round after round.
                import random as _random
                rng = _random.Random(seed + rounds)
                seen = {tuple(sorted(c)) for c in base_cycles}
                for _ in range(orbit):
                    perm = list(range(n))
                    rng.shuffle(perm)
                    for c in base_cycles:
                        pc = tuple(perm[v] for v in c)
                        key = tuple(sorted(pc))
                        if key not in seen:
                            seen.add(key)
                            new_clauses.append(cycle_clause(var, pc))
            if not new_clauses:
                # candidate has NO forbidden cycle: verify independently, then done
                assert eg64.is_counterexample(adj, n, forbid, min_deg=min_deg,
                                              regular=regular), \
                    "CEGAR candidate failed independent checker!"
                return adj, {"rounds": rounds, "cycle_clauses_added": added, "preset_c4_clauses": npreset}
            for cl in new_clauses:
                g.add_clause(cl)
            added += len(new_clauses)
            if verbose:
                print(f"  cegar round {rounds}: +{len(new_clauses)} clauses "
                      f"(total {added})")
    raise RuntimeError("CEGAR exceeded max_rounds")
