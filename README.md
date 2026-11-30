# Lean Hunt Pilot — Lean 猎题试点 (cumulative research repository)

*English first, 中文在后 (Chinese version below).*

**Authors:** DG-Industry & Muse-Zarcy

**Headline result (covering systems, phases 1–5): lcm > 11,486,474 by exact-rational certificates; all 23 candidates ≤ 10,000 kernel-certified in Lean.** The repository also carries the pilot's parallel lines — the Physlib Simple Pendulum period theorem (milestones 3–5, 6a and 6b — series complete, Lean kernel-certified), the Kummer-criterion finite-check foundation, and the EoP additivity study — each in its own directory below.

This repository is the cumulative release of the odd covering system project (Erdős–Selfridge conjecture, Erdős problem #7: no covering system with distinct odd moduli > 1 exists). **It is the merged cumulative edition: the contents of the original phase-1 repository (`odd-covering-bound-5m`) have been merged into this repository, which is now self-contained and carries the complete materials of all five phases** — including the phase-1 `lean945` project, the `verify5m/` independent re-verification, the phase-1 certificate records and progress reports, and the first practice batch. Phase 1 excluded every candidate lcm ≤ 5,000,000 and kernel-certified the case N = 945 in Lean; phase 2 raised the seamless bound to 6,891,884 and proved that the remaining breakpoint N = 6,891,885 is a limit of the certificate framework then in use; phase 3 broke that breakpoint with a new method and completed the Lean certification of all candidates ≤ 10,000; **phase 4 pushed the computation to 2·10⁷, raised the seamless bound to 11,486,474, and isolated exactly two breakpoints that the current framework provably cannot close (details below). Phase 5 (this update) attacked the first breakpoint with a new SAT encoding — the main run was interrupted by a machine replacement and is sealed undecided, so the bound is unchanged and both breakpoints remain open — and extended the parallel lines (pendulum milestone 4; the Kummer-criterion finite-check foundation).**

*Version note on the name: this repository was renamed on 2026-11-29 from `odd-covering-bound-10m` (a phase-3 name, when the bound stood at 10⁷) to `lean-hunt-pilot`, after the bound moved to 11,486,474 and three further work lines joined the repository. Old links redirect automatically. The phase-1 snapshot repository `odd-covering-bound-5m` keeps its name — it is frozen at the phase-1 bound and the name is accurate for it.*

The phase-4 update added two parallel lines of the same pilot programme as separate directories: `pendulum/` (the Physlib Simple Pendulum period theorem, formalised in Lean — milestone 3 in phase 4, milestone 4 added in phase 5, milestone 5 in phase 6) and `eop/` (the equal-correlation family for entanglement-of-purification additivity: numerical roadmarks, a proved reduction lemma, a precise blocker list, and a Lean formalisation of the Gram-spectrum algebra). Phase 5 adds a third directory, `kummer/` (the finite-check foundation for Kummer's criterion, from the lefttosolve practice line). These lines are independent of the covering-system result; see their sections below.

## Main result — and exactly what it is (and is not)

**Result.** Every density-sieve candidate N ≤ 11,486,474 (there are 23,758 of them) is excluded. Hence any covering system with distinct odd moduli > 1 must satisfy

$$\operatorname{lcm} > 11{,}486{,}474.$$

The exclusion is by explicit **exact-rational certificates** (Python `fractions`), each independently re-verified by a separate codebase; see the ledger below. **This bound is not formalised in Lean and carries no kernel certificate** — the Lean results cover only N ≤ 10,000 (next section) and must not be conflated with it.

| Range | Candidates | Conclusion | Evidence level |
|---|---|---|---|
| lcm ≤ 10,000 | 23 | all excluded | **Lean kernel certification** (phase-1 `lean945` + phase-3 `lean-batch`) |
| lcm ≤ 6,891,884 | 14,134 | all excluded | exact-rational CRT capacity certificates (levels 1–3) + independent re-verification |
| N = 6,891,885 (phase-2 breakpoint) | 1 | excluded | case-split + weighted-counting exact certificate + independent re-verification |
| (6,891,885, 10⁷] | 6,526 | all excluded | exact-rational certificates + independent re-verification |
| (10⁷, 2·10⁷] (phase 4) | 20,836 | 20,834 excluded; **2 open** (11,486,475 and 12,837,825, see below) | exact-rational certificates (levels 1–3 + case-split variants) + independent re-verification |
| **lcm ≤ 11,486,474 total** | **23,758** | **all excluded — no odd distinct-moduli covering system** | certificate level (except ≤ 10,000, which is kernel-certified) |
| (context) lcm ≤ 2·10⁷ | 41,497 | all excluded except the 2 breakpoints above | certificate level + independent re-verification |

How the bound was built. A folklore density obstruction forces any such lcm to be an odd "abundant-type" integer (Σ_{d|L, d>1} 1/d ≥ 1); the candidates are exactly those integers. Level 1 is the CRT capacity certificate of Mian–Siddique (Theorem 4.4 of arXiv:2607.25628); level 2 replaces the crude patch bound by the exact maximum intersection with the forced-uncovered set; level 3 enumerates per-prime local configurations over all prime powers. Levels 1–3 clear everything up to 6,891,884 and everything above the phase-2 breakpoint up to 10⁷. In phase 4 the same pipeline processed the 20,836 candidates in (10⁷, 2·10⁷]: level 2 excluded 20,818, level 3 a further 10 of the remaining 18, and the case-split certificate variant of phase 3 (translation-symmetry case split + tower refinement + LP-proposed, exactly verified weights) closed 6 more. Exactly two candidates survive everything:

**The two phase-4 breakpoints (open).**

- **N = 11,486,475** = 3³·5²·7·11·13·17 — best level-2 margin −300091/2073600 ≈ −0.145; best level-3 margin −31187/340480 ≈ −0.092.
- **N = 12,837,825** = 3³·5²·7·11·13·19 — best level-2 margin −303377/2332800 ≈ −0.130; best level-3 margin −28361/383040 ≈ −0.074.

Both were attacked with the full case-split machinery: for 11,486,475 the split tree has 360 nodes / 150 open tower leaves, of which strengthened variants (true-sum LP, a mod-25 case split, alternating two-prime weights) closed 126, and a joint A⁽³⁾×A⁽⁵⁾ weight LP closed 0 of the remaining 24; for 12,837,825, 78 of 90 open leaves closed and the joint LP closed 0 of the remaining 12. The surviving leaves are concentrated in the cases where the used-prime set U is (nearly) all six primes, and there is a structural reason they cannot be closed by these means: on a full-prime leaf the local data at *every* prime is already completely explicit, so **no case distinction remains to split**, and a symmetrisation argument (averaging over the unit groups at the exponent-1 primes does not increase any patch's maximal fibre sum) shows that the joint LP's search space — joint (3,5)-weight table × uniform weights elsewhere — already contains the theoretical optimum of *any* weighted counting on that leaf. The joint-LP optima on the surviving leaves are 12449/12288 ≈ 1.0131 and 169611/163840 ≈ 1.0352 (for 11,486,475) and 20857/20480 ≈ 1.0184 (for 12,837,825, mod-25 class 1) — all ≥ 1. **Honest status: the two breakpoints are in-principle unexcludable inside the "case-split + weighted counting" framework; the LP-optimality step of that statement is solver-grade evidence (weights and values are re-verified in exact rational arithmetic, but the optimality certificate itself rests on the LP solver and the symmetrisation argument), not an exact-rational certificate.** Closing them needs a method outside counting arguments. This phase therefore stops at the clean bound 11,486,474 rather than claiming 2·10⁷. Full details: `covering-system/进展-06.md` (Chinese).

**Update — exact dual certificates (`covering-system/dualcert/`).** The LP-optimality step above has since been upgraded to exact-rational certificate grade: the joint-LP optima of the two breakpoints' open sub-states are now pinned by explicit **dual certificates**. For N = 11,486,475, the 25unused and 25class0 sub-states have optimum exactly 12449/12288 ≈ 1.0131 and the 25class1 sub-state exactly 169611/163840 ≈ 1.0352; for N = 12,837,825, the (unique open) 25class1 sub-state has optimum exactly 20857/20480 ≈ 1.0184. Each certificate pairs the exactly verified primal weights with dual variables y ≥ 0 satisfying the level caps and covering constraints, with the strong-duality identity Clev[0,0] + μ = V holding exactly — so no admissible weight table does better, by weak duality, in exact rational arithmetic. An independent verifier written from scratch (`dualcert_verify.py`, standard library only) re-derives all leaf data from N, compares it against the certificates verbatim, and re-checks primal feasibility and attainment, dual feasibility and the identity: **4/4 PASS**, and a tampered-μ negative control is correctly rejected. Scope, stated plainly: this upgrades only the *framework-limit argument* — **the two breakpoints remain open, no new candidate is excluded, and the seamless bound is unchanged (lcm > 11,486,474)**. Full report: `covering-system/dualcert/进展-dual.md` (Chinese).

**The phase-3 breakpoint, and how it fell.** Phase 2 proved that N = 6,891,885 = 3⁴·5·7·11·13·17 cannot be excluded inside the level-3 framework: its exact worst-case patch sum is 211973/209920 > 1, the per-prime ρ̄ relaxation is lossless on this instance, and all 511 forcing subfamilies were swept (details in `covering-system/进展-04.md`). The phase-3 certificate steps *outside* that framework in two moves:

1. **Case split by translation symmetry.** A translation t can be prescribed independently at each prime (CRT), so every used prime modulus can be normalised to class 0 simultaneously. Splitting on the set U ⊆ {3,5,7,11,13,17} of used primes gives 64 cases; the level-3 capacity computation closes 62. The two survivors are then split further using the residual translation freedom modulo 3, 9, 27, 81 (8 / 40 / 224 nodes), converging to exactly 40 "tower" branches in which the mod-3⁴ configuration is fully determined (the worst-case signature |A| = 41, g = (41,27,9,3,1)).
2. **Non-uniform weighted counting.** On each tower branch, product weights on the 41 points of the 3-part are found (proposed by an LP solver, *verified in exact rational arithmetic*) making the weighted capacity sum < 1: all 40 branches close, the worst weighted sum being 720707/737280 ≈ 0.9775, i.e. margin +16573/737280 ≈ +0.0225.

The certificate (`covering-system/results/sat_N6891885_certvariant.json`, produced by `sat6891885_certvariant.py`) was re-verified end-to-end by an independent bitmask implementation (`covering-system/verify-sat/`): every ρ table, all 64 stage-1 case sums, all 8/40/224 node sums of stages 2–4, and all 40 stage-5 weight sets agree verbatim (`all_checks_ok: true`); small-N controls show no false exclusions (N = 12, which does have a covering, is not excluded). The phase-2 framework-limit statement stands as a statement *about that framework*; the new certificate uses ingredients outside it.

**Independent verification (all phases).** Each phase's computation was re-checked by a separately written codebase sharing no code with the search pipeline: candidate lists recomputed from scratch with zero set difference (10,175 up to 5·10⁶; 10,486 in the new range of phase 2; 20,836 in the new range of phase 4, cumulative 41,497 up to 2·10⁷), and every recorded certificate recomputed with margins agreeing verbatim — phase 1: 10,211/10,211; phase 2 new range: level 2 10,486/10,486, level 3 12/12; phase 3 breakpoint: full agreement as above; **phase 4 (`covering-system/verify20m/`): level-2 certificates 20,836/20,836, level-3 10/10, case-split variant files 8 checked with the 6 claimed exclusions confirmed closed, and the set of not-excluded candidates confirmed to be exactly {11,486,475, 12,837,825}** (100% agreement throughout).

**SAT line (phases 3 and 5): solver-grade cross-checks only.** Every SAT verdict below is a *solver conclusion* — neither a Lean kernel certification nor an exact-rational certificate — and is labelled separately wherever it appears. No conclusion in this repository rests on SAT.

*Phase 3 (E-INT encoding).* The first encoding (`covering-system/sat6891885.py`, design notes in `sat6891885_encoding.md`) was validated on controls — N = 12 SAT with a verified covering, 45 and 105 UNSAT, 945 UNSAT in 1081 s, consistent with the earlier Boolean encoding — but the main run for 6,891,885 did not finish building its model within the allotted time and is **sealed as undecided** (status in `covering-system/results/sat_6891885_status.json`). The root cause was the encoding itself: it materialised one clause per leaf at ≈ 82 leaves/s (575,000 of 6,891,885 leaves built in 7,031 s), never reaching the solver.

*Phase 5 (E-CEGAR encoding, `covering-system/sat_cegar.py`; full report `covering-system/进展-07.md`).* The new encoding removes the bottleneck by never materialising leaf clauses: the master problem carries only CRT projection variables with consistency and downward-closure clauses, and covering clauses are generated lazily — each candidate assignment is checked for exact coverage over the full leaf space by integer bitsets (≈ 1 s per check at N = 6,891,885), and only genuinely uncovered leaves generate a clause. The effective leaf-processing rate is 10⁶–10⁷ leaves/s (4–5 orders of magnitude above E-INT), and the master problem for the breakpoint (8,591 variables, 79,933 clauses) builds in seconds. Validation, before any breakpoint run:

- **Small-N audit, 9/9:** an independent backtracking decider (`covering-system/sat_cegar_audit.py`) agrees case by case — N = 12/24/36 SAT (the N = 12 solution independently verified as a genuine covering), 45/105/135/189/225/315 UNSAT.
- **945 regression:** UNSAT in 77–102 s (Glucose4; the phase-1/3 encodings took 435 s and 1081 s), independently reproduced by a second solver (Glucose3, 160 s, with identical iteration/leaf/clause counts: 3 iterations, 256 leaves, 9,571 clauses). Both case CNFs are included for independent re-checking (`covering-system/results/sat_N945_cegar_caseA.cnf`, `sat_N945_cegar_caseB.cnf`).
- **6,891,885 regression:** did **not** reproduce UNSAT within a 2,700 s budget — case A reached iteration 3 (512 leaves, 422,942 clauses, 89,647 variables) still open — and is sealed UNKNOWN with the full three-attempt record in `covering-system/results/sat_N6891885_cegar_final.json`. That N is already excluded by the phase-3 exact-rational certificate, so no existing conclusion is affected; the pre-breakpoint gate was met via the small-N controls and the modelling-rate improvement instead.

Four genuine bugs were found and fixed en route (an unsound prime-power projection clause family, caught by the N = 12 control; a quadratic big-integer division freeze in the checker; a missing `clear_interrupt` producing false UNKNOWNs; retry chains overrunning the total budget) — all recorded in `进展-07.md` §2.1.

*Breakpoint main run (N = 11,486,475): interrupted, sealed UNKNOWN.* The run was launched detached (nohup) on 2026-11-28 with a 10,800 s budget. Its last checkpoint — case A, iteration 4: 768 leaves, 584,509 clauses, 155,279 variables, 118.1 s elapsed (status file included as `covering-system/results/sat_11486475_status.json`) — shows normal progress, but the machine was then replaced (VM swap) and the process died before writing any final record, case CNFs, or log output. The outcome is therefore **UNKNOWN by interruption, not a solver verdict**: the breakpoint was **not** excluded, no candidate covering was produced, **the seamless bound is unchanged (lcm > 11,486,474), and both breakpoints remain open**. A conclusion requires a re-run in a stable environment.

**Positioning — please read before citing.** Larger bounds have been *claimed* in unrefereed venues: a preprint posted on the Erdős Problems forum claims no lcm below **11,486,475**, and M. Schroeder's Zenodo preprints claim ω(L) ≥ 9, hence L ≥ 9.7×10⁹. Neither claim is peer-reviewed or, to our knowledge, independently verified. Note the precise relationship to the forum claim: its asserted threshold is exactly 11,486,475, and the first candidate it leaves unproven is that same number — which is precisely our first breakpoint. What this repository adds is that **everything strictly below that threshold is now excluded by explicit, individually re-checkable exact-rational certificates with a full independent re-verification**; the forum preprint's own argument for the range below 11,486,475 is not accompanied by per-candidate certificates of this kind, to our knowledge. This result is presented as an independently re-checked per-candidate exact-rational exclusion — *not* as an unconditional record.

## Lean milestone: all 23 candidates ≤ 10,000 are kernel-certified

Separate from the certificate-level bound above, the small cases are now fully formalised:

- **N = 945** (phase 1): `covering-system/lean945/` in this repository. Main theorem `Cover945.no_odd_covering_lcm_dvd_945`, together with the general capacity-exclusion lemma (`capacity_exclusion`) of which the 945 case is an instantiation. This is an *independent re-proof*, not a first proof: Mian–Siddique (arXiv:2607.25628) already kernel-certified the exclusion of all candidates below 10⁴, including 945; its value here is the reusable general lemma and the independent implementation.
- **The other 22 candidates** (phase 3): `covering-system/lean-batch/` in this repository. The counting/capacity modules are verbatim ports of the 945 development (namespace `CoverBatch`); the general lemma `capacity_exclusion` is reused unchanged, and each candidate N gets one file `LeanBatch/Cert<N>.lean` with main theorem `CoverBatch.no_odd_covering_lcm_dvd_<N>` of the same shape. Certificate data (pool, forcing set T, margin) were re-derived and checked in exact rational arithmetic by `gen_certs.py` before generation (e.g. N = 1575: T = {3,5,7}, margin 136/1575; smallest margin: N = 3465, 5/231).

Acceptance evidence: after deleting `.lake/build`, a clean serial rebuild of all modules succeeds (9 min 58 s, `build-clean.log`); the independent check file `AxiomsCheck.lean` reports (`axioms.txt`) that **all 22 main theorems depend on exactly [propext, Classical.choice, Quot.sound]** — no `sorry`, no `admit`, no `native_decide` anywhere in the project. (Build note: build the modules serially; parallel `decide`-heavy builds can exhaust memory on small machines.)

Scope reminder: the Lean certification reaches lcm ≤ 10,000 only. Everything above 10,000 in this repository is exact-rational certificate level, not kernel-checked.

## Parallel line: Simple Pendulum milestones 3 + 4 + 5 + 6a + 6b (Physlib)

`pendulum/` contains working copies of five new files written for the upstream Physlib project — `Descent.lean`, `Quadrature.lean`, `EllipticSubstitution.lean`, `Periodicity.lean` and `GlobalSolution.lean`, whose upstream paths are `Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Descent.lean` and its siblings — together with their progress reports (`pendulum/进展-02.md`, `pendulum/进展-03.md`, `pendulum/进展-04.md`, `pendulum/进展-05.md`, `pendulum/进展-06.md`, Chinese) and a README note. **None has been submitted upstream.** They complete **milestones 3, 4, 5, 6a and 6b** of the Simple Pendulum period theorem ($T = 4\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$) in the sense of the TODO in upstream `PeriodFormula.lean` — the milestone series is complete.

**Milestone 3** (phase 4): the quarter period as the first hitting time of θ = 0 for the motion released from rest. In detail (604 lines, 23 declarations, all `lemma`, no `sorry`): the angle is strictly antitone on $[0, \mathrm{quarterPeriod}]$ with negative angular velocity before arrival (descent monotonicity), and the set of positive zeros is nonempty with its infimum as its least element (`isLeast_quarterPeriod`). Acceptance: builds against upstream master `1c3c16e` under Lean 4.36.0 (6669 jobs); `#print axioms` for the 11 main declarations gives exactly [propext, Classical.choice, Quot.sound].

**Milestone 4** (phase 5): the quarter period as a definite integral, $\mathrm{quarterPeriod}\ \theta = \sqrt{\ell/(2g)} \int_0^{\theta_0} (\cos u - \cos\theta_0)^{-1/2}\,du$ (main result `quarterPeriod_eq_integral` in `Quadrature.lean`, 580 lines, 14 lemmas; statement aligned verbatim with the TODO skeleton). The proof takes the square root of the energy first integral along the descent, proves integrability of the singular integrand by the comparison estimate $\cos u - \cos\theta_0 \ge c\,(\theta_0 - u)$ with an explicit constant, and performs the time-to-angle change of variables on a truncated descent first — Mathlib has no improper-integral substitution lemma for singular endpoints — before letting the truncation tend to zero. Acceptance: module build succeeds (6671 jobs in the dependency closure), the file itself with zero errors and zero warnings; `#print axioms` for the 6 main declarations gives exactly [propext, Classical.choice, Quot.sound]; no `sorry`, no `native_decide`. (Verification scope, as for milestone 3: target module + dependency closure; full-repo build and `lint_all` not run.) **Milestone 5** (phase 6): the elliptic substitution $\sin(\theta/2) = \sin(\theta_0/2)\sin\varphi$ turns the integral into $\mathrm{quarterPeriod}\ \theta = \sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$ with $K$ = `Real.completeEllipticK` (main result in `EllipticSubstitution.lean`, 566 lines, 1 definition + 15 lemmas; the constant chain $\sqrt{\ell/(2g)}\cdot\sqrt 2 = \sqrt{\ell/g}$ was audited on paper before proving). The substitution runs on truncated intervals and closes by $b \to (\pi/2)^-$, with convergence carried by milestone 4's integrability. Acceptance: module build succeeds (6677 jobs in the dependency closure), zero errors and zero warnings; `#print axioms` for the 8 main declarations gives exactly [propext, Classical.choice, Quot.sound]; no `sorry`, no `native_decide`. (Verification scope as before.) The formula side is now closed — $\mathrm{periodFormula} = 4 \cdot \mathrm{quarterPeriod}$ is a pure algebraic corollary. **Milestone 6a** (this update): the periodicity assembly, in `Periodicity.lean` (355 lines, 10 lemmas; report `pendulum/进展-05.md`). Given a global solution θ released from rest at θ₀, the motion is periodic with period `periodFormula θ₀` — `Function.Periodic θ (S.periodFormula θ₀ : Time)` (main result `periodic_periodFormula`), with `periodFormula_eq_four_mul_quarterPeriod` supplying the factor 4 from milestone 5. The proof adds the two solution symmetries milestones 1–2 lacked (time translation and negation of a solution are solutions) and applies the uniqueness theorem at the bottom crossing and at the half period to obtain half-period antisymmetry, used twice to close the full period. Acceptance: module build succeeds (6683 jobs in the dependency closure), the file itself with zero errors and zero warnings; `#print axioms` for all 10 declarations gives exactly [propext, Classical.choice, Quot.sound]; no `sorry`, no `native_decide`. (Verification scope as before.) **Milestone 6b** (this update): global existence, in `GlobalSolution.lean` (549 lines, 10 declarations; report `pendulum/进展-06.md`). Section A proves the general assembly the 6a scoping had found missing in Mathlib (which formalises only local existence): for any globally Lipschitz vector field on a complete normed space, an integral curve through any initial point exists for all time, and is smooth when the field is. The Picard step length depends only on the Lipschitz constant, never on the base point, so extension is a finite induction over $[-(nh), nh]$ and no blow-up alternative arises — the energy a priori bound envisaged in the scoping turned out unnecessary. Section B instantiates the pendulum phase vector field (`exists_global_solution`: a global solution through any initial angle and angular velocity), and the assembly theorem `exists_periodic_of_amplitude` discharges 6a's hypothesis exactly as scoped: for every $\theta_0 \in (0, \pi)$ there is a solution released from rest at $\theta_0$, and it is periodic with period `periodFormula θ₀`. Acceptance: module build succeeds (6685 jobs in the dependency closure), the file itself with zero errors and zero warnings; `#print axioms` for all 10 declarations gives exactly [propext, Classical.choice, Quot.sound]; no `sorry`, no `native_decide`. (Verification scope as before.) **With 6b, milestones 1–6 of the Simple Pendulum period theorem are complete: the period formula and the unconditional periodicity of the motion are both kernel-certified.**

## Parallel line: entanglement of purification on the equal-correlation family

`eop/` concerns the two-qubit classical family $\rho_t = (1-t)\,I_4/4 + t\,\rho_{\mathrm{perf}}$, $t \in [0,1]$ (joint distribution $p_{ij} = (1 + t(-1)^{i+j})/4$), and the question whether $E_P(\rho_t^{\otimes 2}) = 2 E_P(\rho_t)$ at von Neumann order $\alpha = 1$. The general additivity question for EoP is claimed disproved at $\alpha < 1$ by an unrefereed 2026 preprint (NBK26), whose mechanism provably does not occur on this symmetric family; the single-copy closed form $E_P(\rho_t) = h_2((1+\sqrt{1-t^2})/2)$ used here is Theorem 1 of that same unrefereed preprint and is flagged as such wherever it is used. Status, stated plainly:

- **No counterexample found — and counterexamples are now excluded numerically by two independent routes to the 10⁻⁶ level** (at the tested points t ∈ {0.5, 0.6, 0.9}): (i) direct optimisation over general unitaries U(16) finds gaps within floating-point noise (≲ 4.4×10⁻¹⁶); (ii) a convex data relaxation (R) of the purification Gram data is *numerically tight* on this family — after polishing to strictly feasible points (violations ≲ 10⁻¹³), every tested point has entropy ≥ the target 2E₁. These are numerical roadmarks, **not** proofs.
- **The proof is not complete.** What is proved: a per-copy reduction lemma (the single-copy marginal of any two-copy (R)-feasible datum is represented by single-copy (R)-feasible data). The precise remaining blockers are listed in `eop/进展-03.md`: the core one is the **concavity lower bound** — the entropy is concave in the data, so convex duality gives upper bounds, not lower-bound certificates; what is missing is an extreme-point classification of the (R) feasible set under this family's symmetry, or a family-specific spectral (weak-majorisation) inequality. Also open: an analytic single-copy (R1) lower bound, and quantitative control of the conditional mutual information in the reduction route.
- **Lean scope (limited, stated exactly):** `eop/lean/` formalises only the **finite algebraic core of the Gram spectrum** — for the Gram matrix $G(s) = \frac12\big(\begin{smallmatrix}1&s\\ s&1\end{smallmatrix}\big)$, its trace, determinant and eigenpairs, the four eigenpairs of $G(s)^{\otimes 2}$, their orthogonality, and the rational specialisation s = 4/5 (spectra {9/10, 1/10} and {81/100, 9/100, 9/100, 1/100}). All 12 theorems check out with `#print axioms` = exactly [propext, Classical.choice, Quot.sound] (`eop/lean/axioms.txt`). **Entropy and EoP themselves are not formalised** — Mathlib has no usable von Neumann entropy API, and none was improvised.

## Practice formalisations, batch 1 (lefttosolve)

`lefttosolve/` (merged in from the phase-1 repository) collects five groups of Lean proofs of **known results**, produced as exercises against problems listed on [lefttosolve.com](https://lefttosolve.com) (statements read from the public pages only; nothing was submitted there by this project):

1. The exact numerator of the Bernoulli number $B_{32}$ and $37 \mid (\mathrm{bernoulli}'\,32).\mathrm{num}$ — the key computation step behind "37 is irregular".
2. The finite instances of the right-hand side of Kummer's criterion for every regular prime $p < 37$ ($p \in \{5,7,11,13,17,19,23,29,31\}$).
3. Erdős problem 366, known witness $n = 8$ (a 3-full / 2-full adjacent pair statement).
4. Erdős problem 366, variant `three_two`: Golomb's witness $12167 = 23^3$.
5. A bounded negation variant of Erdős 366 `weaker`: no adjacent 3-full pair with first element in $1..200$ (proved by `native_decide`; uses `Lean.ofReduceBool`, as recorded in the sources).

An unfinished attempt at `¬IsRegularPrime 37` itself is included for the record (`lefttosolve/proj/LeftToSolve/RegularPrimes37Attempt.lean`); it contains `sorry` and is **not** a proof — Kummer's criterion is not in Mathlib. Full audit trail: `lefttosolve/选题单.md` and `lefttosolve/进展-L.md` (Chinese).

## Practice formalisations, batch 2 (lefttosolve)

`lefttosolve-batch2/` (carried over from phase 2) contains a second batch of Lean 4 exercises against problems listed on lefttosolve.com (statements and open-status read from the public pages/API only; nothing was submitted anywhere). Of five step-level targets attempted:

- **Completed (1):** `Green70.green_70.variants.five_visible`, step R1.H2 — every nonempty finite planar point set has a collinear 1-subset. Proof: `Batch2/Green70Step.lean`, theorem `green70_five_visible_R1_H2`; `#print axioms` = [propext, Classical.choice, Quot.sound] (independently re-checked). No `native_decide`, no `sorry`.
- **Attempt archived, not a proof:** `Erdos672.erdos_672.variants.oblath` (Obláth) — definitions ported and elaborated, proof route mapped (the remaining case reduces to x⁴+z⁴=2y⁴ and Fermat-style descent), but `Batch2/Erdos672Attempt.lean` contains `sorry` and is explicitly **not** counted as a result.
- Three further targets were analysed and not started, with reasons recorded; see `lefttosolve-batch2/进展-L2.md` for the full audit trail.

## Practice line, phase 5: Kummer's criterion — the finite-check foundation

`kummer/` is a standalone Lean project (Mathlib v4.36.0) laying the foundation for **Kummer's criterion** — `IsRegularPrime p ↔ ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num`, an open problem listed on lefttosolve.com (statement from google-deepmind/formal-conjectures; not in Mathlib). This phase deliberately does not attack the criterion itself; it completes the right-hand side (RHS) and maps what the proof of the equivalence still needs. Full report: `kummer/进展-L3.md` (Chinese); summary note: `kummer/README.md`.

- **One general finite-check theorem:** `kummerRHS_iff_check (p : ℕ) : KummerRHS p ↔ kummerCheck p = true` holds for *every* `p`, so any concrete prime's RHS is now this theorem plus a single kernel `decide`, replacing batch 1's per-prime hand proofs. A statement audit (8 items) confirms the upstream statement matches the textbook criterion (with `Even k` load-bearing, and a fidelity note that LHS transcriptions must keep the `[Fact p.Prime]` argument).
- **Computation layer:** the natural ℚ-valued Bernoulli DP was proved correct but turned out to be kernel-unevaluable — the Lean kernel cannot reduce `Rat.add`/`Rat.mul` at all — so the project rerouted to an integer-pair DP (`bernoulli'_num_eq_int`), using only kernel-reducible ℤ/ℕ arithmetic.
- **New kernel-certified instances:** RHS true for **p = 41, 43, 47** (new), alongside the recovered batch-1 range (5–31), the vacuous boundary cases p = 2, 3, the recovered ¬RHS(37) (witness k = 32), and a new **¬RHS(59)** (witness k = 44; 59 is the next irregular prime after 37). All 17 headline theorems report `#print axioms` = exactly [propext, Classical.choice, Quot.sound]; no `sorry`, no `native_decide`, no `Lean.ofReduceBool`.
- **The criterion itself is not near-term reachable:** its proof needs three bridges absent from Mathlib — (i) the h⁻ formula (relative class number via L(1, χ) and generalised Bernoulli numbers B_{1,χ}, both absent), (ii) the congruence step translating h⁻ divisibility into Bernoulli-numerator divisibility, and (iii) the h⁺ side via the cyclotomic-unit index theorem (only basic cyclotomic units exist). Stickelberger and Herbrand–Ribet are likewise absent. The RHS side is now completely parameterised, so if any bridge lands, the class-number side can be attached to it.

## How to reproduce

Requirements: Python 3 with `fractions` (standard library); `z3-solver` for the LP proposals inside the case-split certificates and the optional SAT cross-checks; `python-sat` (Glucose4/Glucose3) for the phase-5 E-CEGAR line. Lean projects need Lean 4.36.0 + Mathlib (`lake exe cache get`, then `lake build`). The EoP numerics need `numpy`/`scipy` and `mpmath`.

```bash
cd covering-system
python3 search.py            # density sieve / candidate enumeration + verifier self-test
python3 crt_capacity.py      # level-1 certificates (reproduces the ≤10^4 exclusion)
python3 crt2_capacity.py     # level-2 certificates
python3 crt3_capacity.py     # level-3 certificates
python3 crt2_push.py         # push to 5·10^6 (writes results/*.jsonl)
python3 push10m.py           # phase-2 push to 10^7 (breakpoint left open there)
python3 sat6891885_certvariant.py   # phase-3 breakpoint certificate
python3 push20m.py           # phase-4 push over (10^7, 2·10^7] (levels 1–2)
python3 crt3_pass20m.py      # phase-4 level-3 pass on the survivors
python3 certvariant_generic.py      # phase-4 case-split variant (generic form)
cd verify5m && python3 vfy_certs.py   # independent re-check of the ≤5·10^6 certificates
cd ../verify10m && python3 vfy_certs10m.py  # independent re-check of the phase-2 range
cd ../verify-sat && python3 vfy_cert6891885.py  # independent re-check of the breakpoint certificate
cd ../verify20m && python3 vfy_sieve20m.py && python3 vfy_certs20m.py  # phase-4 re-checks
python3 sat_cegar.py          # phase-5 E-CEGAR encoding: controls + 945 regression (see 进展-07.md)
python3 sat_cegar_audit.py    # 9-case cross-audit vs the independent backtracking decider
cd ../kummer && lake build    # Kummer finite-check foundation (Lean 4.36.0; see kummer/README.md)
```

The pendulum files build inside a Physlib checkout with `Descent.lean` / `Quadrature.lean` placed at their upstream paths: `lake build Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Quadrature`.

Recorded outputs live in `covering-system/results/` (one JSON object per candidate: certificate family, margin as an exact fraction, verdict).

## Repository layout

| Path | Contents |
|---|---|
| `covering-system/crt*_capacity.py`, `crt2_push.py`, `push10m.py`, `crt3_pass10m.py` | certificate engines (levels 1–3) and batch drivers (phases 1–2) |
| `covering-system/push20m.py`, `crt3_pass20m.py` | phase-4 batch drivers over (10⁷, 2·10⁷] (levels 1–2, then the level-3 pass) |
| `covering-system/certvariant_generic.py`, `certvariant_plus.py`, `certvariant_joint.py` | phase-4 case-split certificate variants (generic; plus: true-sum LP + mod-25 split + two-prime weights; joint: A⁽³⁾×A⁽⁵⁾ joint-weight LP) |
| `covering-system/search.py`, `crt_batch.py`, `crt_notes.md`, `命题与约束.md` | phase-1 density sieve / candidate enumeration, batch certificate runs, method notes and the formal problem statement with constraints C1–C8 (Chinese) |
| `covering-system/sat_search.py`, `cnf_search.py`, `sat_queue.py` | phase-1 SAT cross-check line (z3 pseudo-Boolean and CNF encodings; corroboration only, no conclusion rests on it) |
| `covering-system/crt3_flex.py`, `crt3x_exact.py`, `crt3x_sweep.py` | forcing-family subset sweep; exact worst-case computation behind the framework-limit result |
| `covering-system/sat6891885_certvariant.py` | phase-3 breakpoint certificate: translation-symmetry case split + weighted counting |
| `covering-system/sat6891885.py`, `sat6891885_encoding.md`, `workline1.md` | E-INT SAT encoding, design notes, phase-3 work log (SAT line sealed undecided) |
| `covering-system/sat_cegar.py`, `sat_cegar_audit.py` | phase-5 E-CEGAR lazy-clause SAT encoding and its independent backtracking cross-audit (solver-grade only) |
| `covering-system/results/` | per-candidate certificate records (jsonl/json), breakpoint certificates, SAT control results and run status (incl. phase 5: 945 case CNFs, the 6,891,885 regression record, the interrupted breakpoint run's last status checkpoint), logs |
| `covering-system/verify5m/` | phase-1 independent re-verification code and report (`验证报告.md`) for the ≤ 5·10⁶ range |
| `covering-system/verify10m/` | independent re-verification code and summaries for the phase-2 range |
| `covering-system/verify-sat/` | independent re-verification of the breakpoint certificate |
| `covering-system/verify20m/` | phase-4 independent re-verification: sieve recount (`sieve_diff20m.json`), certificate re-check (`cert_recheck20m_summary.json`, detail jsonl), code and logs |
| `covering-system/lean945/` | phase-1 Lean project kernel-certifying N = 945 (`axioms.txt`; report `进展-03A.md` inside) |
| `covering-system/lean-batch/` | Lean project certifying the 22 candidates ≠ 945 up to 10,000 (`axioms.txt`, `batch_status.md`, `gen_certs.py`) |
| `covering-system/进展-01.md`, `进展-02.md`, `进展-03B.md`, `进展-04.md`, `进展-05.md`, `进展-06.md`, `进展-07.md` | full progress reports for phases 1–5 (Chinese; the phase-3A Lean report is `lean945/进展-03A.md`) |
| `pendulum/` | Simple Pendulum milestones 3 + 4 + 5 + 6a + 6b (series complete): `Descent.lean`, `Quadrature.lean`, `EllipticSubstitution.lean`, `Periodicity.lean`, `GlobalSolution.lean` (working copies of the upstream-path files), README note, `进展-02.md`, `进展-03.md`, `进展-04.md`, `进展-05.md` and `进展-06.md` reports (Chinese) |
| `covering-system/dualcert/` | exact-rational dual certificates pinning the joint-LP optima of the two phase-4 breakpoints' open sub-states (framework-limit argument upgraded to certificate grade; the breakpoints themselves remain open), generator + from-scratch independent verifier, `进展-dual.md` report (Chinese) |
| `kummer/` | Kummer's criterion, phase 1 (finite-check foundation): standalone Lean project (`Kummer/*.lean`, `Axioms.lean` audit), README note, `进展-L3.md` report (Chinese) |
| `eop/` | EoP equal-correlation family: `进展-03.md` report (Chinese), `scan_family.py` + `family_scan.json` (high-precision values and U(16) optimisation), `relax.py` + `relax_results.json` (relaxation (R) tightness diagnostics), `lean/` (Gram-spectrum algebra formalisation, `axioms.txt`) |
| `lefttosolve/` | practice batch 1 Lean project (`proj/`, sources only), `选题单.md` selection audit and `进展-L.md` full report (Chinese) |
| `lefttosolve-batch2/` | practice batch 2 Lean project (sources only), `进展-L2.md` full report (Chinese) |

This repository is self-contained: the phase-1 materials (the original sieve/SAT scripts, `lean945/`, `verify5m/` sources, the ≤ 5·10⁶ certificate records, and progress reports 01–03B) have been merged in, and the phase-2/3/4 drivers import the level-1/2/3 engines included here, so the full computation up to the 11,486,474 bound and every verification step can be reproduced from this repository alone.

## License

MIT (see `LICENSE`). Practice-line statements originate from google-deepmind/formal-conjectures via lefttosolve.com; the proofs here are original to this repository.

---

# Lean Hunt Pilot — Lean 猎题试点（累计研究仓库）

**作者：** DG-Industry 与 Muse-Zarcy

**头条结果（覆盖系，一至五期）：精确有理数证书排除至 lcm > 11,486,474；≤10000 的 23 个候选全部获 Lean 内核认证。** 本仓同时收录试点项目的各条并行线——Physlib 单摆周期定理（里程碑 3–5、6a 与 6b——系列完成，Lean 内核认证）、Kummer 判则有限检查地基、纯化纠缠可加性研究——各置独立目录，见下。

本仓库是奇数覆盖系项目（Erdős–Selfridge 猜想，Erdős 问题 #7：不存在模互异、奇、且 >1 的覆盖系）的累计发布。**本仓为累计合并版：原第一期仓库（odd-covering-bound-5m）的内容已全部并入本仓，本仓自包含、含五期全部材料**——包括一期的 `lean945` 项目、`verify5m/` 独立复核、500 万阶段的证书记录与进展报告、练手线第一批。第一期排除了全部 lcm 候选 ≤ 5,000,000 并在 Lean 中内核认证了 N = 945 一例；第二期把无缝下界推到 6,891,884，并证明剩余断点 N = 6,891,885 是当时证书框架的上限；第三期用新方法攻克断点，并补齐 ≤10000 全部候选的 Lean 认证；**第四期把计算推进到 2·10⁷、无缝下界提高到 11,486,474，并分离出恰好两个当前框架可证关不掉的断点（见下）。第五期（本次更新）换 SAT 新编码攻坚第一个断点——主跑因机器更换中断、按未决封存，下界不变、两个断点仍开放——并推进并行线（单摆里程碑 4、Kummer 判则有限检查地基）。**

*关于仓库名的一句说明：本仓已于 2026-11-29 由 `odd-covering-bound-10m`（第三期时、下界在 10⁷ 时所起）更名为 `lean-hunt-pilot`——下界已推进到 11,486,474，且仓内另增三条工作线。旧链接自动重定向。第一期快照仓 `odd-covering-bound-5m` 冻结在一期下界、其名对它准确，不更名。*

第四期更新还以独立目录加入同一试点项目的两条并行线：`pendulum/`（Physlib 单摆周期定理，Lean 形式化——四期里程碑 3、五期续里程碑 4、六期续里程碑 5）与 `eop/`（纯化纠缠可加性的等关联族：数值路标、一条已证的约化引理、精确的卡点清单、以及 Gram 谱代数的 Lean 形式化）。第五期再加第三个目录 `kummer/`（Kummer 判则有限检查地基，出自练手线）。这些线与覆盖系主结果相互独立，各见其节。

## 主结果——及其确切定位

**结果。** ≤ 11,486,474 的密度筛候选共 23,758 个，现已全部排除。故任何模互异、奇、>1 的覆盖系必有

$$\operatorname{lcm} > 11{,}486{,}474.$$

排除依据是显式的**精确有理数证书**（Python `fractions`），且每条都由独立代码复核（总账见下表）。**这条下界不是 Lean 形式化、无内核证书**——Lean 结果只覆盖 N ≤ 10,000（见下一节），两者不得混同。

| 范围 | 候选数 | 结论 | 证据等级 |
|---|---|---|---|
| lcm ≤ 10000 | 23 | 全部排除 | **Lean 内核认证**（一期 `lean945` + 三期 `lean-batch`） |
| lcm ≤ 6,891,884 | 14,134 | 全部排除 | 精确有理数 CRT 容量证书（一至三级）+ 独立复核 |
| N = 6,891,885（二期断点） | 1 | 排除 | 分情形 + 加权计数精确证书 + 独立复核 |
| (6,891,885, 10⁷] | 6,526 | 全部排除 | 精确有理数证书 + 独立复核 |
| (10⁷, 2·10⁷]（四期） | 20,836 | 排除 20,834；**2 个未决**（11,486,475 与 12,837,825，见下） | 精确有理数证书（一至三级 + 分情形变体）+ 独立复核 |
| **lcm ≤ 11,486,474 合计** | **23,758** | **全部排除——无奇互异模覆盖系** | 证书级（≤10000 部分为内核认证） |
| （背景）lcm ≤ 2·10⁷ | 41,497 | 除上述 2 个断点外全部排除 | 证书级 + 独立复核 |

下界的构造：由熟知的密度障碍，任何此类 lcm 必为奇的「丰数型」整数（Σ_{d|L, d>1} 1/d ≥ 1），候选恰为这类整数。一级是 Mian–Siddique 的 CRT 容量证书（arXiv:2607.25628 定理 4.4）；二级把粗糙的 patch 上界换成与强迫未覆盖集的精确最大交；三级对全部素幂逐素数枚举局部构型。一至三级清掉 6,891,884 以下全部候选与二期断点以上直至 10⁷ 的全部候选。第四期同一流水线处理 (10⁷, 2·10⁷] 的 20,836 个候选：二级排除 20,818，三级在剩余 18 个中再排除 10 个，三期的分情形证书变体（平移对称分情形 + 塔细化 + LP 提出、精确复算的权重）再关 6 个。恰好两个候选扛住了全部手段：

**第四期的两个断点（未决）。**

- **N = 11,486,475** = 3³·5²·7·11·13·17——二级最佳裕度 −300091/2073600 ≈ −0.145；三级最佳裕度 −31187/340480 ≈ −0.092。
- **N = 12,837,825** = 3³·5²·7·11·13·19——二级最佳裕度 −303377/2332800 ≈ −0.130；三级最佳裕度 −28361/383040 ≈ −0.074。

两个断点都用全套分情形机器攻过：11,486,475 的分情形树共 360 个节点、塔顶开放叶子 150 个，加强变体（真和 LP、模 25 分情形、双素数交替权重）关掉 126 个，A⁽³⁾×A⁽⁵⁾ 联合权重 LP 对剩余 24 个关掉 0 个；12,837,825 的 90 个开放叶子关掉 78 个，联合 LP 对剩余 12 个关掉 0 个。残留叶子集中在「被用素数集 U 几乎为全部六个素数」的情形，且关不掉有结构性原因：在全素数叶子上，**每个**素数处的局部数据都已完全显式，**再无情形可分**；而对称化论证（在其余指数 1 素数处对单位群作用取平均不增任何 patch 的最大纤维和）表明联合 LP 的搜索空间——(3,5) 联合权重表 × 其余素数均匀权重——已经包含加权计数在该叶子上的理论最优。残留叶子的联合 LP 最优值为 12449/12288 ≈ 1.0131 与 169611/163840 ≈ 1.0352（11,486,475）、20857/20480 ≈ 1.0184（12,837,825，模 25 的 class1 子状态），全部 ≥ 1。**如实标注：这两个断点在「分情形 + 加权计数」框架内原理上不可排除；该结论中 LP 最优性一步是求解器证据级（权重与取值均经精确有理数复算，但「最优」本身依赖 LP 求解器与对称化论证），不是精确有理数证书。** 关掉它们需要计数之外的方法。本期因此按纪律停在干净界 11,486,474，不硬报 2·10⁷。完整细节见 `covering-system/进展-06.md`。

**后续更新——精确对偶证书（`covering-system/dualcert/`）。** 上面那步 LP 最优性现已升级为精确有理数证书级：两断点开放子状态的联合 LP 最优值已由显式**对偶证书**钉死。N = 11,486,475 的 25unused 与 25class0 子状态最优值恰为 12449/12288 ≈ 1.0131、25class1 子状态恰为 169611/163840 ≈ 1.0352；N = 12,837,825 的（唯一开放的）25class1 子状态恰为 20857/20480 ≈ 1.0184。每份证书把经精确复算的原问题权重与一组满足层级帽与覆盖约束的对偶变量 y ≥ 0 配对，且强对偶恒等式 Clev[0,0] + μ = V 精确成立——由弱对偶，任何容许权重表都做不到更好，全程精确有理数运算。独立复核脚本从零重写（`dualcert_verify.py`，仅用标准库）：自 N 重导全部叶子数据并与证书逐项比对，再逐条复核原问题可行性与达到 V、对偶可行性与恒等式——**4/4 全部 PASS**，篡改 μ 的负对照亦被正确判 FAIL。范围如实声明：这只是**框架极限论证**的证据升级——**两个断点仍未决、没有新增任何排除、无缝界不变（lcm > 11,486,474）**。完整报告见 `covering-system/dualcert/进展-dual.md`。

**三期断点及其攻克。** 第二期已证明 N = 6,891,885 = 3⁴·5·7·11·13·17 在三级框架内不可排除：其精确最坏 patch 和为 211973/209920 > 1，逐素数 ρ̄ 松弛在此例上零亏损，强迫族全部 511 个子集亦已扫尽（详见 `covering-system/进展-04.md`）。三期证书走出该框架，用了两步：

1. **平移对称性分情形。** 平移量 t 在各素数处的剩余可由 CRT 独立指定，故每个被用的素数模可同时规范到类 0。按被用素数集 U ⊆ {3,5,7,11,13,17} 分 64 情形，三级容量计算关闭 62 个；余下 2 个再用模 3、9、27、81 的剩余平移自由度逐级规范（节点数 8 / 40 / 224），收敛到恰好 40 个「塔」分支——模 3⁴ 的构型被完全确定（最坏签名 |A| = 41，g = (41,27,9,3,1)）。
2. **非均匀加权计数。** 对每个塔分支，在 3-部分的 41 个点上求乘积权重（由 LP 求解器提出、由精确有理数复算判定）使加权容量和 < 1：40 个分支全关，最差加权和为 720707/737280 ≈ 0.9775，即 margin +16573/737280 ≈ +0.0225。

证书（`covering-system/results/sat_N6891885_certvariant.json`，由 `sat6891885_certvariant.py` 生成）已由独立的位掩码实现全程复核（`covering-system/verify-sat/`）：ρ 表、阶段 1 全部 64 个情形和、阶段 2–4 全部 8/40/224 个节点和、阶段 5 全部 40 组权重均与证书逐字一致（`all_checks_ok: true`）；小 N 对照无误杀（N = 12 确有经典覆盖，未被排除）。第二期的框架上限结论作为「关于该框架」的结论依然成立；新证书用的正是框架之外的成分。

**独立复核（四期汇总）。** 每期的计算都由与搜索管线零代码共享的另一套代码复核：候选列表从头重算、集合差为零（≤5·10⁶ 恰 10,175 个；二期新区间恰 10,486 个；四期新区间恰 20,836 个，累计 ≤2·10⁷ 共 41,497 个）；全部已记录证书逐条复算、margin 逐字一致——一期 10,211/10,211；二期新区间二级 10,486/10,486、三级 12/12；三期断点如上全过；**四期（`covering-system/verify20m/`）：二级证书 20,836/20,836、三级 10/10、分情形变体文件 8 份已查且所声称的 6 个排除确认关闭，未排除候选集确认恰为 {11,486,475, 12,837,825}**（全程 100%）。

**SAT 线（三期与五期）：仅作求解器级互校验。** 本节一切 SAT 判定均为*求解器结论*——既非 Lean 内核认证、亦非精确有理数证书——凡出现处均分开标注。本仓库没有任何结论依赖 SAT。

*三期（E-INT 编码）。* 第一版编码（`covering-system/sat6891885.py`，设计说明 `sat6891885_encoding.md`）已在对照例上验证——N = 12 为 SAT 且解经核验为真覆盖，45、105 为 UNSAT，945 为 UNSAT（1081 秒，与早期布尔编码的已知结果一致）——但 6,891,885 的主跑在时限内未建完模，**按未决封存**（状态见 `covering-system/results/sat_6891885_status.json`）。死因在编码本身：逐叶物化子句约 82 叶/秒（7,031 秒只建成 6,891,885 叶中的 575,000 叶），根本到不了求解阶段。

*五期（E-CEGAR 编码，`covering-system/sat_cegar.py`；完整报告 `covering-system/进展-07.md`）。* 新编码永不物化叶子句，瓶颈消除：主问题只含 CRT 投影变量与一致性、向下闭包两族子句，覆盖子句惰性生成——每个候选赋值用整数位集在全叶空间上做精确覆盖检查（N = 6,891,885 时约 1 秒/次），只有真未覆盖的叶才生成子句。有效叶处理速率 10⁶–10⁷ 叶/秒，较旧编码提升 4–5 个数量级；断点的主问题（8,591 变量、79,933 子句）秒级建成。攻断点前的验证：

- **小 N 审计 9/9：** 与独立回溯判定器（`covering-system/sat_cegar_audit.py`）逐例一致——12/24/36 为 SAT（N = 12 的解经独立验算为真覆盖），45/105/135/189/225/315 为 UNSAT；
- **945 回归：** UNSAT，77–102 秒（Glucose4；一期/三期旧编码为 435 秒与 1081 秒），且经第二求解器 Glucose3 独立复现（160 秒，迭代/叶/子句数逐项一致：3 轮、256 叶、9,571 子句）。两情形 CNF 已随仓发布供独立复核（`covering-system/results/sat_N945_cegar_caseA.cnf`、`sat_N945_cegar_caseB.cnf`）；
- **6,891,885 回归：** 2,700 秒预算内**未**复现 UNSAT——情形 A 推进到第 3 轮（512 叶、422,942 子句、89,647 变量）仍未决，按 UNKNOWN 封存（三轮尝试全记录在 `covering-system/results/sat_N6891885_cegar_final.json`）。该 N 已由三期精确有理数证书排除，既有结论不受影响；断点前的门槛改由小 N 对照全过 + 建模速率提升达标。

途中抓出并修掉四个真 bug（素数幂投影子句不健全——由 N = 12 对照当场抓出；检查器大整数除法平方复杂度挂死；中断后未 clear_interrupt 致假 UNKNOWN；重试链越过总预算），全记录见 `进展-07.md` §2.1。

*断点主跑（N = 11,486,475）：中断，UNKNOWN 封存。* 主跑于 2026-11-28 以 nohup detached 启动，预算 10,800 秒。最后检查点——情形 A 第 4 轮：768 叶、584,509 子句、155,279 变量、已用 118.1 秒（状态文件随仓发布：`covering-system/results/sat_11486475_status.json`）——显示推进正常，但其后机器被更换（VM 替换），进程在写出任何最终记录、情形 CNF 与日志之前终止。结局因此是**中断导致的 UNKNOWN，不是求解器判定**：断点**未被排除**、无候选覆盖系产生、**无缝界不变（lcm > 11,486,474）、两个断点仍开放**。要有结论，须在稳定环境重跑。

**定位——引用前请读。** 已有更大的未评审声称：erdosproblems 论坛预印本声称 lcm 不低于 **11,486,475** 即无覆盖系；Schroeder 的 Zenodo 预印本声称 ω(L)≥9 从而 lcm ≥ 9.7×10⁹。两者均未经同行评审、据我们所知亦未经独立复核。与论坛声称的关系须说准确：它声称的门槛恰好是 11,486,475，它第一个没有证掉的候选也正是这个数——恰为我方的第一个断点。本仓库新增的是：**该门槛以下的部分现已由显式、逐条可复算的精确有理数证书坐实，并经过全量独立复核**；据我们所知，论坛预印本对其门槛以下区间的论证并不附带这种逐候选证书。本结果的定位是「经独立复核的精确有理数逐候选排除」，**不是**无条件纪录。

## Lean 里程碑：≤10000 的 23 个候选全部获内核认证

与上面的证书级下界分开：小情形现已全部形式化：

- **N = 945**（一期）：本仓库 `covering-system/lean945/`。主定理 `Cover945.no_odd_covering_lcm_dvd_945`，并附一般容量排除引理 `capacity_exclusion`（945 为其一代入）。归属说明：这是**独立复证**而非首创——Mian–Siddique（arXiv:2607.25628）已对 10⁴ 以下全部候选（含 945）给出内核认证；本工作的价值在可复用的一般引理与独立实现。
- **其余 22 个候选**（三期）：本仓库 `covering-system/lean-batch/`。计数/容量模块为 945 开发的逐字移植（命名空间 `CoverBatch`），一般引理 `capacity_exclusion` 原样复用；每个候选 N 一个文件 `LeanBatch/Cert<N>.lean`，主定理 `CoverBatch.no_odd_covering_lcm_dvd_<N>`，陈述与 945 版同构。证书数据（池、强迫集 T、margin）在生成前由 `gen_certs.py` 以精确有理数逐 N 复核（如 N = 1575：T = {3,5,7}、margin 136/1575；最小 margin 为 N = 3465 的 5/231）。

验收证据：删 `.lake/build` 后逐模块串行从零构建全通（9 分 58 秒，`build-clean.log`）；独立核查文件 `AxiomsCheck.lean` 的输出（`axioms.txt`）显示 **22 条主定理全部恰依赖 [propext, Classical.choice, Quot.sound]**；全项目无 sorry/admit/native_decide。（构建提示：请逐模块串行构建；`decide` 密集型模块并行构建在小内存机器上可能被 OOM 杀。）

范围提醒：Lean 认证只到 lcm ≤ 10,000；本仓库 10000 以上的全部内容均为精确有理数证书级，非内核认证。

## 并行线：单摆里程碑 3 + 4 + 5 + 6a + 6b（Physlib）

`pendulum/` 收录为上游 Physlib 项目新写的五个文件的工作副本——`Descent.lean`、`Quadrature.lean`、`EllipticSubstitution.lean`、`Periodicity.lean` 与 `GlobalSolution.lean`，其上游路径为 `Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Descent.lean` 与同目录的同名文件——及本线进展报告（`pendulum/进展-02.md`、`pendulum/进展-03.md`、`pendulum/进展-04.md`、`pendulum/进展-05.md`、`pendulum/进展-06.md`）与一份 README 小注。**均尚未向上游提交。** 五者完成了单摆周期定理（$T = 4\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$）的**里程碑 3、4、5、6a 与 6b——系列全部完成**（范围按上游 `PeriodFormula.lean` 的 TODO 界定）。

**里程碑 3**（四期）：把四分之一周期取为自静止释放的运动首次到达 θ = 0 的时刻。具体内容（604 行、23 个声明、全 `lemma`、无 `sorry`）：角度在 $[0, \mathrm{quarterPeriod}]$ 上严格反单调、到达前角速度恒负（下落单调性），且角度的正零点集非空、其下确界即其最小元（`isLeast_quarterPeriod`）。验收：在上游 master `1c3c16e`、Lean 4.36.0 下构建通过（6669 jobs）；11 个主要声明的 `#print axioms` 恰为 [propext, Classical.choice, Quot.sound]。

**里程碑 4**（五期）：四分之一周期等于定积分 $\mathrm{quarterPeriod}\ \theta = \sqrt{\ell/(2g)} \int_0^{\theta_0} (\cos u - \cos\theta_0)^{-1/2}\,du$（主结果 `quarterPeriod_eq_integral`，在 `Quadrature.lean`，580 行、14 个引理；陈述与 TODO 骨架逐字对齐）。证明要点：对能量第一积分沿下落段取平方根得角速度公式；奇异被积函数的可积性由比较估计 $\cos u - \cos\theta_0 \ge c\,(\theta_0 - u)$（显式常数）证得；时间到角度的换元先在截断下降段上做——Mathlib 没有奇异端点的反常积分换元引理——再取极限。验收：模块构建通过（依赖闭包 6671 jobs），文件本身零 error、零 warning；6 个主要声明的 `#print axioms` 恰为标准三公理；无 sorry、无 `native_decide`。（验收范围与里程碑 3 先例一致：目标模块 + 依赖闭包；全量构建与 `lint_all` 未跑。）**里程碑 5**（六期）：椭圆代换 $\sin(\theta/2) = \sin(\theta_0/2)\sin\varphi$ 把积分化为 $\mathrm{quarterPeriod}\ \theta = \sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$，$K$ 为 `Real.completeEllipticK`（主结果在 `EllipticSubstitution.lean`，566 行、1 个定义 + 15 个引理；常数链 $\sqrt{\ell/(2g)}\cdot\sqrt 2 = \sqrt{\ell/g}$ 动手前已纸面对账）。代换在截断区间上做、$b \to (\pi/2)^-$ 取极限收官，收敛性由里程碑 4 的可积性承载。验收：模块构建通过（依赖闭包 6677 jobs），零 error、零 warning；8 个主要声明的 `#print axioms` 恰为标准三公理；无 sorry、无 `native_decide`。（验收范围同前。）公式一侧至此彻底关闭——$\mathrm{periodFormula} = 4 \cdot \mathrm{quarterPeriod}$ 是纯代数推论。**里程碑 6a**（本次更新）：周期性总装，`Periodicity.lean`（355 行、10 个引理；报告 `pendulum/进展-05.md`）。给定自 θ₀ 静止释放的全局解 θ，运动以 `periodFormula θ₀` 为周期——`Function.Periodic θ (S.periodFormula θ₀ : Time)`（主结果 `periodic_periodFormula`），其中「4 倍」由里程碑 5 经 `periodFormula_eq_four_mul_quarterPeriod` 供给。证明新补里程碑 1、2 所缺的两个解对称性（解的时间平移与取负仍是解），并由唯一性定理在底部穿越与半周期处得到半周期反对称性、用两次闭合整周期。验收：模块构建通过（依赖闭包 6683 jobs），文件本身零 error、零 warning；全部 10 个声明的 `#print axioms` 恰为标准三公理；无 sorry、无 `native_decide`。（验收范围同前。）**里程碑 6b**（本次更新）：全局存在性，`GlobalSolution.lean`（549 行、10 个声明；报告 `pendulum/进展-06.md`）。A 节补上 6a 界定时发现 Mathlib 缺失的一般组装（Mathlib 只形式化了局部存在性）：完备赋范空间上任意全局 Lipschitz 向量场，过任意初值的积分曲线全时存在，且场光滑时曲线光滑。Picard 步长只依赖 Lipschitz 常数、与出发点无关，延拓因此是 $[-(nh), nh]$ 上的有限步归纳，有限时间爆破根本不出现——界定时预判的能量先验界路线最终并不需要。B 节把一般理论落到单摆相空间向量场（`exists_global_solution`：任意初角、初角速度的全时域解），组装定理 `exists_periodic_of_amplitude` 按界定原样卸除 6a 的假设：任意 θ₀ ∈ (0, π)，存在自 θ₀ 静止释放的解、且以 `periodFormula θ₀` 为周期。验收：模块构建通过（依赖闭包 6685 jobs），文件本身零 error、零 warning；全部 10 个声明的 `#print axioms` 恰为标准三公理；无 sorry、无 `native_decide`。（验收范围同前。）**至此单摆周期定理的里程碑 1–6 全部完成：周期公式与运动的无条件周期性均已获内核认证。**

## 并行线：等关联族上的纯化纠缠可加性

`eop/` 研究两比特经典态族 $\rho_t = (1-t)\,I_4/4 + t\,\rho_{\mathrm{perf}}$，$t \in [0,1]$（联合分布 $p_{ij} = (1 + t(-1)^{i+j})/4$），问题是 von Neumann 阶 $\alpha = 1$ 处是否有 $E_P(\rho_t^{\otimes 2}) = 2 E_P(\rho_t)$。背景口径：EoP 一般可加性已被一篇未评审的 2026 年预印本（NBK26）声称在 $\alpha < 1$ 处证伪，但其制胜机制在本对称族上可证不存在；此处用到的单副本闭式 $E_P(\rho_t) = h_2((1+\sqrt{1-t^2})/2)$ 是同一未评审预印本的定理 1，凡引用处均已标注该依赖。现状如实陈述：

- **未找到反例——且反例已被两条独立数值路线排除到 10⁻⁶ 量级**（测试点 t ∈ {0.5, 0.6, 0.9}）：(i) 一般酉 U(16) 直接优化的 gap 在浮点噪声内（≲ 4.4×10⁻¹⁶）；(ii) 纯化 Gram 数据的凸松弛 (R) 在本族上**数值上是紧的**——抛光到严格可行点（违例 ≲ 10⁻¹³）后，所有测试点的熵 ≥ 目标 2E₁。以上均为数值路标，**不是证明**。
- **证明未完成。** 已证明的：逐副本约化引理（两副本 (R)-可行数据的单副本约化态可由单副本 (R)-可行数据表示）。剩余卡点在 `eop/进展-03.md` 里有精确清单：核心卡点是**凹性下界**——熵在数据上是凹函数，凸对偶只能给上界、给不出下界证书；缺的是 (R) 可行集在本族对称性下的极值点分类，或一条本族专属的谱（弱优超）不等式。此外单副本 (R1) 解析下界、约化路线中的条件互信息定量控制亦未解决。
- **Lean 范围（如实限定）：** `eop/lean/` 只形式化了 **Gram 谱的有限代数核心**——Gram 矩阵 $G(s) = \frac12\big(\begin{smallmatrix}1&s\\ s&1\end{smallmatrix}\big)$ 的迹、行列式与特征对，$G(s)^{\otimes 2}$ 的四个特征对及其正交性，以及有理特化 s = 4/5（谱 {9/10, 1/10} 与 {81/100, 9/100, 9/100, 1/100}）。全部 12 条定理的 `#print axioms` 恰为 [propext, Classical.choice, Quot.sound]（`eop/lean/axioms.txt`）。**熵与 EoP 本身未形式化**——Mathlib 没有可用的 von Neumann 熵 API，本轮不硬凑。

## 练手线第一批（lefttosolve）

`lefttosolve/`（自一期仓库并入）收录 5 组**已知结果**的 Lean 证明，题目取自 [lefttosolve.com](https://lefttosolve.com) 的公开页面（仅读取陈述；本项目未向该站提交过任何内容）：

1. Bernoulli 数 $B_{32}$ 分子的精确值及 $37 \mid (\mathrm{bernoulli}'\,32).\mathrm{num}$——「37 是最小不正则素数」的关键计算步；
2. Kummer 判则右边对全部正则素数 $p<37$（$p\in\{5,7,11,13,17,19,23,29,31\}$）的有限核验实例；
3. Erdős 366 题已知见证 $n=8$；
4. Erdős 366 变体 `three_two`：Golomb 见证 $12167=23^3$；
5. Erdős 366 变体 `weaker` 的有界否定版：首元在 $1..200$ 内无相邻 3-full 对（以 `native_decide` 证明，引入 `Lean.ofReduceBool`，源码中已注明）。

另附 `¬IsRegularPrime 37` 本体的未完成尝试（`lefttosolve/proj/LeftToSolve/RegularPrimes37Attempt.lean`，含 `sorry`，**不是**证明——Kummer 判则不在 Mathlib 中），仅作记录。完整审计见 `lefttosolve/选题单.md` 与 `lefttosolve/进展-L.md`。

## 练手线第二批（lefttosolve）

`lefttosolve-batch2/`（沿第二期）为针对 lefttosolve.com 题目（仅从公开页面/API 读取陈述与开放状态，未向任何站点提交任何内容）的第二批 Lean 4 练习。5 个步骤级目标的结果：

- **完成（1 道）：** `Green70.green_70.variants.five_visible` 步骤 R1.H2——任一非空有限平面点集含共线 1 元子集。证明在 `Batch2/Green70Step.lean`，定理 `green70_five_visible_R1_H2`；`#print axioms` = [propext, Classical.choice, Quot.sound]（经独立复跑核验）。无 native_decide、无 sorry。
- **留档尝试，非证明：** `Erdos672.erdos_672.variants.oblath`（Obláth）——定义已按上游移植并 elaborate、路线已摸清（剩余情形归约到 x⁴+z⁴=2y⁴ 与 Fermat 式无穷递降），但文件 `Batch2/Erdos672Attempt.lean` 含 `sorry`，明确不计入成果。
- 另 3 个目标经分析未立项，理由留档；完整审计记录见 `lefttosolve-batch2/进展-L2.md`。

## 练手线第五期：Kummer 判则——有限检查地基

`kummer/` 是一个独立 Lean 项目（Mathlib v4.36.0），为 **Kummer 判则**——`IsRegularPrime p ↔ ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num`——打地基；该判则是 lefttosolve.com 上的开放题（陈述源出 google-deepmind/formal-conjectures，不在 Mathlib 中）。本期有意不攻判则本体：把右手边（RHS）做完，并摸清判则证明还缺什么。完整报告见 `kummer/进展-L3.md`，小注见 `kummer/README.md`。

- **一条通用有限检查定理：** `kummerRHS_iff_check (p : ℕ) : KummerRHS p ↔ kummerCheck p = true` 对一切 p 成立——任何具体素数的 RHS 从此 = 这条定理 + 一次内核 `decide`，取代第一批逐个素数手写的证明。命题对齐审计（8 项）确认上游陈述与教科书判则逐项一致（其中 `Even k` 是承重假设；转述 LHS 须保留 `[Fact p.Prime]` 参数，已记录）。
- **计算层：** 自然的 ℚ 值 Bernoulli DP 正确性已证完，却发现内核不可求值——**Lean 内核完全不能归约 `Rat.add`/`Rat.mul`**——遂改道整数对 DP（`bernoulli'_num_eq_int`），只用内核可归约的 ℤ/ℕ 运算。
- **新增内核认证实例：** RHS 为真 **p = 41, 43, 47**（新增），连同回收的第一批范围（5–31）、边界空真 p = 2, 3、回收的 ¬RHS(37)（见证 k = 32）与新增的 **¬RHS(59)**（见证 k = 44；59 是 37 之后下一个非正则素数）。17 条头条定理的 `#print axioms` 全部恰为 [propext, Classical.choice, Quot.sound]；无 sorry、无 `native_decide`、无 `Lean.ofReduceBool`。
- **判则本体近期不可达：** 其证明所需的三座桥在 Mathlib 中都缺——(i) h⁻ 公式（相对类数经 L(1,χ) 与广义 Bernoulli 数 B_{1,χ} 表达，两端皆无）；(ii) 把 h⁻ 整除性翻译成 Bernoulli 分子整除性的同余环节；(iii) h⁺ 侧的分圆单位指数定理（只有基础分圆单位元）。Stickelberger 与 Herbrand–Ribet 定理同样缺失。本期已把 RHS 侧完全参数化：三座桥将来有其一落地，类数侧即可接上。

## 如何复算

环境：Python 3（`fractions` 为标准库）；分情形证书内的 LP 提出与可选的 SAT 互校验线另需 `z3-solver`，五期 E-CEGAR 线另需 `python-sat`（Glucose4/Glucose3）。Lean 项目需 Lean 4.36.0 + Mathlib（先 `lake exe cache get` 再 `lake build`）。EoP 数值需 `numpy`/`scipy` 与 `mpmath`。命令清单见上文 “How to reproduce”；已记录的输出在 `covering-system/results/`（每个候选一条 JSON：证书族、精确分数 margin、结论）。

## 目录说明

见上文表格。本仓自包含：一期材料（原始筛法/SAT 脚本、`lean945/`、`verify5m/` 源码、≤5·10⁶ 的证书记录、进展-01 至 03B、练手线第一批 `lefttosolve/`）已全部并入，二、三、四期驱动所依赖的一至三级证书引擎亦在本仓内，故直至 11,486,474 下界的全部计算与每一步复核都可仅凭本仓库复现。

## 许可证

MIT（见 `LICENSE`）。练手线题面源自 google-deepmind/formal-conjectures（经 lefttosolve.com 转引），证明为本仓库原创。
