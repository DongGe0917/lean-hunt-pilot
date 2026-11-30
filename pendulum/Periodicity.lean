/-
Copyright (c) 2026 DG Industry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DG-Industry, Muse-Zarcy
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.EllipticSubstitution
public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula
/-!

# The periodicity of the simple pendulum released from rest

## i. Overview

This module carries out the assembly part of milestone 6 of the `TODO` in
`Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`: given a solution `θ` of
the equation of motion, defined for all time, released from rest at an amplitude
`θ₀ ∈ (0, π)`, the motion is periodic with period `periodFormula θ₀`. The remaining part of
milestone 6 — the existence of such a global solution, for which only local existence
(`SimplePendulum.exists_local_solution`) is formalized so far — is not touched here: every
result is stated under the hypothesis `hθ : S.IsSolution θ`, exactly as in milestones 3–5.

The assembly has three steps. First, the identification of the period with four quarter
periods is now a pure algebraic corollary of milestone 5: `periodFormula θ₀` unfolds to
`4 √(ℓ/g) K(sin² (θ₀/2))` and `quarterPeriod θ` equals `√(ℓ/g) K(sin² (θ₀/2))`, so
`periodFormula θ₀ = 4 * quarterPeriod θ`. Second, the two symmetry transformations of
solutions that the assembly needs are recorded: a time translate `t ↦ θ (t + c)` of a
solution is a solution (the equation of motion is autonomous), and the negation `-θ` of a
solution is a solution (the equation `θ̈ + ω² sin θ = 0` is odd in `θ`); together with the
time reversal of `SimplePendulum.isSolution_comp_neg` these are the inputs of the uniqueness
theorem `SimplePendulum.IsSolution.eq_of_initial`. Third, uniqueness applied to the
translate by one quarter period and to the negated time reversal about the quarter period
gives the antisymmetry of the motion about the bottom crossing, `θ (s + q) = -θ (-s + q)`
for `q` the quarter period; evaluating at `s = q` and differentiating there shows that at
the half period `q + q` the motion is at `-θ 0` with vanishing angular velocity, and one
more application of uniqueness, to the translate by `q + q` and to `-θ`, gives the
half-period antisymmetry `θ (t + (q + q)) = -θ t`. Applying it twice yields the period
`4q = periodFormula θ₀`.

## ii. Key results

- `SimplePendulum.periodFormula_eq_four_mul_quarterPeriod`: under the standard hypotheses,
  `periodFormula θ₀ = 4 * quarterPeriod θ`, the algebraic corollary of milestone 5 that
  closes the formula side of the period theorem.
- `SimplePendulum.isSolution_comp_add_const` and `SimplePendulum.isSolution_neg`: time
  translates and negations of solutions are solutions.
- `SimplePendulum.periodic_periodFormula`: the motion released from rest at `θ₀ ∈ (0, π)`,
  given as a global solution, is periodic with period `periodFormula θ₀`, in the bundled
  form `Function.Periodic θ (periodFormula θ₀ : Time)` used by
  `SimplePendulum.releasedFromRest_periodic` for the small-angle motion.

## iii. Table of contents

- A. The period formula as four quarter periods
- B. Symmetry transformations of solutions
  - B.1. The derivative under a translation of time
  - B.2. Translates and negations of solutions
- C. The assembly of the periodicity
  - C.1. Antisymmetry about the bottom crossing
  - C.2. The half period and the full period

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §11, Problem 1: the period of the libration is four
  times the time of descent to the bottom. [ref: landau_mechanics]
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`, for the
  list of milestones of which this module carries out the assembly part of milestone 6, and
  for `periodFormula` itself.
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.EllipticSubstitution`, for
  milestone 5, `quarterPeriod_eq_sqrt_mul_completeEllipticK`, of which section A is the
  algebraic corollary.
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Solution`, for the
  uniqueness of solutions and the time-reversal symmetry used throughout section C.

-/

@[expose] public section

open Real Time
open scoped ContDiff

namespace ClassicalMechanics

namespace SimplePendulum

variable (S : SimplePendulum) {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ}

/-!

## A. The period formula as four quarter periods

Milestone 5 identified the quarter period with `√(ℓ/g) K(sin² (θ₀/2))`, and `periodFormula`
is by definition `4 √(ℓ/g) K(sin² (θ₀/2))`; the period formula is therefore four times the
quarter period, by pure algebra. This closes the formula side of milestone 6: what remains
is the assembly of section C, which shows that four quarter periods are indeed a period of
the motion, and the global existence of the motion, which is not addressed here.

-/

/-- The period formula is four times the quarter period: `periodFormula θ₀ =
  4 * quarterPeriod θ` for the motion released from rest at `θ₀ ∈ (0, π)`. This is the
  algebraic corollary of milestone 5, `quarterPeriod_eq_sqrt_mul_completeEllipticK`, against
  the definition of `periodFormula`; it is the identification of the period in the assembly
  of milestone 6 of the `TODO` in `PeriodFormula`. -/
lemma periodFormula_eq_four_mul_quarterPeriod (hθ : S.IsSolution θ)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    S.periodFormula θ₀ = 4 * quarterPeriod θ := by
  rw [periodFormula, S.quarterPeriod_eq_sqrt_mul_completeEllipticK hθ hθ₀ hx0 hv0]
  ring

/-!

## B. Symmetry transformations of solutions

The assembly of section C compares, through the uniqueness theorem, a solution with its
transforms under the symmetries of the equation of motion. Time reversal is already
formalized (`isSolution_comp_neg`); the two remaining transforms are time translation,
which uses the autonomy of the equation, and negation, which uses its oddness in `θ`. Both
are proved through the scalar form `equationOfMotion_iff_scalar` of the equation, for which
the derivative of a translate is needed first.

-/

/-!

### B.1. The derivative under a translation of time

-/

/-- The time derivative of a translate of a differentiable curve is the translate of its
  derivative: `∂ₜ (fun s => f (s + c)) t = ∂ₜ f (t + c)`. The translation
  `s ↦ s + c` of `Time` has derivative the identity, so the chain rule leaves the derivative
  of `f` unchanged. (For the upstream library this belongs with the derivative rules of
  `Physlib.SpaceAndTime.Time.Derivatives`, beside `Time.deriv_comp_neg`.) -/
lemma deriv_comp_add_const (f : Time → EuclideanSpace ℝ (Fin 1)) (hf : Differentiable ℝ f)
    (c t : Time) : ∂ₜ (fun s => f (s + c)) t = ∂ₜ f (t + c) := by
  have hg : HasFDerivAt (fun s : Time => s + c) (ContinuousLinearMap.id ℝ Time) t :=
    (hasFDerivAt_id t).add_const c
  have hcomp := (hf (t + c)).hasFDerivAt.comp t hg
  show ∂ₜ (f ∘ (fun s => s + c)) t = ∂ₜ f (t + c)
  rw [Time.deriv_eq, Time.deriv_eq, hcomp.fderiv, ContinuousLinearMap.comp_id]

/-!

### B.2. Translates and negations of solutions

-/

/-- A time translate of a solution is a solution: the equation of motion is autonomous, so
  `t ↦ θ (t + c)` satisfies it with the derivatives of `θ` read at `t + c`
  (`deriv_comp_add_const`). -/
lemma isSolution_comp_add_const (hθ : S.IsSolution θ) (c : Time) :
    S.IsSolution (fun t => θ (t + c)) := by
  refine ⟨hθ.contDiff.comp (by fun_prop), (S.equationOfMotion_iff_scalar _).mpr ?_⟩
  intro t
  have h := (S.equationOfMotion_iff_scalar θ).mp hθ.equationOfMotion (t + c)
  have e1 : ∂ₜ (fun s => θ (s + c)) = fun s => ∂ₜ θ (s + c) :=
    funext fun s => deriv_comp_add_const θ (hθ.contDiff.differentiable (by simp)) c s
  rw [e1, deriv_comp_add_const (∂ₜ θ)
    (Time.deriv_differentiable_of_contDiff θ hθ.contDiff) c t]
  exact h

/-- The negation of a solution is a solution: the scalar equation
  `θ̈ + ω² sin θ = 0` is odd in `θ`, both sides of the equation for `-θ` being the negatives
  of those for `θ`. -/
lemma isSolution_neg (hθ : S.IsSolution θ) : S.IsSolution (-θ) := by
  refine ⟨hθ.contDiff.neg, (S.equationOfMotion_iff_scalar _).mpr ?_⟩
  intro t
  have h := (S.equationOfMotion_iff_scalar θ).mp hθ.equationOfMotion t
  have e2 : ∂ₜ (∂ₜ (-θ)) t = -∂ₜ (∂ₜ θ) t := by
    have e1 : ∂ₜ (-θ) = fun t => -∂ₜ θ t := funext fun t => Time.deriv_neg θ
    rw [e1]
    exact Time.deriv_neg (∂ₜ θ)
  rw [e2]
  have e3 : (-∂ₜ (∂ₜ θ) t) 0 + S.ω ^ 2 * Real.sin ((-θ) t 0)
      = -(∂ₜ (∂ₜ θ) t 0 + S.ω ^ 2 * Real.sin (θ t 0)) := by
    simp [Pi.neg_apply, Real.sin_neg]
    ring
  rw [e3, h, neg_zero]

/-!

## C. The assembly of the periodicity

Throughout, `q` denotes the quarter period as an instant, `((quarterPeriod θ : ℝ) : Time)`.
At `q` the motion is at the bottom of its swing: its angle vanishes there (milestone 3),
and since the angle is the only coordinate of the lift, the lift itself vanishes there.

-/

/-!

### C.1. Antisymmetry about the bottom crossing

The translate of the motion by `q` and the negated time reversal of the motion about `q`
are both solutions, and they have the same initial data at `0`: both are `0` there, the
motion being at the bottom, and their angular velocities agree, the two sign changes of
the negation and the reversal cancelling. By uniqueness they coincide: the motion is
antisymmetric about the bottom crossing. Evaluating at the quarter period itself gives
the state at the half period `q + q`, and differentiating the identity there gives the
angular velocity at the half period.

-/

/-- At the quarter period the motion is at the bottom of its swing as a lift: the lift
  `θ` itself vanishes at the instant `((quarterPeriod θ : ℝ) : Time)`, its only coordinate
  being the angle, which vanishes there by `quarterPeriod_mem`. -/
lemma eq_zero_at_quarterPeriod (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    θ ((quarterPeriod θ : Time)) = 0 := by
  have h := (S.quarterPeriod_mem hθ hθ₀ hx0 hv0).2
  ext i
  fin_cases i
  exact h

/-- The antisymmetry of the motion about the bottom crossing: for every instant `s`,
  `θ (s + q) = -θ (-s + q)`, where `q` is the quarter period. The translate by `q` and the
  negated time reversal about `q` are solutions with the same initial angle `0` and the
  same initial angular velocity, so they agree by `IsSolution.eq_of_initial`. -/
lemma shift_quarterPeriod_eq_neg (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) (s : Time) :
    θ (s + ((quarterPeriod θ : Time))) = -θ (-s + ((quarterPeriod θ : Time))) := by
  have hq0 : θ ((quarterPeriod θ : Time)) = 0 := S.eq_zero_at_quarterPeriod hθ hθ₀ hx0 hv0
  have hdθ : Differentiable ℝ θ := hθ.contDiff.differentiable (by simp)
  have hA : S.IsSolution (fun s => θ (s + ((quarterPeriod θ : Time)))) :=
    S.isSolution_comp_add_const hθ _
  have hA' : S.IsSolution (fun s => θ (-s + ((quarterPeriod θ : Time)))) :=
    S.isSolution_comp_neg hA
  have hB : S.IsSolution (-(fun s => θ (-s + ((quarterPeriod θ : Time))))) :=
    S.isSolution_neg hA'
  have hdA : ∂ₜ (fun s => θ (s + ((quarterPeriod θ : Time)))) 0
      = ∂ₜ θ ((quarterPeriod θ : Time)) := by
    rw [deriv_comp_add_const θ hdθ _ 0, zero_add]
  have hdA' : ∀ s, ∂ₜ (fun s => θ (-s + ((quarterPeriod θ : Time)))) s
      = -∂ₜ (fun s => θ (s + ((quarterPeriod θ : Time)))) (-s) :=
    fun s => Time.deriv_comp_neg (fun s => θ (s + ((quarterPeriod θ : Time)))) s
      ((hA.contDiff.differentiable (by simp)) _)
  have h0 : (fun s => θ (s + ((quarterPeriod θ : Time)))) 0
      = (-(fun s => θ (-s + ((quarterPeriod θ : Time))))) 0 := by
    show θ (0 + ((quarterPeriod θ : Time))) = -θ (-0 + ((quarterPeriod θ : Time)))
    rw [zero_add, neg_zero, zero_add, hq0, neg_zero]
  have hv0' : ∂ₜ (fun s => θ (s + ((quarterPeriod θ : Time)))) 0
      = ∂ₜ (-(fun s => θ (-s + ((quarterPeriod θ : Time))))) 0 := by
    rw [Time.deriv_neg, hdA' 0, neg_zero, hdA, neg_neg]
  have hAB : (fun s => θ (s + ((quarterPeriod θ : Time))))
      = -(fun s => θ (-s + ((quarterPeriod θ : Time)))) :=
    IsSolution.eq_of_initial hA hB h0 hv0'
  exact congrFun hAB s

/-- At the half period `q + q`, `q` the quarter period, the motion is at the negative of
  its initial position: `θ (q + q) = -θ 0`, the antisymmetry
  `shift_quarterPeriod_eq_neg` evaluated at `s = q`. For the motion released from rest at
  `θ₀` this is the far turning point, the angle `-θ₀`. -/
lemma eq_neg_at_quarterPeriod_add_quarterPeriod (hθ : S.IsSolution θ)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    θ (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time))) = -θ 0 := by
  have h := S.shift_quarterPeriod_eq_neg hθ hθ₀ hx0 hv0 ((quarterPeriod θ : Time))
  rwa [neg_add_cancel] at h

/-- At the half period `q + q`, `q` the quarter period, the angular velocity of the motion
  vanishes: `∂ₜ θ (q + q) = 0`. Differentiating the antisymmetry
  `shift_quarterPeriod_eq_neg` at `s = q` expresses `∂ₜ θ (q + q)` as `∂ₜ θ 0`, which
  vanishes since the motion is released from rest: the half period is a turning point. -/
lemma deriv_eq_zero_at_quarterPeriod_add_quarterPeriod (hθ : S.IsSolution θ)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    ∂ₜ θ (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time))) = 0 := by
  have hdθ : Differentiable ℝ θ := hθ.contDiff.differentiable (by simp)
  have hA : S.IsSolution (fun s => θ (s + ((quarterPeriod θ : Time)))) :=
    S.isSolution_comp_add_const hθ _
  have hdA' : ∀ s, ∂ₜ (fun s => θ (-s + ((quarterPeriod θ : Time)))) s
      = -∂ₜ (fun s => θ (s + ((quarterPeriod θ : Time)))) (-s) :=
    fun s => Time.deriv_comp_neg (fun s => θ (s + ((quarterPeriod θ : Time)))) s
      ((hA.contDiff.differentiable (by simp)) _)
  have hfun : (fun s => θ (s + ((quarterPeriod θ : Time))))
      = -(fun s => θ (-s + ((quarterPeriod θ : Time)))) :=
    funext (S.shift_quarterPeriod_eq_neg hθ hθ₀ hx0 hv0)
  have hder := congrFun (congrArg Time.deriv hfun) ((quarterPeriod θ : Time))
  have hL : ∂ₜ (fun s => θ (s + ((quarterPeriod θ : Time)))) ((quarterPeriod θ : Time))
      = ∂ₜ θ (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time))) :=
    deriv_comp_add_const θ hdθ _ _
  have hR : ∂ₜ (-(fun s => θ (-s + ((quarterPeriod θ : Time))))) ((quarterPeriod θ : Time))
      = 0 := by
    rw [Time.deriv_neg, hdA' _, neg_neg,
      deriv_comp_add_const θ hdθ _ _, neg_add_cancel]
    exact hv0
  rwa [hL, hR] at hder

/-!

### C.2. The half period and the full period

The translate of the motion by the half period `q + q` and the negation `-θ` are solutions
with the same initial data at `0` — the state and the angular velocity at the half period,
computed in section C.1 — so by uniqueness the motion is antisymmetric under the half-period
translation. Two half periods therefore make a full period, and the full period is
`4 * quarterPeriod θ = periodFormula θ₀` by section A.

-/

/-- The half-period antisymmetry of the motion: for every instant `t`,
  `θ (t + (q + q)) = -θ t`, where `q` is the quarter period. The translate by `q + q` and
  the negation `-θ` are solutions with the same initial angle and the same (vanishing)
  initial angular velocity, by `eq_neg_at_quarterPeriod_add_quarterPeriod` and
  `deriv_eq_zero_at_quarterPeriod_add_quarterPeriod`, so they agree by
  `IsSolution.eq_of_initial`. -/
lemma shift_quarterPeriod_add_quarterPeriod_eq_neg (hθ : S.IsSolution θ)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) (t : Time) :
    θ (t + (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time)))) = -θ t := by
  have hdθ : Differentiable ℝ θ := hθ.contDiff.differentiable (by simp)
  have hC : S.IsSolution
      (fun t => θ (t + (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time))))) :=
    S.isSolution_comp_add_const hθ _
  have hD : S.IsSolution (-θ) := S.isSolution_neg hθ
  have h0C : (fun t => θ (t + (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time))))) 0
      = (-θ) 0 := by
    show θ (0 + (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time)))) = -θ 0
    rw [zero_add]
    exact S.eq_neg_at_quarterPeriod_add_quarterPeriod hθ hθ₀ hx0 hv0
  have hvC : ∂ₜ (fun t => θ (t + (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time))))) 0
      = ∂ₜ (-θ) 0 := by
    rw [deriv_comp_add_const θ hdθ _ 0, zero_add,
      S.deriv_eq_zero_at_quarterPeriod_add_quarterPeriod hθ hθ₀ hx0 hv0,
      Time.deriv_neg, hv0, neg_zero]
  have hCD : (fun t => θ (t + (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time)))))
      = -θ := IsSolution.eq_of_initial hC hD h0C hvC
  exact congrFun hCD t

/-- **Milestone 6, assembly part** of the `TODO` in
  `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`: the motion of the
  simple pendulum released from rest at an amplitude `θ₀ ∈ (0, π)`, given as a solution
  defined for all time, is periodic with period `periodFormula θ₀`. The half-period
  antisymmetry `shift_quarterPeriod_add_quarterPeriod_eq_neg` applied twice gives the
  period `4 * quarterPeriod θ`, which is `periodFormula θ₀` by
  `periodFormula_eq_four_mul_quarterPeriod`. The other part of milestone 6, the existence
  of a global solution — only local existence, `exists_local_solution`, is formalized so
  far — is not part of this statement: the global solution is the hypothesis `hθ`. -/
lemma periodic_periodFormula (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    Function.Periodic θ (S.periodFormula θ₀ : Time) := by
  intro t
  have hper : ((S.periodFormula θ₀ : Time))
      = (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time)))
        + (((quarterPeriod θ : Time)) + ((quarterPeriod θ : Time))) := by
    rw [S.periodFormula_eq_four_mul_quarterPeriod hθ hθ₀ hx0 hv0]
    ext
    simp [Time.add_val]
    ring
  rw [hper, ← add_assoc,
    S.shift_quarterPeriod_add_quarterPeriod_eq_neg hθ hθ₀ hx0 hv0,
    S.shift_quarterPeriod_add_quarterPeriod_eq_neg hθ hθ₀ hx0 hv0, neg_neg]

end SimplePendulum

end ClassicalMechanics
