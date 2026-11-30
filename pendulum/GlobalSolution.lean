/-
Copyright (c) 2026 DG Industry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DG-Industry, Muse-Zarcy
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Periodicity
/-!

# Global existence of the solutions of the simple pendulum

## i. Overview

This module carries out the existence part of milestone 6 of the `TODO` in
`Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`: the motion of the
simple pendulum released from rest at an amplitude `θ₀` is defined for all time. Only
local existence (`SimplePendulum.exists_local_solution`) was formalized before; combined
with the assembly of `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Periodicity`,
which proves periodicity of any global solution, this gives the periodicity of the motion
released from rest at `θ₀ ∈ (0, π)` as an unconditional statement.

The mathematical content is the standard consequence of the phase-space vector field
being globally Lipschitz (`SimplePendulum.phaseVectorField_lipschitz`): an integral curve
through any point exists for all time, because the Picard–Lindelöf theorem can be applied
on steps of a fixed positive length — the Lipschitz bound makes the length of a step
independent of the point the step starts from — and the steps glue by uniqueness. Section
A carries this out for an arbitrary globally Lipschitz vector field on a complete normed
space: a Picard step on an interval of controlled length, the extension of an integral
curve past the right endpoint of its interval (and, by time reversal, past the left one),
the induction to intervals of every length, the gluing of the resulting curves into one
curve defined on the whole line by uniqueness on closed intervals, and finally the
smoothness of an integral curve of a smooth field, by induction on the order of
differentiation through the equation `γ' = F ∘ γ`. Section B applies this to the
phase-space vector field of the pendulum and reads the global solution of the equation of
motion off the phase curve, through the same bridge (`Time.deriv_comp_toRealCLE_of_hasDerivAt`)
as the local existence theorem.

## ii. Key results

- `exists_hasDerivAt_of_lipschitzWith`: a globally Lipschitz vector field on a complete
  normed space admits an integral curve through any point, defined on the whole real line.
- `contDiff_of_forall_hasDerivAt_eq`: an integral curve of a smooth vector field is
  smooth.
- `SimplePendulum.exists_global_solution`: for any initial angle and angular velocity
  there is a solution of the equation of motion, defined for all time, with that initial
  data.
- `SimplePendulum.exists_periodic_of_amplitude`: for every `θ₀ ∈ (0, π)` there is a
  solution released from rest at `θ₀`, and it is periodic with period `periodFormula θ₀`.

## iii. Table of contents

- A. Global existence for globally Lipschitz vector fields
  - A.1. A Picard step of controlled length
  - A.2. Extension of an integral curve past an endpoint
  - A.3. Integral curves on intervals of every length, and on the whole line
  - A.4. Smoothness of integral curves of smooth fields
- B. The global solution of the pendulum
  - B.1. The phase curve for all time
  - B.2. The solution of the equation of motion
  - B.3. Periodicity, unconditionally

## iv. References

* Arnold, Ordinary Differential Equations, Chapter 4 (Proofs of the main theorems), for
  the existence and uniqueness theorem by Picard iteration and the continuation of
  solutions of globally Lipschitz equations to the whole line. [ref: arnold_ode]
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Solution`, for the
  phase-space vector field, its global Lipschitz bound and its smoothness, and for the
  local existence theorem whose bridge to `Time` is reused here.
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Periodicity`, for the
  assembly part of milestone 6, of which this module is the existence part.

-/

@[expose] public section

open Set Time
open scoped Topology NNReal ContDiff

/-!

## A. Global existence for globally Lipschitz vector fields

Throughout this section `F : E → E` is a vector field on a complete normed space `E` over
`ℝ`, globally Lipschitz with constant `K : ℝ≥0`. The Picard–Lindelöf theorem of Mathlib
(`IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`) applies on an interval
`Icc tmin tmax` about a centre `x₀` as soon as the field is bounded by `L` on a closed ball
of radius `a` about `x₀` with `L * max (tmax - t₀) (t₀ - tmin) ≤ a`. For a globally
Lipschitz field the bound on the ball of radius `a` is `‖F x₀‖ + K * a`, so the condition
holds on any step of length `h` with `K * h ≤ 1 / 2`, with `a = 2 * ‖F x₀‖ * h + 1`: the
step length does not shrink as the curve travels. This is what makes the continuation to
the whole line a finite induction on each compact interval rather than a compactness
argument.

-/

section GlobalExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {K : ℝ≥0}

/-!

### A.1. A Picard step of controlled length

-/

/-- A **Picard step** for a globally Lipschitz vector field: on any interval of length
  `h` with `K * h ≤ 1 / 2` there is an integral curve of `F` through any prescribed
  initial point `x₀` at the left endpoint. The point is that the admissible step length
  `h` depends only on the Lipschitz constant, not on `x₀`: on the closed ball of radius
  `a = 2 * ‖F x₀‖ * h + 1` about `x₀` the field is bounded by `‖F x₀‖ + K * a`, and the
  Picard–Lindelöf condition `(‖F x₀‖ + K * a) * h ≤ a` then holds. -/
lemma exists_hasDerivWithinAt_Icc_of_lipschitzWith (hF : LipschitzWith K F)
    (t₀ : ℝ) (x₀ : E) {h : ℝ} (hh : 0 < h) (hKh : (K : ℝ) * h ≤ 1 / 2) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Icc t₀ (t₀ + h),
      HasDerivWithinAt α (F (α t)) (Icc t₀ (t₀ + h)) t := by
  set aℝ := 2 * ‖F x₀‖ * h + 1 with haℝdef
  have haℝ : 0 ≤ aℝ := by
    have h1 : 0 ≤ ‖F x₀‖ := norm_nonneg _
    nlinarith [mul_nonneg h1 hh.le]
  have hKL : 0 ≤ ‖F x₀‖ + (K : ℝ) * aℝ :=
    add_nonneg (norm_nonneg _) (mul_nonneg K.coe_nonneg haℝ)
  have hbound : ∀ x ∈ Metric.closedBall x₀ (Real.toNNReal aℝ),
      ‖F x‖ ≤ ‖F x₀‖ + (K : ℝ) * aℝ := by
    intro x hx
    have hdist : dist x x₀ ≤ aℝ := by
      rwa [Metric.mem_closedBall, Real.coe_toNNReal _ haℝ] at hx
    have h2 : ‖F x - F x₀‖ ≤ (K : ℝ) * aℝ := by
      have hd := hF.dist_le_mul x x₀
      rw [dist_eq_norm] at hd
      exact le_trans hd (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
    calc ‖F x‖ = ‖F x₀ + (F x - F x₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖F x₀‖ + ‖F x - F x₀‖ := norm_add_le _ _
      _ ≤ ‖F x₀‖ + (K : ℝ) * aℝ := by linarith
  have hpl : IsPicardLindelof (fun _ => F)
      (⟨t₀, mem_Icc.2 ⟨le_refl _, by linarith [hh.le]⟩⟩ : Icc t₀ (t₀ + h)) x₀
      (Real.toNNReal aℝ) 0 (Real.toNNReal (‖F x₀‖ + (K : ℝ) * aℝ)) K := by
    refine ⟨fun _ _ => hF.lipschitzOnWith, fun _ _ => continuousOn_const, ?_, ?_⟩
    · intro t _ x hx
      show ‖F x‖ ≤ _
      refine le_trans (hbound x hx) ?_
      rw [Real.coe_toNNReal _ hKL]
    · show (Real.toNNReal (‖F x₀‖ + (K : ℝ) * aℝ) : ℝ) *
          max ((t₀ + h) - t₀) (t₀ - t₀) ≤ (Real.toNNReal aℝ : ℝ) - (0 : ℝ≥0)
      rw [Real.coe_toNNReal _ hKL, Real.coe_toNNReal _ haℝ, NNReal.coe_zero, sub_zero,
        add_sub_cancel_left, sub_self, max_eq_left hh.le]
      have hKa : (K : ℝ) * aℝ * h ≤ aℝ / 2 := by
        have h3 : (K : ℝ) * h * aℝ ≤ (1 / 2) * aℝ :=
          mul_le_mul_of_nonneg_right hKh haℝ
        linarith
      have hFh : ‖F x₀‖ * h ≤ aℝ / 2 := by
        rw [haℝdef]
        have h1 : 0 ≤ ‖F x₀‖ := norm_nonneg _
        linarith [mul_nonneg h1 hh.le]
      calc (‖F x₀‖ + (K : ℝ) * aℝ) * h = ‖F x₀‖ * h + (K : ℝ) * aℝ * h := by ring
        _ ≤ aℝ / 2 + aℝ / 2 := by linarith
        _ = aℝ := by ring
  obtain ⟨α, hα0, hα⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

/-!

### A.2. Extension of an integral curve past an endpoint

An integral curve on `Icc a b` is extended past `b` by a Picard step starting at
`(b, γ b)`, glued to `γ` at `b`: away from the junction the glued curve agrees with one
of the two curves on a neighbourhood or on a relative neighbourhood of the point, and at
the junction the two one-sided derivatives agree, both being `F (γ b)`, which is the
content of `HasDerivWithinAt.union` over `Icc a b ∪ Icc b (b + h) = Icc a (b + h)`.

-/

/-- **Extension past the right endpoint**: an integral curve of a globally Lipschitz
  field on `Icc a b` extends to an integral curve on `Icc a (b + h)`, for any step
  length `h` with `K * h ≤ 1 / 2`, agreeing with the original curve on `Icc a b`. -/
lemma exists_hasDerivWithinAt_Icc_extend_right (hF : LipschitzWith K F)
    {a b : ℝ} (hab : a ≤ b) (γ : ℝ → E)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (F (γ t)) (Icc a b) t)
    {h : ℝ} (hh : 0 < h) (hKh : (K : ℝ) * h ≤ 1 / 2) :
    ∃ γ' : ℝ → E, (∀ t ∈ Icc a b, γ' t = γ t) ∧
      ∀ t ∈ Icc a (b + h), HasDerivWithinAt γ' (F (γ' t)) (Icc a (b + h)) t := by
  obtain ⟨β, hβ0, hβ⟩ := exists_hasDerivWithinAt_Icc_of_lipschitzWith hF b (γ b) hh hKh
  set γ' := fun t => if t ≤ b then γ t else β t with hγ'def
  have hγ'apply : ∀ t, γ' t = if t ≤ b then γ t else β t := fun t => by rw [hγ'def]
  have hagree : ∀ t ∈ Icc a b, γ' t = γ t := fun t ht => by
    rw [hγ'apply]; exact ite_eq_left ht.2
  have hagreeβ : ∀ t ∈ Icc b (b + h), γ' t = β t := by
    intro t ht
    rw [hγ'apply]
    rcases eq_or_lt_of_le ht.1 with hbt | hbt
    · rw [ite_eq_left (le_of_eq hbt.symm), ← hbt, hβ0]
    · exact ite_eq_right (not_le.2 hbt)
  refine ⟨γ', hagree, fun t ht => ?_⟩
  rcases lt_trichotomy t b with htb | htb | htb
  · -- Below the junction: on `Icc a b` the glued curve is `γ`, and near `t` the
    -- sets `Icc a b` and `Icc a (b + h)` agree.
    have e : γ' t = γ t := hagree t ⟨ht.1, htb.le⟩
    have h1 : HasDerivWithinAt γ' (F (γ t)) (Icc a b) t :=
      (hγ t ⟨ht.1, htb.le⟩).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hagree) e
    have hset : Icc a b =ᶠ[𝓝 t] Icc a (b + h) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [Iio_mem_nhds (show t < (t + b) / 2 by linarith)] with x hx
      have hx1 : x < (t + b) / 2 := hx
      constructor
      · intro hx'
        exact ⟨hx'.1, le_trans hx'.2 (by linarith)⟩
      · intro hx'
        exact ⟨hx'.1, by linarith⟩
    rw [e]
    exact h1.congr_set hset
  · -- The junction `t = b`: glue the two one-sided derivatives.
    rw [htb]
    have hγ'b : γ' b = γ b := hagree b ⟨hab, le_refl _⟩
    have h1 : HasDerivWithinAt γ' (F (γ b)) (Icc a b) b :=
      (hγ b ⟨hab, le_refl _⟩).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hagree) hγ'b
    have h2 : HasDerivWithinAt γ' (F (γ b)) (Icc b (b + h)) b := by
      have h2raw : HasDerivWithinAt γ' (F (β b)) (Icc b (b + h)) b :=
        (hβ b ⟨le_refl _, by linarith [hh.le]⟩).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hagreeβ) (by rw [hγ'b, hβ0])
      rwa [hβ0] at h2raw
    have hunion := h1.union h2
    rw [Icc_union_Icc_eq_Icc hab (by linarith [hh.le] : b ≤ b + h)] at hunion
    rwa [hγ'b]
  · -- Above the junction: on `Icc b (b + h)` the glued curve is `β`, and near `t`
    -- the sets `Icc b (b + h)` and `Icc a (b + h)` agree.
    have e : γ' t = β t := hagreeβ t ⟨htb.le, ht.2⟩
    have h1 : HasDerivWithinAt γ' (F (β t)) (Icc b (b + h)) t :=
      (hβ t ⟨htb.le, ht.2⟩).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hagreeβ) e
    have hset : Icc b (b + h) =ᶠ[𝓝 t] Icc a (b + h) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [Ioi_mem_nhds htb] with x hx
      have hx1 : b < x := hx
      constructor
      · intro hx'
        exact ⟨le_trans hab hx1.le, hx'.2⟩
      · intro hx'
        exact ⟨hx1.le, hx'.2⟩
    rw [e]
    exact h1.congr_set hset


/-!

### A.3. Integral curves on intervals of every length, and on the whole line

-/

omit [CompleteSpace E] in
/-- **Time reversal**: if `γ` is an integral curve of `F` on `Icc a b`, then the
  reversed curve `fun s => γ (-s)` is an integral curve of `-F` on `Icc (-b) (-a)`. -/
lemma hasDerivWithinAt_neg_comp {a b : ℝ} (γ : ℝ → E)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (F (γ t)) (Icc a b) t) :
    ∀ t ∈ Icc (-b) (-a), HasDerivWithinAt (fun s => γ (-s)) (-(F (γ (-t))))
      (Icc (-b) (-a)) t := by
  intro t ht
  have hγF : HasFDerivWithinAt γ
      (ContinuousLinearMap.toSpanSingleton ℝ (F (γ (-t)))) (Icc a b) (-t) :=
    (hγ (-t) ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩).hasFDerivWithinAt
  have hmaps : Set.MapsTo (⇑(-(1 : ℝ →L[ℝ] ℝ))) (Icc (-b) (-a)) (Icc a b) := by
    intro s hs
    simp only [neg_apply, one_apply_eq_self]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hcomp := hγF.comp t
    (ContinuousLinearMap.hasFDerivWithinAt (-(1 : ℝ →L[ℝ] ℝ))) hmaps
  have hCLM : (ContinuousLinearMap.toSpanSingleton ℝ (F (γ (-t)))) ∘SL
      (-(1 : ℝ →L[ℝ] ℝ)) =
      ContinuousLinearMap.toSpanSingleton ℝ (-(F (γ (-t)))) := by
    ext
    simp [ContinuousLinearMap.toSpanSingleton_apply, smul_neg]
  rw [hCLM] at hcomp
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 hcomp

/-- **Extension past the left endpoint**: an integral curve of a globally Lipschitz
  field on `Icc a b` extends to an integral curve on `Icc (a - h) b`, for any step
  length `h` with `K * h ≤ 1 / 2`, agreeing with the original curve on `Icc a b`.
  Proved by time reversal from the extension past the right endpoint. -/
lemma exists_hasDerivWithinAt_Icc_extend_left (hF : LipschitzWith K F)
    {a b : ℝ} (hab : a ≤ b) (γ : ℝ → E)
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (F (γ t)) (Icc a b) t)
    {h : ℝ} (hh : 0 < h) (hKh : (K : ℝ) * h ≤ 1 / 2) :
    ∃ γ' : ℝ → E, (∀ t ∈ Icc a b, γ' t = γ t) ∧
      ∀ t ∈ Icc (a - h) b, HasDerivWithinAt γ' (F (γ' t)) (Icc (a - h) b) t := by
  obtain ⟨gl, hagreeL, hgl⟩ := exists_hasDerivWithinAt_Icc_extend_right hF.neg
    (neg_le_neg hab) (fun s => γ (-s)) (hasDerivWithinAt_neg_comp γ hγ) hh hKh
  have hflip := hasDerivWithinAt_neg_comp (F := -F) gl hgl
  refine ⟨fun t => gl (-t), fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := hagreeL (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using h1
  · have h2 := hflip t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [show -(-a + h) = a - h by ring, show -(-b) = b by ring] at h2
    have hFF : -(-F) = F := by
      funext x
      exact neg_neg (F x)
    rw [Pi.neg_apply, neg_neg] at h2
    exact h2

/-- **Integral curves on symmetric intervals of every length**: for every `n` there
  is an integral curve of a globally Lipschitz field through `x₀` on
  `Icc (-(n * h)) (n * h)`, for any step length `h` with `K * h ≤ 1 / 2`. The curve
  on the degenerate interval `Icc 0 0` is the linear curve `x₀ + t • F x₀`; the step
  extends first past the right endpoint, then past the left one. -/
lemma exists_hasDerivWithinAt_Icc_nat_mul (hF : LipschitzWith K F) (x₀ : E)
    {h : ℝ} (hh : 0 < h) (hKh : (K : ℝ) * h ≤ 1 / 2) :
    ∀ n : ℕ, ∃ γ : ℝ → E, γ 0 = x₀ ∧
      ∀ t ∈ Icc (-((n : ℝ) * h)) ((n : ℝ) * h),
        HasDerivWithinAt γ (F (γ t)) (Icc (-((n : ℝ) * h)) ((n : ℝ) * h)) t := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun t => x₀ + t • F x₀, by simp, fun t ht => ?_⟩
    simp only [Nat.cast_zero, zero_mul, neg_zero] at ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst ht0
    simp only [zero_smul, add_zero]
    have hder : HasDerivAt (fun t => x₀ + t • F x₀) (F x₀) (0 : ℝ) := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (F x₀)
      have h2 := h1.const_add x₀
      simpa using h2
    exact hder.hasDerivWithinAt
  | succ n ih =>
    obtain ⟨γ, hγ0, hγ⟩ := ih
    have hnn : (0 : ℝ) ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    have hmul : ((n : ℝ) * h) ≤ ((n : ℝ) * h) + h := by linarith
    obtain ⟨γ₁, hagree₁, hγ₁⟩ := exists_hasDerivWithinAt_Icc_extend_right hF
      (by linarith) γ hγ hh hKh
    obtain ⟨γ₂, hagree₂, hγ₂⟩ := exists_hasDerivWithinAt_Icc_extend_left hF
      (by linarith) γ₁ hγ₁ hh hKh
    refine ⟨γ₂, ?_, fun t ht => ?_⟩
    · rw [hagree₂ 0 ⟨by linarith, by linarith⟩, hagree₁ 0 ⟨by linarith, by linarith⟩, hγ0]
    · have hcast : (((n + 1 : ℕ) : ℝ)) * h = (n : ℝ) * h + h := by push_cast; ring
      rw [hcast] at ht ⊢
      rw [show -((n : ℝ) * h) - h = -((n : ℝ) * h + h) by ring] at hγ₂
      exact hγ₂ t ht

/-- **Global existence**: a globally Lipschitz vector field on a complete normed
  space admits an integral curve through any point, defined on the whole real line.
  The curve is glued from the curves on the symmetric intervals `Icc (-(N * h)) (N * h)`
  with `N = ⌊|t| / h⌋₊ + 1` at the point `t`; the pieces agree on common intervals by
  uniqueness (`ODE_solution_unique_of_mem_Icc`), so near each point the glued curve
  agrees with a single piece. -/
lemma exists_hasDerivAt_of_lipschitzWith (hF : LipschitzWith K F) (x₀ : E)
    {h : ℝ} (hh : 0 < h) (hKh : (K : ℝ) * h ≤ 1 / 2) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (F (γ t)) t := by
  choose γ hγ0 hγ using exists_hasDerivWithinAt_Icc_nat_mul hF x₀ hh hKh
  have hcoh : ∀ {m n : ℕ}, m ≤ n → ∀ s ∈ Icc (-((m : ℝ) * h)) ((m : ℝ) * h),
      γ n s = γ m s := by
    intro m n hmn s hs
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have hs0 : s = 0 := by
        simp only [hm, Nat.cast_zero, zero_mul, neg_zero] at hs
        exact le_antisymm hs.2 hs.1
      rw [hs0, hγ0 n, hγ0 m]
    · have hmul : ((m : ℝ) * h) ≤ ((n : ℝ) * h) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hh.le
      have hsub : Icc (-((m : ℝ) * h)) ((m : ℝ) * h) ⊆
          Icc (-((n : ℝ) * h)) ((n : ℝ) * h) :=
        Icc_subset_Icc (by linarith) hmul
      have hmpos : (0 : ℝ) < (m : ℝ) * h := mul_pos (by exact_mod_cast hm) hh
      exact ODE_solution_unique_of_mem_Icc (s := fun _ => Set.univ) (v := fun _ => F)
        (a := -((m : ℝ) * h)) (b := ((m : ℝ) * h)) (t₀ := (0 : ℝ)) (f := γ n) (g := γ m)
        (fun _ _ => hF.lipschitzOnWith) ⟨by linarith, by linarith⟩
        (fun t ht => ((hγ n t (hsub ht)).continuousWithinAt).mono hsub)
        (fun t ht => (hγ n t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
          (Icc_mem_nhds (by linarith [ht.1, hmul]) (by linarith [ht.2, hmul])))
        (fun _ _ => trivial)
        (fun t ht => (hγ m t ht).continuousWithinAt)
        (fun t ht => (hγ m t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (fun _ _ => trivial)
        (by rw [hγ0 n, hγ0 m]) hs
  refine ⟨fun t => γ (⌊|t| / h⌋₊ + 1) t, ?_, fun t => ?_⟩
  · show γ (⌊|(0 : ℝ)| / h⌋₊ + 1) 0 = x₀
    have hidx : ⌊|(0 : ℝ)| / h⌋₊ + 1 = 1 := by simp
    rw [hidx]
    exact hγ0 1
  · set N := ⌊|t| / h⌋₊ + 1 with hNdef
    have hNcast : (N : ℝ) = (⌊|t| / h⌋₊ : ℝ) + 1 := by
      rw [hNdef]; push_cast; ring
    have hlt : |t| < (N : ℝ) * h := by
      have h1 : |t| / h < (⌊|t| / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hh).1 h1
      rw [hNcast]
      linarith
    have htIcc : t ∈ Icc (-((N : ℝ) * h)) ((N : ℝ) * h) := abs_le.1 hlt.le
    have hderN : HasDerivAt (γ N) (F (γ N t)) t :=
      (hγ N t htIcc).hasDerivAt
        (Icc_mem_nhds (by have h3 := abs_lt.1 hlt; linarith [h3.1])
          (by have h3 := abs_lt.1 hlt; linarith [h3.2]))
    have heq : (fun s => γ (⌊|s| / h⌋₊ + 1) s) =ᶠ[𝓝 t] γ N := by
      have hδ : (0 : ℝ) < (N : ℝ) * h - |t| := by linarith
      filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have hsabs : |s| < (N : ℝ) * h := by
        have h1 : |s| ≤ |t| + |s - t| := by
          have h2 := abs_add_le t (s - t)
          have e : t + (s - t) = s := by ring
          rw [e] at h2
          exact h2
        linarith
      rcases le_total (⌊|s| / h⌋₊ + 1) N with hle | hle
      · have hslt : |s| < ((⌊|s| / h⌋₊ + 1 : ℕ) : ℝ) * h := by
          have h1 : |s| / h < (⌊|s| / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2 := (div_lt_iff₀ hh).1 h1
          have hcast : ((⌊|s| / h⌋₊ + 1 : ℕ) : ℝ) = (⌊|s| / h⌋₊ : ℝ) + 1 := by
            push_cast; ring
          rw [hcast]
          linarith
        exact (hcoh hle s (abs_le.1 hslt.le)).symm
      · exact hcoh hle s (abs_le.1 hsabs.le)
    exact hderN.congr_of_eventuallyEq heq

/-!

### A.4. Smoothness of integral curves of smooth fields

If `γ' = G ∘ γ` holds pointwise and `G` is smooth, then `γ` is smooth: the derivative
of `γ` is `G ∘ γ`, which gains one order of differentiability over `γ` at each step of
an induction on the order, and `contDiff_succ_iff_hasFDerivAt` closes the step, the
derivative being written as the composition of the constant field of linear maps
`1` with `G ∘ γ` through `ContinuousLinearMap.smulRight`.

-/

omit [CompleteSpace E] in
/-- **Smoothness bootstrap**: an integral curve of a smooth vector field is smooth. -/
lemma contDiff_of_forall_hasDerivAt_eq {G : E → E} (hG : ContDiff ℝ ∞ G)
    (γ : ℝ → E) (hγ : ∀ t : ℝ, HasDerivAt γ (G (γ t)) t) :
    ContDiff ℝ ∞ γ := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 (fun t => (hγ t).continuousAt)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun t => ContinuousLinearMap.toSpanSingleton ℝ (G (γ t)), ?_,
      fun t => (hγ t).hasFDerivAt⟩
    have hle : (n : WithTop ℕ∞) ≤ ∞ := by simp
    have hGn : ContDiff ℝ (n : WithTop ℕ∞) G := hG.of_le hle
    have h1 : ContDiff ℝ (n : WithTop ℕ∞) (G ∘ γ) := hGn.comp ih
    have h2 : ContDiff ℝ (n : WithTop ℕ∞)
        (fun t => (1 : ℝ →L[ℝ] ℝ).smulRight ((G ∘ γ) t)) :=
      contDiff_const.smulRight h1
    simpa [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using h2

end GlobalExistence

/-!

## B. The global solution of the pendulum

-/

namespace ClassicalMechanics

namespace SimplePendulum

variable (S : SimplePendulum)

/-- **The phase curve for all time**: for any initial point `(x₀, v₀)` of the phase
  space there is a smooth integral curve of the phase-space vector field through it,
  defined on the whole real line. The vector field is globally Lipschitz
  (`phaseVectorField_lipschitz`), so Section A applies, with the step length
  `h = 1 / (2 * (1 + ω²))`, for which `(1 + ω²) * h = 1 / 2`. -/
lemma exists_phaseCurve (x₀ v₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      γ 0 = (x₀, v₀) ∧ (∀ τ : ℝ, HasDerivAt γ (S.phaseVectorField (γ τ)) τ) ∧
        ContDiff ℝ ∞ γ := by
  have hpos : (0 : ℝ) < 1 + S.ω ^ 2 := by
    have h1 : 0 ≤ S.ω ^ 2 := sq_nonneg _
    linarith
  have hKh : (Real.toNNReal (1 + S.ω ^ 2) : ℝ) * (1 / (2 * (1 + S.ω ^ 2))) ≤ 1 / 2 := by
    rw [Real.coe_toNNReal _ hpos.le]
    have heq : (1 + S.ω ^ 2) * (1 / (2 * (1 + S.ω ^ 2))) = 1 / 2 := by
      field_simp
    exact le_of_eq heq
  obtain ⟨γ, hγ0, hγ⟩ := exists_hasDerivAt_of_lipschitzWith S.phaseVectorField_lipschitz
    (x₀, v₀) (h := 1 / (2 * (1 + S.ω ^ 2))) (by positivity) hKh
  exact ⟨γ, hγ0, hγ,
    contDiff_of_forall_hasDerivAt_eq (S.phaseVectorField_contDiff ∞) γ hγ⟩

/-- **Global existence for the pendulum**: for any initial angle `x₀` and angular
  velocity `v₀` there is a solution of the equation of motion, defined for all time,
  with `θ 0 = x₀` and `∂ₜ θ 0 = v₀`. The solution is the first component of the global
  phase curve of `exists_phaseCurve`, read back through the bridge
  `Time.deriv_comp_toRealCLE_of_hasDerivAt` of `exists_local_solution`; its smoothness
  is the composition of the smoothness of the phase curve with `Time.val_contDiff`. -/
lemma exists_global_solution (x₀ v₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ θ : Time → EuclideanSpace ℝ (Fin 1), S.IsSolution θ ∧ θ 0 = x₀ ∧ ∂ₜ θ 0 = v₀ := by
  obtain ⟨γ, hγ0, hγ, hγsm⟩ := S.exists_phaseCurve x₀ v₀
  have hd1 : ∀ t : Time,
      ∂ₜ (fun s => (γ (Time.toRealCLE s)).1) t = (γ (Time.toRealCLE t)).2 := by
    intro t
    have hfst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp_hasDerivAt (Time.toRealCLE t)
      (hγ (Time.toRealCLE t))
    apply Time.deriv_comp_toRealCLE_of_hasDerivAt (fun τ => (γ τ).1) t
    simpa [Function.comp_def, phaseVectorField] using hfst
  have hev : ∀ t : Time,
      ∂ₜ (fun s => (γ (Time.toRealCLE s)).1) =ᶠ[nhds t]
        fun s => (γ (Time.toRealCLE s)).2 :=
    fun t => Filter.Eventually.of_forall fun s => hd1 s
  have hd2 : ∀ t : Time,
      ∂ₜ (∂ₜ (fun s => (γ (Time.toRealCLE s)).1)) t =
        (S.phaseVectorField (γ (Time.toRealCLE t))).2 := by
    intro t
    have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.comp_hasDerivAt (Time.toRealCLE t)
      (hγ (Time.toRealCLE t))
    have h2 : ∂ₜ (fun s => (γ (Time.toRealCLE s)).2) t =
        (S.phaseVectorField (γ (Time.toRealCLE t))).2 := by
      apply Time.deriv_comp_toRealCLE_of_hasDerivAt (fun τ => (γ τ).2) t
      simpa [Function.comp_def] using hsnd
    rw [Time.deriv_eq, (hev t).fderiv_eq, ← Time.deriv_eq, h2]
  refine ⟨fun t => (γ (Time.toRealCLE t)).1, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hcomp : ContDiff ℝ ∞ (fun t => γ (Time.toRealCLE t)) :=
      hγsm.comp Time.val_contDiff
    exact hcomp.fst
  · intro t
    rw [hd2 t]
    exact S.inertia_smul_eq_torque _
  · show (γ (Time.toRealCLE 0)).1 = x₀
    rw [map_zero, hγ0]
  · rw [hd1 0, map_zero, hγ0]

/-- **Periodicity, unconditionally**: for every amplitude `θ₀ ∈ (0, π)` there is a
  solution of the equation of motion released from rest at `θ₀`, and it is periodic
  with period `periodFormula θ₀`. This is the assembly
  `SimplePendulum.periodic_periodFormula` of the periodicity module, whose hypothesis
  of a global solution is discharged by `exists_global_solution` at the initial point
  `(single 0 θ₀, 0)`; it completes milestone 6 of the `TODO` in
  `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`. -/
lemma exists_periodic_of_amplitude (θ₀ : ℝ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    ∃ θ : Time → EuclideanSpace ℝ (Fin 1), S.IsSolution θ ∧ θ 0 0 = θ₀ ∧ ∂ₜ θ 0 = 0 ∧
      Function.Periodic θ (S.periodFormula θ₀ : Time) := by
  obtain ⟨θ, hθ, hx0, hv0⟩ := S.exists_global_solution (EuclideanSpace.single 0 θ₀) 0
  have hx0' : θ 0 0 = θ₀ := by
    rw [hx0]
    simp
  exact ⟨θ, hθ, hx0', hv0, S.periodic_periodFormula hθ hθ₀ hx0' hv0⟩

end SimplePendulum

end ClassicalMechanics
