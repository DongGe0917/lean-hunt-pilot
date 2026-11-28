/-
Copyright (c) 2026 DG Industry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DG-Industry, Muse-Zarcy
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Descent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# The quarter period of the simple pendulum as a definite integral

## i. Overview

The quarter period of the simple pendulum released from rest at an amplitude `θ₀` with
`0 < θ₀ < π` was identified in the companion module
`Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Descent` with the first hitting time of
the bottom of the swing, `SimplePendulum.quarterPeriod`. This module carries out milestone 4
of the `TODO` in `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`: it turns
the pointwise energy first integral `θ̇² = 2ω²(cos θ - cos θ₀)` into the definite integral

`quarterPeriod θ = √(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)`,

the quadrature of the descent. Along the descent the angular velocity is the negative square
root of the energy expression, `θ̇ = -√(2ω²(cos θ - cos θ₀))`, so the time of descent is the
integral of the reciprocal square root over the angle. The change of variables from the time
to the angle is singular at the release instant, where the angular velocity vanishes; it is
therefore carried out on a truncated descent `[ε, quarterPeriod θ]` first, where everything
is smooth, and the endpoint `ε = 0` is reached by continuity of the integral at its upper
limit. That continuity rests on the integrability of the integrand on the whole of
`[0, θ₀]`, which is proved here by a comparison estimate at the singular endpoint:
`cos θ - cos θ₀ ≥ c (θ₀ - θ)` with an explicit positive constant `c`, against the integrable
majorant `(θ₀ - θ)^(-1/2)`.

## ii. Key results

- `SimplePendulum.deriv_angle_eq_neg_rpow`: along the descent, up to and including the
  quarter period, the angular velocity is the negative square root of the energy expression,
  `θ̇ = -((2ω²)(cos θ - cos θ₀))^(1/2)`.
- `SimplePendulum.integrableOn_cos_sub_rpow`: the quadrature integrand
  `(cos θ - cos θ₀)^(-1/2)` is integrable on `[0, θ₀]`, by comparison with `(θ₀ - θ)^(-1/2)`.
- `SimplePendulum.quarterPeriod_eq_integral`: the quarter period is the definite integral
  `√(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)` of the `TODO` in `PeriodFormula`
  (milestone 4).

## iii. Table of contents

- A. The angular velocity as a square root
  - A.1. The angular velocity up to the quarter period
  - A.2. The square root formula
- B. Integrability of the quadrature integrand
  - B.1. A comparison estimate at the singular endpoint
  - B.2. Integrability
- C. The change of variables along a truncated descent
- D. The quarter period as a definite integral

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §11, Problem 1: the quarter period as the quadrature
  of the energy first integral. [ref: landau_mechanics]
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`, for the list
  of milestones of which this module carries out milestone 4.
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Descent`, for the first
  hitting time and the monotonicity of the descent (milestone 3).

-/

@[expose] public section

open Real Time MeasureTheory Topology
open scoped ContDiff

namespace ClassicalMechanics

namespace SimplePendulum

variable (S : SimplePendulum) {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ}

/-!

## A. The angular velocity as a square root

The energy first integral of `Descent` gives the square of the angular velocity along the
descent. Since the angular velocity is negative there — up to and including the quarter
period itself, where it is still nonzero — it is the negative square root of the energy
expression, and the cosine gap in that expression is positive.

-/

/-!

### A.1. The angular velocity up to the quarter period

-/

/-- The cosine of an amplitude in `(0, π)` is below `1`. -/
lemma cos_amplitude_lt_one (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) : Real.cos θ₀ < 1 := by
  have h := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_refl 0, Real.pi_pos.le⟩)
    (Set.mem_Icc.mpr ⟨hθ₀.1.le, hθ₀.2.le⟩) hθ₀.1
  rwa [Real.cos_zero] at h

/-- Before the quarter period, the cosine gap of the energy first integral is positive: the
  angle lies strictly between `0` and `θ₀`, and `cos` is strictly antitone on `[0, π]`. -/
lemma cos_angle_sub_cos_pos (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) {τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 (quarterPeriod θ)) :
    0 < Real.cos (angle θ τ) - Real.cos θ₀ := by
  have h1 : 0 < angle θ τ := S.angle_pos_of_lt_quarterPeriod hθ hθ₀ hx0 hv0 hτ
  have h2 : angle θ τ < θ₀ := S.angle_lt_of_lt_quarterPeriod hθ hθ₀ hx0 hv0 hτ
  exact sub_pos.mpr (Real.strictAntiOn_cos ⟨h1.le, h2.le.trans hθ₀.2.le⟩
    ⟨hθ₀.1.le, hθ₀.2.le⟩ h2)

/-- The angular velocity of the motion released from rest is negative up to and including
  the quarter period: on `(0, quarterPeriod θ)` this is `Descent`'s
  `deriv_angle_neg_of_lt_quarterPeriod`, and at the quarter period itself the angular
  velocity is still nonzero — its square is `2ω²(1 - cos θ₀) > 0` — while continuity from
  the left keeps it nonpositive, hence negative. -/
lemma deriv_angle_neg_of_mem_Ioc (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc 0 (quarterPeriod θ)) : deriv (angle θ) τ < 0 := by
  rcases eq_or_lt_of_le hτ.2 with h | h
  · subst h
    have hqpos : 0 < quarterPeriod θ := (S.quarterPeriod_mem hθ hθ₀ hx0 hv0).1
    have hsq : (deriv (angle θ) (quarterPeriod θ)) ^ 2
        = (2 * S.ω ^ 2) * (1 - Real.cos θ₀) := by
      have hE := S.sq_deriv_angle hθ hx0 hv0 (quarterPeriod θ)
      rw [← S.ω_sq, (S.quarterPeriod_mem hθ hθ₀ hx0 hv0).2, Real.cos_zero] at hE
      exact hE
    have hne : deriv (angle θ) (quarterPeriod θ) ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hsq
      have hpos : (0 : ℝ) < (2 * S.ω ^ 2) * (1 - Real.cos θ₀) :=
        mul_pos (mul_pos two_pos (pow_pos S.ω_pos 2))
          (sub_pos.mpr (cos_amplitude_lt_one hθ₀))
      linarith
    have hle : deriv (angle θ) (quarterPeriod θ) ≤ 0 := by
      have htendsto : Filter.Tendsto (deriv (angle θ))
          (𝓝[Set.Iio (quarterPeriod θ)] (quarterPeriod θ))
          (𝓝 (deriv (angle θ) (quarterPeriod θ))) :=
        (S.continuous_deriv_angle hθ).continuousWithinAt
      have hmem : Set.Iio (quarterPeriod θ) ∩ Set.Ioi 0
          ∈ 𝓝[Set.Iio (quarterPeriod θ)] (quarterPeriod θ) :=
        inter_mem_nhdsWithin _ (Ioi_mem_nhds hqpos)
      have hev : ∀ᶠ τ in 𝓝[Set.Iio (quarterPeriod θ)] (quarterPeriod θ),
          deriv (angle θ) τ ∈ Set.Iic 0 := by
        filter_upwards [hmem] with τ hτ
        exact (S.deriv_angle_neg_of_lt_quarterPeriod hθ hθ₀ hx0 hv0 ⟨hτ.2, hτ.1⟩).le
      exact isClosed_Iic.mem_of_tendsto htendsto hev
    exact lt_of_le_of_ne hle hne
  · exact S.deriv_angle_neg_of_lt_quarterPeriod hθ hθ₀ hx0 hv0 ⟨hτ.1, h⟩

/-- The cosine gap of the energy first integral is positive up to and including the quarter
  period: before it the angle lies strictly between `0` and `θ₀`, and at the quarter period
  the gap is `1 - cos θ₀ > 0`. -/
lemma cos_angle_sub_cos_pos_of_mem_Ioc (hθ : S.IsSolution θ)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc 0 (quarterPeriod θ)) :
    0 < Real.cos (angle θ τ) - Real.cos θ₀ := by
  rcases eq_or_lt_of_le hτ.2 with h | h
  · subst h
    rw [(S.quarterPeriod_mem hθ hθ₀ hx0 hv0).2, Real.cos_zero]
    exact sub_pos.mpr (cos_amplitude_lt_one hθ₀)
  · exact S.cos_angle_sub_cos_pos hθ hθ₀ hx0 hv0 ⟨hτ.1, h⟩

/-!

### A.2. The square root formula

-/

/-- The angular velocity along the descent, up to and including the quarter period, is the
  negative square root of the energy expression: at every `τ ∈ (0, quarterPeriod θ]`,
  `θ̇ = -((2ω²)(cos θ - cos θ₀))^(1/2)`. This is the energy first integral
  `SimplePendulum.sq_deriv_angle` with the sign of `Descent`'s
  `deriv_angle_neg_of_mem_Ioc`. -/
lemma deriv_angle_eq_neg_rpow (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) {τ : ℝ}
    (hτ : τ ∈ Set.Ioc 0 (quarterPeriod θ)) :
    deriv (angle θ) τ =
      -((2 * S.ω ^ 2) * (Real.cos (angle θ τ) - Real.cos θ₀)) ^ (1 / 2 : ℝ) := by
  have hneg : deriv (angle θ) τ < 0 := S.deriv_angle_neg_of_mem_Ioc hθ hθ₀ hx0 hv0 hτ
  have hsq : (deriv (angle θ) τ) ^ 2
      = (2 * S.ω ^ 2) * (Real.cos (angle θ τ) - Real.cos θ₀) := by
    have hE := S.sq_deriv_angle hθ hx0 hv0 τ
    rwa [← S.ω_sq] at hE
  have hX : ((2 * S.ω ^ 2) * (Real.cos (angle θ τ) - Real.cos θ₀)) ^ (1 / 2 : ℝ)
      = -(deriv (angle θ) τ) := by
    rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
  rw [hX, neg_neg]

/-!

## B. Integrability of the quadrature integrand

The integrand `(cos θ - cos θ₀)^(-1/2)` blows up at the release angle `θ₀`, where the
angular velocity vanishes. It is nevertheless integrable there: the cosine gap vanishes
only linearly, `cos θ - cos θ₀ ≥ c (θ₀ - θ)` with an explicit positive constant `c`, so the
integrand is dominated by the integrable majorant `c^(-1/2) (θ₀ - θ)^(-1/2)`.

-/

/-!

### B.1. A comparison estimate at the singular endpoint

-/

/-- On the upper half `[θ₀/2, θ₀]` of the amplitude interval, `sin` stays above the smaller
  of its endpoint values: it increases up to `π/2` and decreases afterwards, by
  `sin (π - x) = sin x`. -/
lemma sin_ge_min_sin_of_mem_Icc (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) {x : ℝ}
    (hx : x ∈ Set.Icc (θ₀ / 2) θ₀) :
    min (Real.sin (θ₀ / 2)) (Real.sin θ₀) ≤ Real.sin x := by
  have hpi := Real.pi_pos
  rcases le_total x (Real.pi / 2) with hx2 | hx2
  · rcases eq_or_lt_of_le hx.1 with h | h
    · exact le_trans (min_le_left _ _) (le_of_eq (congrArg Real.sin h))
    · exact le_trans (min_le_left _ _)
        (Real.strictMonoOn_sin ⟨by linarith [hθ₀.1, hpi], by linarith [hx.1, hx2]⟩
          ⟨by linarith [hx.1, hθ₀.1, hpi], hx2⟩ h).le
  · rcases eq_or_lt_of_le hx.2 with h | h
    · exact le_trans (min_le_right _ _) (le_of_eq (congrArg Real.sin h).symm)
    · have h3 : Real.sin θ₀ ≤ Real.sin x := by
        rw [← Real.sin_pi_sub θ₀, ← Real.sin_pi_sub x]
        exact (Real.strictMonoOn_sin ⟨by linarith [hθ₀.2, hpi], by linarith [hx.2, hx2]⟩
          ⟨by linarith [hx.2, hθ₀.2, hpi], by linarith [hx2]⟩ (by linarith [h])).le
      exact le_trans (min_le_right _ _) h3

/-- For `x ∈ [0, π/2]`, `x cos x ≤ sin x`: by the mean value theorem `sin x = x cos c` for
  some `c ∈ (0, x)`, and `cos` is antitone on `[0, π]`, so `cos c ≥ cos x`. -/
lemma sin_ge_mul_cos_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 2)) :
    x * Real.cos x ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]; simp
  obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope Real.sin h
    Real.continuous_sin.continuousOn
    (fun y _ => (Real.hasDerivAt_sin y).differentiableAt.differentiableWithinAt)
  have hslope : Real.sin x = x * Real.cos c := by
    have hx0 : (x : ℝ) ≠ 0 := ne_of_gt h
    rw [Real.deriv_sin, Real.sin_zero, sub_zero, sub_zero] at hcs
    rw [hcs]; field_simp
  rw [hslope]
  exact mul_le_mul_of_nonneg_left
    (Real.cos_le_cos_of_nonneg_of_le_pi hc.1.le (by linarith [hx.2, Real.pi_pos]) hc.2.le)
    hx.1

/-- The comparison estimate at the singular endpoint: on `[0, θ₀]` the cosine gap is at
  least linear in the distance to `θ₀`,
  `cos θ - cos θ₀ ≥ c (θ₀ - θ)` with `c = min (sin (θ₀/2)) (sin θ₀) * cos (θ₀/2)`. This is
  the factorisation `cos θ - cos θ₀ = 2 sin((θ₀+θ)/2) sin((θ₀-θ)/2)` with the first factor
  bounded below by `sin_ge_min_sin_of_mem_Icc` and the second by
  `sin_ge_mul_cos_of_mem_Icc`. -/
lemma cos_sub_cos_ge_of_mem_Icc (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) {u : ℝ}
    (hu : u ∈ Set.Icc 0 θ₀) :
    min (Real.sin (θ₀ / 2)) (Real.sin θ₀) * Real.cos (θ₀ / 2) * (θ₀ - u)
      ≤ Real.cos u - Real.cos θ₀ := by
  have hpi := Real.pi_pos
  have hfac : Real.cos u - Real.cos θ₀
      = 2 * Real.sin ((θ₀ + u) / 2) * Real.sin ((θ₀ - u) / 2) := by
    have h := Real.cos_sub_cos u θ₀
    rw [show (u + θ₀) / 2 = (θ₀ + u) / 2 by ring,
      show (u - θ₀) / 2 = -((θ₀ - u) / 2) by ring, Real.sin_neg] at h
    rw [h]; ring
  have hsin1 : min (Real.sin (θ₀ / 2)) (Real.sin θ₀) ≤ Real.sin ((θ₀ + u) / 2) :=
    sin_ge_min_sin_of_mem_Icc hθ₀ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hsin2 : ((θ₀ - u) / 2) * Real.cos ((θ₀ - u) / 2) ≤ Real.sin ((θ₀ - u) / 2) :=
    sin_ge_mul_cos_of_mem_Icc ⟨by linarith [hu.2], by linarith [hu.1, hθ₀.2, hpi]⟩
  have hcos : Real.cos (θ₀ / 2) ≤ Real.cos ((θ₀ - u) / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hu.2]) (by linarith [hθ₀.2, hpi])
      (by linarith [hu.1])
  have hsin1pos : 0 ≤ min (Real.sin (θ₀ / 2)) (Real.sin θ₀) :=
    le_min (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₀.1]) (by linarith [hθ₀.2]))
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ₀.1.le hθ₀.2.le)
  have hsin1'pos : 0 ≤ Real.sin ((θ₀ + u) / 2) := le_trans hsin1pos hsin1
  have hcospos : 0 ≤ Real.cos (θ₀ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ₀.1, hpi], by linarith [hθ₀.2, hpi]⟩
  rw [hfac]
  calc min (Real.sin (θ₀ / 2)) (Real.sin θ₀) * Real.cos (θ₀ / 2) * (θ₀ - u)
      = min (Real.sin (θ₀ / 2)) (Real.sin θ₀)
        * (Real.cos (θ₀ / 2) * (θ₀ - u)) := by ring
    _ ≤ Real.sin ((θ₀ + u) / 2) * (Real.cos (θ₀ / 2) * (θ₀ - u)) :=
        mul_le_mul_of_nonneg_right hsin1 (mul_nonneg hcospos (sub_nonneg.mpr hu.2))
    _ = Real.sin ((θ₀ + u) / 2) * (2 * (((θ₀ - u) / 2) * Real.cos (θ₀ / 2))) := by ring
    _ ≤ Real.sin ((θ₀ + u) / 2) * (2 * (((θ₀ - u) / 2) * Real.cos ((θ₀ - u) / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcos (by linarith [hu.2])) (by norm_num)) hsin1'pos
    _ ≤ Real.sin ((θ₀ + u) / 2) * (2 * Real.sin ((θ₀ - u) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin2 (by norm_num)) hsin1'pos
    _ = 2 * Real.sin ((θ₀ + u) / 2) * Real.sin ((θ₀ - u) / 2) := by ring

/-!

### B.2. Integrability

-/

/-- The majorant `(θ₀ - θ)^(-1/2)` is integrable on `[0, θ₀]`: it is the derivative of the
  continuous function `-2(θ₀ - θ)^(1/2)`, and the derivative is nonnegative, so
  `intervalIntegral.integrableOn_deriv_of_nonneg` applies. -/
lemma integrableOn_sub_rpow :
    IntegrableOn (fun u => (θ₀ - u) ^ (-(1 / 2 : ℝ))) (Set.Icc 0 θ₀) volume := by
  have h := intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun u => -2 * (θ₀ - u) ^ (1 / 2 : ℝ)) (g' := fun u => (θ₀ - u) ^ (-(1 / 2 : ℝ)))
    (a := 0) (b := θ₀)
    ((continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)))).continuousOn)
    (fun x hx => by
      have hne : θ₀ - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx.2)
      have h1 := ((hasDerivAt_id x).const_sub θ₀).rpow_const (p := (1 / 2 : ℝ)) (Or.inl hne)
      have h2 := h1.const_mul (-2)
      have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      simp only [id_eq] at h2
      rw [hexp] at h2
      convert h2 using 1
      ring)
    (fun x hx => Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  exact (integrableOn_Icc_iff_integrableOn_Ioc (a := 0) (b := θ₀) (μ := volume)).mpr h

/-- The quadrature integrand `(cos θ - cos θ₀)^(-1/2)` is strongly measurable: it is
  continuous at every point where the cosine gap is nonzero — including where the gap is
  negative, since `Real.rpow` at a fixed exponent is continuous at every nonzero base — and
  the exceptional set, where the gap vanishes, is countable, being covered by the two
  arithmetic progressions `θ₀ + 2πℤ` and `-θ₀ + 2πℤ` from `Real.cos_eq_cos_iff`. -/
lemma stronglyMeasurable_cos_sub_rpow :
    StronglyMeasurable (fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) := by
  apply ContinuousOn.stronglyMeasurable_of_countable_compl
    (s := {u : ℝ | Real.cos u - Real.cos θ₀ ≠ 0})
  · intro u hu
    have hcont : ContinuousAt (fun u => Real.cos u - Real.cos θ₀) u :=
      (Real.continuous_cos.sub continuous_const).continuousAt
    exact (hcont.rpow_const (Or.inl hu)).continuousWithinAt
  · have hsub : {u : ℝ | Real.cos u - Real.cos θ₀ = 0} ⊆
        (fun k : ℤ => θ₀ + 2 * Real.pi * k) '' Set.univ ∪
        (fun k : ℤ => -θ₀ + 2 * Real.pi * k) '' Set.univ := by
      intro u hu
      have hu' : Real.cos u = Real.cos θ₀ := sub_eq_zero.mp hu
      rw [Real.cos_eq_cos_iff] at hu'
      obtain ⟨k, hk | hk⟩ := hu'
      · refine Set.mem_union_left _ ⟨-k, Set.mem_univ _, ?_⟩
        have h2 : u = θ₀ - 2 * (k : ℝ) * Real.pi := by linarith [hk]
        rw [h2]; push_cast; ring
      · refine Set.mem_union_right _ ⟨k, Set.mem_univ _, ?_⟩
        have h2 : u = -θ₀ + 2 * (k : ℝ) * Real.pi := by linarith [hk]
        rw [h2]; ring
    simp only [Set.compl_ofPred, ne_eq, not_not]
    exact ((Set.countable_univ.image _).union (Set.countable_univ.image _)).mono hsub

/-- The quadrature integrand `(cos θ - cos θ₀)^(-1/2)` is integrable on `[0, θ₀]`: by the
  comparison estimate `cos_sub_cos_ge_of_mem_Icc` it is dominated by
  `c^(-1/2) (θ₀ - θ)^(-1/2)` with `c > 0` the constant of that estimate, and the majorant is
  integrable by `integrableOn_sub_rpow`. At the endpoint `θ₀` itself both sides vanish. -/
lemma integrableOn_cos_sub_rpow (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    IntegrableOn (fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      (Set.Icc 0 θ₀) volume := by
  have hpi := Real.pi_pos
  have hcpos : 0 < min (Real.sin (θ₀ / 2)) (Real.sin θ₀) * Real.cos (θ₀ / 2) :=
    mul_pos (lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1])
        (by linarith [hθ₀.2]))
      (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2))
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀.1, hpi], by linarith [hθ₀.2, hpi]⟩)
  have hmajor : IntegrableOn
      (fun u => (min (Real.sin (θ₀ / 2)) (Real.sin θ₀) * Real.cos (θ₀ / 2))
          ^ (-(1 / 2 : ℝ)) * (θ₀ - u) ^ (-(1 / 2 : ℝ))) (Set.Icc 0 θ₀) volume :=
    (integrableOn_sub_rpow).const_mul _
  refine MeasureTheory.Integrable.mono' hmajor
    (stronglyMeasurable_cos_sub_rpow).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with u hu
  by_cases huu : u = θ₀
  · rw [huu]
    show ‖(Real.cos θ₀ - Real.cos θ₀) ^ (-(1 / 2 : ℝ))‖
      ≤ (min (Real.sin (θ₀ / 2)) (Real.sin θ₀) * Real.cos (θ₀ / 2)) ^ (-(1 / 2 : ℝ))
        * (θ₀ - θ₀) ^ (-(1 / 2 : ℝ))
    rw [sub_self, sub_self, Real.zero_rpow (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)]
    simp
  · have hgap : 0 < Real.cos u - Real.cos θ₀ :=
      sub_pos.mpr (Real.strictAntiOn_cos ⟨hu.1, hu.2.trans hθ₀.2.le⟩ ⟨hθ₀.1.le, hθ₀.2.le⟩
        (lt_of_le_of_ne hu.2 huu))
    have hbound := cos_sub_cos_ge_of_mem_Icc hθ₀ hu
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hgap.le _)]
    refine le_trans (Real.rpow_le_rpow_of_nonpos (mul_pos hcpos
      (sub_pos.mpr (lt_of_le_of_ne hu.2 huu))) hbound (by norm_num)) ?_
    exact le_of_eq (Real.mul_rpow hcpos.le (sub_nonneg.mpr hu.2))

/-!

## C. The change of variables along a truncated descent

-/

/-- The change of variables from the time to the angle along a truncated descent: for
  `0 < ε < quarterPeriod θ`, the remaining descent time `quarterPeriod θ - ε` equals
  `(2ω²)^(-1/2)` times the quadrature integral from the bottom up to the angle at time `ε`.
  On the truncated descent the angular velocity never vanishes, so the substitution is the
  ordinary `intervalIntegral.integral_comp_mul_deriv'`; the pointwise integrand identity
  is `(g ∘ angle) · θ̇ = -1`, from `deriv_angle_eq_neg_rpow`, since the angle decreases
  from `angle θ ε` to `0` over the remaining time. -/
lemma quarterPeriod_sub_integral_eq (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 (quarterPeriod θ)) :
    (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
        * ∫ u in (0)..(angle θ ε), (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))
      = quarterPeriod θ - ε := by
  have hq := S.quarterPeriod_mem hθ hθ₀ hx0 hv0
  have hω2 : (0 : ℝ) < 2 * S.ω ^ 2 := mul_pos two_pos (pow_pos S.ω_pos 2)
  have hanti : AntitoneOn (angle θ) (Set.Icc 0 (quarterPeriod θ)) :=
    (S.strictAntiOn_angle_quarterPeriod hθ hθ₀ hx0 hv0).antitoneOn
  have hgcont : ContinuousOn
      (fun u => (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
        * (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      ((angle θ) '' Set.uIcc ε (quarterPeriod θ)) := by
    refine ContinuousOn.mono (s := Set.Icc 0 (angle θ ε)) ?_ ?_
    · intro u hu
      have hgap : 0 < Real.cos u - Real.cos θ₀ := by
        have hεlt : angle θ ε < θ₀ := S.angle_lt_of_lt_quarterPeriod hθ hθ₀ hx0 hv0 hε
        have h1 : Real.cos (angle θ ε) ≤ Real.cos u :=
          Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [hεlt, hθ₀.2]) hu.2
        have h2 : Real.cos θ₀ < Real.cos (angle θ ε) :=
          sub_pos.mp (S.cos_angle_sub_cos_pos hθ hθ₀ hx0 hv0 hε)
        linarith
      have hcont : ContinuousAt (fun u => Real.cos u - Real.cos θ₀) u :=
        (Real.continuous_cos.sub continuous_const).continuousAt
      exact (continuousAt_const.mul
        (hcont.rpow_const (Or.inl (ne_of_gt hgap)))).continuousWithinAt
    · rintro v ⟨τ, hτ, rfl⟩
      rw [Set.uIcc_of_le hε.2.le] at hτ
      refine ⟨?_, hanti ⟨hε.1.le, hε.2.le⟩
        ⟨(lt_of_lt_of_le hε.1 hτ.1).le, hτ.2⟩ hτ.1⟩
      rcases eq_or_lt_of_le hτ.2 with h | h
      · have h0 : angle θ τ = 0 := by rw [h]; exact hq.2
        exact h0.ge
      · exact (S.angle_pos_of_lt_quarterPeriod hθ hθ₀ hx0 hv0
          ⟨lt_of_lt_of_le hε.1 hτ.1, h⟩).le
  have hderiv : ∀ x ∈ Set.uIcc ε (quarterPeriod θ),
      HasDerivAt (angle θ) (deriv (angle θ) x) x := by
    intro x _
    have h := S.hasDerivAt_angle hθ x
    rw [← h.deriv] at h
    exact h
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv
    (S.continuous_deriv_angle hθ).continuousOn hgcont
  rw [hq.2] at hcomp
  have hprod : Set.EqOn (fun x => ((fun u => (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
        * (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) ∘ angle θ) x
          * deriv (angle θ) x)
      (fun _ => -1) (Set.uIcc ε (quarterPeriod θ)) := by
    intro τ hτ
    rw [Set.uIcc_of_le hε.2.le] at hτ
    have hτIoc : τ ∈ Set.Ioc 0 (quarterPeriod θ) := ⟨lt_of_lt_of_le hε.1 hτ.1, hτ.2⟩
    have hgap : 0 < Real.cos (angle θ τ) - Real.cos θ₀ :=
      S.cos_angle_sub_cos_pos_of_mem_Ioc hθ hθ₀ hx0 hv0 hτIoc
    have hder := S.deriv_angle_eq_neg_rpow hθ hθ₀ hx0 hv0 hτIoc
    have e1 : (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ)) * (2 * S.ω ^ 2) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hω2, show (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) = 0 by norm_num,
        Real.rpow_zero]
    have e2 : (Real.cos (angle θ τ) - Real.cos θ₀) ^ (-(1 / 2 : ℝ))
        * (Real.cos (angle θ τ) - Real.cos θ₀) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hgap, show (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) = 0 by norm_num,
        Real.rpow_zero]
    show (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
        * (Real.cos (angle θ τ) - Real.cos θ₀) ^ (-(1 / 2 : ℝ))
        * deriv (angle θ) τ = -1
    rw [hder, Real.mul_rpow hω2.le hgap.le]
    have hrw : (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
        * (Real.cos (angle θ τ) - Real.cos θ₀) ^ (-(1 / 2 : ℝ))
        * -((2 * S.ω ^ 2) ^ (1 / 2 : ℝ)
          * (Real.cos (angle θ τ) - Real.cos θ₀) ^ (1 / 2 : ℝ))
      = -((2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ)) * (2 * S.ω ^ 2) ^ (1 / 2 : ℝ))
        * ((Real.cos (angle θ τ) - Real.cos θ₀) ^ (-(1 / 2 : ℝ))
          * (Real.cos (angle θ τ) - Real.cos θ₀) ^ (1 / 2 : ℝ)) := by ring
    rw [hrw, e1, e2]; norm_num
  have hLHS : ∫ x in ε..(quarterPeriod θ),
        ((fun u => (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
          * (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) ∘ angle θ) x
          * deriv (angle θ) x = -(quarterPeriod θ - ε) := by
    rw [intervalIntegral.integral_congr hprod]
    simp [intervalIntegral.integral_const]
  have hRHS : ∫ x in (angle θ ε)..0, (fun u => (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
        * (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) x
      = -((2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
        * ∫ u in (0)..(angle θ ε), (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) := by
    rw [intervalIntegral.integral_symm]
    congr 1
    exact intervalIntegral.integral_const_mul _ _
  rw [hLHS, hRHS] at hcomp
  linarith [hcomp]

/-!

## D. The quarter period as a definite integral

-/

/-- The constant of the quadrature: `(2ω²)^(-1/2) = √(ℓ/(2g))`, since
  `(√2 · ω)² · (ℓ/(2g)) = ω²ℓ/g = 1` by `SimplePendulum.ω_sq`. -/
lemma rpow_two_mul_omega_sq_inv_half :
    (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ)) = √(S.ℓ / (2 * S.g)) := by
  have hω2 : (0 : ℝ) < 2 * S.ω ^ 2 := mul_pos two_pos (pow_pos S.ω_pos 2)
  have h1 : (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ)) = ((2 * S.ω ^ 2) ^ (1 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg hω2.le _
  rw [h1, ← Real.sqrt_eq_rpow]
  have h2 : √(2 * S.ω ^ 2) = √2 * S.ω := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq S.ω_pos.le]
  rw [h2]
  have h3 : √2 * S.ω * √(S.ℓ / (2 * S.g)) = 1 := by
    have e : √2 * S.ω = √(2 * S.ω ^ 2) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq S.ω_pos.le]
    rw [e, ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * S.ω ^ 2 by positivity)]
    have e2 : 2 * S.ω ^ 2 * (S.ℓ / (2 * S.g)) = 1 := by
      rw [S.ω_sq]
      field_simp [ne_of_gt S.g_pos, ne_of_gt S.ℓ_pos]
    rw [e2, Real.sqrt_one]
  have h3' : √(S.ℓ / (2 * S.g)) * (√2 * S.ω) = 1 := by
    rw [mul_comm]; exact h3
  have h4 : √(S.ℓ / (2 * S.g)) = (√2 * S.ω)⁻¹ := eq_inv_of_mul_eq_one_left h3'
  rw [h4]

/-- **Milestone 4** of the `TODO` in
  `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`: the quarter period of
  the simple pendulum released from rest at an amplitude `θ₀ ∈ (0, π)` is the definite
  integral `√(ℓ/(2g)) ∫ θ in 0..θ₀, (cos θ - cos θ₀)^(-1/2)`. The truncated substitution of
  `quarterPeriod_sub_integral_eq` is passed to the limit `ε → 0⁺`: the angle at time `ε`
  tends to `θ₀` inside `[0, θ₀]`, the integral is continuous in its upper limit by
  `integrableOn_cos_sub_rpow`, and the remaining descent time tends to the quarter period,
  so uniqueness of limits gives the formula. -/
lemma quarterPeriod_eq_integral (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    quarterPeriod θ = √(S.ℓ / (2 * S.g))
      * ∫ u in (0)..θ₀, (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)) := by
  have hq := S.quarterPeriod_mem hθ hθ₀ hx0 hv0
  have hInt : IntegrableOn (fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      (Set.Icc 0 θ₀) volume := integrableOn_cos_sub_rpow hθ₀
  have hInt' : IntegrableOn (fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      (Set.uIcc 0 θ₀) volume := by
    rwa [Set.uIcc_of_le hθ₀.1.le]
  have hprim : ContinuousOn (fun x => ∫ u in (0)..x,
      (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) (Set.Icc 0 θ₀) := by
    rw [← Set.uIcc_of_le hθ₀.1.le]
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume) hInt'
  have hA : Filter.Tendsto (angle θ) (𝓝[Set.Ioi 0] 0) (𝓝[Set.Icc 0 θ₀] θ₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Filter.Tendsto (angle θ) (𝓝 0) (𝓝 θ₀) := by
        have h := (S.continuous_angle hθ).tendsto (x := 0)
        rwa [angle_zero hx0] at h
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hq.1] with ε hε
      exact ⟨(S.angle_pos_of_lt_quarterPeriod hθ hθ₀ hx0 hv0 hε).le,
        (S.angle_lt_of_lt_quarterPeriod hθ hθ₀ hx0 hv0 hε).le⟩
  have hlim1 : Filter.Tendsto (fun ε => ∫ u in (0)..(angle θ ε),
      (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) (𝓝[Set.Ioi 0] 0)
      (𝓝 (∫ u in (0)..θ₀, (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))) :=
    Filter.Tendsto.comp (hprim θ₀ ⟨hθ₀.1.le, le_refl θ₀⟩) hA
  have hlim2 : Filter.Tendsto (fun ε => (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
      * ∫ u in (0)..(angle θ ε), (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      (𝓝[Set.Ioi 0] 0) (𝓝 ((2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
      * ∫ u in (0)..θ₀, (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))) :=
    hlim1.const_mul _
  have hlim3 : Filter.Tendsto (fun ε => quarterPeriod θ - ε) (𝓝[Set.Ioi 0] 0)
      (𝓝 (quarterPeriod θ - 0)) := by
    have hid : Filter.Tendsto (fun ε : ℝ => ε) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
    exact hid.const_sub _
  have hev : (fun ε => (2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
      * ∫ u in (0)..(angle θ ε), (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      =ᶠ[𝓝[Set.Ioi 0] 0] (fun ε => quarterPeriod θ - ε) := by
    filter_upwards [Ioo_mem_nhdsGT hq.1] with ε hε
    exact S.quarterPeriod_sub_integral_eq hθ hθ₀ hx0 hv0 hε
  have hlim2' : Filter.Tendsto (fun ε => quarterPeriod θ - ε) (𝓝[Set.Ioi 0] 0)
      (𝓝 ((2 * S.ω ^ 2) ^ (-(1 / 2 : ℝ))
      * ∫ u in (0)..θ₀, (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))) :=
    hlim2.congr' hev
  have huniq := tendsto_nhds_unique hlim3 hlim2'
  rw [S.rpow_two_mul_omega_sq_inv_half] at huniq
  simpa using huniq

end SimplePendulum

end ClassicalMechanics
