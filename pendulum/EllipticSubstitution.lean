/-
Copyright (c) 2026 DG Industry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DG-Industry, Muse-Zarcy
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Quadrature
public import Physlib.Mathematics.SpecialFunctions.EllipticIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-!

# The quarter period of the simple pendulum as an elliptic integral

## i. Overview

The companion module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Quadrature` wrote
the quarter period of the simple pendulum released from rest at an amplitude `θ₀` with
`0 < θ₀ < π` as the definite integral

`quarterPeriod θ = √(ℓ/(2g)) ∫ u in 0..θ₀, (cos u - cos θ₀)^(-1/2)`.

This module carries out milestone 5 of the `TODO` in
`Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`: the substitution
`sin (u/2) = sin (θ₀/2) sin φ` of Landau & Lifshitz, §11, Problem 1, which turns that
integral into the complete elliptic integral of the first kind. Writing `k = sin (θ₀/2)`,
the substitution angle `u = 2 arcsin (k sin φ)` is smooth on the whole of `[0, π/2]`, with
derivative `2k cos φ / √(1 - k² sin² φ)`, and the cosine gap of the quadrature becomes
`cos u - cos θ₀ = 2k² cos² φ`, so the integrand times the Jacobian collapses to
`√2 (1 - k² sin² φ)^(-1/2)`. The substitution is nevertheless singular as a change of
variables in the angle `u` at the endpoint `u = θ₀`, where the quadrature integrand blows
up, so it is carried out on truncated intervals `[0, b]` with `b < π/2` first — where the
integrand is continuous on the whole image — and the endpoint `b = π/2` is reached by
continuity of both sides, the left by the integrability of the quadrature integrand proved
in `Quadrature`. The constant `√2` produced by the substitution turns `√(ℓ/(2g))` into
`√(ℓ/g)`, giving

`quarterPeriod θ = √(ℓ/g) completeEllipticK (sin² (θ₀/2))`.

## ii. Key results

- `SimplePendulum.substAngle`: the substitution angle `2 arcsin (sin (θ₀/2) sin φ)`.
- `SimplePendulum.hasDerivAt_substAngle`: its derivative is
  `2 sin (θ₀/2) cos φ / √(1 - sin² (θ₀/2) sin² φ)`.
- `SimplePendulum.integral_cos_sub_rpow_eq_sqrt_two_mul_completeEllipticK`: the quadrature
  integral of `Quadrature` is `√2 completeEllipticK (sin² (θ₀/2))`.
- `SimplePendulum.quarterPeriod_eq_sqrt_mul_completeEllipticK`: the quarter period is
  `√(ℓ/g) completeEllipticK (sin² (θ₀/2))` (milestone 5).

## iii. Table of contents

- A. The substitution angle and its derivative
  - A.1. Endpoints and bounds of the substitution
  - A.2. The derivative of the substitution
- B. The truncated substitution
  - B.1. The cosine gap under the substitution
  - B.2. The substitution on a truncated interval
- C. The quadrature integral as an elliptic integral
- D. The quarter period as an elliptic integral

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §11, Problem 1: the substitution
  `sin (θ/2) = sin (θ₀/2) sin φ` turning the quadrature of the pendulum into the complete
  elliptic integral of the first kind. [ref: landau_mechanics]
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`, for the
  list of milestones of which this module carries out milestone 5, and for
  `Real.completeEllipticK` in the parameter convention `m = k²`.
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Quadrature`, for the
  quarter period as a definite integral and the integrability of its integrand
  (milestone 4).

-/

@[expose] public section

open Real Time MeasureTheory Topology
open scoped ContDiff

namespace ClassicalMechanics

namespace SimplePendulum

variable (S : SimplePendulum) {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ}

/-!

## A. The substitution angle and its derivative

The substitution `sin (u/2) = sin (θ₀/2) sin φ` is implemented by the angle
`u = 2 arcsin (sin (θ₀/2) sin φ)`. Since `|sin (θ₀/2) sin φ| ≤ sin (θ₀/2) < 1`, the
`arcsin` is evaluated strictly inside its domain, the substitution angle is smooth on the
whole line, and it maps `[0, π/2]` onto `[0, θ₀]`.

-/

/-- The substitution angle of the elliptic substitution `sin (u/2) = sin (θ₀/2) sin φ`:
`u = 2 arcsin (sin (θ₀/2) sin φ)`. At `φ = 0` it is `0`, at `φ = π/2` it is the amplitude
`θ₀` itself. -/
noncomputable def substAngle (θ₀ φ : ℝ) : ℝ :=
  2 * Real.arcsin (Real.sin (θ₀ / 2) * Real.sin φ)

/-- The sine of the half-amplitude is positive for `θ₀ ∈ (0, π)`. -/
lemma sin_half_pos (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) : 0 < Real.sin (θ₀ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1]) (by linarith [hθ₀.2, Real.pi_pos])

/-- The sine of the half-amplitude is below `1` for `θ₀ ∈ (0, π)`: the half-amplitude lies
in `(0, π/2)`, where `sin` is strictly increasing up to `sin (π/2) = 1`. -/
lemma sin_half_lt_one (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) : Real.sin (θ₀ / 2) < 1 := by
  have hpi := Real.pi_pos
  have h := Real.strictMonoOn_sin
    (show θ₀ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hθ₀.1], by linarith [hθ₀.2]⟩)
    (show Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith, le_refl _⟩)
    (show θ₀ / 2 < Real.pi / 2 by linarith [hθ₀.2])
  rwa [Real.sin_pi_div_two] at h

/-- The square of the sine of the half-amplitude is below `1`. -/
lemma sin_half_sq_lt_one (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    Real.sin (θ₀ / 2) ^ 2 < 1 := by
  have h1 : (0 : ℝ) < (1 - Real.sin (θ₀ / 2)) * (1 + Real.sin (θ₀ / 2)) :=
    mul_pos (sub_pos.mpr (sin_half_lt_one hθ₀)) (by linarith [sin_half_pos hθ₀])
  nlinarith

/-!

### A.1. Endpoints and bounds of the substitution

-/

/-- The substitution angle vanishes at `φ = 0`. -/
lemma substAngle_zero : substAngle θ₀ 0 = 0 := by
  simp [substAngle]

/-- The substitution angle at `φ = π/2` is the amplitude `θ₀` itself:
`arcsin (sin (θ₀/2)) = θ₀/2`, the half-amplitude lying in `(0, π/2)`. -/
lemma substAngle_pi_div_two (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    substAngle θ₀ (Real.pi / 2) = θ₀ := by
  have hpi := Real.pi_pos
  show 2 * Real.arcsin (Real.sin (θ₀ / 2) * Real.sin (Real.pi / 2)) = θ₀
  rw [Real.sin_pi_div_two, mul_one,
    Real.arcsin_sin (by linarith [hθ₀.1]) (by linarith [hθ₀.2, hpi])]
  ring

/-- The radicand `1 - sin² (θ₀/2) sin² φ` of the elliptic integrand is positive at every
`φ`: `sin² (θ₀/2) sin² φ ≤ sin² (θ₀/2) < 1`. -/
lemma elliptic_radicand_pos (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    0 < 1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2 := by
  have hle : Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2 ≤ Real.sin (θ₀ / 2) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (Real.sin_sq_le_one φ)
  linarith [sin_half_sq_lt_one hθ₀]

/-- The substitution angle maps `[0, π/2]` into `[0, θ₀]`: both `sin φ` and `arcsin` are
monotone, and `arcsin (sin (θ₀/2)) = θ₀/2`. -/
lemma substAngle_mem_Icc (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) {φ : ℝ}
    (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) : substAngle θ₀ φ ∈ Set.Icc 0 θ₀ := by
  have hpi := Real.pi_pos
  have hk := sin_half_pos hθ₀
  have hsinφ : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2])
  have hsin1 : Real.sin φ ≤ 1 := by
    have h := Real.strictMonoOn_sin.monotoneOn
      (show φ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hφ.1], hφ.2⟩)
      (show Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
        ⟨by linarith, le_refl _⟩)
      hφ.2
    rwa [Real.sin_pi_div_two] at h
  have hle : Real.sin (θ₀ / 2) * Real.sin φ ≤ Real.sin (θ₀ / 2) := by
    have h := mul_le_mul_of_nonneg_left hsin1 hk.le
    rwa [mul_one] at h
  have h3 : Real.arcsin (Real.sin (θ₀ / 2) * Real.sin φ) ≤ θ₀ / 2 :=
    (Real.arcsin_le_arcsin hle).trans_eq
      (Real.arcsin_sin (by linarith [hθ₀.1]) (by linarith [hθ₀.2, hpi]))
  refine ⟨?_, ?_⟩
  · show (0 : ℝ) ≤ 2 * Real.arcsin (Real.sin (θ₀ / 2) * Real.sin φ)
    exact mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (mul_nonneg hk.le hsinφ))
  · show 2 * Real.arcsin (Real.sin (θ₀ / 2) * Real.sin φ) ≤ θ₀
    linarith

/-- For `b < π/2` the substitution angle at `b` is still strictly below the amplitude
`θ₀`: `sin b < 1`, so `sin (θ₀/2) sin b < sin (θ₀/2)`, and `arcsin` is strictly monotone
on `[-1, 1]`. -/
lemma substAngle_lt (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) {b : ℝ}
    (hb : b ∈ Set.Ico 0 (Real.pi / 2)) : substAngle θ₀ b < θ₀ := by
  have hpi := Real.pi_pos
  have hk := sin_half_pos hθ₀
  have hk1 := sin_half_lt_one hθ₀
  have hsinb : Real.sin b < 1 := by
    have h := Real.strictMonoOn_sin ⟨by linarith [hb.1], by linarith [hb.2]⟩
      ⟨by linarith, le_refl _⟩ hb.2
    rwa [Real.sin_pi_div_two] at h
  have hlt : Real.sin (θ₀ / 2) * Real.sin b < Real.sin (θ₀ / 2) := by
    have h := mul_lt_mul_of_pos_left hsinb hk
    rwa [mul_one] at h
  have hx : (-1 : ℝ) ≤ Real.sin (θ₀ / 2) * Real.sin b := by
    have h1 : Real.sin (θ₀ / 2) * (-1) ≤ Real.sin (θ₀ / 2) * Real.sin b :=
      mul_le_mul_of_nonneg_left (neg_one_le_sin b) hk.le
    rw [mul_neg_one] at h1
    linarith
  have hlt2 : Real.arcsin (Real.sin (θ₀ / 2) * Real.sin b) < θ₀ / 2 := by
    have h := Real.arcsin_lt_arcsin hx hlt hk1.le
    rwa [Real.arcsin_sin (by linarith [hθ₀.1]) (by linarith [hθ₀.2, hpi])] at h
  show 2 * Real.arcsin (Real.sin (θ₀ / 2) * Real.sin b) < θ₀
  linarith

/-!

### A.2. The derivative of the substitution

-/

/-- The substitution angle is differentiable everywhere, with derivative
`2 sin (θ₀/2) cos φ / √(1 - sin² (θ₀/2) sin² φ)`: the chain rule applied to `arcsin`,
whose argument `sin (θ₀/2) sin φ` stays in `(-1, 1)` since `sin (θ₀/2) < 1`. -/
lemma hasDerivAt_substAngle (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    HasDerivAt (substAngle θ₀)
      (2 * Real.sin (θ₀ / 2) * Real.cos φ
        * (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹) φ := by
  have hk := sin_half_pos hθ₀
  have hk1 := sin_half_lt_one hθ₀
  have habs : |Real.sin (θ₀ / 2) * Real.sin φ| < 1 := by
    rw [abs_mul, abs_of_pos hk]
    calc Real.sin (θ₀ / 2) * |Real.sin φ|
        ≤ Real.sin (θ₀ / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) hk.le
      _ = Real.sin (θ₀ / 2) := mul_one _
      _ < 1 := hk1
  have hne1 : Real.sin (θ₀ / 2) * Real.sin φ ≠ -1 :=
    ne_of_gt (abs_lt.mp habs).1
  have hne2 : Real.sin (θ₀ / 2) * Real.sin φ ≠ 1 :=
    ne_of_lt (abs_lt.mp habs).2
  have hin : HasDerivAt (fun φ => Real.sin (θ₀ / 2) * Real.sin φ)
      (Real.sin (θ₀ / 2) * Real.cos φ) φ :=
    (Real.hasDerivAt_sin φ).const_mul _
  have harc0 := HasDerivAt.comp φ (Real.hasDerivAt_arcsin hne1 hne2) hin
  have harc : HasDerivAt (fun φ => Real.arcsin (Real.sin (θ₀ / 2) * Real.sin φ))
      ((1 / √(1 - (Real.sin (θ₀ / 2) * Real.sin φ) ^ 2))
        * (Real.sin (θ₀ / 2) * Real.cos φ)) φ := by
    convert harc0 using 1
    funext x
    rfl
  have h2 := harc.const_mul 2
  have harg : (1 : ℝ) - (Real.sin (θ₀ / 2) * Real.sin φ) ^ 2
      = 1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2 := by ring
  convert h2 using 1
  · funext x
    rfl
  · rw [harg, one_div]
    ring

/-- The substitution angle is continuous. -/
lemma continuous_substAngle (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    Continuous (substAngle θ₀) :=
  continuous_iff_continuousAt.mpr fun φ => (hasDerivAt_substAngle hθ₀ φ).continuousAt

/-- The derivative of the substitution angle is continuous: the radicand
`1 - sin² (θ₀/2) sin² φ` is positive everywhere, so its square root never vanishes. -/
lemma continuous_deriv_substAngle (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    Continuous fun φ => 2 * Real.sin (θ₀ / 2) * Real.cos φ
      * (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹ := by
  have h1 : Continuous fun φ : ℝ => (1 : ℝ) - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2 := by
    fun_prop
  have h2 : Continuous fun φ : ℝ => √(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) :=
    Real.continuous_sqrt.comp h1
  have h3 : Continuous fun φ : ℝ =>
      (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹ :=
    h2.inv₀ fun φ => (Real.sqrt_pos.mpr (elliptic_radicand_pos hθ₀ φ)).ne'
  exact (continuous_const.mul Real.continuous_cos).mul h3

/-!

## B. The truncated substitution

On a truncated interval `[0, b]` with `b < π/2` the image of the substitution stays
strictly below `θ₀`, where the quadrature integrand is continuous, so the ordinary change
of variables applies; the pointwise identity of the integrand against the Jacobian is the
computation `(2k² cos² φ)^(-1/2) · 2k cos φ / √(1 - k² sin² φ) = √2 (1 - k² sin² φ)^(-1/2)`.

-/

/-!

### B.1. The cosine gap under the substitution

-/

/-- The cosine gap of the quadrature under the substitution:
`cos (substAngle θ₀ φ) - cos θ₀ = 2 sin² (θ₀/2) cos² φ`, from
`cos (2 arcsin (k sin φ)) = 1 - 2k² sin² φ` and `cos θ₀ = 1 - 2k²`. -/
lemma cos_substAngle_sub_cos (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    Real.cos (substAngle θ₀ φ) - Real.cos θ₀
      = 2 * Real.sin (θ₀ / 2) ^ 2 * Real.cos φ ^ 2 := by
  have hk := sin_half_pos hθ₀
  have hk1 := sin_half_lt_one hθ₀
  have habs : |Real.sin (θ₀ / 2) * Real.sin φ| ≤ 1 := by
    rw [abs_mul, abs_of_pos hk]
    calc Real.sin (θ₀ / 2) * |Real.sin φ|
        ≤ Real.sin (θ₀ / 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) hk.le
      _ = Real.sin (θ₀ / 2) := mul_one _
      _ ≤ 1 := hk1.le
  have h1 : Real.cos (substAngle θ₀ φ)
      = 1 - 2 * Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2 := by
    have hcos : Real.cos (Real.arcsin (Real.sin (θ₀ / 2) * Real.sin φ))
        = √(1 - (Real.sin (θ₀ / 2) * Real.sin φ) ^ 2) :=
      Real.cos_arcsin _
    have hsq : (√(1 - (Real.sin (θ₀ / 2) * Real.sin φ) ^ 2)) ^ 2
        = 1 - (Real.sin (θ₀ / 2) * Real.sin φ) ^ 2 := by
      apply Real.sq_sqrt
      have hsq1 : (Real.sin (θ₀ / 2) * Real.sin φ) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
      linarith
    show Real.cos (2 * Real.arcsin (Real.sin (θ₀ / 2) * Real.sin φ))
      = 1 - 2 * Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2
    rw [Real.cos_two_mul, hcos, hsq]
    ring
  have h2 : Real.cos θ₀ = 1 - 2 * Real.sin (θ₀ / 2) ^ 2 := by
    have h : Real.cos θ₀ = Real.cos (2 * (θ₀ / 2)) := by ring_nf
    rw [h, Real.cos_two_mul, Real.cos_sq']
    ring
  rw [h1, h2, Real.cos_sq']
  ring

/-- The quadrature integrand is continuous on `[0, x]` whenever `x < θ₀`: there the
cosine gap is positive, `cos` being strictly antitone on `[0, π]`. -/
lemma continuousOn_cos_sub_rpow_of_lt (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) {x : ℝ}
    (hx : x < θ₀) : ContinuousOn
      (fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) (Set.Icc 0 x) := by
  intro u hu
  have hgap : 0 < Real.cos u - Real.cos θ₀ :=
    sub_pos.mpr (Real.strictAntiOn_cos ⟨hu.1, (hu.2.trans hx.le).trans hθ₀.2.le⟩
      ⟨hθ₀.1.le, hθ₀.2.le⟩ (hu.2.trans_lt hx))
  have hcont : ContinuousAt (fun u => Real.cos u - Real.cos θ₀) u :=
    (Real.continuous_cos.sub continuous_const).continuousAt
  exact (hcont.rpow_const (Or.inl (ne_of_gt hgap))).continuousWithinAt

/-!

### B.2. The substitution on a truncated interval

-/

/-- The substitution on a truncated interval `[0, b]`, `b < π/2`: the quadrature integral
up to the substitution angle at `b` is `√2` times the elliptic integrand integral up to
`b`. On the truncated interval `cos φ > 0`, so the pointwise identity
`(2k² cos² φ)^(-1/2) · (2k cos φ / √(1 - k² sin² φ)) = √2 (1 - k² sin² φ)^(-1/2)` holds
without exception, and the integrand is continuous on the image, which stays below `θ₀`
by `substAngle_lt`. -/
lemma integral_cos_sub_rpow_substAngle (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) {b : ℝ}
    (hb : b ∈ Set.Ico 0 (Real.pi / 2)) :
    ∫ u in (0)..(substAngle θ₀ b), (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))
      = √2 * ∫ φ in (0)..b,
          (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hk := sin_half_pos hθ₀
  have hgcont : ContinuousOn (fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      (substAngle θ₀ '' Set.uIcc 0 b) := by
    refine ContinuousOn.mono (continuousOn_cos_sub_rpow_of_lt hθ₀
      (x := substAngle θ₀ b) (substAngle_lt hθ₀ hb)) ?_
    rintro v ⟨φ, hφ, rfl⟩
    rw [Set.uIcc_of_le hb.1] at hφ
    refine ⟨(substAngle_mem_Icc hθ₀ (φ := φ) ⟨hφ.1, hφ.2.trans hb.2.le⟩).1, ?_⟩
    have hsin : Real.sin φ ≤ Real.sin b :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, hb.2]⟩
        ⟨by linarith [hb.1, Real.pi_pos], hb.2.le⟩ hφ.2
    have hle : Real.sin (θ₀ / 2) * Real.sin φ ≤ Real.sin (θ₀ / 2) * Real.sin b :=
      mul_le_mul_of_nonneg_left hsin hk.le
    have h2 : substAngle θ₀ φ ≤ substAngle θ₀ b :=
      mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin hle) (by norm_num)
    exact h2
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (f := substAngle θ₀)
    (f' := fun φ => 2 * Real.sin (θ₀ / 2) * Real.cos φ
      * (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹)
    (g := fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
    (fun x _ => hasDerivAt_substAngle hθ₀ x)
    (continuous_deriv_substAngle hθ₀).continuousOn hgcont
  rw [substAngle_zero] at hcomp
  have hprod : Set.EqOn (fun x => ((fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
        ∘ substAngle θ₀) x
        * (fun φ => 2 * Real.sin (θ₀ / 2) * Real.cos φ
          * (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹) x)
      (fun φ => √2 * (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)))
      (Set.uIcc 0 b) := by
    intro φ hφ
    rw [Set.uIcc_of_le hb.1] at hφ
    have hcos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by
        linarith [hφ.2, hb.2]⟩
    have hB : (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (elliptic_radicand_pos hθ₀ φ)).ne'
    have hA : √2 * (Real.sin (θ₀ / 2) * Real.cos φ) ≠ 0 :=
      mul_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) (mul_ne_zero hk.ne' hcos.ne')
    have e1 : (Real.cos (substAngle θ₀ φ) - Real.cos θ₀) ^ (-(1 / 2 : ℝ))
        = (√2 * (Real.sin (θ₀ / 2) * Real.cos φ))⁻¹ := by
      rw [cos_substAngle_sub_cos hθ₀ φ,
        show (2 : ℝ) * Real.sin (θ₀ / 2) ^ 2 * Real.cos φ ^ 2
          = 2 * (Real.sin (θ₀ / 2) * Real.cos φ) ^ 2 by ring,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq (mul_nonneg hk.le hcos.le)]
    have e2 : (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ))
        = (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹ := by
      rw [Real.rpow_neg (elliptic_radicand_pos hθ₀ φ).le, ← Real.sqrt_eq_rpow]
    show (Real.cos (substAngle θ₀ φ) - Real.cos θ₀) ^ (-(1 / 2 : ℝ))
        * (2 * Real.sin (θ₀ / 2) * Real.cos φ
          * (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹)
      = √2 * (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ))
    rw [e1, e2]
    have h2kc : 2 * Real.sin (θ₀ / 2) * Real.cos φ
        = √2 * (√2 * (Real.sin (θ₀ / 2) * Real.cos φ)) := by
      rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [h2kc]
    calc (√2 * (Real.sin (θ₀ / 2) * Real.cos φ))⁻¹
          * (√2 * (√2 * (Real.sin (θ₀ / 2) * Real.cos φ))
            * (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹)
        = ((√2 * (Real.sin (θ₀ / 2) * Real.cos φ))⁻¹
            * (√2 * (Real.sin (θ₀ / 2) * Real.cos φ)))
          * (√2 * (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹) := by ring
      _ = √2 * (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹ := by
          rw [inv_mul_cancel₀ hA, one_mul]
  have hInt : (∫ x in (0)..b, ((fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
        ∘ substAngle θ₀) x
        * (fun φ => 2 * Real.sin (θ₀ / 2) * Real.cos φ
          * (√(1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2))⁻¹) x)
      = √2 * ∫ φ in (0)..b,
          (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_congr hprod]
    exact intervalIntegral.integral_const_mul _ _
  rw [hInt] at hcomp
  exact hcomp.symm

/-!

## C. The quadrature integral as an elliptic integral

Both sides of the truncated substitution are continuous in `b` on `[0, π/2]`: the elliptic
side because its integrand is continuous, the quadrature side by the integrability of the
quadrature integrand on `[0, θ₀]` from `Quadrature` composed with the substitution angle.
Passing `b → π/2` therefore gives the substitution at the full amplitude, where the
elliptic side is `completeEllipticK (sin² (θ₀/2))` by definition.

-/

/-- The quadrature integral of `Quadrature` is `√2` times the complete elliptic integral:
`∫ u in 0..θ₀, (cos u - cos θ₀)^(-1/2) = √2 completeEllipticK (sin² (θ₀/2))`. The
truncated substitution of `integral_cos_sub_rpow_substAngle` is passed to the limit
`b → π/2` by uniqueness of limits. -/
lemma integral_cos_sub_rpow_eq_sqrt_two_mul_completeEllipticK
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) :
    ∫ u in (0)..θ₀, (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))
      = √2 * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2) := by
  have hpi := Real.pi_pos
  have hInt : IntegrableOn (fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      (Set.Icc 0 θ₀) volume := integrableOn_cos_sub_rpow hθ₀
  have hInt' : IntegrableOn (fun u => (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      (Set.uIcc 0 θ₀) volume := by
    rwa [Set.uIcc_of_le hθ₀.1.le]
  have hprim : ContinuousOn (fun x => ∫ u in (0)..x,
      (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) (Set.Icc 0 θ₀) := by
    rw [← Set.uIcc_of_le hθ₀.1.le]
    exact intervalIntegral.continuousOn_primitive_interval (μ := volume) hInt'
  have hmem : Set.Iio (Real.pi / 2) ∩ Set.Ioi 0
      ∈ 𝓝[Set.Iio (Real.pi / 2)] (Real.pi / 2) :=
    inter_mem_nhdsWithin _ (Ioi_mem_nhds (by linarith))
  have hA : Filter.Tendsto (substAngle θ₀) (𝓝[Set.Iio (Real.pi / 2)] (Real.pi / 2))
      (𝓝[Set.Icc 0 θ₀] θ₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Filter.Tendsto (substAngle θ₀) (𝓝 (Real.pi / 2)) (𝓝 θ₀) := by
        have h := (continuous_substAngle hθ₀).tendsto (x := Real.pi / 2)
        rwa [substAngle_pi_div_two hθ₀] at h
      exact hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with φ hφ
      exact substAngle_mem_Icc hθ₀ ⟨hφ.2.le, hφ.1.le⟩
  have hlim1 : Filter.Tendsto (fun b => ∫ u in (0)..(substAngle θ₀ b),
      (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))
      (𝓝[Set.Iio (Real.pi / 2)] (Real.pi / 2))
      (𝓝 (∫ u in (0)..θ₀, (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ)))) :=
    Filter.Tendsto.comp (hprim θ₀ ⟨hθ₀.1.le, le_refl θ₀⟩) hA
  have hKcont : Continuous fun φ : ℝ =>
      (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    Real.continuous_completeEllipticK_integrand (sin_half_sq_lt_one hθ₀)
  have hlim2 : Filter.Tendsto (fun b => √2 * ∫ φ in (0)..b,
      (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)))
      (𝓝[Set.Iio (Real.pi / 2)] (Real.pi / 2))
      (𝓝 (√2 * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2))) := by
    have hI : IntegrableOn
        (fun φ : ℝ => (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)))
        (Set.uIcc 0 Real.pi) volume := by
      rw [Set.uIcc_of_le hpi.le]
      exact hKcont.integrableOn_Icc
    have hcon : ContinuousOn (fun b : ℝ => ∫ φ in (0)..b,
        (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)))
        (Set.uIcc 0 Real.pi) :=
      intervalIntegral.continuousOn_primitive_interval (μ := volume) hI
    have hAt : ContinuousAt (fun b : ℝ => ∫ φ in (0)..b,
        (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ))) (Real.pi / 2) :=
      hcon.continuousAt (by
        rw [Set.uIcc_of_le hpi.le]
        exact Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith))
          Set.Ioo_subset_Icc_self)
    have hT : Filter.Tendsto (fun b : ℝ => ∫ φ in (0)..b,
        (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)))
        (𝓝[Set.Iio (Real.pi / 2)] (Real.pi / 2))
        (𝓝 (∫ φ in (0)..(Real.pi / 2),
          (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)))) :=
      hAt.tendsto.mono_left nhdsWithin_le_nhds
    have hT2 := hT.const_mul √2
    rw [Real.completeEllipticK_def]
    exact hT2
  have hev : (fun b => √2 * ∫ φ in (0)..b,
      (1 - Real.sin (θ₀ / 2) ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ)))
      =ᶠ[𝓝[Set.Iio (Real.pi / 2)] (Real.pi / 2)]
      (fun b => ∫ u in (0)..(substAngle θ₀ b),
        (Real.cos u - Real.cos θ₀) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [hmem] with b hb
    exact (integral_cos_sub_rpow_substAngle hθ₀ ⟨hb.2.le, hb.1⟩).symm
  have hlim1' := hlim2.congr' hev
  exact tendsto_nhds_unique hlim1 hlim1'

/-!

## D. The quarter period as an elliptic integral

The constant `√2` of the substitution converts the constant `√(ℓ/(2g))` of the quadrature
into `√(ℓ/g)`: `√2 * √(ℓ/(2g)) = √(2 * (ℓ/(2g))) = √(ℓ/g)`. Together with the assembly of
milestone 6 this is consistent with `periodFormula θ₀ = 4 √(ℓ/g) K (sin² (θ₀/2))`, the
period being four times the quarter period.

-/

/-- The constant of the elliptic substitution: `√2 * √(ℓ/(2g)) = √(ℓ/g)`, since
`2 * (ℓ/(2g)) = ℓ/g`. -/
lemma sqrt_two_mul_sqrt_ell_div_two_g :
    √2 * √(S.ℓ / (2 * S.g)) = √(S.ℓ / S.g) := by
  have h2g : (2 : ℝ) * (S.ℓ / (2 * S.g)) = S.ℓ / S.g := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), h2g]

/-- **Milestone 5** of the `TODO` in
`Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`: the quarter period of
the simple pendulum released from rest at an amplitude `θ₀ ∈ (0, π)` is
`√(ℓ/g) completeEllipticK (sin² (θ₀/2))`. This is the quadrature of
`quarterPeriod_eq_integral` (milestone 4) with the substitution
`sin (u/2) = sin (θ₀/2) sin φ` applied by
`integral_cos_sub_rpow_eq_sqrt_two_mul_completeEllipticK`, and the constant `√2` of the
substitution absorbed into `√(ℓ/(2g))`. -/
lemma quarterPeriod_eq_sqrt_mul_completeEllipticK (hθ : S.IsSolution θ)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    quarterPeriod θ
      = √(S.ℓ / S.g) * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2) := by
  rw [S.quarterPeriod_eq_integral hθ hθ₀ hx0 hv0,
    integral_cos_sub_rpow_eq_sqrt_two_mul_completeEllipticK hθ₀]
  calc √(S.ℓ / (2 * S.g)) * (√2 * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2))
      = (√2 * √(S.ℓ / (2 * S.g)))
        * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2) := by ring
    _ = √(S.ℓ / S.g) * Real.completeEllipticK (Real.sin (θ₀ / 2) ^ 2) := by
        rw [S.sqrt_two_mul_sqrt_ell_div_two_g]

end SimplePendulum

end ClassicalMechanics
