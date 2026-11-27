/-
Copyright (c) 2026 DG Industry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DG-Industry, Muse-Zarcy
-/
module

public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.ReleasedFromRest
public import Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Solution
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!

# The descent of the simple pendulum released from rest

## i. Overview

A solution of the simple pendulum released from rest at an amplitude `θ₀` with `0 < θ₀ < π`
first falls towards the bottom of its swing. This module proves that the fall is monotone and
that the bottom is reached in finite time: the angle, read as a function of the real time
coordinate, is strictly decreasing on the whole interval from the release instant to the first
instant at which it vanishes, its derivative is negative throughout the interior of that
interval, and it stays strictly between `0` and `θ₀` there. The first instant at which the
angle vanishes is the quarter period of the motion, in the sense of the milestones listed in
the `TODO` of `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`: milestone 3
of that list, the quarter period as the first hitting time of `θ = 0`, with the monotonicity of
the descent as its input.

The only inputs are the energy first integral
`SimplePendulum.sq_deriv_eq_of_isSolution_of_deriv_zero'`, which gives
`θ̇² = (2g/ℓ)(cos θ - cos θ₀)` at every instant, and the equation of motion itself, which gives
`θ̈ = -ω² sin θ`. The argument is the classical one. The angular velocity vanishes at the
release instant and its derivative there is `-ω² sin θ₀ < 0`, so the angular velocity is
negative immediately after release. It then cannot vanish again while the angle is still
positive: at a first such instant the energy first integral would force `cos θ = cos θ₀`, while
the strict decrease of the angle up to that instant forces `θ < θ₀`, and `cos` is injective on
`[0, π]`. Finally the descent cannot last forever: once the angle has dropped strictly below
`θ₀` the energy first integral bounds the angular velocity away from zero, so the angle would
be driven below `0` in finite time.

## ii. Key results

- `SimplePendulum.angle` is the angle of a motion as a function of the real time coordinate,
  and `SimplePendulum.deriv_angle`, `SimplePendulum.deriv_deriv_angle_eq` and
  `SimplePendulum.sq_deriv_angle` are its first derivative, its second derivative and its
  energy first integral.
- `SimplePendulum.deriv_angle_neg_of_angle_pos`: on any interval on which the angle of the
  motion released from rest stays positive, the angular velocity is negative on the interior
  and the angle is strictly antitone on the whole interval.
- `SimplePendulum.exists_angle_eq_zero`: the descending angle reaches `0` in finite time.
- `SimplePendulum.quarterPeriod` is the first hitting time of `θ = 0`, and
  `SimplePendulum.isLeast_quarterPeriod`, `SimplePendulum.angle_pos_of_lt_quarterPeriod`,
  `SimplePendulum.deriv_angle_neg_of_lt_quarterPeriod` and
  `SimplePendulum.strictAntiOn_angle_quarterPeriod` record that it is positive, that it is the
  least positive zero of the angle, and that the descent to it is strictly monotone.

## iii. Table of contents

- A. The angle as a function of the real time
  - A.1. The angle and its derivatives
  - A.2. The energy first integral of the angle
- B. The monotonicity of the descent
  - B.1. The angular velocity is negative just after release
  - B.2. The angular velocity stays negative while the angle is positive
- C. The first hitting time of the bottom
  - C.1. The bottom is reached in finite time
  - C.2. The quarter period and the descent to it

## iv. References

* Landau & Lifshitz, Mechanics, 3rd ed., §11, Problem 1: the quarter period of the pendulum
  released from rest is the time of descent to the bottom. [ref: landau_mechanics]
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.PeriodFormula`, for the list
  of milestones of which this module carries out milestone 3.
* The module `Physlib.ClassicalMechanics.Pendulum.SimplePendulum.ReleasedFromRest`, for the
  energy first integral used here.

-/

@[expose] public section

open Real Time
open scoped ContDiff

namespace ClassicalMechanics

namespace SimplePendulum

variable (S : SimplePendulum) {θ : Time → EuclideanSpace ℝ (Fin 1)} {θ₀ : ℝ}

/-!

## A. The angle as a function of the real time

The analysis of the descent — first hitting times, monotonicity, the intermediate and mean
value theorems — is the calculus of functions on `ℝ`, while a motion of the pendulum is a curve
on the affine space `Time`. This section transports a motion to `ℝ` through the canonical
equivalence `Time.toRealCLE`, and records its angle, its angular velocity and angular
acceleration, and its energy first integral, as statements about a function on `ℝ`.

-/

/-!

### A.1. The angle and its derivatives

-/

/-- The angle of the motion `θ` at the real time `τ`: the component of the lift `θ` at the
  instant `Time.toRealCLE.symm τ`, the instant with real time coordinate `τ`. -/
noncomputable def angle (θ : Time → EuclideanSpace ℝ (Fin 1)) (τ : ℝ) : ℝ :=
  θ (Time.toRealCLE.symm τ) 0

/-- The coordinate projection `EuclideanSpace.proj 0` reads off the angle: it sends a point of
  the one-dimensional Euclidean space to its component at `0`. -/
lemma proj_zero_apply (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.proj (0 : Fin 1) x = x 0 := rfl

/-- The angle, as a function of the real time, is the zeroth coordinate projection of the
  motion composed with the identification of real time with `Time`. -/
lemma angle_eq_proj :
    angle θ = fun τ => (EuclideanSpace.proj (0 : Fin 1)) (θ (Time.toRealCLE.symm τ)) := rfl

/-- The angle of a solution, as a function of the real time, has as its derivative at `τ` the
  angular velocity of the motion at the corresponding instant. -/
lemma hasDerivAt_angle (hθ : S.IsSolution θ) (τ : ℝ) :
    HasDerivAt (angle θ) (∂ₜ θ (Time.toRealCLE.symm τ) 0) τ := by
  have h1 : HasDerivAt (fun τ : ℝ => θ (Time.toRealCLE.symm τ))
      (∂ₜ θ (Time.toRealCLE.symm τ)) τ :=
    Time.hasDerivAt_comp_toRealCLE_symm θ τ (hθ.contDiff.differentiable (by simp) _)
  have h2 := (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt τ h1
  rw [angle_eq_proj]
  exact h2

/-- The derivative of the angle of a solution at the real time `τ` is the angular velocity of
  the motion at the corresponding instant. -/
lemma deriv_angle (hθ : S.IsSolution θ) (τ : ℝ) :
    deriv (angle θ) τ = ∂ₜ θ (Time.toRealCLE.symm τ) 0 :=
  (S.hasDerivAt_angle hθ τ).deriv

/-- The derivative of the angle, as a function of the real time, is the zeroth coordinate
  projection of the `Time` derivative of the motion. -/
lemma deriv_angle_eq_proj (hθ : S.IsSolution θ) :
    deriv (angle θ) =
      fun τ => (EuclideanSpace.proj (0 : Fin 1)) (∂ₜ θ (Time.toRealCLE.symm τ)) := by
  funext τ
  rw [S.deriv_angle hθ τ, proj_zero_apply]

/-- The angle of a solution is continuous as a function of the real time. -/
lemma continuous_angle (hθ : S.IsSolution θ) : Continuous (angle θ) :=
  continuous_iff_continuousAt.mpr fun τ => (S.hasDerivAt_angle hθ τ).continuousAt

/-- The angular velocity of a solution, as a function of the real time, is continuous. -/
lemma continuous_deriv_angle (hθ : S.IsSolution θ) : Continuous (deriv (angle θ)) := by
  have hfun : deriv (angle θ) = fun τ => ∂ₜ θ (Time.toRealCLE.symm τ) 0 :=
    funext fun τ => S.deriv_angle hθ τ
  rw [hfun]
  exact (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    ((Time.deriv_differentiable_of_contDiff θ hθ.contDiff).continuous.comp
      Time.toRealCLE.symm.continuous)

/-- The second derivative of the angle of a solution at the real time `τ` is the angular
  acceleration of the motion at the corresponding instant. -/
lemma hasDerivAt_deriv_angle (hθ : S.IsSolution θ) (τ : ℝ) :
    HasDerivAt (deriv (angle θ)) (∂ₜ (∂ₜ θ) (Time.toRealCLE.symm τ) 0) τ := by
  rw [S.deriv_angle_eq_proj hθ]
  have h1 : HasDerivAt (fun τ : ℝ => ∂ₜ θ (Time.toRealCLE.symm τ))
      (∂ₜ (∂ₜ θ) (Time.toRealCLE.symm τ)) τ :=
    Time.hasDerivAt_comp_toRealCLE_symm (∂ₜ θ) τ
      ((Time.deriv_differentiable_of_contDiff θ hθ.contDiff) _)
  have h2 := (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt τ h1
  exact h2

/-- The second derivative of the angle of a solution is `-ω²` times the sine of the angle: the
  scalar equation of motion `θ̈ + ω² sin θ = 0`, as a statement about a function on `ℝ`. -/
lemma deriv_deriv_angle_eq (hθ : S.IsSolution θ) (τ : ℝ) :
    deriv (deriv (angle θ)) τ = -(S.ω ^ 2 * Real.sin (angle θ τ)) := by
  rw [(S.hasDerivAt_deriv_angle hθ τ).deriv,
    S.acceleration_eq_of_equationOfMotion θ hθ.equationOfMotion]
  simp [angle]

/-- The angle of the motion at the release instant is the amplitude: `angle θ 0 = θ₀` when
  `θ 0 0 = θ₀`. -/
lemma angle_zero (hx0 : θ 0 0 = θ₀) : angle θ 0 = θ₀ := by
  show θ (Time.toRealCLE.symm 0) 0 = θ₀
  rw [map_zero]
  exact hx0

/-- The angular velocity of the motion released from rest vanishes at the release instant, as
  a statement about the angle as a function on `ℝ`. -/
lemma deriv_angle_zero (hθ : S.IsSolution θ) (hv0 : ∂ₜ θ 0 = 0) :
    deriv (angle θ) 0 = 0 := by
  rw [S.deriv_angle hθ 0]
  simp [map_zero, hv0]

/-!

### A.2. The energy first integral of the angle

-/

/-- The energy first integral of a solution released from rest at the amplitude `θ₀`, as a
  statement about the angle as a function on `ℝ`: at every real time `τ`,
  `θ̇² = (2g/ℓ)(cos θ - cos θ₀)`. -/
lemma sq_deriv_angle (hθ : S.IsSolution θ) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) (τ : ℝ) :
    (deriv (angle θ) τ) ^ 2 = 2 * (S.g / S.ℓ) * (Real.cos (angle θ τ) - Real.cos θ₀) := by
  rw [S.deriv_angle hθ τ]
  exact S.sq_deriv_eq_of_isSolution_of_deriv_zero' hθ hx0 hv0 _

/-!

## B. The monotonicity of the descent

The two steps of the classical argument. First, the angular velocity is negative immediately
after release, because it vanishes at the release instant and its derivative there is
`-ω² sin θ₀ < 0`. Secondly, the angular velocity cannot vanish again while the angle is still
positive: at a first instant where it did, the energy first integral would force
`cos θ = cos θ₀`, contradicting the strict decrease of the angle up to that instant.

-/

/-!

### B.1. The angular velocity is negative just after release

-/

/-- Immediately after release, the angular velocity of the motion released from rest at
  `θ₀ ∈ (0, π)` is negative: there is `d > 0` with `deriv (angle θ) τ < 0` for `τ ∈ (0, d)`.
  The angular acceleration at the release instant is `-ω² sin θ₀ < 0`, so the angular velocity,
  which vanishes there, is strictly antitone on a first interval `[0, d]`. -/
lemma exists_deriv_angle_neg (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    ∃ d > 0, ∀ τ ∈ Set.Ioo 0 d, deriv (angle θ) τ < 0 := by
  -- The angular acceleration is a continuous function of the time, negative at `0`.
  have hg : Continuous (deriv (deriv (angle θ))) := by
    have hfun : deriv (deriv (angle θ)) = fun τ => -(S.ω ^ 2 * Real.sin (angle θ τ)) :=
      funext fun τ => S.deriv_deriv_angle_eq hθ τ
    rw [hfun]
    exact (continuous_const.mul (Real.continuous_sin.comp (S.continuous_angle hθ))).neg
  have hg0 : deriv (deriv (angle θ)) 0 < 0 := by
    rw [S.deriv_deriv_angle_eq hθ 0, angle_zero hx0]
    exact neg_lt_zero.mpr (mul_pos (pow_pos S.ω_pos 2)
      (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2))
  -- Hence the angular acceleration is negative on a whole first interval `[0, d]`.
  have hev : ∀ᶠ τ in nhds (0 : ℝ), deriv (deriv (angle θ)) τ < 0 :=
    hg.continuousAt.eventually (eventually_lt_nhds hg0)
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨η / 2, half_pos hη, fun τ hτ => ?_⟩
  -- On `[0, η/2]` the angular velocity is strictly antitone, and it vanishes at `0`.
  have hanti : StrictAntiOn (deriv (angle θ)) (Set.Icc 0 (η / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (η / 2))
      (S.continuous_deriv_angle hθ).continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    apply hη'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1.le]
    linarith [hx.2, hη]
  have hle := hanti (Set.mem_Icc.mpr ⟨le_refl 0, (half_pos hη).le⟩)
    (Set.mem_Icc.mpr ⟨hτ.1.le, hτ.2.le⟩) hτ.1
  rwa [S.deriv_angle_zero hθ hv0] at hle

/-!

### B.2. The angular velocity stays negative while the angle is positive

-/

/-- While the angle of the motion released from rest at `θ₀ ∈ (0, π)` stays positive, the
  angular velocity is negative and the angle strictly decreases: on every interval `[0, T]`
  on which the angle is positive, `deriv (angle θ) < 0` on `(0, T)` and `angle θ` is strictly
  antitone on `[0, T]`.

  The proof argues by contradiction at a first instant where the angular velocity vanishes.
  The angular velocity is negative just after release (section B.1), so the set of its zeros
  in `[a, u]`, for a first interval point `a` with negative angular velocity, is closed and has
  a least element `s > 0`; the angular velocity keeps its sign on `(0, s)`, the angle strictly
  decreases on `[0, s]`, and the energy first integral at `s` then gives `cos (angle θ s) =
  cos θ₀` with `0 < angle θ s < θ₀`, contradicting the injectivity of `cos` on `[0, π]`. -/
lemma deriv_angle_neg_of_angle_pos (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) {T : ℝ} (hT : 0 < T)
    (hpos : ∀ τ ∈ Set.Icc 0 T, 0 < angle θ τ) :
    (∀ τ ∈ Set.Ioo 0 T, deriv (angle θ) τ < 0) ∧
      StrictAntiOn (angle θ) (Set.Icc 0 T) := by
  obtain ⟨d, hd, hdneg⟩ := S.exists_deriv_angle_neg hθ hθ₀ hx0 hv0
  have hcont := S.continuous_deriv_angle hθ
  have hsign : ∀ τ ∈ Set.Ioo 0 T, deriv (angle θ) τ < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hu0⟩ := hcon
    -- A point `a` of the first interval with negative angular velocity, before `u`.
    set a := min (u / 2) (d / 2) with ha
    have ha0 : 0 < a := lt_min (half_pos hu.1) (half_pos hd)
    have hau : a < u := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hu.1)
    have had : a < d := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd)
    have haneg : deriv (angle θ) a < 0 := hdneg a ⟨ha0, had⟩
    -- The zeros of the angular velocity in `[a, u]` form a closed, nonempty set.
    set Z : Set ℝ := deriv (angle θ) ⁻¹' {0} ∩ Set.Icc a u with hZ
    have hZmem : ∀ t : ℝ, t ∈ Z ↔ deriv (angle θ) t = 0 ∧ t ∈ Set.Icc a u :=
      fun t => by simp only [hZ, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    have hZne : Z.Nonempty := by
      rcases eq_or_lt_of_le hu0 with h | h
      · exact ⟨u, (hZmem u).mpr ⟨h.symm, ⟨hau.le, le_refl u⟩⟩⟩
      · have hmem : (0 : ℝ) ∈ Set.Icc (deriv (angle θ) a) (deriv (angle θ) u) :=
          ⟨haneg.le, h.le⟩
        obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc hau.le hcont.continuousOn hmem
        exact ⟨z, (hZmem z).mpr ⟨hz0, hzIcc⟩⟩
    have hZclosed : IsClosed Z :=
      (isClosed_singleton.preimage hcont).inter isClosed_Icc
    have hZbdd : BddBelow Z := ⟨a, fun t ht => ((hZmem t).mp ht).2.1⟩
    -- Its least element `s` is a first zero of the angular velocity, and `s > 0`.
    set s := sInf Z with hs
    obtain ⟨hs0, hsIcc⟩ := (hZmem s).mp (hZclosed.csInf_mem hZne hZbdd)
    have hspos : 0 < s := ha0.trans_le hsIcc.1
    -- The angular velocity does not vanish, and is not positive, on `(0, s)`.
    have hne : ∀ t ∈ Set.Ioo 0 s, deriv (angle θ) t ≠ 0 := by
      intro t ht ht0
      by_cases hta : t ≤ a
      · exact (ne_of_lt (hdneg t ⟨ht.1, hta.trans_lt had⟩)) ht0
      · have htZ : t ∈ Z := (hZmem t).mpr ⟨ht0, ⟨le_of_not_ge hta, ht.2.le.trans hsIcc.2⟩⟩
        exact (not_le_of_gt ht.2) (csInf_le hZbdd htZ)
    have hneg : ∀ t ∈ Set.Ioo 0 s, deriv (angle θ) t < 0 := by
      intro t ht
      rcases lt_or_gt_of_ne (hne t ht) with h | h
      · exact h
      · by_cases hta : t ≤ a
        · exact hdneg t ⟨ht.1, hta.trans_lt had⟩
        · have hat : a < t := lt_of_not_ge hta
          have hmem : (0 : ℝ) ∈ Set.Icc (deriv (angle θ) a) (deriv (angle θ) t) :=
            ⟨haneg.le, h.le⟩
          obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc hat.le hcont.continuousOn hmem
          have hza : a < z :=
            lt_of_le_of_ne hzIcc.1 (fun hzz => by
              subst hzz
              exact absurd hz0 (ne_of_lt haneg))
          have hzZ : z ∈ Z :=
            (hZmem z).mpr ⟨hz0, ⟨hza.le, hzIcc.2.trans (ht.2.le.trans hsIcc.2)⟩⟩
          have hsz := csInf_le hZbdd hzZ
          linarith [ht.2, hzIcc.2]
    -- The angle strictly decreases on `[0, s]`, so `angle θ s < θ₀`; but the energy first
    -- integral at `s`, where the angular velocity vanishes, gives `cos (angle θ s) = cos θ₀`.
    have hanti : StrictAntiOn (angle θ) (Set.Icc 0 s) :=
      strictAntiOn_of_deriv_neg (convex_Icc 0 s) (S.continuous_angle hθ).continuousOn
        (by rwa [interior_Icc])
    have hφs : angle θ s < θ₀ := by
      have h := hanti (Set.mem_Icc.mpr ⟨le_refl 0, hspos.le⟩)
        (Set.mem_Icc.mpr ⟨hspos.le, le_refl s⟩) hspos
      rwa [angle_zero hx0] at h
    have hφspos : 0 < angle θ s := hpos s ⟨hspos.le, hsIcc.2.trans hu.2.le⟩
    have hcos : Real.cos (angle θ s) = Real.cos θ₀ := by
      have hE := S.sq_deriv_angle hθ hx0 hv0 s
      rw [hs0, zero_pow two_ne_zero] at hE
      have hne2 : (2 : ℝ) * (S.g / S.ℓ) ≠ 0 :=
        mul_ne_zero two_ne_zero (div_ne_zero S.g_ne_zero S.ℓ_ne_zero)
      have h := (mul_eq_zero.mp hE.symm).resolve_left hne2
      exact sub_eq_zero.mp h
    have hcontra : angle θ s = θ₀ :=
      Real.strictAntiOn_cos.injOn ⟨hφspos.le, hφs.le.trans hθ₀.2.le⟩
        ⟨hθ₀.1.le, hθ₀.2.le⟩ hcos
    linarith
  refine ⟨hsign, strictAntiOn_of_deriv_neg (convex_Icc 0 T)
    (S.continuous_angle hθ).continuousOn ?_⟩
  rwa [interior_Icc]

/-!

## C. The first hitting time of the bottom

The descent cannot last forever, and the first time the angle vanishes — the infimum of its
positive zeros, which is itself a zero — is the quarter period of the motion. On the way to it
the angle stays strictly between `0` and `θ₀`, the angular velocity is negative, and the angle
is strictly antitone on the whole closed interval of the descent.

-/

/-!

### C.1. The bottom is reached in finite time

-/

/-- The angle of the motion released from rest at `θ₀ ∈ (0, π)` reaches `0` in finite time:
  there is `t > 0` with `angle θ t = 0`.

  Otherwise the angle would stay positive for all time; but then, by section B.2, it would be
  strictly decreasing, and once below its value at time `1` the energy first integral would
  bound the angular velocity away from zero by a constant `c > 0`, driving the angle below `0`
  within the further time `(angle θ 1 + 1) / c` — a contradiction. -/
lemma exists_angle_eq_zero (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    ∃ t > 0, angle θ t = 0 := by
  by_contra hcon
  push Not at hcon
  -- The angle stays positive for all nonnegative times.
  have hpos : ∀ t ∈ Set.Ici 0, 0 < angle θ t := by
    intro t ht
    rcases eq_or_lt_of_le ht with h | htpos
    · rw [← h, angle_zero hx0]
      exact hθ₀.1
    · by_contra hneg
      push Not at hneg
      rcases eq_or_lt_of_le hneg with h0 | hneg'
      · exact hcon t htpos h0
      · have hmem : (0 : ℝ) ∈ Set.Icc (angle θ t) (angle θ 0) :=
          ⟨hneg'.le, by rw [angle_zero hx0]; exact hθ₀.1.le⟩
        obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc' htpos.le
          (S.continuous_angle hθ).continuousOn hmem
        have hzpos : 0 < z :=
          lt_of_le_of_ne hzIcc.1 (fun hzz => by
            rw [← hzz, angle_zero hx0] at hz0
            exact (ne_of_gt hθ₀.1) hz0)
        exact hcon z hzpos hz0
  have hB : ∀ T > 0, (∀ τ ∈ Set.Ioo 0 T, deriv (angle θ) τ < 0) ∧
      StrictAntiOn (angle θ) (Set.Icc 0 T) :=
    fun T hT => S.deriv_angle_neg_of_angle_pos hθ hθ₀ hx0 hv0 hT
      (fun τ hτ => hpos τ hτ.1)
  -- The value at time `1`, and the resulting lower bound on the speed of the descent.
  obtain ⟨hderiv1, hanti1⟩ := hB 1 one_pos
  have hφ1 : angle θ 1 < θ₀ := by
    have h := hanti1 (Set.mem_Icc.mpr ⟨le_refl 0, zero_le_one⟩)
      (Set.mem_Icc.mpr ⟨zero_le_one, le_refl 1⟩) one_pos
    rwa [angle_zero hx0] at h
  have hφ1pos : 0 < angle θ 1 := hpos 1 (by norm_num)
  have hcos1 : Real.cos θ₀ < Real.cos (angle θ 1) :=
    Real.strictAntiOn_cos ⟨hφ1pos.le, hφ1.le.trans hθ₀.2.le⟩ ⟨hθ₀.1.le, hθ₀.2.le⟩ hφ1
  set c := Real.sqrt (2 * S.ω ^ 2 * (Real.cos (angle θ 1) - Real.cos θ₀)) with hc
  have hcpos : 0 < c :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos (pow_pos S.ω_pos 2)) (sub_pos.mpr hcos1))
  have hderiv_le : ∀ t ≥ 1, deriv (angle θ) t ≤ -c := by
    intro t ht1
    have ht0 : 0 < t := one_pos.trans_le ht1
    obtain ⟨hderivT, hantiT⟩ := hB (t + 1) (by linarith)
    have hdt : deriv (angle θ) t < 0 := hderivT t ⟨ht0, by linarith⟩
    have hφt : angle θ t ≤ angle θ 1 := by
      rcases eq_or_lt_of_le ht1 with h | h
      · rw [← h]
      · exact (hantiT (Set.mem_Icc.mpr ⟨zero_le_one, by linarith⟩)
          (Set.mem_Icc.mpr ⟨ht0.le, by linarith⟩) h).le
    have hφtpos : 0 < angle θ t := hpos t ht0.le
    have hcost : Real.cos (angle θ 1) ≤ Real.cos (angle θ t) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφtpos.le (hφ1.le.trans hθ₀.2.le) hφt
    have hE := S.sq_deriv_angle hθ hx0 hv0 t
    rw [← S.ω_sq] at hE
    have hsq : c ^ 2 ≤ (deriv (angle θ) t) ^ 2 := by
      rw [hc, Real.sq_sqrt (mul_pos (mul_pos two_pos (pow_pos S.ω_pos 2))
        (sub_pos.mpr hcos1)).le, hE]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hcost _)
        (mul_nonneg two_pos.le (pow_nonneg S.ω_pos.le 2))
    have hcle : c ≤ |deriv (angle θ) t| := by
      have h1 : c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hcpos.le).symm
      rw [h1, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    rw [abs_of_neg hdt] at hcle
    linarith
  -- The mean value theorem then drives the angle below `0` in finite time.
  set t := 1 + (angle θ 1 + 1) / c with ht
  have ht1 : 1 < t := by
    have hdiv : 0 < (angle θ 1 + 1) / c := div_pos (by linarith) hcpos
    linarith
  obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope (angle θ) ht1
    (S.continuous_angle hθ).continuousOn
    (fun x _ => (S.hasDerivAt_angle hθ x).differentiableAt.differentiableWithinAt)
  have hξle := hderiv_le ξ hξ.1.le
  rw [hξeq] at hξle
  have hmul := (div_le_iff₀ (sub_pos.mpr ht1)).mp hξle
  have htc : c * (t - 1) = angle θ 1 + 1 := by
    have hc0 : c ≠ 0 := ne_of_gt hcpos
    rw [ht]
    field_simp
    ring
  have hφtpos : 0 < angle θ t := hpos t (by linarith : (0:ℝ) ≤ t)
  linarith

/-!

### C.2. The quarter period and the descent to it

-/

/-- The quarter period of the motion `θ` released from rest: the first time, in the real time
  coordinate, at which its angle vanishes — the infimum of the positive zeros of the angle.
  Its identification with a quarter of `SimplePendulum.periodFormula θ₀` is the content of the
  later milestones in `PeriodFormula`; here it is recorded as a first hitting time, with the
  monotonicity of the descent to it. -/
noncomputable def quarterPeriod (θ : Time → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  sInf {t | 0 < t ∧ angle θ t = 0}

/-- The quarter period is a positive zero of the angle: the infimum of the positive zeros of
  the angle is itself a positive zero, the set of positive zeros being nonempty
  (`exists_angle_eq_zero`) and its infimum lying in its closure, which is contained in the
  closed set of nonnegative zeros; and no positive zero is smaller than a first interval on
  which the angle, being continuous and positive at `0`, stays positive. -/
lemma quarterPeriod_mem (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    quarterPeriod θ ∈ {t | 0 < t ∧ angle θ t = 0} := by
  set A : Set ℝ := {t | 0 < t ∧ angle θ t = 0} with hA
  obtain ⟨t₁, ht₁, ht₁0⟩ := S.exists_angle_eq_zero hθ hθ₀ hx0 hv0
  have hAne : A.Nonempty := ⟨t₁, ht₁, ht₁0⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.le⟩
  have hBclosed : IsClosed {t : ℝ | 0 ≤ t ∧ angle θ t = 0} := by
    have hset : {t : ℝ | 0 ≤ t ∧ angle θ t = 0} =
        Set.Ici 0 ∩ (angle θ) ⁻¹' {0} := by
      ext t
      simp [Set.mem_preimage]
    rw [hset]
    exact isClosed_Ici.inter (isClosed_singleton.preimage (S.continuous_angle hθ))
  have hsub : A ⊆ {t : ℝ | 0 ≤ t ∧ angle θ t = 0} := by
    intro t ht
    exact ⟨ht.1.le, ht.2⟩
  have hmem : quarterPeriod θ ∈ {t : ℝ | 0 ≤ t ∧ angle θ t = 0} :=
    closure_minimal hsub hBclosed (csInf_mem_closure hAne hAbdd)
  -- Positivity: the angle stays positive on a first interval `[0, η]`.
  have hev : ∀ᶠ τ in nhds (0 : ℝ), 0 < angle θ τ :=
    (S.continuous_angle hθ).continuousAt.eventually
      (eventually_gt_nhds (by rw [angle_zero hx0]; exact hθ₀.1))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.mp hev
  have hηle : η ≤ quarterPeriod θ := by
    apply le_csInf hAne
    intro t ht
    by_contra hlt
    push Not at hlt
    have h1 : angle θ t > 0 := by
      apply hη'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      exact hlt
    rw [ht.2] at h1
    exact (lt_irrefl 0) h1
  exact ⟨hη.trans_le hηle, hmem.2⟩

/-- Before the quarter period, the angle of the motion released from rest is positive: a zero
  or a negative value before the first hitting time would, by the intermediate value theorem,
  produce an earlier positive zero. -/
lemma angle_pos_of_lt_quarterPeriod (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (quarterPeriod θ)) : 0 < angle θ t := by
  have hAbdd : BddBelow {t : ℝ | 0 < t ∧ angle θ t = 0} :=
    ⟨0, fun t ht => ht.1.le⟩
  by_contra hneg
  push Not at hneg
  rcases eq_or_lt_of_le hneg with h0 | hneg'
  · have htA : t ∈ {t : ℝ | 0 < t ∧ angle θ t = 0} := ⟨ht.1, h0⟩
    exact (not_le_of_gt ht.2) (csInf_le hAbdd htA)
  · have hmem : (0 : ℝ) ∈ Set.Icc (angle θ t) (angle θ 0) :=
      ⟨hneg'.le, by rw [angle_zero hx0]; exact hθ₀.1.le⟩
    obtain ⟨z, hzIcc, hz0⟩ := intermediate_value_Icc' ht.1.le
      (S.continuous_angle hθ).continuousOn hmem
    have hzpos : 0 < z :=
      lt_of_le_of_ne hzIcc.1 (fun hzz => by
        rw [← hzz, angle_zero hx0] at hz0
        exact (ne_of_gt hθ₀.1) hz0)
    have hzA : z ∈ {t : ℝ | 0 < t ∧ angle θ t = 0} := ⟨hzpos, hz0⟩
    have hle : quarterPeriod θ ≤ z := csInf_le hAbdd hzA
    exact absurd (hle.trans hzIcc.2) (not_le_of_gt ht.2)

/-- Before the quarter period, the angular velocity of the motion released from rest is
  negative: apply section B.2 on the interval `[0, T]` for a time `T` strictly between the
  given time and the quarter period, on which the angle is positive. -/
lemma deriv_angle_neg_of_lt_quarterPeriod (hθ : S.IsSolution θ)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (quarterPeriod θ)) : deriv (angle θ) t < 0 := by
  set T := (t + quarterPeriod θ) / 2 with hT
  have hTpos : 0 < T := by linarith [ht.1, ht.2]
  have htT : t < T := by linarith [ht.2]
  have hTq : T < quarterPeriod θ := by linarith [ht.2]
  have hpos : ∀ τ ∈ Set.Icc 0 T, 0 < angle θ τ := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with h | h
    · rw [← h, angle_zero hx0]
      exact hθ₀.1
    · exact S.angle_pos_of_lt_quarterPeriod hθ hθ₀ hx0 hv0 ⟨h, hτ.2.trans_lt hTq⟩
  exact (S.deriv_angle_neg_of_angle_pos hθ hθ₀ hx0 hv0 hTpos hpos).1 t ⟨ht.1, htT⟩

/-- The descent to the quarter period is strictly monotone: the angle of the motion released
  from rest is strictly antitone on the whole closed interval `[0, quarterPeriod]`. -/
lemma strictAntiOn_angle_quarterPeriod (hθ : S.IsSolution θ)
    (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi) (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    StrictAntiOn (angle θ) (Set.Icc 0 (quarterPeriod θ)) := by
  have hqpos : 0 < quarterPeriod θ :=
    (S.quarterPeriod_mem hθ hθ₀ hx0 hv0).1
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 _) (S.continuous_angle hθ).continuousOn ?_
  rw [interior_Icc]
  exact fun τ hτ => S.deriv_angle_neg_of_lt_quarterPeriod hθ hθ₀ hx0 hv0 hτ

/-- Before the quarter period, the angle of the motion released from rest is below the
  amplitude: it has been strictly decreasing since the release instant. -/
lemma angle_lt_of_lt_quarterPeriod (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (quarterPeriod θ)) : angle θ t < θ₀ := by
  have hqpos : 0 < quarterPeriod θ := (S.quarterPeriod_mem hθ hθ₀ hx0 hv0).1
  have h := (S.strictAntiOn_angle_quarterPeriod hθ hθ₀ hx0 hv0)
    (Set.mem_Icc.mpr ⟨le_refl 0, hqpos.le⟩) (Set.mem_Icc.mpr ⟨ht.1.le, ht.2.le⟩) ht.1
  rwa [angle_zero hx0] at h

/-- The quarter period is the least positive zero of the angle of the motion released from
  rest: `IsLeast` of the set of positive zeros. This is milestone 3 of the `TODO` in
  `PeriodFormula`: the quarter period as the first hitting time of `θ = 0`, with the
  monotonicity of the descent recorded in the lemmas above. -/
lemma isLeast_quarterPeriod (hθ : S.IsSolution θ) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hx0 : θ 0 0 = θ₀) (hv0 : ∂ₜ θ 0 = 0) :
    IsLeast {t | 0 < t ∧ angle θ t = 0} (quarterPeriod θ) :=
  ⟨S.quarterPeriod_mem hθ hθ₀ hx0 hv0,
    fun t ht => csInf_le ⟨0, fun u hu => hu.1.le⟩ ht⟩

end SimplePendulum

end ClassicalMechanics
