import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Pairwise
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanBatch.Capacity

open Finset

namespace CoverBatch

/-! # L1 certificate data + L3 assembly for N = 6435 (batch line, cf. lean945). -/

/-- The modulus pool for `N = 6435`: all divisors of 6435 exceeding 1. -/
def pool6435 : Finset ℕ := {3, 5, 9, 11, 13, 15, 33, 39, 45, 55, 65, 99, 117, 143, 165, 195, 429, 495, 585, 715, 1287, 2145, 6435}

/-- The CRT certificate family `T = {3, 5, 11, 13}` for `N = 6435`. -/
def certT6435 : Finset ℕ := {3, 5, 11, 13}

/-- Every element of the pool divides 6435 and is at least 2. -/
lemma pool6435_dvd {d : ℕ} (h : d ∈ pool6435) : d ∣ 6435 ∧ 2 ≤ d := by
  fin_cases h <;> exact ⟨by norm_num, by norm_num⟩

set_option maxRecDepth 1048576 in
lemma mem_pool6435 {d : ℕ} (hdvd : d ∣ 6435) (hd : 2 ≤ d) : d ∈ pool6435 := by
  have key : ∀ m ∈ Finset.range 6436, m ∣ 6435 → 2 ≤ m → m ∈ pool6435 := by decide
  exact key d (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hdvd))) hdvd hd

/-- The certificate family is contained in the pool. -/
lemma certT6435_subset_pool6435 : certT6435 ⊆ pool6435 := by
  intro x hx
  fin_cases hx <;> simp [pool6435]

/-- The elements of `T = {3, 5, 11, 13}` are pairwise coprime. -/
lemma certT6435_pairwise : (certT6435 : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  fin_cases hx <;> fin_cases hy <;> simp_all <;> norm_num [Nat.Coprime]

/-- The pool minus the certificate family, explicitly. -/
lemma pool6435_sdiff_certT6435 :
    pool6435 \ certT6435 = {9, 15, 33, 39, 45, 55, 65, 99, 117, 143, 165, 195, 429, 495, 585, 715, 1287, 2145, 6435} := by
  decide

/-- Certificate arithmetic, left side. -/
lemma cert6435_sum : ∑ d ∈ pool6435 \ certT6435, (1 : ℚ) / d = 719 / 2145 := by
  rw [pool6435_sdiff_certT6435]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- Certificate arithmetic, right side. -/
lemma cert6435_prod : ∏ d ∈ certT6435, (1 - (1 : ℚ) / d) = 64 / 143 := by
  norm_num [certT6435, Finset.prod_insert, Finset.prod_singleton]

/-- The certificate inequality `(★)` for `N = 6435`, margin `241/2145`. -/
lemma cert6435_inequality :
    ∑ d ∈ pool6435 \ certT6435, (1 : ℚ) / d < ∏ d ∈ certT6435, (1 - (1 : ℚ) / d) := by
  rw [cert6435_sum, cert6435_prod]
  norm_num

/-- **Main theorem (N = 6435).** There is no covering system of `ℤ` whose moduli
    are pairwise distinct, all odd, all `> 1`, and whose lcm divides `6435`. -/
theorem no_odd_covering_lcm_dvd_6435 :
    ¬ ∃ (ι : Type) (inst : Fintype ι) (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧
      ((@Finset.univ ι inst).lcm n) ∣ 6435 ∧
      (∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (n i : ℤ)]) := by
  rintro ⟨ι, instF, n, a, hgt, _hodd, hinj, hlcm, hcover⟩
  classical
  letI := instF
  have hdiv : ∀ i, n i ∣ 6435 :=
    fun i => dvd_trans (Finset.dvd_lcm (Finset.mem_univ i)) hlcm
  obtain ⟨r, hr_spec⟩ : ∃ r : ℕ → ℕ, ∀ i, ((a i % (n i : ℤ)).toNat) = r (n i)
      ∧ r (n i) < n i := by
    refine ⟨fun d => if h : ∃ j, n j = d then ((a (Classical.choose h) % (d : ℤ)).toNat) else 0,
      fun i => ?_⟩
    have hexd : ∃ j, n j = n i := ⟨i, rfl⟩
    have hchoose : Classical.choose hexd = i := by
      apply hinj
      exact Classical.choose_spec hexd
    have hni : (0 : ℤ) < (n i : ℤ) := by
      exact_mod_cast (show 0 < n i by have := hgt i; omega)
    have htoNat : ((a i % (n i : ℤ)).toNat : ℤ) = a i % (n i : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hni))
    constructor
    · show (a i % (n i : ℤ)).toNat
        = (if h : ∃ j, n j = n i then ((a (Classical.choose h) % (n i : ℤ)).toNat) else 0)
      rw [dif_pos hexd, hchoose]
    · show (if h : ∃ j, n j = n i then ((a (Classical.choose h) % (n i : ℤ)).toNat) else 0)
        < n i
      rw [dif_pos hexd, hchoose]
      have hlt : a i % (n i : ℤ) < (n i : ℤ) := Int.emod_lt_of_pos _ hni
      exact_mod_cast (htoNat ▸ hlt)
  have hr : ∀ i, ∀ x : ℕ, (x : ℤ) ≡ a i [ZMOD (n i : ℤ)] → x % (n i) = r (n i) % (n i) := by
    intro i x hx
    obtain ⟨heq, hlt⟩ := hr_spec i
    have hni0 : (n i : ℤ) ≠ 0 := by
      exact_mod_cast (show n i ≠ 0 by have := hgt i; omega)
    have h1 : ((x % (n i) : ℕ) : ℤ) = ((r (n i) : ℕ) : ℤ) := by
      rw [Int.natCast_mod, ← heq,
        Int.toNat_of_nonneg (Int.emod_nonneg _ hni0)]
      exact hx
    have h2 : x % (n i) = r (n i) := Nat.cast_inj.mp h1
    rw [h2, Nat.mod_eq_of_lt hlt]
  have hcover' : ∀ x < 6435, ∃ d ∈ Finset.univ.image n, x % d = r d % d := by
    intro x _
    obtain ⟨i, hi⟩ := hcover (x : ℤ)
    exact ⟨n i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hr i x hi⟩
  exact capacity_exclusion (by norm_num : 0 < 6435) certT6435_subset_pool6435
    (by
      intro d hd
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hd
      rw [← hi]
      exact mem_pool6435 (hdiv i) (hgt i))
    (fun d hd => pool6435_dvd hd) certT6435_pairwise r hcover' cert6435_inequality

end CoverBatch
