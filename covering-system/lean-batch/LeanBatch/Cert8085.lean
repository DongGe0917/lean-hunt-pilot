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

/-! # L1 certificate data + L3 assembly for N = 8085 (batch line, cf. lean945). -/

/-- The modulus pool for `N = 8085`: all divisors of 8085 exceeding 1. -/
def pool8085 : Finset ℕ := {3, 5, 7, 11, 15, 21, 33, 35, 49, 55, 77, 105, 147, 165, 231, 245, 385, 539, 735, 1155, 1617, 2695, 8085}

/-- The CRT certificate family `T = {3, 5, 7, 11}` for `N = 8085`. -/
def certT8085 : Finset ℕ := {3, 5, 7, 11}

/-- Every element of the pool divides 8085 and is at least 2. -/
lemma pool8085_dvd {d : ℕ} (h : d ∈ pool8085) : d ∣ 8085 ∧ 2 ≤ d := by
  fin_cases h <;> exact ⟨by norm_num, by norm_num⟩

set_option maxRecDepth 1048576 in
lemma mem_pool8085 {d : ℕ} (hdvd : d ∣ 8085) (hd : 2 ≤ d) : d ∈ pool8085 := by
  have key : ∀ m ∈ Finset.range 8086, m ∣ 8085 → 2 ≤ m → m ∈ pool8085 := by decide
  exact key d (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hdvd))) hdvd hd

/-- The certificate family is contained in the pool. -/
lemma certT8085_subset_pool8085 : certT8085 ⊆ pool8085 := by
  intro x hx
  fin_cases hx <;> simp [pool8085]

/-- The elements of `T = {3, 5, 7, 11}` are pairwise coprime. -/
lemma certT8085_pairwise : (certT8085 : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  fin_cases hx <;> fin_cases hy <;> simp_all <;> norm_num [Nat.Coprime]

/-- The pool minus the certificate family, explicitly. -/
lemma pool8085_sdiff_certT8085 :
    pool8085 \ certT8085 = {15, 21, 33, 35, 49, 55, 77, 105, 147, 165, 231, 245, 385, 539, 735, 1155, 1617, 2695, 8085} := by
  decide

/-- Certificate arithmetic, left side. -/
lemma cert8085_sum : ∑ d ∈ pool8085 \ certT8085, (1 : ℚ) / d = 2129 / 8085 := by
  rw [pool8085_sdiff_certT8085]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- Certificate arithmetic, right side. -/
lemma cert8085_prod : ∏ d ∈ certT8085, (1 - (1 : ℚ) / d) = 32 / 77 := by
  norm_num [certT8085, Finset.prod_insert, Finset.prod_singleton]

/-- The certificate inequality `(★)` for `N = 8085`, margin `1231/8085`. -/
lemma cert8085_inequality :
    ∑ d ∈ pool8085 \ certT8085, (1 : ℚ) / d < ∏ d ∈ certT8085, (1 - (1 : ℚ) / d) := by
  rw [cert8085_sum, cert8085_prod]
  norm_num

/-- **Main theorem (N = 8085).** There is no covering system of `ℤ` whose moduli
    are pairwise distinct, all odd, all `> 1`, and whose lcm divides `8085`. -/
theorem no_odd_covering_lcm_dvd_8085 :
    ¬ ∃ (ι : Type) (inst : Fintype ι) (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧
      ((@Finset.univ ι inst).lcm n) ∣ 8085 ∧
      (∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (n i : ℤ)]) := by
  rintro ⟨ι, instF, n, a, hgt, _hodd, hinj, hlcm, hcover⟩
  classical
  letI := instF
  have hdiv : ∀ i, n i ∣ 8085 :=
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
  have hcover' : ∀ x < 8085, ∃ d ∈ Finset.univ.image n, x % d = r d % d := by
    intro x _
    obtain ⟨i, hi⟩ := hcover (x : ℤ)
    exact ⟨n i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hr i x hi⟩
  exact capacity_exclusion (by norm_num : 0 < 8085) certT8085_subset_pool8085
    (by
      intro d hd
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hd
      rw [← hi]
      exact mem_pool8085 (hdiv i) (hgt i))
    (fun d hd => pool8085_dvd hd) certT8085_pairwise r hcover' cert8085_inequality

end CoverBatch
