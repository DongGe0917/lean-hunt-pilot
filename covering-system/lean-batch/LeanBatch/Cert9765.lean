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

/-! # L1 certificate data + L3 assembly for N = 9765 (batch line, cf. lean945). -/

/-- The modulus pool for `N = 9765`: all divisors of 9765 exceeding 1. -/
def pool9765 : Finset ℕ := {3, 5, 7, 9, 15, 21, 31, 35, 45, 63, 93, 105, 155, 217, 279, 315, 465, 651, 1085, 1395, 1953, 3255, 9765}

/-- The CRT certificate family `T = {3, 5, 7, 31}` for `N = 9765`. -/
def certT9765 : Finset ℕ := {3, 5, 7, 31}

/-- Every element of the pool divides 9765 and is at least 2. -/
lemma pool9765_dvd {d : ℕ} (h : d ∈ pool9765) : d ∣ 9765 ∧ 2 ≤ d := by
  fin_cases h <;> exact ⟨by norm_num, by norm_num⟩

set_option maxRecDepth 1048576 in
lemma mem_pool9765 {d : ℕ} (hdvd : d ∣ 9765) (hd : 2 ≤ d) : d ∈ pool9765 := by
  have key : ∀ m ∈ Finset.range 9766, m ∣ 9765 → 2 ≤ m → m ∈ pool9765 := by decide
  exact key d (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hdvd))) hdvd hd

/-- The certificate family is contained in the pool. -/
lemma certT9765_subset_pool9765 : certT9765 ⊆ pool9765 := by
  intro x hx
  fin_cases hx <;> simp [pool9765]

/-- The elements of `T = {3, 5, 7, 31}` are pairwise coprime. -/
lemma certT9765_pairwise : (certT9765 : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  fin_cases hx <;> fin_cases hy <;> simp_all <;> norm_num [Nat.Coprime]

/-- The pool minus the certificate family, explicitly. -/
lemma pool9765_sdiff_certT9765 :
    pool9765 \ certT9765 = {9, 15, 21, 35, 45, 63, 93, 105, 155, 217, 279, 315, 465, 651, 1085, 1395, 1953, 3255, 9765} := by
  decide

/-- Certificate arithmetic, left side. -/
lemma cert9765_sum : ∑ d ∈ pool9765 \ certT9765, (1 : ℚ) / d = 73 / 217 := by
  rw [pool9765_sdiff_certT9765]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- Certificate arithmetic, right side. -/
lemma cert9765_prod : ∏ d ∈ certT9765, (1 - (1 : ℚ) / d) = 96 / 217 := by
  norm_num [certT9765, Finset.prod_insert, Finset.prod_singleton]

/-- The certificate inequality `(★)` for `N = 9765`, margin `23/217`. -/
lemma cert9765_inequality :
    ∑ d ∈ pool9765 \ certT9765, (1 : ℚ) / d < ∏ d ∈ certT9765, (1 - (1 : ℚ) / d) := by
  rw [cert9765_sum, cert9765_prod]
  norm_num

/-- **Main theorem (N = 9765).** There is no covering system of `ℤ` whose moduli
    are pairwise distinct, all odd, all `> 1`, and whose lcm divides `9765`. -/
theorem no_odd_covering_lcm_dvd_9765 :
    ¬ ∃ (ι : Type) (inst : Fintype ι) (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧
      ((@Finset.univ ι inst).lcm n) ∣ 9765 ∧
      (∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (n i : ℤ)]) := by
  rintro ⟨ι, instF, n, a, hgt, _hodd, hinj, hlcm, hcover⟩
  classical
  letI := instF
  have hdiv : ∀ i, n i ∣ 9765 :=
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
  have hcover' : ∀ x < 9765, ∃ d ∈ Finset.univ.image n, x % d = r d % d := by
    intro x _
    obtain ⟨i, hi⟩ := hcover (x : ℤ)
    exact ⟨n i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hr i x hi⟩
  exact capacity_exclusion (by norm_num : 0 < 9765) certT9765_subset_pool9765
    (by
      intro d hd
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hd
      rw [← hi]
      exact mem_pool9765 (hdiv i) (hgt i))
    (fun d hd => pool9765_dvd hd) certT9765_pairwise r hcover' cert9765_inequality

end CoverBatch
