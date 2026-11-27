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

/-! # L1 certificate data + L3 assembly for N = 3465 (batch line, cf. lean945). -/

/-- The modulus pool for `N = 3465`: all divisors of 3465 exceeding 1. -/
def pool3465 : Finset ℕ := {3, 5, 7, 9, 11, 15, 21, 33, 35, 45, 55, 63, 77, 99, 105, 165, 231, 315, 385, 495, 693, 1155, 3465}

/-- The CRT certificate family `T = {3, 5, 7, 11}` for `N = 3465`. -/
def certT3465 : Finset ℕ := {3, 5, 7, 11}

/-- Every element of the pool divides 3465 and is at least 2. -/
lemma pool3465_dvd {d : ℕ} (h : d ∈ pool3465) : d ∣ 3465 ∧ 2 ≤ d := by
  fin_cases h <;> exact ⟨by norm_num, by norm_num⟩

set_option maxRecDepth 1048576 in
lemma mem_pool3465 {d : ℕ} (hdvd : d ∣ 3465) (hd : 2 ≤ d) : d ∈ pool3465 := by
  have key : ∀ m ∈ Finset.range 3466, m ∣ 3465 → 2 ≤ m → m ∈ pool3465 := by decide
  exact key d (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hdvd))) hdvd hd

/-- The certificate family is contained in the pool. -/
lemma certT3465_subset_pool3465 : certT3465 ⊆ pool3465 := by
  intro x hx
  fin_cases hx <;> simp [pool3465]

/-- The elements of `T = {3, 5, 7, 11}` are pairwise coprime. -/
lemma certT3465_pairwise : (certT3465 : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  fin_cases hx <;> fin_cases hy <;> simp_all <;> norm_num [Nat.Coprime]

/-- The pool minus the certificate family, explicitly. -/
lemma pool3465_sdiff_certT3465 :
    pool3465 \ certT3465 = {9, 15, 21, 33, 35, 45, 55, 63, 77, 99, 105, 165, 231, 315, 385, 495, 693, 1155, 3465} := by
  decide

/-- Certificate arithmetic, left side. -/
lemma cert3465_sum : ∑ d ∈ pool3465 \ certT3465, (1 : ℚ) / d = 13 / 33 := by
  rw [pool3465_sdiff_certT3465]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- Certificate arithmetic, right side. -/
lemma cert3465_prod : ∏ d ∈ certT3465, (1 - (1 : ℚ) / d) = 32 / 77 := by
  norm_num [certT3465, Finset.prod_insert, Finset.prod_singleton]

/-- The certificate inequality `(★)` for `N = 3465`, margin `5/231`. -/
lemma cert3465_inequality :
    ∑ d ∈ pool3465 \ certT3465, (1 : ℚ) / d < ∏ d ∈ certT3465, (1 - (1 : ℚ) / d) := by
  rw [cert3465_sum, cert3465_prod]
  norm_num

/-- **Main theorem (N = 3465).** There is no covering system of `ℤ` whose moduli
    are pairwise distinct, all odd, all `> 1`, and whose lcm divides `3465`. -/
theorem no_odd_covering_lcm_dvd_3465 :
    ¬ ∃ (ι : Type) (inst : Fintype ι) (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧
      ((@Finset.univ ι inst).lcm n) ∣ 3465 ∧
      (∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (n i : ℤ)]) := by
  rintro ⟨ι, instF, n, a, hgt, _hodd, hinj, hlcm, hcover⟩
  classical
  letI := instF
  have hdiv : ∀ i, n i ∣ 3465 :=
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
  have hcover' : ∀ x < 3465, ∃ d ∈ Finset.univ.image n, x % d = r d % d := by
    intro x _
    obtain ⟨i, hi⟩ := hcover (x : ℤ)
    exact ⟨n i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hr i x hi⟩
  exact capacity_exclusion (by norm_num : 0 < 3465) certT3465_subset_pool3465
    (by
      intro d hd
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hd
      rw [← hi]
      exact mem_pool3465 (hdiv i) (hgt i))
    (fun d hd => pool3465_dvd hd) certT3465_pairwise r hcover' cert3465_inequality

end CoverBatch
