import Kummer.BernoulliInt

/-!
# The Kummer right-hand side as one decidable check

`KummerRHS p` is the right-hand side of the platform target
`RegularPrimes.isRegularPrime_iff_Bernoulli`, restated verbatim (the target
itself lives in the FormalConjectures statement repository and is not in
Mathlib).  The single general theorem `kummerRHS_iff_check` identifies it
with the boolean computation `kummerCheck p`, whose only ingredients are
kernel-reducible `ℤ`/`ℕ` operations (via `bernNumInt`).  Hence the RHS for
*any* concrete prime is settled by this one theorem plus `decide` — replacing
the first batch's per-prime hand-written proofs.
-/

namespace Kummer

/-- The right-hand side of Kummer's criterion, verbatim. -/
def KummerRHS (p : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num

/-- Executable form of `KummerRHS p`: even `k` with `2 ≤ k ≤ p - 3` are
    `List.range' 2 (p - 4)` filtered by parity. -/
def kummerCheck (p : ℕ) : Bool :=
  ((List.range' 2 (p - 4)).filter (fun k => k % 2 == 0)).all
    (fun k => decide (¬ (p : ℤ) ∣ bernNumInt k))

/-- **The general finite-check theorem.**  For every `p` (prime or not), the
    Kummer right-hand side is equivalent to the boolean check. -/
theorem kummerRHS_iff_check (p : ℕ) : KummerRHS p ↔ kummerCheck p = true := by
  unfold KummerRHS kummerCheck
  constructor
  · intro h
    rw [List.all_eq_true]
    intro k hk
    rw [List.mem_filter, List.mem_range'] at hk
    obtain ⟨⟨i, hi, hik⟩, hk3⟩ := hk
    have hkIcc : k ∈ Finset.Icc 2 (p - 3) := by
      rw [Finset.mem_Icc]
      constructor <;> omega
    have hkE : Even k := by
      have hke : k % 2 = 0 := of_decide_eq_true (by simpa using hk3)
      exact Nat.even_iff.mpr hke
    have hnd := h k hkIcc hkE
    rw [bernoulli'_num_eq_int] at hnd
    exact decide_eq_true_eq.mpr hnd
  · intro h
    rw [List.all_eq_true] at h
    intro k hkIcc hkE
    rw [Finset.mem_Icc] at hkIcc
    have hkf : k ∈ (List.range' 2 (p - 4)).filter (fun k => k % 2 == 0) := by
      rw [List.mem_filter, List.mem_range']
      refine ⟨⟨k - 2, by omega, by omega⟩, ?_⟩
      have hke : k % 2 = 0 := Nat.even_iff.mp hkE
      simp [hke]
    have hk := h k hkf
    have hnd : ¬ (p : ℤ) ∣ bernNumInt k := of_decide_eq_true (by simpa using hk)
    rwa [bernoulli'_num_eq_int]

/-- Refutation principle: a single even witness `k ∈ [2, p - 3]` with
    `p ∣ (bernoulli' k).num` refutes the RHS.  The divisibility side goal is
    again a kernel computation. -/
theorem not_kummerRHS_of_dvd {p k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ p - 3)
    (hkE : Even k) (hdvd : (p : ℤ) ∣ bernNumInt k) : ¬ KummerRHS p := by
  intro h
  exact h k (by rw [Finset.mem_Icc]; exact ⟨hk1, hk2⟩) hkE
    (by simpa [bernoulli'_num_eq_int] using hdvd)

/-! ## Instances by the one general theorem + `decide`

Regression: the nine primes of the first batch, previously proved by
hand-written per-prime arguments in `KummerSmall.lean`.  The kernel
reductions behind `decide` nest deeply (the DP lists are built by recursion),
so the elaborator recursion depth is raised for this section. -/

set_option maxRecDepth 100000

theorem kummer_rhs_5 : KummerRHS 5 := (kummerRHS_iff_check 5).mpr (by decide)
theorem kummer_rhs_7 : KummerRHS 7 := (kummerRHS_iff_check 7).mpr (by decide)
theorem kummer_rhs_11 : KummerRHS 11 := (kummerRHS_iff_check 11).mpr (by decide)
theorem kummer_rhs_13 : KummerRHS 13 := (kummerRHS_iff_check 13).mpr (by decide)
theorem kummer_rhs_17 : KummerRHS 17 := (kummerRHS_iff_check 17).mpr (by decide)
theorem kummer_rhs_19 : KummerRHS 19 := (kummerRHS_iff_check 19).mpr (by decide)
theorem kummer_rhs_23 : KummerRHS 23 := (kummerRHS_iff_check 23).mpr (by decide)
theorem kummer_rhs_29 : KummerRHS 29 := (kummerRHS_iff_check 29).mpr (by decide)
theorem kummer_rhs_31 : KummerRHS 31 := (kummerRHS_iff_check 31).mpr (by decide)

/-- Boundary cases: for `p = 2, 3` the range `Icc 2 (p - 3)` is empty
    (truncated subtraction), so the RHS is vacuously true. -/
theorem kummer_rhs_2 : KummerRHS 2 := (kummerRHS_iff_check 2).mpr (by decide)
theorem kummer_rhs_3 : KummerRHS 3 := (kummerRHS_iff_check 3).mpr (by decide)

/-- New instances beyond the first batch's hand-checked range. -/
theorem kummer_rhs_41 : KummerRHS 41 := (kummerRHS_iff_check 41).mpr (by decide)
theorem kummer_rhs_43 : KummerRHS 43 := (kummerRHS_iff_check 43).mpr (by decide)
theorem kummer_rhs_47 : KummerRHS 47 := (kummerRHS_iff_check 47).mpr (by decide)

/-- Refutations: `37 ∣ (bernoulli' 32).num` (witness `k = 32`), recovering the
    arithmetic half of the first batch's `¬ IsRegularPrime 37` attempt. -/
theorem not_kummer_rhs_37 : ¬ KummerRHS 37 :=
  not_kummerRHS_of_dvd (p := 37) (k := 32) (by norm_num) (by norm_num)
    (by norm_num) (by decide)

/-- `59 ∣ (bernoulli' 44).num`: 59 is the next irregular prime after 37. -/
theorem not_kummer_rhs_59 : ¬ KummerRHS 59 :=
  not_kummerRHS_of_dvd (p := 59) (k := 44) (by norm_num) (by norm_num)
    (by norm_num) (by decide)

end Kummer
