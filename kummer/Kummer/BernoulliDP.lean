import Kummer.Pascal
import Mathlib.NumberTheory.Bernoulli

/-!
# A verified dynamic program for Bernoulli numbers

Mathlib's `bernoulli'` is defined by well-founded recursion, so the kernel
cannot evaluate `(bernoulli' 32).num` directly (batch 1 of the practice line
burned 6 minutes of CPU on `#eval` without a result, and fell back to a chain
of hand-proved value lemmas).  This file replaces the hand-written chain by
one machine-checked dynamic program:

* `bernList n` is the list `[B₀', …, Bₙ']` built by the defining recurrence
  of `bernoulli'`, with binomial coefficients supplied by `chooseFast`
  (Pascal rows, polynomial time — see `Kummer/Pascal.lean`);
* `bernList_idx_of_le` proves, by a single induction, that every entry of
  `bernList n` is the corresponding `bernoulli' k`;
* hence `bernRat n = bernoulli' n` and `(bernoulli' n).num = bernNum n`,
  where `bernNum` is kernel-computable.

After this file, evaluating a Bernoulli numerator at any concrete index is
a single `decide`, not a hand-written lemma chain.
-/

/-- Auxiliary recursion for `nextBern`: sums
    `(chooseFast m j / (m - j + 1)) * bⱼ` over the list `L = [b₀, …, b_{t-1}]`,
    starting at index `j`.  Pattern matching on the list keeps evaluation
    structural (and avoids any indexing in the sum itself). -/
def nextBernAux (m : ℕ) : List ℚ → ℕ → ℚ
  | [], _ => 0
  | b :: bs, j => ((chooseFast m j : ℚ) / ((m - j + 1 : ℕ) : ℚ)) * b
      + nextBernAux m bs (j + 1)

/-- The next Bernoulli number after the list `L = [B₀', …, B_{m-1}']`,
    computed by the defining recurrence of `bernoulli'`. -/
def nextBern (m : ℕ) (L : List ℚ) : ℚ := 1 - nextBernAux m L 0

/-- `bernList n = [B₀', B₁', …, Bₙ']`, built one entry at a time. -/
def bernList : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => let L := bernList n; L ++ [nextBern (n + 1) L]

theorem bernList_length (n : ℕ) : (bernList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (bernList n ++ [nextBern (n + 1) (bernList n)]).length = n + 1 + 1
    rw [List.length_append, ih]
    rfl

/-- The auxiliary sum, identified with the `Finset.range` sum appearing in
    `bernoulli'_def`, under the hypothesis that the list entries are the
    Bernoulli numbers starting at index `j`. -/
theorem nextBernAux_eq_sum (m : ℕ) :
    ∀ (L : List ℚ) (j : ℕ), (∀ k, k < L.length → idx L k = bernoulli' (j + k)) →
      nextBernAux m L j =
        ∑ k ∈ Finset.range L.length,
          ((m.choose (j + k) : ℚ) / ((m - (j + k) + 1 : ℕ) : ℚ)) * bernoulli' (j + k) := by
  intro L
  induction L with
  | nil =>
    intro j _
    show (0 : ℚ) = ∑ k ∈ Finset.range (0 : ℕ), _
    simp
  | cons b bs ih =>
    intro j h
    have hb : b = bernoulli' j := by
      have h0 := h 0 (by simp)
      simpa using h0
    have hbs : ∀ k, k < bs.length → idx bs k = bernoulli' (j + 1 + k) := by
      intro k hk
      have h2 := h (k + 1) (by simp only [List.length_cons]; omega)
      rwa [idx_cons_succ, show j + (k + 1) = j + 1 + k from by omega] at h2
    show ((chooseFast m j : ℚ) / ((m - j + 1 : ℕ) : ℚ)) * b + nextBernAux m bs (j + 1) = _
    rw [ih (j + 1) hbs, hb, chooseFast_eq]
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    conv_lhs => rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show j + (k + 1) = j + 1 + k from by omega]

/-- Every entry of `bernList n` at an in-range index is the corresponding
    Bernoulli number.  This single induction replaces the per-value lemma
    chains of the earlier hand-written approach. -/
theorem bernList_idx_of_le : ∀ (n k : ℕ), k ≤ n → idx (bernList n) k = bernoulli' k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    show (1 : ℚ) = bernoulli' 0
    exact bernoulli'_zero.symm
  | succ n ih =>
    intro k hk
    by_cases hkn : k ≤ n
    · show idx (bernList n ++ [nextBern (n + 1) (bernList n)]) k = bernoulli' k
      rw [idx_append, if_pos (by rw [bernList_length]; omega)]
      exact ih k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      show idx (bernList n ++ [nextBern (n + 1) (bernList n)]) (n + 1) = bernoulli' (n + 1)
      rw [idx_append, if_neg (by rw [bernList_length]; omega), bernList_length, Nat.sub_self]
      show nextBern (n + 1) (bernList n) = bernoulli' (n + 1)
      have hL : ∀ k, k < (bernList n).length → idx (bernList n) k = bernoulli' (0 + k) := by
        intro k hk
        rw [bernList_length] at hk
        simpa using ih k (by omega)
      show 1 - nextBernAux (n + 1) (bernList n) 0 = bernoulli' (n + 1)
      rw [nextBernAux_eq_sum (n + 1) (bernList n) 0 hL, bernoulli'_def, bernList_length]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [zero_add]
      have hcast : (((n + 1 - k + 1 : ℕ)) : ℚ) = ((n + 1 : ℕ) : ℚ) - ((k : ℕ) : ℚ) + 1 := by
        have e : n + 1 - k + 1 = n + 2 - k := by omega
        rw [e, Nat.cast_sub (show k ≤ n + 2 by omega)]
        push_cast
        ring
      rw [hcast]

/-- The computable `n`-th Bernoulli number: last entry of `bernList n`. -/
def bernRat (n : ℕ) : ℚ := idx (bernList n) n

/-- `bernRat` really computes `bernoulli'`. -/
theorem bernRat_eq (n : ℕ) : bernRat n = bernoulli' n :=
  bernList_idx_of_le n n le_rfl

/-- The computable numerator of the `n`-th Bernoulli number. -/
def bernNum (n : ℕ) : ℤ := (bernRat n).num

/-- `(bernoulli' n).num` equals the computable `bernNum n`, for every `n`.
    This is the bridge that turns Bernoulli-numerator checks into `decide`. -/
theorem bernoulli'_num_eq (n : ℕ) : (bernoulli' n).num = bernNum n := by
  rw [bernNum, bernRat_eq]
