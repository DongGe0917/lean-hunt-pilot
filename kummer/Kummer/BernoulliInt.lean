import Mathlib.NumberTheory.Bernoulli
import Kummer.Pascal

/-!
# Integer-pair Bernoulli DP (kernel-computable)

The kernel cannot reduce `Rat.add` / `Rat.mul` at all (verified empirically:
even `(1/2 : ℚ) + (1/3 : ℚ) = 5/6` fails by `decide`), so the rational DP of
`Kummer.BernoulliDP` — proved correct there — can never be *evaluated* by
`decide`.  This module re-implements the same recurrence over unnormalized
integer pairs `(n, d)` representing `n / d`, using only `ℤ`/`ℕ` operations
(which the kernel does reduce, `Nat.gcd` and `Int.ediv` included), with one
gcd normalization per Bernoulli number to keep the integers small.

Correctness is proved against `bernoulli'`; the numerator is extracted with
`Rat.num_mkRat`, so no coprimality side conditions are needed.
-/

namespace Kummer

/-- The rational value of an unnormalized pair. -/
def pval (a : ℤ × ℕ) : ℚ := (a.1 : ℚ) / (a.2 : ℚ)

/-- Subtraction of unnormalized pairs. -/
def psub (a b : ℤ × ℕ) : ℤ × ℕ :=
  (a.1 * (b.2 : ℤ) - b.1 * (a.2 : ℤ), a.2 * b.2)

/-- The `j`-th summand pair of the Bernoulli recurrence at level `m`:
    `C(m, j) / (m - j + 1) * b`. -/
def pterm (m j : ℕ) (b : ℤ × ℕ) : ℤ × ℕ :=
  ((chooseFast m j : ℤ) * b.1, (m - j + 1) * b.2)

/-- gcd normalization of a pair (value-preserving, proved below). -/
def pnorm (a : ℤ × ℕ) : ℤ × ℕ :=
  (a.1 / (a.2.gcd a.1.natAbs : ℤ), a.2 / a.2.gcd a.1.natAbs)

theorem pval_psub {a b : ℤ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) :
    pval (psub a b) = pval a - pval b := by
  have ha' : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.2 : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold pval psub
  simp only [Prod.fst, Prod.snd]
  push_cast
  field_simp

theorem pval_pterm {m j : ℕ} {b : ℤ × ℕ} (hb : 0 < b.2) :
    pval (pterm m j b)
      = ((chooseFast m j : ℚ) / ((m - j + 1 : ℕ) : ℚ)) * pval b := by
  have hb' : (b.2 : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hm' : ((m - j + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : 0 < m - j + 1).ne'
  unfold pval pterm
  simp only [Prod.fst, Prod.snd]
  push_cast
  field_simp

/-- `1 - ∑_{j} C(m, j)/(m - j + 1) * B_j` over pairs, recursing on the list of
    previously computed pairs; `j` is the running index. -/
def nextBernPairAux : ℕ → List (ℤ × ℕ) → ℕ → ℤ × ℕ
  | _, [], _ => (1, 1)
  | m, b :: bs, j => psub (nextBernPairAux m bs (j + 1)) (pterm m j b)

theorem nextBernPairAux_den_pos (m : ℕ) :
    ∀ (L : List (ℤ × ℕ)) (j : ℕ),
      (∀ k, k < L.length → 0 < (idx L k).2) →
      0 < (nextBernPairAux m L j).2 := by
  intro L
  induction L with
  | nil => intro j _; exact Nat.one_pos
  | cons b bs ih =>
    intro j h
    have hb : 0 < b.2 := by
      have h0 := h 0 (by simp)
      simpa using h0
    have hbs : ∀ k, k < bs.length → 0 < (idx bs k).2 := by
      intro k hk
      have h2 := h (k + 1) (by simp only [List.length_cons]; omega)
      rwa [idx_cons_succ] at h2
    show 0 < (psub (nextBernPairAux m bs (j + 1)) (pterm m j b)).2
    unfold psub pterm
    simp only [Prod.snd]
    exact Nat.mul_pos (ih (j + 1) hbs) (Nat.mul_pos (by omega) hb)

theorem nextBernPairAux_pval (m : ℕ) :
    ∀ (L : List (ℤ × ℕ)) (j : ℕ),
      (∀ k, k < L.length → pval (idx L k) = bernoulli' (j + k)) →
      (∀ k, k < L.length → 0 < (idx L k).2) →
      pval (nextBernPairAux m L j)
        = 1 - ∑ k ∈ Finset.range L.length,
            ((chooseFast m (j + k) : ℚ) / ((m - (j + k) + 1 : ℕ) : ℚ))
              * bernoulli' (j + k) := by
  intro L
  induction L with
  | nil => intro j _ _; simp [nextBernPairAux, pval]
  | cons b bs ih =>
    intro j h hden
    have hb : b = idx (b :: bs) 0 := rfl
    have hbv : pval b = bernoulli' j := by
      have h0 := h 0 (by simp)
      simpa using h0
    have hbden : 0 < b.2 := by
      have h0 := hden 0 (by simp)
      simpa using h0
    have hbs : ∀ k, k < bs.length → pval (idx bs k) = bernoulli' (j + 1 + k) := by
      intro k hk
      have h2 := h (k + 1) (by simp only [List.length_cons]; omega)
      rwa [idx_cons_succ, show j + (k + 1) = j + 1 + k from by omega] at h2
    have hbsden : ∀ k, k < bs.length → 0 < (idx bs k).2 := by
      intro k hk
      have h2 := hden (k + 1) (by simp only [List.length_cons]; omega)
      rwa [idx_cons_succ] at h2
    have hpden : 0 < (pterm m j b).2 := by
      unfold pterm
      exact Nat.mul_pos (by omega) hbden
    show pval (psub (nextBernPairAux m bs (j + 1)) (pterm m j b)) = _
    rw [pval_psub (nextBernPairAux_den_pos m bs (j + 1) hbsden) hpden,
      pval_pterm hbden, hbv, ih (j + 1) hbs hbsden]
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    have hterm : ((chooseFast m (j + 0) : ℚ) / ((m - (j + 0) + 1 : ℕ) : ℚ))
          * bernoulli' (j + 0)
        = ((chooseFast m j : ℚ) / ((m - j + 1 : ℕ) : ℚ)) * bernoulli' j := by
      simp
    rw [hterm, sub_sub]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show j + (k + 1) = j + 1 + k from by omega]

/-- The list of normalized Bernoulli pairs: `bernPairList n` has length `n + 1`
    and entry `k` represents `bernoulli' k`. -/
def bernPairList : ℕ → List (ℤ × ℕ)
  | 0 => [(1, 1)]
  | n + 1 =>
    let L := bernPairList n
    L ++ [pnorm (nextBernPairAux (n + 1) L 0)]

theorem bernPairList_length : ∀ n, (bernPairList n).length = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (bernPairList n ++ [pnorm (nextBernPairAux (n + 1) (bernPairList n) 0)]).length = n + 2
    rw [List.length_append, ih]
    rfl

theorem pnorm_den_pos {a : ℤ × ℕ} (ha : 0 < a.2) : 0 < (pnorm a).2 := by
  unfold pnorm
  simp only [Prod.snd]
  apply Nat.div_pos _ _
  · exact Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)
  · exact Nat.gcd_pos_of_pos_left _ ha

theorem pval_pnorm {a : ℤ × ℕ} (ha : 0 < a.2) : pval (pnorm a) = pval a := by
  have ha' : a.2 ≠ 0 := by omega
  have hnum : (pnorm a).1 = (mkRat a.1 a.2).num := by
    unfold pnorm
    simp only [Prod.fst]
    rw [Rat.num_mkRat, if_neg ha']
  have hden : (pnorm a).2 = (mkRat a.1 a.2).den := by
    unfold pnorm
    simp only [Prod.snd]
    rw [Rat.den_mkRat, if_neg ha']
  unfold pval
  rw [hnum, hden, Rat.num_div_den, Rat.mkRat_eq_divInt, Rat.divInt_eq_div,
    Int.cast_natCast]

theorem bernPairList_den_pos : ∀ (n k : ℕ), k ≤ n → 0 < (idx (bernPairList n) k).2 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    interval_cases k
    exact Nat.one_pos
  | succ n ih =>
    intro k hk
    by_cases hkn : k ≤ n
    · show 0 < (idx (bernPairList n ++ [pnorm (nextBernPairAux (n + 1) (bernPairList n) 0)]) k).2
      rw [idx_append, if_pos (by rw [bernPairList_length]; omega)]
      exact ih k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      show 0 < (idx (bernPairList n ++ [pnorm (nextBernPairAux (n + 1) (bernPairList n) 0)]) (n + 1)).2
      rw [idx_append, if_neg (by rw [bernPairList_length]; omega), bernPairList_length,
        Nat.sub_self]
      show 0 < (pnorm (nextBernPairAux (n + 1) (bernPairList n) 0)).2
      apply pnorm_den_pos
      apply nextBernPairAux_den_pos
      intro t ht
      rw [bernPairList_length] at ht
      exact ih t (by omega)

theorem bernPairList_idx_of_le :
    ∀ (n k : ℕ), k ≤ n → pval (idx (bernPairList n) k) = bernoulli' k := by
  intro n
  induction n with
  | zero =>
    intro k hk
    interval_cases k
    show pval (1, 1) = bernoulli' 0
    rw [bernoulli'_zero]
    norm_num [pval]
  | succ n ih =>
    intro k hk
    by_cases hkn : k ≤ n
    · show pval (idx (bernPairList n ++ [pnorm (nextBernPairAux (n + 1) (bernPairList n) 0)]) k)
        = bernoulli' k
      rw [idx_append, if_pos (by rw [bernPairList_length]; omega)]
      exact ih k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      show pval (idx (bernPairList n ++ [pnorm (nextBernPairAux (n + 1) (bernPairList n) 0)]) (n + 1))
        = bernoulli' (n + 1)
      rw [idx_append, if_neg (by rw [bernPairList_length]; omega), bernPairList_length,
        Nat.sub_self]
      show pval (pnorm (nextBernPairAux (n + 1) (bernPairList n) 0)) = bernoulli' (n + 1)
      have hden : 0 < (nextBernPairAux (n + 1) (bernPairList n) 0).2 := by
        apply nextBernPairAux_den_pos
        intro t ht
        rw [bernPairList_length] at ht
        exact bernPairList_den_pos n t (by omega)
      rw [pval_pnorm hden]
      have hL : ∀ t, t < (bernPairList n).length → pval (idx (bernPairList n) t)
          = bernoulli' (0 + t) := by
        intro t ht
        rw [bernPairList_length] at ht
        simpa using ih t (by omega)
      have hLden : ∀ t, t < (bernPairList n).length → 0 < (idx (bernPairList n) t).2 := by
        intro t ht
        rw [bernPairList_length] at ht
        exact bernPairList_den_pos n t (by omega)
      rw [nextBernPairAux_pval (n + 1) (bernPairList n) 0 hL hLden, bernoulli'_def,
        bernPairList_length]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [zero_add]
      rw [chooseFast_eq]
      have hcast : (((n + 1 - k + 1 : ℕ)) : ℚ) = ((n + 1 : ℕ) : ℚ) - ((k : ℕ) : ℚ) + 1 := by
        have e : n + 1 - k + 1 = n + 2 - k := by omega
        rw [e, Nat.cast_sub (show k ≤ n + 2 by omega)]
        push_cast
        ring
      rw [hcast]

/-- The normalized pair representing `bernoulli' n`. -/
def bernPair (n : ℕ) : ℤ × ℕ := idx (bernPairList n) n

/-- The kernel-computable Bernoulli numerator: `(bernoulli' n).num`, extracted
    from the normalized pair via `Rat.num_mkRat`. -/
def bernNumInt (n : ℕ) : ℤ :=
  (bernPair n).1 / ((bernPair n).2.gcd (bernPair n).1.natAbs : ℤ)

theorem bernoulli'_num_eq_int : ∀ n, (bernoulli' n).num = bernNumInt n := by
  intro n
  have hval : pval (bernPair n) = bernoulli' n := bernPairList_idx_of_le n n le_rfl
  have hden : (bernPair n).2 ≠ 0 := by
    have h : 0 < (bernPair n).2 := bernPairList_den_pos n n le_rfl
    omega
  have hmk : pval (bernPair n) = mkRat (bernPair n).1 (bernPair n).2 := by
    unfold pval
    rw [Rat.mkRat_eq_divInt, Rat.divInt_eq_div, Int.cast_natCast]
  rw [← hval, hmk, Rat.num_mkRat, if_neg hden]
  rfl

end Kummer
