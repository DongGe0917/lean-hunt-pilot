import Mathlib.Tactic

/-!
# Pascal rows and a polynomial-time binomial coefficient

`Nat.choose` is defined by the naive recursion
`choose (n+1) (k+1) = choose n k + choose n (k+1)`, whose kernel evaluation
tree is exponential (this is why batch 1 of the practice line had to prove
`Nat.choose` values through hand-written Pascal DP lemmas).  Here we compute
rows of Pascal's triangle as lists once and for all, prove the rows correct
against `Nat.choose` by a single induction, and read off a fast
`chooseFast`.  The only indexing device is the total function `idx` below,
whose equation lemmas are definitional, so no library indexing API is needed.
-/

/-- Total list indexing with default `0` / `default` outside the list.
    Defined by recursion so that its equation lemmas are `rfl`-lemmas. -/
def idx {α : Type*} [Inhabited α] : List α → ℕ → α
  | [], _ => default
  | a :: _, 0 => a
  | _ :: as, k + 1 => idx as k

@[simp] theorem idx_nil {α : Type*} [Inhabited α] (k : ℕ) :
    idx ([] : List α) k = default := rfl

@[simp] theorem idx_cons_zero {α : Type*} [Inhabited α] (a : α) (as : List α) :
    idx (a :: as) 0 = a := rfl

@[simp] theorem idx_cons_succ {α : Type*} [Inhabited α] (a : α) (as : List α) (k : ℕ) :
    idx (a :: as) (k + 1) = idx as k := rfl

/-- An index at or beyond the length reads the default value. -/
theorem idx_eq_default_of_length_le {α : Type*} [Inhabited α] (l : List α) (k : ℕ)
    (h : l.length ≤ k) : idx l k = default := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    cases k with
    | zero => simp at h
    | succ k => exact ih k (by simpa using h)

/-- Indexing into an append: left part if the index is in range, else the
    right part at the shifted index. -/
theorem idx_append {α : Type*} [Inhabited α] (l₁ l₂ : List α) (k : ℕ) :
    idx (l₁ ++ l₂) k = if k < l₁.length then idx l₁ k else idx l₂ (k - l₁.length) := by
  induction l₁ generalizing k with
  | nil => simp
  | cons a as ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.cons_append, idx_cons_succ, ih]
      simp only [List.length_cons]
      split_ifs with h1 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · congr 1; omega

/-- Row `n` of Pascal's triangle, as a list of length `n + 1`. -/
def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => (0 :: pascalRow n).zipWith (· + ·) (pascalRow n ++ [0])

theorem pascalRow_length (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((0 :: pascalRow n).zipWith (· + ·) (pascalRow n ++ [0])).length = n + 2
    rw [List.length_zipWith, List.length_cons, List.length_append, ih]
    simp

/-- Indexing a `zipWith (· + ·)` at an in-range index adds the entries. -/
theorem idx_zipWith_add (l₁ l₂ : List ℕ) (k : ℕ)
    (hlen : l₁.length = l₂.length) (hk : k < l₁.length) :
    idx (l₁.zipWith (· + ·) l₂) k = idx l₁ k + idx l₂ k := by
  induction l₁ generalizing l₂ k with
  | nil => simp at hk
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      cases k with
      | zero => rfl
      | succ k =>
        have hlen' : as.length = bs.length := by simpa using hlen
        have hk' : k < as.length := by simpa using hk
        show idx (List.zipWith (· + ·) as bs) k = idx as k + idx bs k
        exact ih bs k hlen' hk'

/-- Fast binomial coefficient: entry `k` of Pascal row `n` (zero if out of range). -/
def chooseFast (n k : ℕ) : ℕ := idx (pascalRow n) k

/-- The fast coefficient agrees with `Nat.choose` everywhere. -/
theorem chooseFast_eq (n k : ℕ) : chooseFast n k = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero =>
      show idx ((0 :: pascalRow n).zipWith (· + ·) (pascalRow n ++ [0])) 0 = (n + 1).choose 0
      rw [show (n + 1).choose 0 = 1 from Nat.choose_zero_right _]
      have hlen : (0 :: pascalRow n).length = (pascalRow n ++ [0]).length := by
        simp [pascalRow_length]
      have hk : 0 < (0 :: pascalRow n).length := by simp [pascalRow_length]
      rw [idx_zipWith_add _ _ 0 hlen hk, idx_cons_zero]
      have h0 : idx (pascalRow n ++ [0]) 0 = 1 := by
        rw [idx_append]
        split_ifs with hif
        · have ih0 : idx (pascalRow n) 0 = Nat.choose n 0 := ih 0
          rwa [Nat.choose_zero_right] at ih0
        · exfalso
          rw [pascalRow_length] at hif
          omega
      rw [h0, zero_add]
    | succ k =>
      by_cases hk : k ≤ n
      · -- in-range: Pascal's rule through the zipWith
        have hlen : (0 :: pascalRow n).length = (pascalRow n ++ [0]).length := by
          simp [pascalRow_length]
        have hklt : k + 1 < (0 :: pascalRow n).length := by simp [pascalRow_length]; omega
        show idx ((0 :: pascalRow n).zipWith (· + ·) (pascalRow n ++ [0])) (k + 1)
            = (n + 1).choose (k + 1)
        rw [idx_zipWith_add _ _ (k + 1) hlen hklt, idx_cons_succ, Nat.choose_succ_succ]
        by_cases hkn : k < n
        · have h1 : idx (pascalRow n ++ [0]) (k + 1) = idx (pascalRow n) (k + 1) := by
            rw [idx_append]
            split_ifs with hif
            · rfl
            · exfalso
              rw [pascalRow_length] at hif
              omega
          have ihk : idx (pascalRow n) k = Nat.choose n k := ih k
          have ihk1 : idx (pascalRow n) (k + 1) = Nat.choose n (k + 1) := ih (k + 1)
          rw [h1, ihk, ihk1]
        · -- k = n: the appended 0 closes the row
          have hkn' : k = n := by omega
          have h1 : idx (pascalRow n ++ [0]) (k + 1) = 0 := by
            rw [idx_append]
            split_ifs with hif
            · exfalso
              rw [pascalRow_length] at hif
              omega
            · rw [pascalRow_length, show k + 1 - (n + 1) = 0 by omega]
              rfl
          have ihk : idx (pascalRow n) k = Nat.choose n k := ih k
          rw [h1, ihk, add_zero, hkn', Nat.choose_self,
            Nat.choose_eq_zero_of_lt (show n < n + 1 by omega), add_zero]
      · -- out of range: both sides vanish
        show idx ((0 :: pascalRow n).zipWith (· + ·) (pascalRow n ++ [0])) (k + 1)
            = (n + 1).choose (k + 1)
        have h1 : idx ((0 :: pascalRow n).zipWith (· + ·) (pascalRow n ++ [0])) (k + 1) = 0 := by
          apply idx_eq_default_of_length_le
          rw [List.length_zipWith]
          simp [pascalRow_length]
          omega
        have h2 : (n + 1).choose (k + 1) = 0 := by
          apply Nat.choose_eq_zero_of_lt
          omega
        rw [h1, h2]
