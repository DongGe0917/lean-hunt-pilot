#!/usr/bin/env python3
"""Verify L1 CRT capacity certificates for the 22 batch candidates in exact
rational arithmetic (source: ../results/crt_batch_le10000.jsonl), then emit
one Lean file per N into LeanBatch/ (Cert<N>.lean data + theorem).

Checks per N: pool = {d : d | N, d > 1}; T subset of pool; T pairwise coprime;
margin = prod_{d in T} (1 - 1/d) - sum_{d in pool\\T} 1/d > 0 and equals the
margin recorded in the jsonl.
"""
import json
from fractions import Fraction
from math import gcd

TARGETS = [1575, 2205, 2835, 3465, 4095, 4725, 5355, 5775, 5985, 6435, 6615,
           6825, 7245, 7425, 7875, 8085, 8415, 8505, 8925, 9135, 9555, 9765]

recs = {}
with open('../results/crt_batch_le10000.jsonl') as f:
    for line in f:
        d = json.loads(line)
        if d.get('N') in TARGETS:
            recs[d['N']] = d

IMPORTS = """import Mathlib.Data.Finset.Card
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
"""

def fmt_set(xs):
    return "{" + ", ".join(str(x) for x in xs) + "}"

def fmt_frac(q: Fraction):
    return f"{q.numerator} / {q.denominator}"

out_rows = []
for N in TARGETS:
    rec = recs[N]
    assert rec['verdict'] == 'EXCLUDED_BY_CRT', N
    T = rec['best_T']
    pool = [d for d in range(2, N + 1) if N % d == 0]
    assert set(T) <= set(pool), (N, T)
    for i, a in enumerate(T):
        for b in T[i+1:]:
            assert gcd(a, b) == 1, (N, a, b)
    s = sum((Fraction(1, d) for d in pool if d not in T), Fraction(0))
    p = Fraction(1)
    for d in T:
        p *= 1 - Fraction(1, d)
    margin = p - s
    assert margin > 0, N
    assert margin == Fraction(rec['best_margin']), (N, margin, rec['best_margin'])
    sdiff = [d for d in pool if d not in T]
    print(f"N={N} |pool|={len(pool)} T={T} sum={s} prod={p} margin={margin} OK")

    body = f"""{IMPORTS}
open Finset

namespace CoverBatch

/-! # L1 certificate data + L3 assembly for N = {N} (batch line, cf. lean945). -/

/-- The modulus pool for `N = {N}`: all divisors of {N} exceeding 1. -/
def pool{N} : Finset ℕ := {fmt_set(pool)}

/-- The CRT certificate family `T = {fmt_set(T)}` for `N = {N}`. -/
def certT{N} : Finset ℕ := {fmt_set(T)}

/-- Every element of the pool divides {N} and is at least 2. -/
lemma pool{N}_dvd {{d : ℕ}} (h : d ∈ pool{N}) : d ∣ {N} ∧ 2 ≤ d := by
  fin_cases h <;> exact ⟨by norm_num, by norm_num⟩

set_option maxRecDepth 1048576 in
lemma mem_pool{N} {{d : ℕ}} (hdvd : d ∣ {N}) (hd : 2 ≤ d) : d ∈ pool{N} := by
  have key : ∀ m ∈ Finset.range {N + 1}, m ∣ {N} → 2 ≤ m → m ∈ pool{N} := by decide
  exact key d (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (by norm_num) hdvd))) hdvd hd

/-- The certificate family is contained in the pool. -/
lemma certT{N}_subset_pool{N} : certT{N} ⊆ pool{N} := by
  intro x hx
  fin_cases hx <;> simp [pool{N}]

/-- The elements of `T = {fmt_set(T)}` are pairwise coprime. -/
lemma certT{N}_pairwise : (certT{N} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  rw [Finset.mem_coe] at hx hy
  fin_cases hx <;> fin_cases hy <;> simp_all <;> norm_num [Nat.Coprime]

/-- The pool minus the certificate family, explicitly. -/
lemma pool{N}_sdiff_certT{N} :
    pool{N} \\ certT{N} = {fmt_set(sdiff)} := by
  decide

/-- Certificate arithmetic, left side. -/
lemma cert{N}_sum : ∑ d ∈ pool{N} \\ certT{N}, (1 : ℚ) / d = {fmt_frac(s)} := by
  rw [pool{N}_sdiff_certT{N}]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

/-- Certificate arithmetic, right side. -/
lemma cert{N}_prod : ∏ d ∈ certT{N}, (1 - (1 : ℚ) / d) = {fmt_frac(p)} := by
  norm_num [certT{N}, Finset.prod_insert, Finset.prod_singleton]

/-- The certificate inequality `(★)` for `N = {N}`, margin `{margin}`. -/
lemma cert{N}_inequality :
    ∑ d ∈ pool{N} \\ certT{N}, (1 : ℚ) / d < ∏ d ∈ certT{N}, (1 - (1 : ℚ) / d) := by
  rw [cert{N}_sum, cert{N}_prod]
  norm_num

/-- **Main theorem (N = {N}).** There is no covering system of `ℤ` whose moduli
    are pairwise distinct, all odd, all `> 1`, and whose lcm divides `{N}`. -/
theorem no_odd_covering_lcm_dvd_{N} :
    ¬ ∃ (ι : Type) (inst : Fintype ι) (n : ι → ℕ) (a : ι → ℤ),
      (∀ i, 1 < n i) ∧ (∀ i, Odd (n i)) ∧ Function.Injective n ∧
      ((@Finset.univ ι inst).lcm n) ∣ {N} ∧
      (∀ z : ℤ, ∃ i, z ≡ a i [ZMOD (n i : ℤ)]) := by
  rintro ⟨ι, instF, n, a, hgt, _hodd, hinj, hlcm, hcover⟩
  classical
  letI := instF
  have hdiv : ∀ i, n i ∣ {N} :=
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
  have hcover' : ∀ x < {N}, ∃ d ∈ Finset.univ.image n, x % d = r d % d := by
    intro x _
    obtain ⟨i, hi⟩ := hcover (x : ℤ)
    exact ⟨n i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hr i x hi⟩
  exact capacity_exclusion (by norm_num : 0 < {N}) certT{N}_subset_pool{N}
    (by
      intro d hd
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hd
      rw [← hi]
      exact mem_pool{N} (hdiv i) (hgt i))
    (fun d hd => pool{N}_dvd hd) certT{N}_pairwise r hcover' cert{N}_inequality

end CoverBatch
"""
    with open(f'LeanBatch/Cert{N}.lean', 'w') as f:
        f.write(body)
    out_rows.append((N, T, str(margin)))

print("generated", len(out_rows), "files")
