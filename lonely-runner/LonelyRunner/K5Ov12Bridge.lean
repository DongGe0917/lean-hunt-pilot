/-
# Lonely Runner — k=5 B2/B4（W=12）有限核查：桥（里程碑 51）

对应进展-51.md §3：`K5Ov12Def.lean` 的新 Bool 谓词与 Finset
命题之间的桥，及载体条件的集合刻画：

- `carrier_iff_badF6_empty`：乘积载体条件
  `g·e6Of W v = -2W` ⟺ 坏集为空（一般 W；正向是 M43 的
  `badF6_eq_empty_of_carrier`，反向经基数方程
  `six_mul_badF6_card`）；
- `noTriB12_eq_true_iff`：Bool 无三重 ⟺ `tripSum6 12 = 0`
  （经 M50 的逐点桥 `three_le_cntB12_iff`）；
- `carrB12_eq_true_iff`：Bool 载体 ⟺ `BadF6 12 v = ∅`
  （经 M50 的 `badRep12_eq_true_iff`）。
-/

import LonelyRunner.K5Ov12Def
import LonelyRunner.K5Tri12Bridge
import LonelyRunner.K5Ov

namespace LonelyRunner

open Finset

/-! ## 载体 ⟺ 坏集为空（一般 W） -/

/-- **载体 ⟺ 坏集为空**：`g·e6Of W v = -2W ⟺ BadF6 W v = ∅`
（`0 < W`）。正向为 M43 的 `badF6_eq_empty_of_carrier`；
反向：坏集为空 ⟹ 基数 0 ⟹ 基数方程
`six_mul_badF6_card` 给出乘积条件。 -/
theorem carrier_iff_badF6_empty {W v : ℕ} (hW : 0 < W) :
    (v.gcd W : ℤ) * e6Of W v = -2 * (W : ℤ) ↔ BadF6 W v = ∅ := by
  constructor
  · exact badF6_eq_empty_of_carrier hW
  · intro h
    have h6 := six_mul_badF6_card (W := W) (v := v) hW
    rw [h, Finset.card_empty] at h6
    simp only [Nat.mul_zero, Nat.cast_zero] at h6
    omega

/-! ## 无三重 Bool 桥 -/

/-- Bool 无三重 ⟺ `tripSum6 12 a b c d = 0`：逐点覆盖次数
`≤ 2` ⟺ 四个三重交皆空（经 `three_le_cntB12_iff`：
次数 `≥ 3` ⟺ 指标落入某个三重交）。 -/
theorem noTriB12_eq_true_iff {a b c d : ℕ} :
    noTriB12 a b c d = true ↔ tripSum6 12 a b c d = 0 := by
  unfold noTriB12
  constructor
  · intro h
    have hall : ∀ m < 12, cntB12 a b c d m ≤ 2 := by
      intro m hm
      have h' : (List.range 12).all
          (fun m => decide (cntB12 a b c d m ≤ 2)) = true := h
      exact of_decide_eq_true (List.all_eq_true.mp h' m (List.mem_range.mpr hm))
    have z1 : (BadF6 12 a ∩ BadF6 12 b ∩ BadF6 12 c).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm12 : m < 12 :=
        (mem_badF6.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1
      have h3 : 3 ≤ cntB12 a b c d m :=
        (three_le_cntB12_iff hm12).mpr (Or.inl hm)
      have hle := hall m hm12
      omega
    have z2 : (BadF6 12 a ∩ BadF6 12 b ∩ BadF6 12 d).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm12 : m < 12 :=
        (mem_badF6.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1
      have h3 : 3 ≤ cntB12 a b c d m :=
        (three_le_cntB12_iff hm12).mpr (Or.inr (Or.inl hm))
      have hle := hall m hm12
      omega
    have z3 : (BadF6 12 a ∩ BadF6 12 c ∩ BadF6 12 d).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm12 : m < 12 :=
        (mem_badF6.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1
      have h3 : 3 ≤ cntB12 a b c d m :=
        (three_le_cntB12_iff hm12).mpr (Or.inr (Or.inr (Or.inl hm)))
      have hle := hall m hm12
      omega
    have z4 : (BadF6 12 b ∩ BadF6 12 c ∩ BadF6 12 d).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm12 : m < 12 :=
        (mem_badF6.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1
      have h3 : 3 ≤ cntB12 a b c d m :=
        (three_le_cntB12_iff hm12).mpr (Or.inr (Or.inr (Or.inr hm)))
      have hle := hall m hm12
      omega
    unfold tripSum6
    rw [z1, z2, z3, z4]
  · intro h
    have hall : ∀ m < 12, cntB12 a b c d m ≤ 2 := by
      intro m hm
      by_contra hgt
      have h3 : 3 ≤ cntB12 a b c d m := by omega
      have htri := (three_le_cntB12_iff hm).mp h3
      unfold tripSum6 at h
      rcases htri with h1 | h1 | h1 | h1 <;>
        · have hpos := Finset.card_pos.mpr ⟨m, h1⟩; omega
    rw [List.all_eq_true]
    intro m hm
    rw [List.mem_range] at hm
    rw [decide_eq_true_eq]
    exact hall m hm

/-! ## 载体 Bool 桥 -/

/-- Bool 载体 ⟺ `BadF6 12 v = ∅`：`badRep12` 处处为假
⟺ 无指标落入坏集（经 `badRep12_eq_true_iff`）。 -/
theorem carrB12_eq_true_iff {v : ℕ} :
    carrB12 v = true ↔ BadF6 12 v = ∅ := by
  unfold carrB12
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hmem
    have hm12 : m < 12 := (mem_badF6.mp hmem).1
    have h' := List.all_eq_true.mp h m (List.mem_range.mpr hm12)
    have htrue : badRep12 v m = true := (badRep12_eq_true_iff hm12).mpr hmem
    simp [htrue] at h'
  · intro h
    rw [List.all_eq_true]
    intro m hm
    rw [List.mem_range] at hm
    cases hb : badRep12 v m with
    | false => rfl
    | true =>
      exfalso
      have hmem : m ∈ BadF6 12 v := (badRep12_eq_true_iff hm).mp hb
      rw [h] at hmem
      simp at hmem

end LonelyRunner
