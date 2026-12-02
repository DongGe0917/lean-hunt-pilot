/-
# Lonely Runner — k=4 支 (ii)（(★)）的纤维层再刻画（里程碑 24）

支 (ii) 的二阶间隙 (★)（进展-11/12/13，卡点 K4-1d-L″）：
`K4FailEq ∧ W 偶 ∧ 5∣W ⟹ 20 ∣ (W + Σ gᵢe5Ofᵢ)`，等价于
`R := Ω₀₁ + Ω₀₂ + Ω₁₂ − Ω₀₁₂ ≡ 0 (mod 4)`。本文件用里程碑 20 的
纤维 machinery（`fiber5`，步长 `W/5`）重新刻画 (★) 的 mod 4 分量：

- **纤维容斥**（`fibS_eq_of_cover`）：覆盖时每条纤维内
  `S(a) := Ω₀₁(a) + Ω₀₂(a) + Ω₁₂(a) − Ω₀₁₂(a) = Σᵢ nᵢ(a) − 5`，
  `nᵢ(a) = |Badᵢ ∩ fiber5 W a|`；求和得 `R = Σ_a S(a)`
  （`sum_fibS_eq`）。
- **ρ 配对**（`fibS_symm`、`R5_eq_two_mul_half`）：反射
  `m ↦ W−1−m` 把纤维 `a` 映到纤维 `W/5−1−a` 且保持每个坏集，
  故 `S(a) = S(W/5−1−a)`，`R = 2·Σ_{a<W/10} S(a)`；于是
  (★) ⟺ **纤维半和为偶数**（`twenty_dvd_iff_fibHalf_even`）。
  注：该半和的奇偶经纤维容斥恒等于 `(Σ|Badᵢ| − W)/2` 的奇偶——
  ρ 在偶 W 无不动点，纤维二分与点半线二分同样坍缩为同义反复，
  (★) 的真实内容不在二分本身，而在 `S(a)` 的分布（见下）。
- **2-FC 恒等式**（`two_fc_fibS`、`two_fc_R5_eq`）：两 FC + 一 F2
  且覆盖时，逐纤维 `S(a) = 5·[a ∈ Ã₀∩Ã₁] + n₂(a)`，求和得
  **`R = 5t + |Bad₂|`**，`t = |Ã₀ ∩ Ã₁|` 为两 FC 纤维提升的交集
  基数。于是 (★) ⟺ `t + |Bad₂| ≡ 0 (mod 4)`
  （`two_fc_four_dvd_iff`）；`t = 0` ⟺ 两 FC 坏集不交
  （`lift_inter_card_eq_zero_iff`），即 K4-1c-F 在 2-FC 层的形状。
- **20∣W 的单杀手层**（`badF5_card_mod_four_of_twenty_dvd`）：
  `20∣W ∧ 5∤g ⟹ 4 ∣ |BadF5 W v|`（经 `e5Of` 在 `5∣W'` 处的闭式：
  `v'` 奇 ⟹ `e = 0`；`v'` 偶 ⟹ `e = −5` 且 `W'` 奇迫使 `4∣g`）。
  推论（`two_fc_star_iff_of_twenty_dvd`）：20∣W 的 2-FC 层中
  (★) ⟺ `4 ∣ t`，特别地 K4-1c-F（`t = 0`）⟹ (★)
  （`two_fc_star_of_lift_disjoint_of_twenty_dvd`）。

假设 (ii) 仍未用（如实记录，与全线一致）。见进展-24。
-/

import LonelyRunner.K4Fiber
import LonelyRunner.K4ClassA

namespace LonelyRunner

open Finset

/-- **纤维缺陷量** `S(a)`：纤维 `fiber5 W a` 内的重叠容斥
`Ω₀₁(a) + Ω₀₂(a) + Ω₁₂(a) − Ω₀₁₂(a)`（交集均与纤维取交）。 -/
def fibS (W v₀ v₁ v₂ a : ℕ) : ℤ :=
  ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ fiber5 W a).card : ℤ)
    + ((BadF5 W v₀ ∩ BadF5 W v₂ ∩ fiber5 W a).card : ℤ)
    + ((BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a).card : ℤ)
    - ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a).card : ℤ)

/-- **全局缺陷量** `R = Ω₀₁ + Ω₀₂ + Ω₁₂ − Ω₀₁₂`
（`K4FailEq` 左端括号内的量；(★) 即 `4 ∣ R`）。 -/
def R5 (W v₀ v₁ v₂ : ℕ) : ℤ :=
  ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ)
    + ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ)
    + ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
    - ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)

/-- 任意 `X ⊆ range W` 按纤维分划：`|X| = Σ_a |X ∩ fiber5 W a|`。 -/
theorem card_eq_sum_fiber_inter {W : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (X : Finset ℕ) (hX : X ⊆ Finset.range W) :
    X.card = ∑ a ∈ Finset.range (W / 5), (X ∩ fiber5 W a).card := by
  classical
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  have hset : X = (Finset.range (W / 5)).biUnion (fun a => X ∩ fiber5 W a) := by
    ext x
    constructor
    · intro hx
      have hxW : x < W := Finset.mem_range.mp (hX hx)
      exact Finset.mem_biUnion.mpr ⟨x % (W / 5),
        Finset.mem_range.mpr (Nat.mod_lt _ hq),
        Finset.mem_inter.mpr ⟨hx, mem_fiber5_self h5 hxW⟩⟩
    · intro hx
      obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hxa).1
  have hdisj : ∀ a ∈ Finset.range (W / 5), ∀ b ∈ Finset.range (W / 5),
      a ≠ b → Disjoint (X ∩ fiber5 W a) (X ∩ fiber5 W b) := by
    intro a ha b hb hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hmod : ∀ {c : ℕ}, c < W / 5 → x ∈ fiber5 W c → x % (W / 5) = c := by
      intro c hc hx
      obtain ⟨k, -, rfl⟩ := mem_fiber5.mp hx
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
    have e1 := hmod (Finset.mem_range.mp ha) (Finset.mem_inter.mp hxa).2
    have e2 := hmod (Finset.mem_range.mp hb) (Finset.mem_inter.mp hxb).2
    exact hab (e1.symm.trans e2)
  calc X.card
      = ((Finset.range (W / 5)).biUnion (fun a => X ∩ fiber5 W a)).card :=
        congrArg Finset.card hset
    _ = ∑ a ∈ Finset.range (W / 5), (X ∩ fiber5 W a).card :=
        Finset.card_biUnion hdisj

/-- **`R` 的纤维分解**：`Σ_a S(a) = R`（纯分划，不需覆盖）。 -/
theorem sum_fibS_eq {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W) :
    ∑ a ∈ Finset.range (W / 5), fibS W v₀ v₁ v₂ a = R5 W v₀ v₁ v₂ := by
  classical
  have c1 : ∀ X : Finset ℕ, X ⊆ Finset.range W →
      (∑ a ∈ Finset.range (W / 5), ((X ∩ fiber5 W a).card : ℤ))
        = (X.card : ℤ) := by
    intro X hX
    rw [← Nat.cast_sum, card_eq_sum_fiber_inter hW h5 X hX]
  have hBad : ∀ v : ℕ, BadF5 W v ⊆ Finset.range W :=
    fun v => Finset.filter_subset _ _
  have h01 : BadF5 W v₀ ∩ BadF5 W v₁ ⊆ Finset.range W :=
    fun x hx => hBad v₀ (Finset.mem_inter.mp hx).1
  have h02 : BadF5 W v₀ ∩ BadF5 W v₂ ⊆ Finset.range W :=
    fun x hx => hBad v₀ (Finset.mem_inter.mp hx).1
  have h12 : BadF5 W v₁ ∩ BadF5 W v₂ ⊆ Finset.range W :=
    fun x hx => hBad v₁ (Finset.mem_inter.mp hx).1
  have h012 : BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂ ⊆ Finset.range W :=
    fun x hx => h01 (Finset.mem_inter.mp hx).1
  unfold fibS R5
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    c1 _ h01, c1 _ h02, c1 _ h12, c1 _ h012]

/-- **纤维容斥**：覆盖时逐纤维 `S(a) = Σᵢ |Badᵢ ∩ fiber| − 5`。 -/
theorem fibS_eq_of_cover {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    {a : ℕ} (ha : a < W / 5) :
    fibS W v₀ v₁ v₂ a
      = ((BadF5 W v₀ ∩ fiber5 W a).card : ℤ)
        + ((BadF5 W v₁ ∩ fiber5 W a).card : ℤ)
        + ((BadF5 W v₂ ∩ fiber5 W a).card : ℤ) - 5 := by
  classical
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  set A := BadF5 W v₀ ∩ fiber5 W a with hA
  set B := BadF5 W v₁ ∩ fiber5 W a with hB
  set C := BadF5 W v₂ ∩ fiber5 W a with hC
  have hunion : A ∪ B ∪ C = fiber5 W a := by
    ext x
    constructor
    · intro hx
      simp only [hA, hB, hC, Finset.mem_union, Finset.mem_inter] at hx
      rcases hx with (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩ <;> exact h
    · intro hx
      have hxW : x < W := Finset.mem_range.mp (fiber5_subset_range h5 ha hx)
      have hxU : x ∈ BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ := by
        rw [hcov]
        exact Finset.mem_range.mpr hxW
      simp only [Finset.mem_union] at hxU
      simp only [hA, hB, hC, Finset.mem_union, Finset.mem_inter]
      rcases hxU with (h | h) | h
      · exact Or.inl (Or.inl ⟨h, hx⟩)
      · exact Or.inl (Or.inr ⟨h, hx⟩)
      · exact Or.inr ⟨h, hx⟩
  have hU : ((A ∪ B ∪ C).card : ℤ)
      = ((A.card : ℤ) + (B.card : ℤ) + (C.card : ℤ))
        - (((A ∩ B).card : ℤ) + ((A ∩ C).card : ℤ) + ((B ∩ C).card : ℤ))
        + ((A ∩ B ∩ C).card : ℤ) := by
    have c1 := Finset.card_union_add_card_inter (A ∪ B) C
    have c2 := Finset.card_union_add_card_inter A B
    have c3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
    have e1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) :=
      Finset.union_inter_distrib_right _ _ _
    have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    rw [e1] at c1
    rw [e2] at c3
    have c1z : ((A ∪ B ∪ C).card : ℤ) + (((A ∩ C) ∪ (B ∩ C)).card : ℤ)
        = ((A ∪ B).card : ℤ) + ((C.card : ℤ)) := by exact_mod_cast c1
    have c2z : ((A ∪ B).card : ℤ) + ((A ∩ B).card : ℤ)
        = ((A.card : ℤ)) + ((B.card : ℤ)) := by exact_mod_cast c2
    have c3z : (((A ∩ C) ∪ (B ∩ C)).card : ℤ) + ((A ∩ B ∩ C).card : ℤ)
        = ((A ∩ C).card : ℤ) + ((B ∩ C).card : ℤ) := by exact_mod_cast c3
    omega
  have eAB : A ∩ B = BadF5 W v₀ ∩ BadF5 W v₁ ∩ fiber5 W a := by
    rw [hA, hB]
    ext x
    simp only [Finset.mem_inter]
    tauto
  have eAC : A ∩ C = BadF5 W v₀ ∩ BadF5 W v₂ ∩ fiber5 W a := by
    rw [hA, hC]
    ext x
    simp only [Finset.mem_inter]
    tauto
  have eBC : B ∩ C = BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a := by
    rw [hB, hC]
    ext x
    simp only [Finset.mem_inter]
    tauto
  have eABC : A ∩ B ∩ C = BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a := by
    rw [hA, hB, hC]
    ext x
    simp only [Finset.mem_inter]
    tauto
  have hcard : ((A ∪ B ∪ C).card : ℤ) = 5 := by
    rw [hunion, fiber5_card hq]
    norm_num
  rw [eABC, eAB, eAC, eBC] at hU
  unfold fibS
  omega

/-- 反射保持任意坏集交集与纤维的交集基数：纤维 `a` 与
`W/5−1−a` 上的交集基数相等（`X` 须反射封闭且元素 `< W`）。 -/
theorem card_inter_fiber_reflect {W : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (X : Finset ℕ) (hrefl : ∀ m ∈ X, W - 1 - m ∈ X) (hX : ∀ m ∈ X, m < W)
    {a : ℕ} (ha : a < W / 5) :
    (X ∩ fiber5 W (W / 5 - 1 - a)).card = (X ∩ fiber5 W a).card := by
  classical
  have hW5 : W = 5 * (W / 5) := (Nat.mul_div_cancel' h5).symm
  refine Finset.card_bij' (i := fun m _ => W - 1 - m)
    (j := fun m _ => W - 1 - m) (hi := ?_) (hj := ?_)
    (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [Finset.mem_inter] at hm ⊢
    obtain ⟨hmX, hmf⟩ := hm
    obtain ⟨k, hk, rfl⟩ := mem_fiber5.mp hmf
    have hP : k * (W / 5) ≤ 4 * (W / 5) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (4 - k) * (W / 5) = 4 * (W / 5) - k * (W / 5) :=
      Nat.sub_mul _ _ _
    refine ⟨hrefl _ hmX, mem_fiber5.mpr ⟨4 - k, by omega, by omega⟩⟩
  · intro m hm
    rw [Finset.mem_inter] at hm ⊢
    obtain ⟨hmX, hmf⟩ := hm
    obtain ⟨k, hk, rfl⟩ := mem_fiber5.mp hmf
    have hP : k * (W / 5) ≤ 4 * (W / 5) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (4 - k) * (W / 5) = 4 * (W / 5) - k * (W / 5) :=
      Nat.sub_mul _ _ _
    refine ⟨hrefl _ hmX, mem_fiber5.mpr ⟨4 - k, by omega, by omega⟩⟩
  · intro m hm
    have hmW : m < W := hX m (Finset.mem_inter.mp hm).1
    show W - 1 - (W - 1 - m) = m
    omega
  · intro m hm
    have hmW : m < W := hX m (Finset.mem_inter.mp hm).1
    show W - 1 - (W - 1 - m) = m
    omega

/-- **纤维 ρ 对称**：`10∣W` 时 `S(W/5−1−a) = S(a)`。 -/
theorem fibS_symm {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h10 : 10 ∣ W)
    {a : ℕ} (ha : a < W / 5) :
    fibS W v₀ v₁ v₂ (W / 5 - 1 - a) = fibS W v₀ v₁ v₂ a := by
  classical
  have h5 : 5 ∣ W := dvd_trans (by norm_num) h10
  have hr : ∀ (v : ℕ), ∀ m ∈ BadF5 W v, W - 1 - m ∈ BadF5 W v := by
    intro v m hm
    exact (badF5_reflect_mem hW (mem_badF5.mp hm).1).mpr hm
  have hlt : ∀ (v : ℕ), ∀ m ∈ BadF5 W v, m < W :=
    fun v m hm => (mem_badF5.mp hm).1
  have key : ∀ X : Finset ℕ, (∀ m ∈ X, W - 1 - m ∈ X)
      → (∀ m ∈ X, m < W)
      → (X ∩ fiber5 W (W / 5 - 1 - a)).card = (X ∩ fiber5 W a).card :=
    fun X hrX hX => card_inter_fiber_reflect hW h5 X hrX hX ha
  unfold fibS
  rw [key (BadF5 W v₀ ∩ BadF5 W v₁)
      (fun m hm => Finset.mem_inter.mpr
        ⟨hr v₀ m (Finset.mem_inter.mp hm).1,
          hr v₁ m (Finset.mem_inter.mp hm).2⟩)
      (fun m hm => hlt v₀ m (Finset.mem_inter.mp hm).1),
    key (BadF5 W v₀ ∩ BadF5 W v₂)
      (fun m hm => Finset.mem_inter.mpr
        ⟨hr v₀ m (Finset.mem_inter.mp hm).1,
          hr v₂ m (Finset.mem_inter.mp hm).2⟩)
      (fun m hm => hlt v₀ m (Finset.mem_inter.mp hm).1),
    key (BadF5 W v₁ ∩ BadF5 W v₂)
      (fun m hm => Finset.mem_inter.mpr
        ⟨hr v₁ m (Finset.mem_inter.mp hm).1,
          hr v₂ m (Finset.mem_inter.mp hm).2⟩)
      (fun m hm => hlt v₁ m (Finset.mem_inter.mp hm).1),
    key (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
      (fun m hm => Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr
          ⟨hr v₀ m (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1,
            hr v₁ m (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).2⟩,
          hr v₂ m (Finset.mem_inter.mp hm).2⟩)
      (fun m hm => hlt v₀ m
        (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1)]

/-- **`R` 的纤维半和式**：`10∣W` 时 `R = 2·Σ_{a<W/10} S(a)`。 -/
theorem R5_eq_two_mul_half {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h10 : 10 ∣ W) :
    R5 W v₀ v₁ v₂
      = 2 * ∑ a ∈ Finset.range (W / 10), fibS W v₀ v₁ v₂ a := by
  classical
  obtain ⟨q, rfl⟩ := h10
  have h5 : (5 : ℕ) ∣ 10 * q := ⟨2 * q, by ring⟩
  have h10' : (10 : ℕ) ∣ 10 * q := dvd_mul_right 10 q
  have hq5 : (10 * q) / 5 = 2 * q := by omega
  have hq10 : (10 * q) / 10 = q := by omega
  have hterm : ∀ a ∈ Finset.range q, fibS (10 * q) v₀ v₁ v₂ (q + a)
      = fibS (10 * q) v₀ v₁ v₂ (q - 1 - a) := by
    intro a ha
    have ha' : a < q := Finset.mem_range.mp ha
    have hqa : q + a < (10 * q) / 5 := by rw [hq5]; omega
    have hsymm : fibS (10 * q) v₀ v₁ v₂ (q + a)
        = fibS (10 * q) v₀ v₁ v₂ ((10 * q) / 5 - 1 - (q + a)) :=
      (fibS_symm (W := 10 * q) (v₀ := v₀) (v₁ := v₁) (v₂ := v₂)
        (a := q + a) hW h10' hqa).symm
    rw [hq5] at hsymm
    have hidx : 2 * q - 1 - (q + a) = q - 1 - a := by omega
    rw [hidx] at hsymm
    exact hsymm
  have h2 : (∑ a ∈ Finset.range q, fibS (10 * q) v₀ v₁ v₂ (q + a))
      = ∑ a ∈ Finset.range q, fibS (10 * q) v₀ v₁ v₂ a :=
    (Finset.sum_congr rfl hterm).trans
      (Finset.sum_range_reflect (fun a => fibS (10 * q) v₀ v₁ v₂ a) q)
  calc R5 (10 * q) v₀ v₁ v₂
      = ∑ a ∈ Finset.range (2 * q), fibS (10 * q) v₀ v₁ v₂ a := by
        rw [← sum_fibS_eq hW h5, hq5]
    _ = (∑ a ∈ Finset.range q, fibS (10 * q) v₀ v₁ v₂ a)
          + ∑ a ∈ Finset.range q, fibS (10 * q) v₀ v₁ v₂ (q + a) := by
        rw [show 2 * q = q + q from by ring, Finset.sum_range_add]
    _ = (∑ a ∈ Finset.range q, fibS (10 * q) v₀ v₁ v₂ a)
          + ∑ a ∈ Finset.range q, fibS (10 * q) v₀ v₁ v₂ a := by
        rw [h2]
    _ = 2 * ∑ a ∈ Finset.range ((10 * q) / 10),
          fibS (10 * q) v₀ v₁ v₂ a := by
        rw [hq10]
        ring

/-- **(★) ⟺ `4 ∣ R`**（桥）：`K4FailEq` 给 `5R = W + Σgᵢeᵢ`，
故 `20 ∣ W + Σgᵢeᵢ ⟺ 20 ∣ 5R ⟺ 4 ∣ R`。这是 M12/13 的
(★)（`Σgᵢeᵢ ≡ −W (mod 20)`）在重叠组合 `R` 上的等价形。 -/
theorem star_iff_four_dvd_R5 {W v₀ v₁ v₂ : ℕ}
    (hEq : K4FailEq W v₀ v₁ v₂) :
    (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
        + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
      ↔ (4 : ℤ) ∣ R5 W v₀ v₁ v₂ := by
  unfold K4FailEq at hEq
  unfold R5
  omega

/-- **(★) 的纤维半和等价形 K4-1d-F**：`K4FailEq ∧ 10∣W` 时
`20 ∣ (W + Σgᵢe5Ofᵢ) ⟺ Σ_{a<W/10} S(a)` 为偶数
（经桥 `4 ∣ R` 与劈分 `R = 2·半和`）。 -/
theorem twenty_dvd_iff_fibHalf_even {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h10 : 10 ∣ W) (hEq : K4FailEq W v₀ v₁ v₂) :
    (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
        + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
      ↔ Even (∑ a ∈ Finset.range (W / 10), fibS W v₀ v₁ v₂ a) := by
  rw [star_iff_four_dvd_R5 hEq,
    R5_eq_two_mul_half hW h10 (v₀ := v₀) (v₁ := v₁) (v₂ := v₂)]
  constructor
  · intro h4
    obtain ⟨k, hk⟩ := h4
    exact ⟨k, by omega⟩
  · intro hE
    obtain ⟨k, hk⟩ := hE
    exact ⟨k, by omega⟩

/-- FC 杀手与纤维的交：坏集交纤维或为整条纤维、或为空，
由基点 `a` 本身的坏性决定。 -/
theorem inter_fiber_card_of_fc {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hfc : 5 ∣ v.gcd W) {a : ℕ} (ha : a < W / 5) :
    BadF5 W v ∩ fiber5 W a
      = if a ∈ BadF5 W v then fiber5 W a else ∅ := by
  classical
  ext x
  by_cases hb : a ∈ BadF5 W v
  · rw [if_pos hb]
    constructor
    · intro hx
      exact (Finset.mem_inter.mp hx).2
    · intro hx
      exact Finset.mem_inter.mpr
        ⟨(badF5_fiber_const_of_fc hW h5 hfc ha hx).mpr hb, hx⟩
  · rw [if_neg hb]
    constructor
    · intro hx
      exfalso
      exact hb ((badF5_fiber_const_of_fc hW h5 hfc ha
        (Finset.mem_inter.mp hx).2).mp (Finset.mem_inter.mp hx).1)
    · intro hx
      simp at hx

set_option maxHeartbeats 800000 in
/-- **2-FC 逐纤维式**：覆盖 + 两 FC + 一 F2 时，
`S(a) = 5·[a ∈ Ã₀∩Ã₁] + |Bad₂ ∩ fiber a|`。 -/
theorem two_fc_fibS {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    {a : ℕ} (ha : a < W / 5) :
    fibS W v₀ v₁ v₂ a
      = (if a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
            ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
          then (5 : ℤ) else 0)
        + ((BadF5 W v₂ ∩ fiber5 W a).card : ℤ) := by
  classical
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  have F0 := inter_fiber_card_of_fc hW h5 hfc0 ha
  have F1 := inter_fiber_card_of_fc hW h5 hfc1 ha
  have hcov_a := fc_pair_fiber_cover_of_two_fc hW h5 hcov hfc0 hfc1 h2 ha
  have e01 : BadF5 W v₀ ∩ BadF5 W v₁ ∩ fiber5 W a
      = (BadF5 W v₀ ∩ fiber5 W a) ∩ (BadF5 W v₁ ∩ fiber5 W a) := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have e02 : BadF5 W v₀ ∩ BadF5 W v₂ ∩ fiber5 W a
      = (BadF5 W v₀ ∩ fiber5 W a) ∩ BadF5 W v₂ := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have e12 : BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a
      = (BadF5 W v₁ ∩ fiber5 W a) ∩ BadF5 W v₂ := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have e012 : BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a
      = ((BadF5 W v₀ ∩ fiber5 W a) ∩ (BadF5 W v₁ ∩ fiber5 W a))
        ∩ BadF5 W v₂ := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  by_cases hb0 : a ∈ BadF5 W v₀ <;> by_cases hb1 : a ∈ BadF5 W v₁
  · have hmem : a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)) := by
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨ha, hb0⟩, ⟨ha, hb1⟩⟩
    rw [if_pos hmem]
    have c01 : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ fiber5 W a).card = 5 := by
      rw [e01, F0, F1, if_pos hb0, if_pos hb1, Finset.inter_self,
        fiber5_card hq]
    have c02 : (BadF5 W v₀ ∩ BadF5 W v₂ ∩ fiber5 W a).card
        = (BadF5 W v₂ ∩ fiber5 W a).card := by
      rw [e02, F0, if_pos hb0, Finset.inter_comm (fiber5 W a) (BadF5 W v₂)]
    have c12 : (BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a).card
        = (BadF5 W v₂ ∩ fiber5 W a).card := by
      rw [e12, F1, if_pos hb1, Finset.inter_comm (fiber5 W a) (BadF5 W v₂)]
    have c012 : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a).card
        = (BadF5 W v₂ ∩ fiber5 W a).card := by
      rw [e012, F0, F1, if_pos hb0, if_pos hb1, Finset.inter_self,
        Finset.inter_comm (fiber5 W a) (BadF5 W v₂)]
    unfold fibS
    rw [c01, c02, c12, c012]
    omega
  · have hnmem : a ∉ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)) := by
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
      rintro ⟨⟨-, -⟩, ⟨-, h⟩⟩
      exact hb1 h
    rw [if_neg hnmem]
    have c01 : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ fiber5 W a).card = 0 := by
      rw [e01, F0, F1, if_pos hb0, if_neg hb1, Finset.inter_empty,
        Finset.card_empty]
    have c02 : (BadF5 W v₀ ∩ BadF5 W v₂ ∩ fiber5 W a).card
        = (BadF5 W v₂ ∩ fiber5 W a).card := by
      rw [e02, F0, if_pos hb0, Finset.inter_comm (fiber5 W a) (BadF5 W v₂)]
    have c12 : (BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a).card = 0 := by
      rw [e12, F1, if_neg hb1, Finset.empty_inter, Finset.card_empty]
    have c012 : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a).card
        = 0 := by
      rw [e012, F0, F1, if_pos hb0, if_neg hb1, Finset.inter_empty,
        Finset.empty_inter, Finset.card_empty]
    unfold fibS
    rw [c01, c02, c12, c012]
    omega
  · have hnmem : a ∉ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)) := by
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
      rintro ⟨⟨-, h⟩, ⟨-, -⟩⟩
      exact hb0 h
    rw [if_neg hnmem]
    have c01 : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ fiber5 W a).card = 0 := by
      rw [e01, F0, F1, if_neg hb0, if_pos hb1, Finset.empty_inter,
        Finset.card_empty]
    have c02 : (BadF5 W v₀ ∩ BadF5 W v₂ ∩ fiber5 W a).card = 0 := by
      rw [e02, F0, if_neg hb0, Finset.empty_inter, Finset.card_empty]
    have c12 : (BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a).card
        = (BadF5 W v₂ ∩ fiber5 W a).card := by
      rw [e12, F1, if_pos hb1, Finset.inter_comm (fiber5 W a) (BadF5 W v₂)]
    have c012 : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂ ∩ fiber5 W a).card
        = 0 := by
      rw [e012, F0, F1, if_neg hb0, if_pos hb1, Finset.empty_inter,
        Finset.empty_inter, Finset.card_empty]
    unfold fibS
    rw [c01, c02, c12, c012]
    omega
  · exfalso
    rcases hcov_a with h | h
    · exact hb0 h
    · exact hb1 h

/-- **2-FC 恒等式**：覆盖 + 两 FC + 一 F2 时
`R = 5·|Ã₀ ∩ Ã₁| + |Bad₂|`（求和 `two_fc_fibS`）。 -/
theorem two_fc_R5_eq {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    R5 W v₀ v₁ v₂
      = 5 * ((((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
          ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))).card : ℤ)
        + ((BadF5 W v₂).card : ℤ) := by
  classical
  rw [← sum_fibS_eq hW h5]
  have hsum : ∀ a ∈ Finset.range (W / 5), fibS W v₀ v₁ v₂ a
      = (if a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
            ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
          then (5 : ℤ) else 0)
        + ((BadF5 W v₂ ∩ fiber5 W a).card : ℤ) :=
    fun a ha => two_fc_fibS hW h5 hcov hfc0 hfc1 h2 (Finset.mem_range.mp ha)
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]
  have hI : (∑ a ∈ Finset.range (W / 5),
        (if a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
            ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
          then (5 : ℤ) else 0))
      = 5 * ((((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
          ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))).card : ℤ) := by
    have hsub : ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
        ⊆ Finset.range (W / 5) :=
      fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
    calc (∑ a ∈ Finset.range (W / 5),
          (if a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
              ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
            then (5 : ℤ) else 0))
        = ∑ a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
            ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)),
            (if a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
                ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))
              then (5 : ℤ) else 0) := by
          symm
          apply Finset.sum_subset hsub
          intro x _ hx
          rw [if_neg hx]
      _ = ∑ _a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
            ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)),
            (5 : ℤ) :=
          Finset.sum_congr rfl (fun a ha => if_pos ha)
      _ = 5 * ((((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
            ∩ ((Finset.range (W / 5)).filter
              (fun a => a ∈ BadF5 W v₁))).card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hB : (∑ a ∈ Finset.range (W / 5),
        ((BadF5 W v₂ ∩ fiber5 W a).card : ℤ))
      = ((BadF5 W v₂).card : ℤ) := by
    exact_mod_cast (card_eq_sum_fiber_inter hW h5 (BadF5 W v₂)
      (Finset.filter_subset _ _)).symm
  rw [hI, hB]

/-- **2-FC 层 (★) 的精确形状**：`4 ∣ R ⟺ 4 ∣ t + |Bad₂|`，
`t = |Ã₀ ∩ Ã₁|`（由 `two_fc_R5_eq` 与 `5t ≡ t (mod 4)`）。 -/
theorem two_fc_four_dvd_iff {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (4 : ℤ) ∣ R5 W v₀ v₁ v₂
      ↔ (4 : ℤ) ∣ (((((Finset.range (W / 5)).filter
            (fun a => a ∈ BadF5 W v₀))
          ∩ ((Finset.range (W / 5)).filter
            (fun a => a ∈ BadF5 W v₁))).card : ℤ)
        + ((BadF5 W v₂).card : ℤ)) := by
  rw [two_fc_R5_eq hW h5 hcov hfc0 hfc1 h2]
  omega

/-- **提升交集基数为零 ⟺ 两 FC 坏集不交**（K4-1c-F 在 2-FC 层的
计数形状；与 `triple_card_eq_zero_iff_of_two_fc` 的 Ω₀₁₂ 形状对应）。 -/
theorem lift_inter_card_eq_zero_iff {W v₀ v₁ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) :
    (((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))).card = 0
      ↔ (BadF5 W v₀ ∩ BadF5 W v₁).card = 0 := by
  classical
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  constructor
  · intro h
    by_contra hne
    obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hm01 := Finset.mem_inter.mp hm
    have hmW : m < W := (mem_badF5.mp hm01.1).1
    set a := m % (W / 5) with ha_def
    have ha : a < W / 5 := Nat.mod_lt _ hq
    have hmfib : m ∈ fiber5 W a := mem_fiber5_self h5 hmW
    have ha0 : a ∈ BadF5 W v₀ :=
      (badF5_fiber_const_of_fc hW h5 hfc0 ha hmfib).mp hm01.1
    have ha1 : a ∈ BadF5 W v₁ :=
      (badF5_fiber_const_of_fc hW h5 hfc1 ha hmfib).mp hm01.2
    have hmem : a ∈ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁)) :=
      Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, ha0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, ha1⟩⟩
    have hpos : 0 < (((Finset.range (W / 5)).filter
        (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter
          (fun a => a ∈ BadF5 W v₁))).card :=
      Finset.card_pos.mpr ⟨a, hmem⟩
    omega
  · intro h
    by_contra hne
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have ha01 := Finset.mem_inter.mp ha
    have ha0 : a ∈ BadF5 W v₀ := (Finset.mem_filter.mp ha01.1).2
    have ha1 : a ∈ BadF5 W v₁ := (Finset.mem_filter.mp ha01.2).2
    have hmem : a ∈ BadF5 W v₀ ∩ BadF5 W v₁ :=
      Finset.mem_inter.mpr ⟨ha0, ha1⟩
    have hpos : 0 < (BadF5 W v₀ ∩ BadF5 W v₁).card :=
      Finset.card_pos.mpr ⟨a, hmem⟩
    omega

/-- **20∣W 时 F2 杀手的坏集基数被 4 整除**（单杀手型事实）：
`5∣W'`（由 `5∣W ∧ 5∤g`）后用 `e5Of` 闭式——`v'` 奇 ⟹ `e = 0`；
`v'` 偶 ⟹ `e = −5` 且互素迫使 `W'` 奇、`20∣W = g·W'` 迫使
`4∣g`，两种情形都给 `20 ∣ g·e5Of`，再由
`5|Bad| = 2W + g·e5Of` 读出。 -/
theorem badF5_card_mod_four_of_twenty_dvd {W v : ℕ} (hW : 0 < W)
    (h20 : 20 ∣ W) (hf2 : ¬ 5 ∣ v.gcd W) :
    (4 : ℤ) ∣ ((BadF5 W v).card : ℤ) := by
  classical
  have h5W : 5 ∣ W := dvd_trans (by norm_num) h20
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have hWeq : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hcop : Nat.Coprime (v / v.gcd W) (W / v.gcd W) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have h5W' : 5 ∣ W / v.gcd W := by
    have h : 5 ∣ v.gcd W * (W / v.gcd W) := hWeq ▸ h5W
    rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h with h | h
    · exact absurd h hf2
    · exact h
  have hge : (20 : ℤ) ∣ (v.gcd W : ℤ) * e5Of W v := by
    rcases Nat.even_or_odd (v / v.gcd W) with hev | hodd
    · have he : e5Of W v = -5 :=
        e5Of_eq_neg_five_of_dvd_five_even hW h5W' hev
      have hW'odd : Odd (W / v.gcd W) := by
        by_contra hcon
        rw [Nat.not_odd_iff_even] at hcon
        have h2v : (2 : ℕ) ∣ v / v.gcd W := even_iff_two_dvd.mp hev
        have h2W : (2 : ℕ) ∣ W / v.gcd W := even_iff_two_dvd.mp hcon
        have hdvd : (2 : ℕ) ∣ Nat.gcd (v / v.gcd W) (W / v.gcd W) :=
          Nat.dvd_gcd h2v h2W
        have hgcdeq : Nat.gcd (v / v.gcd W) (W / v.gcd W) = 1 := hcop
        rw [hgcdeq] at hdvd
        exact (by norm_num : ¬ (2 : ℕ) ∣ 1) hdvd
      have h4g : 4 ∣ v.gcd W := by
        have h2cop : Nat.Coprime 2 (W / v.gcd W) := by
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          intro hdvd2
          exact (Nat.not_even_iff_odd.mpr hW'odd) (even_iff_two_dvd.mpr hdvd2)
        have hcop4 : Nat.Coprime 4 (W / v.gcd W) := by
          have h := h2cop.pow_left 2
          norm_num at h
          exact h
        have h4 : 4 ∣ v.gcd W * (W / v.gcd W) := by
          have h20' : 20 ∣ v.gcd W * (W / v.gcd W) := hWeq ▸ h20
          exact dvd_trans (by norm_num) h20'
        exact hcop4.dvd_of_dvd_mul_right h4
      have h4gz : (4 : ℤ) ∣ (v.gcd W : ℤ) := by exact_mod_cast h4g
      rw [he]
      omega
    · have he : e5Of W v = 0 := e5Of_eq_zero_of_dvd_five_odd hW h5W' hodd
      rw [he]
      simp
  have hcard := five_mul_badF5_card (v := v) hW
  have h20W : (20 : ℤ) ∣ (W : ℤ) := by exact_mod_cast h20
  omega

/-- **20∣W 的 2-FC 层：(★) ⟺ `4 ∣ t`**（`two_fc_R5_eq` +
`badF5_card_mod_four_of_twenty_dvd`）。 -/
theorem two_fc_star_iff_of_twenty_dvd {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h20 : 20 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (4 : ℤ) ∣ R5 W v₀ v₁ v₂
      ↔ (4 : ℤ) ∣ ((((Finset.range (W / 5)).filter
            (fun a => a ∈ BadF5 W v₀))
          ∩ ((Finset.range (W / 5)).filter
            (fun a => a ∈ BadF5 W v₁))).card : ℤ) := by
  have h5 : 5 ∣ W := dvd_trans (by norm_num) h20
  rw [two_fc_R5_eq hW h5 hcov hfc0 hfc1 h2]
  have hB := badF5_card_mod_four_of_twenty_dvd hW h20 h2
  omega

/-- **20∣W 时 K4-1c-F ⟹ (★)（2-FC 层）**：提升不交（`t = 0`）
给出 `4 ∣ R`。 -/
theorem two_fc_star_of_lift_disjoint_of_twenty_dvd {W v₀ v₁ v₂ : ℕ}
    (hW : 0 < W) (h20 : 20 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    (ht : (((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
        ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))).card
      = 0) :
    (4 : ℤ) ∣ R5 W v₀ v₁ v₂ := by
  refine (two_fc_star_iff_of_twenty_dvd hW h20 hcov hfc0 hfc1 h2).mpr ?_
  rw [ht]
  simp

end LonelyRunner
