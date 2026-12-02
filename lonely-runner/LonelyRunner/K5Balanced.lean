/-
# Lonely Runner — k=5 交叠层 B5 平衡子族下降装配（里程碑 53）

对应进展-53.md：为进展-49 §3 剩余登记的残差 `K5OvBalancedDescent`
立项（此前只有名字、无 def；M50/M51 两处注释以此名指称）。

- `K5Balanced`：平衡型逐字定形 = M48 普查乘积剖面 `(0,4,0)`
  （四杀手乘积 `gᵢ·e6Of` 全零、每杀手 `6·|BadF6| = 2W`）；
  普查 37,349 / 91,744 = 40.7% 的交叠失败属此族（探针级，
  `notes/probe_m53.py` 双跑复核）。
- 算术层：平衡杀手 ⟹ `3 ∣ W`（经 M43 `ge6Of_eq_zero_cases`）；
  平衡 + 失败 ⟹ `3·ovX6 = W`；平衡 ⟹ 无载体，故纯两两平衡
  构型恰落 B5 析取支 `K5OvPair`（接线）。
- 下降层：`fail_descent_three`（一般失败沿 3 下降到 `W/3` 层，
  经 M49 并集截面恒等式 + `classP_card` 的基数论证；探针全量
  114,667 例 0 违例）；截面记账 `ovX6_eq_secOv3_add`
  （`X(W) = X(W/3) + 2·secOv6(sec₀)`：截面 0/2 重叠量经对径
  双射相等、截面 1 恰为约化层 `ovX6`——把 M49 只给了
  截面 1 的 `ovX6` 截面分解补齐为三截面全记账）；迭代
  `fail_descent_terminal`
  到 `3 ∤ W₀` 终端层、`ovX6` 沿链单调不增。
- 装配层：残差 `K5OvBalancedDescent` 逐字登记（未证）+
  放电接线 `balanced_lonely_of_resid` 已证；`W = 6` 平衡
  失败由 M49 直接放电（`balanced_lonely_at_six` 接线）。
  平衡性在约化层不保持（探针：约化层仅 10.1% 仍平衡），
  下降产物是终端层失败 + 记账约束、不是同类子问题；
  放电本体（并集界）与 `K5FiberOverlapS` 同族，见残差注释。
-/

import LonelyRunner.K5Sect
import LonelyRunner.K5B1

namespace LonelyRunner

open Finset

/-! ## 平衡定形与算术层 -/

/-- **平衡型**（M48 普查剖面 `(0,4,0)` 的逐字形式对应物）：
四杀手乘积 `pᵢ = gᵢ · e6Of W vᵢ` 全为零，即每名杀手
`6 · |BadF6 W vᵢ| = 2W`（`six_mul_badF6_card_of_ge6Of_eq_zero`）。 -/
def K5Balanced (W v₀ v₁ v₂ v₃ : ℕ) : Prop :=
  (v₀.gcd W : ℤ) * e6Of W v₀ = 0 ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = 0
    ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = 0 ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = 0

/-- **零乘积杀手迫使 `3 ∣ W`**：`g·e6Of = 0` ⟹ `e6Of = 0` 且
`W' = W/g` 满足 `W' % 6 ∈ {0, 3}`（M43 刻画），故 `3 ∣ W' ∣ W`。
探针自检 A（全平衡杀手 0 违例）的形式化。 -/
theorem three_dvd_W_of_ge6Of_eq_zero {W v : ℕ} (hW : 0 < W)
    (hp : (v.gcd W : ℤ) * e6Of W v = 0) : 3 ∣ W := by
  obtain ⟨-, hcases⟩ := ge6Of_eq_zero_cases hW hp
  have h3d : 3 ∣ W / v.gcd W := by
    rcases hcases with h | ⟨h, -⟩ <;> omega
  have hW' : v.gcd W * (W / v.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
  rw [← hW']
  exact dvd_mul_of_dvd_right h3d _

/-- **平衡 ⟹ `3 ∣ W`**（对任一杀手用上一引理）。 -/
theorem three_dvd_W_of_balanced {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hb : K5Balanced W v₀ v₁ v₂ v₃) : 3 ∣ W :=
  three_dvd_W_of_ge6Of_eq_zero hW hb.1

/-- **平衡 ⟹ 无载体**：载体要求某杀手乘积 `= −2W ≠ 0`，
与平衡（全零）在 `W > 0` 时不相容。 -/
theorem not_carrier_of_balanced {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hb : K5Balanced W v₀ v₁ v₂ v₃) : ¬ K5OvCarrier W v₀ v₁ v₂ v₃ := by
  obtain ⟨h0, h1, h2, h3⟩ := hb
  have hW' : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hW
  intro h
  have h' : (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ)
      ∨ (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ)
      ∨ (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ)
      ∨ (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ) := h
  rcases h' with h | h | h | h <;> omega

/-- **B5 析取支接线**：平衡 ∧ 纯两两（`tripSum6 = 0`）⟹
`K5OvPair`——`fail_cases_v1` 的第五支假设面（无载体由平衡
自动给出）。 -/
theorem k5OvPair_of_balanced {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hb : K5Balanced W v₀ v₁ v₂ v₃)
    (htrip : tripSum6 W v₀ v₁ v₂ v₃ = 0) : K5OvPair W v₀ v₁ v₂ v₃ :=
  ⟨htrip, not_carrier_of_balanced hW hb⟩

/-- **平衡失败的 `X` 值**：平衡 ∧ `K5FailEq` ⟹ `3·ovX6 = W`
（失败方程 `6X = 2W + Σpᵢ` 中 `Σpᵢ = 0`）。探针自检 B
（`X = W/3`，全平衡失败 0 违例）的形式化。 -/
theorem three_mul_ovX6_of_balanced {W v₀ v₁ v₂ v₃ : ℕ}
    (hb : K5Balanced W v₀ v₁ v₂ v₃) (hfail : K5FailEq W v₀ v₁ v₂ v₃) :
    3 * ovX6 W v₀ v₁ v₂ v₃ = (W : ℤ) := by
  obtain ⟨h0, h1, h2, h3⟩ := hb
  have h := (k5FailEq_iff_ovX6 W v₀ v₁ v₂ v₃).mp hfail
  omega

/-! ## 下降引理（一般失败沿 3 下降） -/

/-- **失败沿 3 下降**：`3 ∣ W` 时四杀手在 `W` 层全覆盖 ⟹
在 `W/3` 层全覆盖（同一组杀手）。机制：约化层并集基数
= 顶层并集在截面-3 上的基数（M49 并集截面恒等式）
= `|classP 3 W| = W/3`（`classP_card`），而约化层并集
⊆ `range (W/3)`，基数相等迫使集合相等。探针全量
114,667 个失败 0 违例（`notes/probe_m53.py` P1）。 -/
theorem fail_descent_three {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h3 : 3 ∣ W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      = Finset.range W) :
    BadF6 (W / 3) v₀ ∪ BadF6 (W / 3) v₁ ∪ BadF6 (W / 3) v₂
      ∪ BadF6 (W / 3) v₃ = Finset.range (W / 3) := by
  apply Finset.eq_of_subset_of_card_le
  · have hsub : ∀ v : ℕ, BadF6 (W / 3) v ⊆ Finset.range (W / 3) :=
      fun v => Finset.filter_subset _ _
    exact Finset.union_subset
      (Finset.union_subset (Finset.union_subset (hsub v₀) (hsub v₁))
        (hsub v₂)) (hsub v₃)
  · rw [Finset.card_range]
    have hcard := badF6_union_inter_classP_three_card hW h3
      (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
    rw [hfail] at hcard
    have hcap : Finset.range W ∩ classP 3 W = classP 3 W := by
      apply Finset.inter_eq_right.mpr
      intro m hm
      exact Finset.mem_range.mpr (mem_classP.mp hm).1
    rw [hcap, classP_card (show Odd 3 from ⟨1, rfl⟩) h3] at hcard
    omega

/-! ## 截面记账（分量形截面分解） -/

/-- 模 3 截面类 `sec_r = {m < W : m % 3 = r}`。 -/
def secMod3 (W r : ℕ) : Finset ℕ := (Finset.range W).filter (fun m => m % 3 = r)

theorem mem_secMod3 {W r m : ℕ} : m ∈ secMod3 W r ↔ m < W ∧ m % 3 = r := by
  simp [secMod3, Finset.mem_filter, Finset.mem_range]

/-- 截面 1 恰是 `classP 3`（`(2m+1) % 3 = 0 ⟺ m % 3 = 1`）。 -/
theorem classP_three_eq_secMod3_one (W : ℕ) : classP 3 W = secMod3 W 1 := by
  ext m
  rw [mem_classP, mem_secMod3]
  constructor <;> intro h <;> exact ⟨h.1, by omega⟩

/-- 三截面分割任意 `A ⊆ range W` 的基数（对任意 `W` 成立：
截面按 `m % 3` 分割 `range W`）。 -/
theorem card_eq_sum_card_inter_secMod3 {W : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range W) :
    A.card = (A ∩ secMod3 W 0).card + (A ∩ secMod3 W 1).card
      + (A ∩ secMod3 W 2).card := by
  classical
  have hsec : secMod3 W 0 ∪ secMod3 W 1 ∪ secMod3 W 2 = Finset.range W := by
    ext m
    simp only [Finset.mem_union, mem_secMod3, Finset.mem_range]
    omega
  have hsplit : A = (A ∩ secMod3 W 0) ∪ (A ∩ secMod3 W 1) ∪ (A ∩ secMod3 W 2) := by
    conv_lhs => rw [← Finset.inter_eq_left.mpr hA, ← hsec,
      Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
  have d01 : Disjoint (A ∩ secMod3 W 0) (A ∩ secMod3 W 1) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_inter, mem_secMod3] at hm1 hm2
    omega
  have d02 : Disjoint (A ∩ secMod3 W 0) (A ∩ secMod3 W 2) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_inter, mem_secMod3] at hm1 hm2
    omega
  have d12 : Disjoint (A ∩ secMod3 W 1) (A ∩ secMod3 W 2) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_inter, mem_secMod3] at hm1 hm2
    omega
  have hcard : A.card
      = ((A ∩ secMod3 W 0) ∪ (A ∩ secMod3 W 1) ∪ (A ∩ secMod3 W 2)).card := by
    conv_lhs => rw [hsplit]
  rw [hcard,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02, d12⟩),
    Finset.card_union_of_disjoint d01]

/-- **截面重叠量**：截面集 `S` 上的
`Σᵢ|BadF6 W vᵢ ∩ S| − |(∪ᵢ BadF6 W vᵢ) ∩ S|`（ℤ）。 -/
def secOv6 (W : ℕ) (S : Finset ℕ) (v₀ v₁ v₂ v₃ : ℕ) : ℤ :=
  (((BadF6 W v₀ ∩ S).card : ℤ) + ((BadF6 W v₁ ∩ S).card : ℤ)
    + ((BadF6 W v₂ ∩ S).card : ℤ) + ((BadF6 W v₃ ∩ S).card : ℤ))
  - (((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃) ∩ S).card : ℤ)

/-- 截面重叠量非负（并集基数 ≤ 基数和，逐截面成立）。 -/
theorem secOv6_nonneg (W : ℕ) (S : Finset ℕ) (v₀ v₁ v₂ v₃ : ℕ) :
    0 ≤ secOv6 W S v₀ v₁ v₂ v₃ := by
  have hU : (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃) ∩ S
      = (BadF6 W v₀ ∩ S) ∪ (BadF6 W v₁ ∩ S) ∪ (BadF6 W v₂ ∩ S)
        ∪ (BadF6 W v₃ ∩ S) := by
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
      Finset.union_inter_distrib_right]
  have h1 := Finset.card_union_le
    ((BadF6 W v₀ ∩ S) ∪ (BadF6 W v₁ ∩ S) ∪ (BadF6 W v₂ ∩ S)) (BadF6 W v₃ ∩ S)
  have h2 := Finset.card_union_le
    ((BadF6 W v₀ ∩ S) ∪ (BadF6 W v₁ ∩ S)) (BadF6 W v₂ ∩ S)
  have h3 := Finset.card_union_le (BadF6 W v₀ ∩ S) (BadF6 W v₁ ∩ S)
  unfold secOv6
  rw [hU]
  omega

/-- **对径截面等式（一般集版）**：`3 ∣ W` 时，对径映射
`m ↦ W−1−m` 把截面 0 双射到截面 2；对在该映射下封闭、
元素皆 `< W` 的集合 `A`，两截面基数相等。 -/
theorem card_inter_secMod3_zero_eq_two {W : ℕ} (hW : 0 < W) (h3 : 3 ∣ W)
    {A : Finset ℕ} (hAlt : ∀ m ∈ A, m < W)
    (hinv : ∀ m ∈ A, W - 1 - m ∈ A) :
    (A ∩ secMod3 W 0).card = (A ∩ secMod3 W 2).card := by
  classical
  obtain ⟨q, hq⟩ := h3
  refine Finset.card_bij' (i := fun m _ => W - 1 - m)
    (j := fun m _ => W - 1 - m) (hi := ?_) (hj := ?_)
    (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [Finset.mem_inter, mem_secMod3] at hm
    rw [Finset.mem_inter, mem_secMod3]
    exact ⟨hinv m hm.1, by omega, by omega⟩
  · intro m hm
    rw [Finset.mem_inter, mem_secMod3] at hm
    rw [Finset.mem_inter, mem_secMod3]
    exact ⟨hinv m hm.1, by omega, by omega⟩
  · intro m hm
    rw [Finset.mem_inter] at hm
    have hmW : m < W := hAlt m hm.1
    show W - 1 - (W - 1 - m) = m
    omega
  · intro m hm
    rw [Finset.mem_inter] at hm
    have hmW : m < W := hAlt m hm.1
    show W - 1 - (W - 1 - m) = m
    omega

/-- 对径截面等式（杀手版）：坏集在对径映射下封闭
（`badF6_antipodal`）。 -/
theorem card_badF6_inter_secMod3_zero_eq_two {W v : ℕ} (hW : 0 < W)
    (h3 : 3 ∣ W) :
    (BadF6 W v ∩ secMod3 W 0).card = (BadF6 W v ∩ secMod3 W 2).card :=
  card_inter_secMod3_zero_eq_two hW h3
    (fun m hm => (mem_badF6.mp hm).1)
    (fun m hm => (badF6_antipodal hW (mem_badF6.mp hm).1).mpr hm)

/-- 对径截面等式（并集版）：四杀手并集在对径映射下封闭。 -/
theorem card_union_inter_secMod3_zero_eq_two {W v₀ v₁ v₂ v₃ : ℕ}
    (hW : 0 < W) (h3 : 3 ∣ W) :
    ((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃) ∩ secMod3 W 0).card
      = ((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃)
        ∩ secMod3 W 2).card := by
  have hAlt : ∀ m ∈ BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃,
      m < W := by
    intro m hm
    rcases Finset.mem_union.mp hm with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (mem_badF6.mp h).1
        · exact (mem_badF6.mp h).1
      · exact (mem_badF6.mp h).1
    · exact (mem_badF6.mp h).1
  have hinv : ∀ m ∈ BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃,
      W - 1 - m ∈ BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ := by
    intro m hm
    have key : ∀ {x : ℕ}, m ∈ BadF6 W x → W - 1 - m ∈ BadF6 W x :=
      fun {x} hx => (badF6_antipodal hW (mem_badF6.mp hx).1).mpr hx
    rcases Finset.mem_union.mp hm with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inl (key h))))))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inr (key h))))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (key h))))
    · exact Finset.mem_union.mpr (Or.inr (key h))
  exact card_inter_secMod3_zero_eq_two hW h3 hAlt hinv

/-- **截面记账主恒等式**：`3 ∣ W` 时顶层重叠量按三截面分解，
截面 1 恰为约化层 `ovX6 (W/3)` 全量（M49 `ovX6_section_three`）、
截面 0 与 2 的重叠量相等（对径），故
`ovX6 W = ovX6 (W/3) + 2 · secOv6 (sec₀)`。
补齐进展-49 §3 剩余登记第 1 条（分量形截面分解）；
探针自检 C 全量 0 违例。 -/
theorem ovX6_eq_secOv3_add {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h3 : 3 ∣ W) :
    ovX6 W v₀ v₁ v₂ v₃
      = ovX6 (W / 3) v₀ v₁ v₂ v₃
        + 2 * secOv6 W (secMod3 W 0) v₀ v₁ v₂ v₃ := by
  have hsub : ∀ v : ℕ, BadF6 W v ⊆ Finset.range W :=
    fun v => Finset.filter_subset _ _
  have hUsub : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      ⊆ Finset.range W :=
    Finset.union_subset (Finset.union_subset
      (Finset.union_subset (hsub v₀) (hsub v₁)) (hsub v₂)) (hsub v₃)
  have c0 := card_eq_sum_card_inter_secMod3 (hsub v₀)
  have c1 := card_eq_sum_card_inter_secMod3 (hsub v₁)
  have c2 := card_eq_sum_card_inter_secMod3 (hsub v₂)
  have c3 := card_eq_sum_card_inter_secMod3 (hsub v₃)
  have cU := card_eq_sum_card_inter_secMod3 hUsub
  have e0 := card_badF6_inter_secMod3_zero_eq_two hW h3 (v := v₀)
  have e1 := card_badF6_inter_secMod3_zero_eq_two hW h3 (v := v₁)
  have e2 := card_badF6_inter_secMod3_zero_eq_two hW h3 (v := v₂)
  have e3 := card_badF6_inter_secMod3_zero_eq_two hW h3 (v := v₃)
  have eU := card_union_inter_secMod3_zero_eq_two hW h3
    (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
  have hsec1 : secOv6 W (secMod3 W 1) v₀ v₁ v₂ v₃
      = ovX6 (W / 3) v₀ v₁ v₂ v₃ := by
    unfold secOv6
    rw [← classP_three_eq_secMod3_one]
    exact ovX6_section_three hW h3
  have hsum : (((BadF6 W v₀).card : ℤ) + ((BadF6 W v₁).card : ℤ)
        + ((BadF6 W v₂).card : ℤ) + ((BadF6 W v₃).card : ℤ))
      - (((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃).card : ℤ))
      = secOv6 W (secMod3 W 0) v₀ v₁ v₂ v₃
        + secOv6 W (secMod3 W 1) v₀ v₁ v₂ v₃
        + secOv6 W (secMod3 W 2) v₀ v₁ v₂ v₃ := by
    unfold secOv6
    omega
  have hsec2 : secOv6 W (secMod3 W 2) v₀ v₁ v₂ v₃
      = secOv6 W (secMod3 W 0) v₀ v₁ v₂ v₃ := by
    unfold secOv6
    rw [← e0, ← e1, ← e2, ← e3, ← eU]
  rw [ovX6_eq_sum_sub_union, hsum, hsec1, hsec2]
  ring

/-! ## 下降迭代：终端层 -/

/-- **下降迭代（终端层）**：任意失败构型沿 3 反复下降，
到达 `W = 3^a · W₀`、`3 ∤ W₀` 的终端层仍失败，且
`ovX6` 沿链单调不增（每步由截面记账
`ovX6 W = ovX6 (W/3) + 2·secOv6(sec₀)` 与截面重叠量
非负给出）。强归纳于 `W`。 -/
theorem fail_descent_terminal {v₀ v₁ v₂ v₃ : ℕ} :
    ∀ W : ℕ, 0 < W →
      (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
        = Finset.range W) →
      ∃ W₀ a : ℕ, W = 3 ^ a * W₀ ∧ ¬ 3 ∣ W₀ ∧ 0 < W₀ ∧
        (BadF6 W₀ v₀ ∪ BadF6 W₀ v₁ ∪ BadF6 W₀ v₂ ∪ BadF6 W₀ v₃
          = Finset.range W₀)
        ∧ ovX6 W₀ v₀ v₁ v₂ v₃ ≤ ovX6 W v₀ v₁ v₂ v₃ := by
  intro W
  induction W using Nat.strong_induction_on with
  | _ W ih =>
    intro hW hfail
    by_cases h3 : 3 ∣ W
    · have hW3pos : 0 < W / 3 :=
        Nat.div_pos (Nat.le_of_dvd hW h3) (by norm_num)
      have hlt : W / 3 < W := Nat.div_lt_self hW (by norm_num)
      obtain ⟨W₀, a, hWeq, hnd, hpos, hfail0, hle⟩ :=
        ih (W / 3) hlt hW3pos (fail_descent_three hW h3 hfail)
      have hid := ovX6_eq_secOv3_add hW h3
        (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
      have hnn := secOv6_nonneg W (secMod3 W 0) v₀ v₁ v₂ v₃
      refine ⟨W₀, a + 1, ?_, hnd, hpos, hfail0, by omega⟩
      have e1 : W = 3 * (W / 3) := (Nat.mul_div_cancel' h3).symm
      rw [e1, hWeq, pow_succ]
      ring
    · exact ⟨W, 0, by simp, h3, hW, hfail, le_refl _⟩

/-- **平衡下降的终端形状**：平衡失败下降到终端层仍失败，
且终端 `ovX6` 受顶层记账约束 `3·ovX6(W₀) ≤ W`
（顶层 `3·ovX6(W) = W` + 沿链单调不增）。终端层
`3 ∤ W₀` 上无杀手可平衡（`three_dvd_W_of_ge6Of_eq_zero`
的逆否：乘积为零迫使 `3 ∣` 该层锚），与探针终端剖面
`n₀` 恒 0 一致。 -/
theorem balanced_descent_terminal {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hb : K5Balanced W v₀ v₁ v₂ v₃)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      = Finset.range W) :
    ∃ W₀ a : ℕ, W = 3 ^ a * W₀ ∧ ¬ 3 ∣ W₀ ∧ 0 < W₀ ∧
      (BadF6 W₀ v₀ ∪ BadF6 W₀ v₁ ∪ BadF6 W₀ v₂ ∪ BadF6 W₀ v₃
        = Finset.range W₀)
      ∧ 3 * ovX6 W₀ v₀ v₁ v₂ v₃ ≤ (W : ℤ) := by
  obtain ⟨W₀, a, hWeq, hnd, hpos, hfail0, hle⟩ :=
    fail_descent_terminal W hW hfail
  have hX := three_mul_ovX6_of_balanced hb ((antipodal6_fail_iff hW).mp hfail)
  exact ⟨W₀, a, hWeq, hnd, hpos, hfail0, by omega⟩

/-! ## 残差登记与装配接线 -/

/-- **B5 平衡子族放电残差（逐字登记，未证；里程碑 53 立项）**：
装配口径（`6 ∣ W`、`12 ≤ W`、杀手正性、锚极大性）下的平衡
失败构型满足 G6 并集界。`W = 6` 层不在面内：已由 M49
`w6_lonely_of_fail6` 放电（见 `balanced_lonely_at_six`）。
证据级支持：探针全量平衡失败（`w₄ ≤ 60`，37,349 例）的
并集裕量 `5W − |∪badG6|` 恒 ≥ 2 且随 `W` 增长
（`notes/probe_m53.py`）；但 singles 和恒 ≥ `5W`，裕量全
部来自坏集间重叠的联合分布——与不交层 `K5FiberOverlapS`
同族（计数-分布墙），本期逐字登记、不冒充关闭。
下降侧面已由本期 `fail_descent_terminal` /
`balanced_descent_terminal` 完全刻画：平衡失败 ⟺ 其
3-下降链存在且顶层 `3·ovX6 = W`；终端失败真实存在，
下降不产生放电，缺口只在本并集界。 -/
def K5OvBalancedDescent : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W → 6 ∣ W → 12 ≤ W →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      = Finset.range W →
    K5Balanced W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **平衡子族条件放电接线**：残差成立 ⟹ 装配口径下的
平衡失败构型有对径族之外的孤独时刻（经救援桥
`lonely_of_union_bound`）。 -/
theorem balanced_lonely_of_resid (hres : K5OvBalancedDescent)
    {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h6 : 6 ∣ W) (h12 : 12 ≤ W)
    (h0 : 0 < v₀) (h1 : 0 < v₁) (h2 : 0 < v₂) (h3 : 0 < v₃)
    (hm0 : 6 ∣ v₀ → v₀ < W) (hm1 : 6 ∣ v₁ → v₁ < W)
    (hm2 : 6 ∣ v₂ → v₂ < W) (hm3 : 6 ∣ v₃ → v₃ < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      = Finset.range W)
    (hb : K5Balanced W v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  lonely_of_union_bound hW
    (hres hW h6 h12 h0 h1 h2 h3 hm0 hm1 hm2 hm3 hfail hb)

/-- **基层接线（`W = 6`）**：`W = 6` 的失败构型（含全部
平衡构型——平衡假设在此层不需要）在正性 + 锚极大性
（`≤` 形）下由 M49 的 `w6_lonely_of_fail6` 直接放电。
故残差 `K5OvBalancedDescent` 的面从 `12 ≤ W` 起。 -/
theorem balanced_lonely_at_six {v₀ v₁ v₂ v₃ : ℕ}
    (h0 : 0 < v₀) (h1 : 0 < v₁) (h2 : 0 < v₂) (h3 : 0 < v₃)
    (hm0 : 6 ∣ v₀ → v₀ ≤ 6) (hm1 : 6 ∣ v₁ → v₁ ≤ 6)
    (hm2 : 6 ∣ v₂ → v₂ ≤ 6) (hm3 : 6 ∣ v₃ → v₃ ≤ 6)
    (hfail : K5FailEq 6 v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((6 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  w6_lonely_of_fail6 rfl (show (6 : ℕ) < 12 by norm_num)
    h0 h1 h2 h3 hm0 hm1 hm2 hm3 hfail

end LonelyRunner
