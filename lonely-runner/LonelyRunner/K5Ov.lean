/-
# Lonely Runner — k=5 交叠层骨架（里程碑 48）

对应进展-48.md §3：交叠失败（失败 ∧ `1 ≤ X`）的分支骨架，
平行 k=4 的 residual 链做法（K4V14 等）。普查口径见进展-48 §1
（`w₄ ≤ 60`：交叠失败 91,744 例，分支份额 B1 14.7% / B2 3.1% /
B3 30.0% / B4 6.7% / B5 45.5%，探针级）。

- `ovX6`：重叠组合 `X = Σpairs − Σtriples + quad`（K5FailEq 左边）；
  `pairSum6` / `tripSum6` / `quadCard6`：其 ℕ 分量；
- `ovX6_eq_sum_sub_union`：容斥恒等式 `X = Σ|BadF6| − |并|`（无条件）；
- `ovX6_nonneg_of_fail`：失败 ⟹ `0 ≤ X`；
- `pair_card_le_ovX6_of_fail`：失败下任一对交基数 `≤ X`——
  故失败 ∧ `X = 0` ⟹ 两两交全空（`pairSum6_eq_zero_of_ovX6_eq_zero_of_fail`，
  与 M43 不交层假设面逐字衔接）；
- 五分支 Prop（逐字）：`K5OvSmall`（`W < 12`，装配口径即 `W = 6`）、
  `K5OvQuad`（`quad ≥ 1`，有四重点）、`K5OvTri`（`quad = 0 ∧
  Σtriples ≥ 1`，有三重点无四重点）、`K5OvPairCarr`（`Σtriples = 0 ∧`
  有载体，纯两两带载体）、`K5OvPair`（`Σtriples = 0 ∧` 无载体，纯两两）；
  载体谓词 `K5OvCarrier`（`∃i, gᵢ·e6Of = −2W`，即该杀手坏集为空）；
- `overlap_fail_cases`：失败 ∧ `1 ≤ X` ⟹ 五分支析取；
- `fail_cases_v1`：失败 ⟹ `X = 0 ∨` 五分支（k=5 v1 骨架：
  第一支即 M43 不交层，其余五支为交叠层）。
-/

import LonelyRunner.K5Disj

namespace LonelyRunner

open Finset

/-! ## 重叠组合与分量 -/

/-- 重叠组合 `X`（`K5FailEq` 左边的容斥修正量，ℤ）。 -/
def ovX6 (W v₀ v₁ v₂ v₃ : ℕ) : ℤ :=
  ((((BadF6 W v₀ ∩ BadF6 W v₁).card : ℤ)
        + ((BadF6 W v₀ ∩ BadF6 W v₂).card : ℤ)
        + ((BadF6 W v₀ ∩ BadF6 W v₃).card : ℤ)
        + ((BadF6 W v₁ ∩ BadF6 W v₂).card : ℤ)
        + ((BadF6 W v₁ ∩ BadF6 W v₃).card : ℤ)
        + ((BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ))
      - (((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂).card : ℤ)
        + ((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₃).card : ℤ)
        + ((BadF6 W v₀ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ)
        + ((BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ))
      + ((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ))

/-- 两两交基数之和（ℕ）。 -/
def pairSum6 (W v₀ v₁ v₂ v₃ : ℕ) : ℕ :=
  (BadF6 W v₀ ∩ BadF6 W v₁).card + (BadF6 W v₀ ∩ BadF6 W v₂).card
    + (BadF6 W v₀ ∩ BadF6 W v₃).card + (BadF6 W v₁ ∩ BadF6 W v₂).card
    + (BadF6 W v₁ ∩ BadF6 W v₃).card + (BadF6 W v₂ ∩ BadF6 W v₃).card

/-- 三重交基数之和（ℕ）。 -/
def tripSum6 (W v₀ v₁ v₂ v₃ : ℕ) : ℕ :=
  (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂).card
    + (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₃).card
    + (BadF6 W v₀ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card
    + (BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card

/-- 四重交基数（ℕ）。 -/
def quadCard6 (W v₀ v₁ v₂ v₃ : ℕ) : ℕ :=
  (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card

/-- `K5FailEq` 以 `ovX6` 重述（定义逐字展开）。 -/
theorem k5FailEq_iff_ovX6 (W v₀ v₁ v₂ v₃ : ℕ) :
    K5FailEq W v₀ v₁ v₂ v₃ ↔
      6 * ovX6 W v₀ v₁ v₂ v₃ = 2 * (W : ℤ) + (v₀.gcd W : ℤ) * e6Of W v₀
        + (v₁.gcd W : ℤ) * e6Of W v₁ + (v₂.gcd W : ℤ) * e6Of W v₂
        + (v₃.gcd W : ℤ) * e6Of W v₃ :=
  Iff.rfl

/-- `ovX6` 的分量展开。 -/
theorem ovX6_eq (W v₀ v₁ v₂ v₃ : ℕ) :
    ovX6 W v₀ v₁ v₂ v₃ = (pairSum6 W v₀ v₁ v₂ v₃ : ℤ)
      - (tripSum6 W v₀ v₁ v₂ v₃ : ℤ) + (quadCard6 W v₀ v₁ v₂ v₃ : ℤ) := by
  unfold ovX6 pairSum6 tripSum6 quadCard6
  push_cast
  ring

/-! ## 容斥恒等式与 X 的符号 -/

/-- **容斥恒等式**：`X = Σ|BadF6| − |并|`（无条件；两次三集容斥，
与 `antipodal6_fail_iff` 同款构件）。 -/
theorem ovX6_eq_sum_sub_union (W v₀ v₁ v₂ v₃ : ℕ) :
    ovX6 W v₀ v₁ v₂ v₃
      = (((BadF6 W v₀).card : ℤ) + ((BadF6 W v₁).card : ℤ)
          + ((BadF6 W v₂).card : ℤ) + ((BadF6 W v₃).card : ℤ))
        - ((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃).card : ℤ) := by
  have h3a := card_union_three_int (BadF6 W v₀) (BadF6 W v₁) (BadF6 W v₂)
  have h3b := card_union_three_int (BadF6 W v₀ ∩ BadF6 W v₃) (BadF6 W v₁ ∩ BadF6 W v₃)
    (BadF6 W v₂ ∩ BadF6 W v₃)
  have c1 := Finset.card_union_add_card_inter
    (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂) (BadF6 W v₃)
  have e1 : (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂) ∩ BadF6 W v₃
      = (BadF6 W v₀ ∩ BadF6 W v₃) ∪ (BadF6 W v₁ ∩ BadF6 W v₃)
        ∪ (BadF6 W v₂ ∩ BadF6 W v₃) := by
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right]
  have e2 : (BadF6 W v₀ ∩ BadF6 W v₃) ∩ (BadF6 W v₁ ∩ BadF6 W v₃)
      = BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₃ := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩
  have e3 : (BadF6 W v₀ ∩ BadF6 W v₃) ∩ (BadF6 W v₂ ∩ BadF6 W v₃)
      = BadF6 W v₀ ∩ BadF6 W v₂ ∩ BadF6 W v₃ := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩
  have e4 : (BadF6 W v₁ ∩ BadF6 W v₃) ∩ (BadF6 W v₂ ∩ BadF6 W v₃)
      = BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃ := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩
  have e5 : (BadF6 W v₀ ∩ BadF6 W v₃) ∩ (BadF6 W v₁ ∩ BadF6 W v₃)
        ∩ (BadF6 W v₂ ∩ BadF6 W v₃)
      = BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃ := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, -⟩⟩, ⟨h4, -⟩⟩
      exact ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
    · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
      exact ⟨⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩, ⟨h4, h2⟩⟩
  rw [e1] at c1
  rw [e5, e2, e3, e4] at h3b
  unfold ovX6
  omega

/-- 失败 ⟹ `0 ≤ X`（`X = Σ|BadF6| − W` 且并集基数 ≤ 基数和）。 -/
theorem ovX6_nonneg_of_fail {W v₀ v₁ v₂ v₃ : ℕ}
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W) :
    0 ≤ ovX6 W v₀ v₁ v₂ v₃ := by
  have hU := ovX6_eq_sum_sub_union W v₀ v₁ v₂ v₃
  rw [hfail, Finset.card_range] at hU
  have u1 := Finset.card_union_le (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂) (BadF6 W v₃)
  have u2 := Finset.card_union_le (BadF6 W v₀ ∪ BadF6 W v₁) (BadF6 W v₂)
  have u3 := Finset.card_union_le (BadF6 W v₀) (BadF6 W v₁)
  rw [hfail, Finset.card_range] at u1
  omega

/-- 四集一般引理：任一指定对的交基数 ≤ `Σ单 − |并|`（ℤ）。
机制：`|并| ≤ |A∪B| + |C| + |D| = Σ单 − |A∩B|`。 -/
theorem pair_card_le_sum_sub_union (A B C D : Finset ℕ) :
    ((A ∩ B).card : ℤ)
      ≤ (((A.card : ℤ) + (B.card : ℤ)) + (C.card : ℤ) + (D.card : ℤ))
        - ((A ∪ B ∪ C ∪ D).card : ℤ) := by
  have h1 : (A ∪ B ∪ C ∪ D).card ≤ (A ∪ B).card + C.card + D.card := by
    refine le_trans (Finset.card_union_le _ _) ?_
    have h := Finset.card_union_le (A ∪ B) C
    omega
  have h2 := Finset.card_union_add_card_inter A B
  have h1' : ((A ∪ B ∪ C ∪ D).card : ℤ)
      ≤ (((A ∪ B).card : ℤ) + (C.card : ℤ) + (D.card : ℤ)) := by exact_mod_cast h1
  have h2' : ((A ∪ B).card : ℤ) + ((A ∩ B).card : ℤ)
      = (A.card : ℤ) + (B.card : ℤ) := by exact_mod_cast h2
  omega

/-- 失败下任一对交基数 `≤ X`：六对逐对陈述（每对经
`pair_card_le_sum_sub_union` 的相应置换 + 并集交换律接线）。 -/
theorem pair_cards_le_ovX6_of_fail {W v₀ v₁ v₂ v₃ : ℕ}
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W) :
    ((BadF6 W v₀ ∩ BadF6 W v₁).card : ℤ) ≤ ovX6 W v₀ v₁ v₂ v₃
    ∧ ((BadF6 W v₀ ∩ BadF6 W v₂).card : ℤ) ≤ ovX6 W v₀ v₁ v₂ v₃
    ∧ ((BadF6 W v₀ ∩ BadF6 W v₃).card : ℤ) ≤ ovX6 W v₀ v₁ v₂ v₃
    ∧ ((BadF6 W v₁ ∩ BadF6 W v₂).card : ℤ) ≤ ovX6 W v₀ v₁ v₂ v₃
    ∧ ((BadF6 W v₁ ∩ BadF6 W v₃).card : ℤ) ≤ ovX6 W v₀ v₁ v₂ v₃
    ∧ ((BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ) ≤ ovX6 W v₀ v₁ v₂ v₃ := by
  have hU := ovX6_eq_sum_sub_union W v₀ v₁ v₂ v₃
  have b01 := pair_card_le_sum_sub_union (BadF6 W v₀) (BadF6 W v₁) (BadF6 W v₂) (BadF6 W v₃)
  have e02 : BadF6 W v₀ ∪ BadF6 W v₂ ∪ BadF6 W v₁ ∪ BadF6 W v₃
      = BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ := by
    ext x; simp only [Finset.mem_union]; tauto
  have b02 := pair_card_le_sum_sub_union (BadF6 W v₀) (BadF6 W v₂) (BadF6 W v₁) (BadF6 W v₃)
  rw [e02] at b02
  have e03 : BadF6 W v₀ ∪ BadF6 W v₃ ∪ BadF6 W v₁ ∪ BadF6 W v₂
      = BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ := by
    ext x; simp only [Finset.mem_union]; tauto
  have b03 := pair_card_le_sum_sub_union (BadF6 W v₀) (BadF6 W v₃) (BadF6 W v₁) (BadF6 W v₂)
  rw [e03] at b03
  have e12 : BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₀ ∪ BadF6 W v₃
      = BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ := by
    ext x; simp only [Finset.mem_union]; tauto
  have b12 := pair_card_le_sum_sub_union (BadF6 W v₁) (BadF6 W v₂) (BadF6 W v₀) (BadF6 W v₃)
  rw [e12] at b12
  have e13 : BadF6 W v₁ ∪ BadF6 W v₃ ∪ BadF6 W v₀ ∪ BadF6 W v₂
      = BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ := by
    ext x; simp only [Finset.mem_union]; tauto
  have b13 := pair_card_le_sum_sub_union (BadF6 W v₁) (BadF6 W v₃) (BadF6 W v₀) (BadF6 W v₂)
  rw [e13] at b13
  have e23 : BadF6 W v₂ ∪ BadF6 W v₃ ∪ BadF6 W v₀ ∪ BadF6 W v₁
      = BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ := by
    ext x; simp only [Finset.mem_union]; tauto
  have b23 := pair_card_le_sum_sub_union (BadF6 W v₂) (BadF6 W v₃) (BadF6 W v₀) (BadF6 W v₁)
  rw [e23] at b23
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- 失败 ∧ `X = 0` ⟹ 两两交全空——与 M43 不交层
（`sum_e6Of_eq_neg_two_mul_of_disjoint_fail` 的假设面）逐字衔接。 -/
theorem pairSum6_eq_zero_of_ovX6_eq_zero_of_fail {W v₀ v₁ v₂ v₃ : ℕ}
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (hX0 : ovX6 W v₀ v₁ v₂ v₃ = 0) :
    pairSum6 W v₀ v₁ v₂ v₃ = 0 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := pair_cards_le_ovX6_of_fail hfail
  unfold pairSum6
  omega

/-! ## 五分支（逐字 Prop） -/

/-- 分支 B1（小 W）：`W < 12`。装配口径下锚 `6 ∣ W`，即 `W = 6`；
普查份额 13,500 / 91,744 = 14.7%（`w₄ ≤ 60`），且该层 `X = 2` 恒成立
（探针级，进展-48 §1）。 -/
def K5OvSmall (W v₀ v₁ v₂ v₃ : ℕ) : Prop := W < 12

/-- 分支 B2（有四重点）：四重交非空。普查份额 2,846 / 91,744 = 3.1%。
四重交基数被 `gcd(g₀,g₁,g₂,g₃)` 型量子整除（M40 `gcd_dvd_overlap6_quad_card`）。 -/
def K5OvQuad (W v₀ v₁ v₂ v₃ : ℕ) : Prop := 1 ≤ quadCard6 W v₀ v₁ v₂ v₃

/-- 分支 B3（有三重点、无四重点）：`quad = 0 ∧ Σtriples ≥ 1`
（等价于重数剖面 `Ω₃ ≥ 1 ∧ Ω₄ = 0`，因 `Σtriples = Ω₃ + 4Ω₄`）。
普查份额 27,481 / 91,744 = 30.0%。 -/
def K5OvTri (W v₀ v₁ v₂ v₃ : ℕ) : Prop :=
  quadCard6 W v₀ v₁ v₂ v₃ = 0 ∧ 1 ≤ tripSum6 W v₀ v₁ v₂ v₃

/-- 载体谓词：某杀手乘积 `= −2W`（等价于其坏集为空，M43
`badF6_eq_empty_of_carrier`）。 -/
def K5OvCarrier (W v₀ v₁ v₂ v₃ : ℕ) : Prop :=
  (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ)
    ∨ (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ)
    ∨ (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ)
    ∨ (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ)

/-- 分支 B4（纯两两带载体）：`Σtriples = 0`（蕴含 `quad = 0`，纯两两
重叠）∧ 有载体。普查份额 6,156 / 91,744 = 6.7%；普查内载体只出现
在本分支（重数类交叉表，探针级）。 -/
def K5OvPairCarr (W v₀ v₁ v₂ v₃ : ℕ) : Prop :=
  tripSum6 W v₀ v₁ v₂ v₃ = 0 ∧ K5OvCarrier W v₀ v₁ v₂ v₃

/-- 分支 B5（纯两两无载体）：`Σtriples = 0 ∧` 无载体——交叠层最大分支。
普查份额 41,761 / 91,744 = 45.5%。其放电需要纯两两层的重叠下界，
即 K5-1 墙的本体所在（进展-48 §4）。 -/
def K5OvPair (W v₀ v₁ v₂ v₃ : ℕ) : Prop :=
  tripSum6 W v₀ v₁ v₂ v₃ = 0 ∧ ¬ K5OvCarrier W v₀ v₁ v₂ v₃

/-! ## 骨架定理 -/

/-- **交叠层分支骨架**：失败 ∧ `1 ≤ X` ⟹ 五分支析取。
证明为纯情形分拆（`W` 小 / quad / Σtriples / 载体四层 by_cases），
分支的难度分级见进展-48 §4。 -/
theorem overlap_fail_cases {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (hX : 1 ≤ ovX6 W v₀ v₁ v₂ v₃) :
    K5OvSmall W v₀ v₁ v₂ v₃ ∨ K5OvQuad W v₀ v₁ v₂ v₃ ∨ K5OvTri W v₀ v₁ v₂ v₃
      ∨ K5OvPairCarr W v₀ v₁ v₂ v₃ ∨ K5OvPair W v₀ v₁ v₂ v₃ := by
  by_cases hsmall : W < 12
  · exact Or.inl hsmall
  · by_cases hquad : 1 ≤ quadCard6 W v₀ v₁ v₂ v₃
    · exact Or.inr (Or.inl hquad)
    · have hq0 : quadCard6 W v₀ v₁ v₂ v₃ = 0 := by omega
      by_cases htrip : 1 ≤ tripSum6 W v₀ v₁ v₂ v₃
      · exact Or.inr (Or.inr (Or.inl ⟨hq0, htrip⟩))
      · have ht0 : tripSum6 W v₀ v₁ v₂ v₃ = 0 := by omega
        by_cases hcarr : K5OvCarrier W v₀ v₁ v₂ v₃
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht0, hcarr⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht0, hcarr⟩)))

/-- **k=5 v1 骨架**：失败 ⟹ `X = 0`（M43 不交层；且由
`pairSum6_eq_zero_of_ovX6_eq_zero_of_fail` 知此时两两交全空）
∨ 交叠五分支。 -/
theorem fail_cases_v1 {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W) :
    ovX6 W v₀ v₁ v₂ v₃ = 0
      ∨ (K5OvSmall W v₀ v₁ v₂ v₃ ∨ K5OvQuad W v₀ v₁ v₂ v₃ ∨ K5OvTri W v₀ v₁ v₂ v₃
        ∨ K5OvPairCarr W v₀ v₁ v₂ v₃ ∨ K5OvPair W v₀ v₁ v₂ v₃) := by
  rcases (ovX6_nonneg_of_fail hfail).eq_or_lt with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr (overlap_fail_cases hW hfail (by omega))

end LonelyRunner
