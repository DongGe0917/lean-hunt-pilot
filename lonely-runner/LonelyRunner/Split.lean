/-
# Lonely Runner — H2 按 k 拆分（里程碑 2）

把 `H2`（进展-01.md §1.2 的站内陈述）按运动跑者数 `k = 3, 4, 5, 6, 7` 拆成
五个独立子目标 `H2_3 … H2_7`，并给出两种粒度的拼合引理（全部已证、无 sorry）：

- 细粒度：`H2_3 ∧ … ∧ H2_7 → H2`（`h2_of_parts`），且 `H2 ↔ ∀ k ∈ [3, 7], H2k k`
  （`h2_iff_forall_h2k`）；
- C3 退路粒度：`H2_le6`（`k ≤ 6` 的合取）与 `H2_k7` 分开推进、最后拼合
  （`h2_of_le6_k7`）。

另附全称整数情形的按 k 版本 `IntegerCaseK` 及其蕴含 `H2k` 的引理，
与里程碑 1 的 `integerCase_implies_h2` 对齐。
-/

import LonelyRunner.Statement
import Mathlib.Tactic.IntervalCases

namespace LonelyRunner

/-- H2 的按 k 本体：固定运动跑者数 `k`，前提与结论与站内 `H2` 逐字相同，
只是不再自带 `3 ≤ k ≤ 7` 的范围条件（范围由拼合引理负责）。 -/
def H2k (k : ℕ) : Prop :=
  ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

/-- 子目标：k = 3（4 名跑者）。 -/
def H2_3 : Prop := H2k 3

/-- 子目标：k = 4（5 名跑者）。 -/
def H2_4 : Prop := H2k 4

/-- 子目标：k = 5（6 名跑者）。 -/
def H2_5 : Prop := H2k 5

/-- 子目标：k = 6（7 名跑者，Barajas–Serra 2008 的层）。 -/
def H2_6 : Prop := H2k 6

/-- 子目标：k = 7（8 名跑者，本线最重的一层，见进展-02.md 的 C2 论证）。 -/
def H2_7 : Prop := H2k 7

/-- C3 退路的低阶合取：`3 ≤ k ≤ 6` 的全部子目标。 -/
def H2_le6 : Prop := ∀ k : ℕ, 3 ≤ k → k ≤ 6 → H2k k

/-- C3 退路的高阶单件：`k = 7` 子目标（即 `H2_7`）。 -/
def H2_k7 : Prop := H2k 7

/-- 拆分等价：`H2` 当且仅当每个 `3 ≤ k ≤ 7` 的 `H2k k`。定义展开即得。 -/
theorem h2_iff_forall_h2k : H2 ↔ ∀ k : ℕ, 3 ≤ k → k ≤ 7 → H2k k := Iff.rfl

/-- 细粒度拼合：五个子目标齐了即得 `H2`。 -/
theorem h2_of_parts (h3 : H2_3) (h4 : H2_4) (h5 : H2_5) (h6 : H2_6) (h7 : H2_7) :
    H2 := by
  intro k hk3 hk7 w hpos hmono hgcd hi hii
  interval_cases k
  · exact h3 w hpos hmono hgcd hi hii
  · exact h4 w hpos hmono hgcd hi hii
  · exact h5 w hpos hmono hgcd hi hii
  · exact h6 w hpos hmono hgcd hi hii
  · exact h7 w hpos hmono hgcd hi hii

/-- C3 粒度拼合：`H2_le6` 与 `H2_k7` 拼成 `H2`。 -/
theorem h2_of_le6_k7 (hle : H2_le6) (h7 : H2_k7) : H2 := by
  intro k hk3 hk7 w hpos hmono hgcd hi hii
  by_cases hk6 : k ≤ 6
  · exact hle k hk3 hk6 w hpos hmono hgcd hi hii
  · have hk : k = 7 := by omega
    subst hk
    exact h7 w hpos hmono hgcd hi hii

/-- 全称整数情形的按 k 版本：与 `H2k` 同前提但去掉额外假设 (i)(ii)。 -/
def IntegerCaseK (k : ℕ) : Prop :=
  ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

/-- 已证（无 sorry）：按 k 的全称整数情形蕴含按 k 的 H2——额外假设只收窄范围。 -/
theorem integerCaseK_implies_h2k {k : ℕ} (h : IntegerCaseK k) : H2k k := by
  intro w hpos hmono hgcd _ _
  exact h w hpos hmono hgcd

/-- 已证（无 sorry）：里程碑 1 的全称整数情形 `IntegerCase` 逐 k 蕴含 `H2k k`。 -/
theorem integerCase_implies_h2k (h : IntegerCase) {k : ℕ} (hk3 : 3 ≤ k) (hk7 : k ≤ 7) :
    H2k k :=
  integerCaseK_implies_h2k (h k hk3 hk7)

end LonelyRunner
