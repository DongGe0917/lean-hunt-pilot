/-
# Lonely Runner — 陈述层（里程碑 1：陈述落地）

本文件只做「陈述」：母题、站内约化步 H2、以及我们自拟的整数情形全称陈述，
三者之间的一个已证蕴含。H2 本体在本里程碑以 `sorry` 占位（见 `h2_placeholder`），
**占位不计入任何成果**；其公理状态由 `AxiomsCheck.lean` 如实打印。

来源（2026-11-30 只读核对，未注册/未提交）：
- 母题与 H2 题面：lefttosolve.com 公开问题页
  `LonelyRunnerConjecture.lonely_runner_conjecture` 及其约化步页 `...R1.H2`。
- 母题上游：formal-conjectures `FormalConjectures/Wikipedia/LonelyRunnerConjecture.lean:39`
  （站内题面页标注）。
-/

import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Algebra.GCDMonoid.Finset

namespace LonelyRunner

/-- 母题（Lonely Runner 猜想本体，开放问题）——站内题面逐字转录，仅作对照锚点，
本工程不声称证明它。`speed` 为嵌入（速度两两不同），`lonely r t` 由 `lonely_def`
定义为跑者 `r` 在时刻 `t` 与所有其他跑者的圆周距离 ≥ 1/n。 -/
theorem lonely_runner_conjecture (n : ℕ)
    (speed : Fin n ↪ ℝ) (lonely : Fin n → ℝ → Prop)
    (lonely_def :
      ∀ r t, lonely r t ↔
        ∀ r2 : Fin n, r2 ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / n)
    (r : Fin n) : ∃ t ≥ 0, lonely r t := by
  sorry

/-- 站内约化 R1 的假设 H2（站内步页 ID 以 `R1.H2` 计；母题页标题作
「Reduction R1 · 4 hypotheses」）——逐字转录站内 `def H2 : Prop`。

读法：k 个正整数速度（3 ≤ k ≤ 7），严格递增、整体 gcd 为 1，且额外满足
  (i)  某个速度被 k+1 整除；
  (ii) 存在相邻下标 i, j（j = i+1 且 j 不是最后一个）使 (k-1) * w j < 2 * k * w i；
结论：存在 t ≥ 0 使每个 t * w i 在单位圆上到 0 的距离 ≥ 1/(k+1)
（即 k 个运动跑者 + 1 个静止跑者的 (k+1) 跑者孤独时刻）。 -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → k ≤ 7 → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    (∃ i : Fin k, (k + 1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k - 1) * w j < 2 * k * w i) →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

/-- 我们自拟的「整数情形全称陈述」：与 H2 同前提但**去掉**额外假设 (i)(ii)。
它对应文献已知定理在 3 ≤ k ≤ 7 的整数速度切片（k ≤ 6：Barajas–Serra 2008；
k = 7：Rosenfeld 2025 计算机辅助）。此定义是我们为审计对齐而写，非站内原文。 -/
def IntegerCase : Prop :=
  ∀ (k : ℕ), 3 ≤ k → k ≤ 7 → ∀ (w : Fin k → ℕ),
    (∀ i : Fin k, 0 < w i) →
    StrictMono w →
    Finset.univ.gcd w = 1 →
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k + 1 : ℕ) : ℝ)

/-- 已证（无 sorry）：全称整数情形蕴含 H2——H2 的两条额外假设只是收窄了
适用范围。此引理把审计结论「H2 是已知整数切片的子情形」落成机器可检的事实。 -/
theorem integerCase_implies_h2 (h : IntegerCase) : H2 := by
  intro k hk3 hk7 w hpos hmono hgcd _ _
  exact h k hk3 hk7 w hpos hmono hgcd

/-- ⚠ **占位，非成果**：里程碑 1 只要求 H2 陈述编译通过；证明在后续里程碑。
本定理经 `sorry` 闭合，`#print axioms` 将如实显示 `sorryAx`（见 AxiomsCheck.lean
与 进展-01.md 的公理口径说明）。 -/
theorem h2_placeholder : H2 := by
  sorry

/-- 基础设施引理（已证，后续里程碑的桥）：单位圆上到 0 的距离等于到最近整数的
距离 `|x - round x|`。由 `UnitAddCircle.norm_eq` 与 `dist_eq_norm` 直接得到。 -/
theorem dist_zero_eq_abs_sub_round (x : ℝ) :
    dist ((x : ℝ) : UnitAddCircle) 0 = |x - round x| := by
  rw [dist_eq_norm, sub_zero]
  exact UnitAddCircle.norm_eq

end LonelyRunner
