/-
# Lonely Runner — k=5 果实 7：S 族救援残差的证伪与修正（里程碑 44）

对应进展-44.md。M43 登记的 S 族救援残差 `K5RescueS`（`K5Disj.lean`）
经探针完备口径测绘发现**逐字为假**：反例族
`(v₀, v₁, v₂, v₃) = (3W, 1, 3W−2, 3W−1)`（`6 ∣ W`）满足其全部
假设（不交失败 + 乘积 `(−2W, 0, 0, 0)`），但 G6 并集基数恰 `= 5W`，
裕量 0（探针 `probe_m44b` Part B 对 `6∣W≤60` 逐项核验；
Part A 完备口径下裕量 0 构型的载体剩余类恰为 `3W`，无一例外）。

本文件：
- `not_K5RescueS`：以 W=6 实例 `(18, 1, 16, 17)` 内核 `decide`
  证伪原残差（机器可检的硬事实，非探针级）；
- `K5RescueS'`：**修正版残差**（逐字登记，未证）——补上装配语境
  实际提供的两条假设：`6 ∣ W` 与**锚极大性**（每名杀手
  `6 ∣ v → v < W`；装配中锚是最大 6 倍数速度，见
  `anchor_killer_maximal`），及杀手正性。探针口径下修正版
  最小裕量恰 `W/3`（W∈{6,12,18,24} 完备口径 + 普查 ≤42）。
- `gcd_ne_W_of_maximal`：极大性 ⟹ 任何杀手 `gcd(v, W) ≠ W`
  （载体 `W' = 1` 层整体排除——裕量 0 构型全在该层）；
- `anchor_killer_maximal`：装配层接线——`StrictMono w` 下
  四名杀手（`killerA5..D5`）自动满足极大性假设；
- `s_type_lonely_of_K5RescueS'`：修正版残差 ⟹ S 型放电
  （经 M43 的 `lonely_of_union_bound`），放电链只缺 `K5RescueS'`
  本身。
-/

import LonelyRunner.K5Disj

namespace LonelyRunner

open Finset

/-- **原 S 族残差 `K5RescueS` 为假**：W=6、杀手 `(18, 1, 16, 17)`
满足其全部假设（不交失败、乘积 `(−12, 0, 0, 0)`），但 G6 并集
基数恰 30 = 5W，并集界不成立。全部事实由内核 `decide` 判定。
反例的形状：载体 `18 = 3W` 本身是被 6 整除且大于锚 W 的速度——
装配语境中锚取最大 6 倍数速度，此构型不会出现（见
`K5RescueS'` 的极大性假设）。 -/
theorem not_K5RescueS : ¬ K5RescueS := by
  intro h
  have hub := h (W := 6) (v₀ := 18) (v₁ := 1) (v₂ := 16) (v₃ := 17)
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hnb : ¬ K5UnionBound 6 18 1 16 17 := by
    unfold K5UnionBound
    decide
  exact hnb hub

/-- **修正版 S 族救援残差（逐字登记，未证）**：在 M43 原残差的
假设面上补装配语境实际提供的三组假设——`6 ∣ W`（锚被 6 整除）、
杀手正性、**锚极大性**（`6 ∣ vᵢ → vᵢ < W`，装配中锚为最大
6 倍数速度，`anchor_killer_maximal` 已证装配自动满足）。
原残差的反例族 `(3W, 1, 3W−2, 3W−1)` 被极大性排除
（`6 ∣ 3W` 且 `3W > W`）。探针口径：本陈述在 W∈{6,12,18,24}
剩余类完备口径与 w₄≤42 普查口径下全量成立，最小裕量恰 `W/3`
（`probe_m44/44b/44c`，双跑一致）。 -/
def K5RescueS' : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W → 6 ∣ W →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    (BadF6 W v₀ ∩ BadF6 W v₁).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₂ ∩ BadF6 W v₃).card = 0 →
    (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) →
    (v₁.gcd W : ℤ) * e6Of W v₁ = 0 →
    (v₂.gcd W : ℤ) * e6Of W v₂ = 0 →
    (v₃.gcd W : ℤ) * e6Of W v₃ = 0 →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **极大性排除载体 `W' = 1` 层**：`6 ∣ W` 且杀手满足极大性
（`6 ∣ v → v < W`）与正性时，`gcd(v, W) ≠ W`，即 `W' ≠ 1`。
探针完备口径下全部裕量 0 构型的载体都在 `W' = 1` 层
（载体剩余类恰 `3W`），本引理把该层整体排除。 -/
theorem gcd_ne_W_of_maximal {W v : ℕ} (_hW : 0 < W) (h6W : 6 ∣ W)
    (hv : 0 < v) (hmax : 6 ∣ v → v < W) :
    v.gcd W ≠ W := by
  intro hg
  have hdvd : W ∣ v := hg ▸ Nat.gcd_dvd_left v W
  have h6v : 6 ∣ v := h6W.trans hdvd
  have hlt : v < W := hmax h6v
  have hle : W ≤ v := Nat.le_of_dvd hv hdvd
  omega

/-- **装配层极大性接线**：`w` 严格递增时，四名杀手
（`killerA5..D5 w`）对锚 `W = w (anchorIdx5 w)` 自动满足
极大性假设 `6 ∣ v → v < W`。机制：锚是自上而下第一个被 6
整除的下标——锚之上的杀手不被 6 整除（假设空真），锚之下的
杀手由严格递增小于锚。逐分支与 `h2_5_outside_gap` 的锚点
定值同款。 -/
theorem anchor_killer_maximal (w : Fin 5 → ℕ) (hmono : StrictMono w) :
    (6 ∣ w (killerA5 w) → w (killerA5 w) < w (anchorIdx5 w)) ∧
    (6 ∣ w (killerB5 w) → w (killerB5 w) < w (anchorIdx5 w)) ∧
    (6 ∣ w (killerC5 w) → w (killerC5 w) < w (anchorIdx5 w)) ∧
    (6 ∣ w (killerD5 w) → w (killerD5 w) < w (anchorIdx5 w)) := by
  by_cases h4 : (5 + 1) ∣ w 4
  · have ha : anchorIdx5 w = 4 := by unfold anchorIdx5; rw [if_pos h4]
    have hA : killerA5 w = 0 := by unfold killerA5; rw [if_pos h4]
    have hB : killerB5 w = 1 := by unfold killerB5; rw [if_pos h4]
    have hC : killerC5 w = 2 := by unfold killerC5; rw [if_pos h4]
    have hD : killerD5 w = 3 := by unfold killerD5; rw [if_pos h4]
    rw [hA, hB, hC, hD, ha]
    exact ⟨fun _ => hmono (by decide), fun _ => hmono (by decide),
      fun _ => hmono (by decide), fun _ => hmono (by decide)⟩
  · by_cases h3 : (5 + 1) ∣ w 3
    · have ha : anchorIdx5 w = 3 := by unfold anchorIdx5; rw [if_neg h4, if_pos h3]
      have hA : killerA5 w = 0 := by unfold killerA5; rw [if_neg h4, if_pos h3]
      have hB : killerB5 w = 1 := by unfold killerB5; rw [if_neg h4, if_pos h3]
      have hC : killerC5 w = 2 := by unfold killerC5; rw [if_neg h4, if_pos h3]
      have hD : killerD5 w = 4 := by unfold killerD5; rw [if_neg h4, if_pos h3]
      rw [hA, hB, hC, hD, ha]
      exact ⟨fun _ => hmono (by decide), fun _ => hmono (by decide),
        fun _ => hmono (by decide), fun h => absurd h h4⟩
    · by_cases h2 : (5 + 1) ∣ w 2
      · have ha : anchorIdx5 w = 2 := by
          unfold anchorIdx5; rw [if_neg h4, if_neg h3, if_pos h2]
        have hA : killerA5 w = 0 := by
          unfold killerA5; rw [if_neg h4, if_neg h3, if_pos h2]
        have hB : killerB5 w = 1 := by
          unfold killerB5; rw [if_neg h4, if_neg h3, if_pos h2]
        have hC : killerC5 w = 3 := by
          unfold killerC5; rw [if_neg h4, if_neg h3, if_pos h2]
        have hD : killerD5 w = 4 := by
          unfold killerD5; rw [if_neg h4, if_neg h3, if_pos h2]
        rw [hA, hB, hC, hD, ha]
        exact ⟨fun _ => hmono (by decide), fun _ => hmono (by decide),
          fun h => absurd h h3, fun h => absurd h h4⟩
      · by_cases h1 : (5 + 1) ∣ w 1
        · have ha : anchorIdx5 w = 1 := by
            unfold anchorIdx5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          have hA : killerA5 w = 0 := by
            unfold killerA5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          have hB : killerB5 w = 2 := by
            unfold killerB5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          have hC : killerC5 w = 3 := by
            unfold killerC5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          have hD : killerD5 w = 4 := by
            unfold killerD5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          rw [hA, hB, hC, hD, ha]
          exact ⟨fun _ => hmono (by decide), fun h => absurd h h2,
            fun h => absurd h h3, fun h => absurd h h4⟩
        · have ha : anchorIdx5 w = 0 := by
            unfold anchorIdx5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          have hA : killerA5 w = 1 := by
            unfold killerA5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          have hB : killerB5 w = 2 := by
            unfold killerB5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          have hC : killerC5 w = 3 := by
            unfold killerC5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          have hD : killerD5 w = 4 := by
            unfold killerD5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          rw [hA, hB, hC, hD, ha]
          exact ⟨fun h => absurd h h1, fun h => absurd h h2,
            fun h => absurd h h3, fun h => absurd h h4⟩

/-- **S 型放电接线（修正版）**：修正版残差 `K5RescueS'` 一旦
成立，S 型不交失败构型（指标 0 为载体代表，假设面与
`K5RescueS'` 逐字同款）即经 M43 救援接线放电为孤独时刻。
放电链缺口只剩 `K5RescueS'` 本身。 -/
theorem s_type_lonely_of_K5RescueS' (hS' : K5RescueS')
    {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < W) (hmax1 : 6 ∣ v₁ → v₁ < W)
    (hmax2 : 6 ∣ v₂ → v₂ < W) (hmax3 : 6 ∣ v₃ → v₃ < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0)
    (hp0 : (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ))
    (hp1 : (v₁.gcd W : ℤ) * e6Of W v₁ = 0)
    (hp2 : (v₂.gcd W : ℤ) * e6Of W v₂ = 0)
    (hp3 : (v₃.gcd W : ℤ) * e6Of W v₃ = 0) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  lonely_of_union_bound hW
    (hS' hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
      hfail h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3)

end LonelyRunner
