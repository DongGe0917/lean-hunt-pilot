/-
# Lonely Runner — k=4 主定理 v2（里程碑 8，组装）

对应进展-08.md：把里程碑 7 的骨架 `core_lonely5`（唯一显式假设
`¬ K4FailEq`）升级为 v2：对径失败若发生且三坏集两两不交、锚
`W ∈ {5, 10}`，则刚性分类（`K4Rigid`）+ G5 有限核查（`K4Check`）
给出孤独时刻，失败假设被放电。残差假设因此从"无对径失败"
收窄为"对径失败 ⟹ 不交且锚 ∈ {5, 10}"——带重叠的失败（K4-1）
与不交失败在其他锚的分类（K4-4c 观察，`w₃ ≤ 45` 枚举内未见）
仍为显式假设，不以 sorry 顶替。
-/

import LonelyRunner.K4Rigid

namespace LonelyRunner

open Finset

/-- 锚下标与三杀手下标的四种构型（与 `h2_4_outside_gap` 内分案同源，
独立成引理供 v2 组装复用）。 -/
theorem anchor_killer_indices (w : Fin 4 → ℕ) :
    (anchorIdx4 w = 3 ∧ killerA4 w = 0 ∧ killerB4 w = 1 ∧ killerC4 w = 2)
    ∨ (anchorIdx4 w = 2 ∧ killerA4 w = 0 ∧ killerB4 w = 1 ∧ killerC4 w = 3)
    ∨ (anchorIdx4 w = 1 ∧ killerA4 w = 0 ∧ killerB4 w = 2 ∧ killerC4 w = 3)
    ∨ (anchorIdx4 w = 0 ∧ killerA4 w = 1 ∧ killerB4 w = 2 ∧ killerC4 w = 3) := by
  by_cases h3 : (4 + 1) ∣ w 3
  · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
    · unfold anchorIdx4; rw [if_pos h3]
    · unfold killerA4; rw [if_pos h3]
    · unfold killerB4; rw [if_pos h3]
    · unfold killerC4; rw [if_pos h3]
  · by_cases h2 : (4 + 1) ∣ w 2
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩)
      · unfold anchorIdx4; rw [if_neg h3, if_pos h2]
      · unfold killerA4; rw [if_neg h3, if_pos h2]
      · unfold killerB4; rw [if_neg h3, if_pos h2]
      · unfold killerC4; rw [if_neg h3, if_pos h2]
    · by_cases h1 : (4 + 1) ∣ w 1
      · refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, ?_, ?_⟩))
        · unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_pos h1]
        · unfold killerA4; rw [if_neg h3, if_neg h2, if_pos h1]
        · unfold killerB4; rw [if_neg h3, if_neg h2, if_pos h1]
        · unfold killerC4; rw [if_neg h3, if_neg h2, if_pos h1]
      · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩))
        · unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_neg h1]
        · unfold killerA4; rw [if_neg h3, if_neg h2, if_neg h1]
        · unfold killerB4; rw [if_neg h3, if_neg h2, if_neg h1]
        · unfold killerC4; rw [if_neg h3, if_neg h2, if_neg h1]

/-- **锚最大性**：任一被 5 整除的速度不超过锚值
（锚取最大下标、`StrictMono` 给出下标序即值序）。 -/
theorem anchorIdx4_max {w : Fin 4 → ℕ} (hmono : StrictMono w)
    (j : Fin 4) (hj : (4 + 1) ∣ w j) : w j ≤ w (anchorIdx4 w) := by
  by_cases h3 : (4 + 1) ∣ w 3
  · have ha : anchorIdx4 w = 3 := by unfold anchorIdx4; rw [if_pos h3]
    rw [ha]
    fin_cases j
    · exact le_of_lt (hmono (by decide))
    · exact le_of_lt (hmono (by decide))
    · exact le_of_lt (hmono (by decide))
    · exact le_refl _
  · by_cases h2 : (4 + 1) ∣ w 2
    · have ha : anchorIdx4 w = 2 := by unfold anchorIdx4; rw [if_neg h3, if_pos h2]
      rw [ha]
      fin_cases j
      · exact le_of_lt (hmono (by decide))
      · exact le_of_lt (hmono (by decide))
      · exact le_refl _
      · exact absurd hj h3
    · by_cases h1 : (4 + 1) ∣ w 1
      · have ha : anchorIdx4 w = 1 := by
          unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_pos h1]
        rw [ha]
        fin_cases j
        · exact le_of_lt (hmono (by decide))
        · exact le_refl _
        · exact absurd hj h2
        · exact absurd hj h3
      · have ha : anchorIdx4 w = 0 := by
          unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_neg h1]
        rw [ha]
        fin_cases j
        · exact le_refl _
        · exact absurd hj h1
        · exact absurd hj h2
        · exact absurd hj h3

/-- **k=4 核心（v2，不交失败放电）**：锚 `W` 与三杀手在下列任一情形
都有孤独时刻：(i) 不满足失败方程（里程碑 7 骨架）；(ii) 满足失败方程
但三坏集两两不交且 `W = 5`（模态刚性 + G5 核查）或 `W = 10`
（W=10 刚性 + G5 核查）。情形 (ii) 以显式假设 `hres` 承接：
带重叠的失败与其他锚的不交失败不在本定理覆盖内。 -/
theorem core_lonely5_v2 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ W ∧ v₁ ≠ W ∧ v₂ ≠ W)
    (hmax : (5 ∣ v₀ → v₀ ≤ W) ∧ (5 ∣ v₁ → v₁ ≤ W) ∧ (5 ∣ v₂ → v₂ ≤ W))
    (hres : K4FailEq W v₀ v₁ v₂ →
      (BadF5 W v₀ ∩ BadF5 W v₁).card = 0
        ∧ (BadF5 W v₀ ∩ BadF5 W v₂).card = 0
        ∧ (BadF5 W v₁ ∩ BadF5 W v₂).card = 0
        ∧ (W = 5 ∨ W = 10)) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  by_cases hEq : K4FailEq W v₀ v₁ v₂
  · obtain ⟨h01, h02, h12, hW5 | hW10⟩ := hres hEq
    · -- W = 5：模态刚性 + G5 核查
      subst hW5
      have hfail : BadF5 5 v₀ ∪ BadF5 5 v₁ ∪ BadF5 5 v₂ = Finset.range 5 :=
        (antipodal5_fail_iff (by norm_num)).mpr hEq
      have hS := sum_e5Of_eq_neg_of_disjoint_fail (show 0 < 5 by norm_num)
        hfail h01 h02 h12
      have hS' : (v₀.gcd 5 : ℤ) * e5Of 5 v₀ + (v₁.gcd 5 : ℤ) * e5Of 5 v₁
          + (v₂.gcd 5 : ℤ) * e5Of 5 v₂ = -5 := by omega
      have hn5₀ : ¬ 5 ∣ v₀ := fun h5 => hne.1 (by
        have h1 := hmax.1 h5
        have h2 := Nat.le_of_dvd hv.1 h5
        omega)
      have hn5₁ : ¬ 5 ∣ v₁ := fun h5 => hne.2.1 (by
        have h1 := hmax.2.1 h5
        have h2 := Nat.le_of_dvd hv.2.1 h5
        omega)
      have hn5₂ : ¬ 5 ∣ v₂ := fun h5 => hne.2.2 (by
        have h1 := hmax.2.2 h5
        have h2 := Nat.le_of_dvd hv.2.2 h5
        omega)
      have hr := rigid5 hv hne hmax hS' h01 h02 h12
      rcases hr with ⟨hev, hsp⟩ | ⟨hev, hsp⟩ | ⟨hev, hsp⟩
      · rcases hsp with ⟨hB, hC⟩ | ⟨hC, hB⟩
        · obtain ⟨t, ht0, h5, h0, h1, h2⟩ := exists_g5_point5
            (mem_resA5_of hev hn5₀) (mem_resB5_of hB) (mem_resC5_of hC)
          exact ⟨t, ht0, h5, h0, h1, h2⟩
        · obtain ⟨t, ht0, h5, h0, h2, h1⟩ := exists_g5_point5
            (mem_resA5_of hev hn5₀) (mem_resB5_of hB) (mem_resC5_of hC)
          exact ⟨t, ht0, h5, h0, h1, h2⟩
      · rcases hsp with ⟨hB, hC⟩ | ⟨hC, hB⟩
        · obtain ⟨t, ht0, h5, h1, h0, h2⟩ := exists_g5_point5
            (mem_resA5_of hev hn5₁) (mem_resB5_of hB) (mem_resC5_of hC)
          exact ⟨t, ht0, h5, h0, h1, h2⟩
        · obtain ⟨t, ht0, h5, h1, h2, h0⟩ := exists_g5_point5
            (mem_resA5_of hev hn5₁) (mem_resB5_of hB) (mem_resC5_of hC)
          exact ⟨t, ht0, h5, h0, h1, h2⟩
      · rcases hsp with ⟨hB, hC⟩ | ⟨hC, hB⟩
        · obtain ⟨t, ht0, h5, h2, h0, h1⟩ := exists_g5_point5
            (mem_resA5_of hev hn5₂) (mem_resB5_of hB) (mem_resC5_of hC)
          exact ⟨t, ht0, h5, h0, h1, h2⟩
        · obtain ⟨t, ht0, h5, h2, h1, h0⟩ := exists_g5_point5
            (mem_resA5_of hev hn5₂) (mem_resB5_of hB) (mem_resC5_of hC)
          exact ⟨t, ht0, h5, h0, h1, h2⟩
    · -- W = 10：W=10 刚性 + G5 核查
      subst hW10
      have hfail : BadF5 10 v₀ ∪ BadF5 10 v₁ ∪ BadF5 10 v₂ = Finset.range 10 :=
        (antipodal5_fail_iff (by norm_num)).mpr hEq
      have hS := sum_e5Of_eq_neg_of_disjoint_fail (show 0 < 10 by norm_num)
        hfail h01 h02 h12
      have hS' : (v₀.gcd 10 : ℤ) * e5Of 10 v₀ + (v₁.gcd 10 : ℤ) * e5Of 10 v₁
          + (v₂.gcd 10 : ℤ) * e5Of 10 v₂ = -10 := by omega
      have hr := rigid10 hv hne hmax hS'
      rcases hr with ⟨hN, hZ1, hZ2⟩ | ⟨hZ1, hN, hZ2⟩ | ⟨hZ1, hZ2, hN⟩
      · obtain ⟨t, ht0, h10, h0, h1, h2⟩ := exists_g5_point10 hN hZ1 hZ2
        exact ⟨t, ht0, h10, h0, h1, h2⟩
      · obtain ⟨t, ht0, h10, h1, h0, h2⟩ := exists_g5_point10 hN hZ1 hZ2
        exact ⟨t, ht0, h10, h0, h1, h2⟩
      · obtain ⟨t, ht0, h10, h2, h0, h1⟩ := exists_g5_point10 hN hZ1 hZ2
        exact ⟨t, ht0, h10, h0, h1, h2⟩
  · exact core_lonely5 hW hEq

/-- **k=4 主定理（v2）**：在残差假设"对径失败 ⟹ 三坏集两两不交且锚
`∈ {5, 10}`"之下 `H2_4` 成立。对比里程碑 7 的 `h2_4_of_gapfree`
（假设"无对径失败"），本版把全部不交失败类放电；
残差恰为：带重叠的对径失败（K4-1 主攻点）与锚 `∉ {5, 10}` 的
不交失败（K4-4c 分类观察，未证）。 -/
theorem h2_4_v2
    (hres : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
          ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
        ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
        ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
        ∧ (w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10)) :
    H2_4 := by
  intro w hpos hmono hgcd hi hii
  have hmaxA : ∀ j : Fin 4, (4 + 1) ∣ w j → w j ≤ w (anchorIdx4 w) :=
    fun j hj => anchorIdx4_max hmono j hj
  have hneA : w (killerA4 w) ≠ w (anchorIdx4 w) := by
    rcases anchor_killer_indices w with ⟨ha, hA, _, _⟩ | ⟨ha, hA, _, _⟩
      | ⟨ha, hA, _, _⟩ | ⟨ha, hA, _, _⟩ <;> rw [hA, ha] <;>
      exact hmono.injective.ne (by decide)
  have hneB : w (killerB4 w) ≠ w (anchorIdx4 w) := by
    rcases anchor_killer_indices w with ⟨ha, _, hB, _⟩ | ⟨ha, _, hB, _⟩
      | ⟨ha, _, hB, _⟩ | ⟨ha, _, hB, _⟩ <;> rw [hB, ha] <;>
      exact hmono.injective.ne (by decide)
  have hneC : w (killerC4 w) ≠ w (anchorIdx4 w) := by
    rcases anchor_killer_indices w with ⟨ha, _, _, hC⟩ | ⟨ha, _, _, hC⟩
      | ⟨ha, _, _, hC⟩ | ⟨ha, _, _, hC⟩ <;> rw [hC, ha] <;>
      exact hmono.injective.ne (by decide)
  obtain ⟨t, ht0, hWd, hv₀d, hv₁d, hv₂d⟩ := core_lonely5_v2
    (W := w (anchorIdx4 w)) (v₀ := w (killerA4 w)) (v₁ := w (killerB4 w))
    (v₂ := w (killerC4 w)) (hpos _)
    ⟨hpos _, hpos _, hpos _⟩ ⟨hneA, hneB, hneC⟩
    ⟨fun h5 => hmaxA _ h5, fun h5 => hmaxA _ h5, fun h5 => hmaxA _ h5⟩
    (fun hEq => hres w hpos hmono hgcd hEq)
  have h15 : (1 : ℝ) / ((4 + 1 : ℕ) : ℝ) = 1 / ((5 : ℕ) : ℝ) := by norm_num
  refine ⟨t, ht0, fun i => ?_⟩
  rw [h15]
  rcases anchor_killer_indices w with ⟨ha, hA, hB, hC⟩ | ⟨ha, hA, hB, hC⟩
    | ⟨ha, hA, hB, hC⟩ | ⟨ha, hA, hB, hC⟩
  · fin_cases i
    · rwa [hA] at hv₀d
    · rwa [hB] at hv₁d
    · rwa [hC] at hv₂d
    · rwa [ha] at hWd
  · fin_cases i
    · rwa [hA] at hv₀d
    · rwa [hB] at hv₁d
    · rwa [ha] at hWd
    · rwa [hC] at hv₂d
  · fin_cases i
    · rwa [hA] at hv₀d
    · rwa [ha] at hWd
    · rwa [hB] at hv₁d
    · rwa [hC] at hv₂d
  · fin_cases i
    · rwa [ha] at hWd
    · rwa [hA] at hv₀d
    · rwa [hB] at hv₁d
    · rwa [hC] at hv₂d

end LonelyRunner
