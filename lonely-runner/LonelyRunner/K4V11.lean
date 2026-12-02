/-
# Lonely Runner — k=4 主定理 v11：支 (ii) 的 FC0 部分整体关闭（里程碑 26）

v10 的支 (ii) 残差为「Even W ∧ ¬ 10 ∣ (W + Σgᵢe5Ofᵢ)」。
里程碑 25（K4FC0）把 FC0 层 (★) 约化到最后一位，里程碑 26
（K4FC0Close）以 20-影子点证明 **K4-1d-FC0**（深杀手个数恰
为 1）。按进展-25 §8 的装配设计，本版在支 (ii) 追加两个
层限制的永假析取支：

1. **(ii-b)** `Even ∧ ¬(★) ∧ FC0 ∧ 20∣W`：由
   `twenty_dvd_of_fc0_of_twenty_dvd` 放电（纯算术，
   不需要 `K4FailEq`）；
2. **(ii-c)** `Even ∧ ¬(★) ∧ FC0 ∧ 5∣W ∧ W % 4 = 2`：由
   `k4_1d_fc0`（deepCount = 1 为奇）经
   `twenty_dvd_iff_odd_deep_of_fc0` 与 ¬(★) 矛盾放电。
   §8 原文形状未显式写 `5∣W`（h2 语境由锚自动满足），
   core 语境装配时显式补入，如实记录。

至此支 (ii) 的 FC0 部分整体关闭：FC0 ∧ Even ∧ ¬(★) 的构型
在 `20∣W` 与 `W % 20 = 10` 两层均已放电，前沿只剩 1-FC /
2-FC 层（M24 形状不变）。其余各支与 v10 逐字相同。陈述由
脚本自 K4V10 原文抽取改写（`notes/gen_m26_k4v11.py`），
与 v10 的差异恰为支 (ii) 一处（脚本内断言核对）。
`residual_v11_of_residual_v10` 给出 v10 残差覆盖 ⟹ v11
残差覆盖（纯路由），即收窄不丢构型。假设 (ii) 仍未用
（如实记录，与此前一致）。见进展-26。
-/

import LonelyRunner.K4V10
import LonelyRunner.K4FC0Close

namespace LonelyRunner

/-- **k=4 核心定理（v11，支 (ii) 的 FC0 部分整体关闭）**：
支 (ii) 由 v10 的「Even ∧ ¬ 10∣(W + Σge)」扩为三支：
原支 (ii-a) 之外，追加 FC0 层的两个永假析取支 (ii-b)
`20∣W` 层与 (ii-c) `W % 4 = 2` 层（后者显式带 `5∣W`，
见文件头注）。两支分别由 M25 的算术关闭与 M26 的
K4-1d-FC0 放电。其余各支与 v10 逐字相同。 -/
theorem core_lonely5_v11 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ W ∧ v₁ ≠ W ∧ v₂ ≠ W)
    (hmax : (5 ∣ v₀ → v₀ ≤ W) ∧ (5 ∣ v₁ → v₁ ≤ W) ∧ (5 ∣ v₂ → v₂ ≤ W))
    (hres : K4FailEq W v₀ v₁ v₂ →
      (((BadF5 W v₀ ∩ BadF5 W v₁).card = 0
        ∧ (BadF5 W v₀ ∩ BadF5 W v₂).card = 0
        ∧ (BadF5 W v₁ ∩ BadF5 W v₂).card = 0
        ∧ ((W = 5 ∨ W = 10)
          ∨ ¬ (5 ∣ v₀.gcd W ∧ 5 ∣ v₁.gcd W ∧ 5 ∣ v₂.gcd W)
            ∧ ¬ (¬ 5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W)
          ∨ (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)) = 5
            ∨ W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)) = 10)))
      ∨ (Even W ∧ ¬ (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂)
      ∨ (Even W ∧ ¬ (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
          ∧ ¬ 5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W
          ∧ 20 ∣ W)
      ∨ (Even W ∧ ¬ (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
          ∧ ¬ 5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W
          ∧ 5 ∣ W ∧ W % 4 = 2)
      ∨ (Odd W ∧ ¬ (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
          - 5 * pairParity5 v₀ v₁ v₂
          - 10 * oddPsi5 W v₀ v₁ v₂))
      ∨ (W / v₀.gcd W = 5 ∧ e5Of W v₀ = -5 ∧
        ((¬ 5 ∣ (W / v₁.gcd W) ∧ 5 ∣ (W / v₂.gcd W))
        ∨ (5 ∣ (W / v₁.gcd W) ∧ ¬ 5 ∣ (W / v₂.gcd W))))) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  by_cases hEq : K4FailEq W v₀ v₁ v₂
  · rcases hres hEq with (h | h | h | h | h) | h
    · exact core_lonely5_v10 hW hv hne hmax
        (fun _ => Or.inl (Or.inl h))
    · exact core_lonely5_v10 hW hv hne hmax
        (fun _ => Or.inl (Or.inr (Or.inl h)))
    · exact absurd (twenty_dvd_of_fc0_of_twenty_dvd hW h.2.2.2.2.2
        h.2.2.1 h.2.2.2.1 h.2.2.2.2.1) h.2.1
    · have hdc1 : deepCount W v₀ v₁ v₂ = 1 :=
        k4_1d_fc0 hW h.2.2.2.2.2.1 h.2.2.2.2.2.2 hEq h.2.2.1
          h.2.2.2.1 h.2.2.2.2.1
      have hstar : (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂ :=
        (twenty_dvd_iff_odd_deep_of_fc0 hW h.2.2.2.2.2.1
          h.2.2.2.2.2.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1).mpr
          (by rw [hdc1]; exact ⟨0, rfl⟩)
      exact (h.2.1 hstar).elim
    · exact core_lonely5_v10 hW hv hne hmax
        (fun _ => Or.inl (Or.inr (Or.inr h)))
    · exact core_lonely5_v10 hW hv hne hmax (fun _ => Or.inr h)
  · exact core_lonely5_v10 hW hv hne hmax (fun hEq' => (hEq hEq').elim)

/-- **k=4 主定理（v11，支 (ii) 的 FC0 部分整体关闭）**：
残差 = v10 残差，但支 (ii) 追加 FC0 层的两个永假析取支
(ii-b)/(ii-c)（见 `core_lonely5_v11` 说明），分别由
`twenty_dvd_of_fc0_of_twenty_dvd` 与 `k4_1d_fc0` 在
h2 语境（锚自带 `5∣W`、本陈述形状亦显式带 `5∣W`）放电。
其余各支与 v10 逐字相同。 -/
theorem h2_4_v11
    (hres : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      (((BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ ((w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10)
            ∨ ¬ (5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∧ ¬ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 5
              ∨ w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 10)))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))
            ∧ 20 ∣ w (anchorIdx4 w))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))
            ∧ 5 ∣ w (anchorIdx4 w) ∧ w (anchorIdx4 w) % 4 = 2)
        ∨ (Odd (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
              - 5 * pairParity5 (w (killerA4 w)) (w (killerB4 w))
                  (w (killerC4 w))
              - 10 * oddPsi5 (w (anchorIdx4 w)) (w (killerA4 w))
                  (w (killerB4 w)) (w (killerC4 w))))
        ∨ ((w (anchorIdx4 w)) / (w (killerA4 w)).gcd (w (anchorIdx4 w)) = 5
          ∧ e5Of (w (anchorIdx4 w)) (w (killerA4 w)) = -5
          ∧ ((¬ 5 ∣ (w (anchorIdx4 w))
                / (w (killerB4 w)).gcd (w (anchorIdx4 w))
              ∧ 5 ∣ (w (anchorIdx4 w))
                  / (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (5 ∣ (w (anchorIdx4 w))
                  / (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (anchorIdx4 w))
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w)))))) :
    H2_4 := by
  refine h2_4_v10 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with (h | h | h | h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact absurd (twenty_dvd_of_fc0_of_twenty_dvd (hpos _)
      h.2.2.2.2.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1) h.2.1
  · have hdc1 : deepCount (w (anchorIdx4 w)) (w (killerA4 w))
        (w (killerB4 w)) (w (killerC4 w)) = 1 :=
      k4_1d_fc0 (hpos _) h.2.2.2.2.2.1 h.2.2.2.2.2.2 hEq h.2.2.1
        h.2.2.2.1 h.2.2.2.2.1
    have hstar : (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
        + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
          * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
        + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
          * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
        + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
          * e5Of (w (anchorIdx4 w)) (w (killerC4 w)) :=
      (twenty_dvd_iff_odd_deep_of_fc0 (hpos _) h.2.2.2.2.2.1
        h.2.2.2.2.2.2 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1).mpr
        (by rw [hdc1]; exact ⟨0, rfl⟩)
    exact (h.2.1 hstar).elim
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr h

/-- **残差覆盖（v10 ⟹ v11）**：v10 残差覆盖蕴含 v11
残差覆盖——支 (iii)、支 (i)、(4b) 原样，支 (ii) 并入
v11 的 (ii-a)，奇支注入位置不变（(ii-b)/(ii-c) 为永假
析取支，路由不需要）。故 `h2_4_v11` 的收窄不丢任何
构型。 -/
theorem residual_v11_of_residual_v10
    (h10 : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      (((BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ ((w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10)
            ∨ ¬ (5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∧ ¬ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 5
              ∨ w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 10)))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))
        ∨ (Odd (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
              - 5 * pairParity5 (w (killerA4 w)) (w (killerB4 w))
                  (w (killerC4 w))
              - 10 * oddPsi5 (w (anchorIdx4 w)) (w (killerA4 w))
                  (w (killerB4 w)) (w (killerC4 w))))
        ∨ ((w (anchorIdx4 w)) / (w (killerA4 w)).gcd (w (anchorIdx4 w)) = 5
          ∧ e5Of (w (anchorIdx4 w)) (w (killerA4 w)) = -5
          ∧ ((¬ 5 ∣ (w (anchorIdx4 w))
                / (w (killerB4 w)).gcd (w (anchorIdx4 w))
              ∧ 5 ∣ (w (anchorIdx4 w))
                  / (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (5 ∣ (w (anchorIdx4 w))
                  / (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (anchorIdx4 w))
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w)))))) :
    ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      (((BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ ((w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10)
            ∨ ¬ (5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∧ ¬ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 5
              ∨ w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))) = 10)))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))
            ∧ 20 ∣ w (anchorIdx4 w))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
            ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))
            ∧ 5 ∣ w (anchorIdx4 w) ∧ w (anchorIdx4 w) % 4 = 2)
        ∨ (Odd (w (anchorIdx4 w))
            ∧ ¬ (20 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
              - 5 * pairParity5 (w (killerA4 w)) (w (killerB4 w))
                  (w (killerC4 w))
              - 10 * oddPsi5 (w (anchorIdx4 w)) (w (killerA4 w))
                  (w (killerB4 w)) (w (killerC4 w))))
        ∨ ((w (anchorIdx4 w)) / (w (killerA4 w)).gcd (w (anchorIdx4 w)) = 5
          ∧ e5Of (w (anchorIdx4 w)) (w (killerA4 w)) = -5
          ∧ ((¬ 5 ∣ (w (anchorIdx4 w))
                / (w (killerB4 w)).gcd (w (anchorIdx4 w))
              ∧ 5 ∣ (w (anchorIdx4 w))
                  / (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (5 ∣ (w (anchorIdx4 w))
                  / (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (anchorIdx4 w))
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w))))) := by
  intro w hpos hmono hgcd hEq
  rcases h10 w hpos hmono hgcd hEq with (h | h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr h

end LonelyRunner
