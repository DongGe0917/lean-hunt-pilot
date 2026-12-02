/-
# Lonely Runner — k=4 主定理 v9：支 (i) 二阶收窄（里程碑 18 组装）

v8 的奇支（支 (i)）残差为 `Odd W ∧ ¬ 10 ∣ (W + ΣgE5) − 5f`。
里程碑 18 的二阶恒等式 `fail_odd_second_order`（K4Odd2）给出
间隙量的精确值 `(W + ΣgE5 − 5f)/10 = Σᵢ HBᵢ − (W−1)/2`，
其 mod 20 推论 `fail_odd_twenty_dvd` 把第二比特钉死为单杀手
数据 `oddPsi5`。本文件据此把奇支收窄为
`Odd W ∧ ¬ 20 ∣ (W + ΣgE5) − 5f − 10·oddPsi5`：该支在
`K4FailEq` 下仍永假（由 `fail_odd_twenty_dvd`），但残差假设
严格更弱——未被覆盖的奇 W 构型从此必须满足显式同余
`W + ΣgE5 − 5f ≡ 10·oddPsi5 (mod 20)`。其余各支（不交 ∧
锚 ∈ {5, 10}、偶支、(4b) 裸混合支）与 v8 逐字相同；陈述由
脚本自 K4V8/K4V7 原文抽取改写（`notes/gen_m18_k4v9.py`），
diff 核对：与 v8/v7 的差异恰为奇支一处。
`residual_v9_of_residual_v8` 给出 v8 残差覆盖 ⟹ v9 残差
覆盖（奇支经 `20 ∣ · ⟹ 10 ∣ ·` 路由），即收窄不丢构型。
假设 (ii) 仍未用（如实记录，与此前一致）。见进展-18。
-/

import LonelyRunner.K4V8
import LonelyRunner.K4Odd2

namespace LonelyRunner

/-- **k=4 核心定理（v9，支 (i) 二阶收窄）**：残差奇支由
v7 的 `Odd W ∧ ¬ 10 ∣ (W + ΣgE5) − 5f` 收窄为
`Odd W ∧ ¬ 20 ∣ (W + ΣgE5) − 5f − 10·oddPsi5`——
`fail_odd_twenty_dvd` 保证该支在 `K4FailEq` 下永假，
未覆盖的奇 W 失败构型必须满足二阶同余
`W + ΣgE5 − 5f ≡ 10·oddPsi5 (mod 20)`，其中 `oddPsi5`
由单杀手半线坏点数决定。其余各支与 v7 逐字相同。 -/
theorem core_lonely5_v9 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ W ∧ v₁ ≠ W ∧ v₂ ≠ W)
    (hmax : (5 ∣ v₀ → v₀ ≤ W) ∧ (5 ∣ v₁ → v₁ ≤ W) ∧ (5 ∣ v₂ → v₂ ≤ W))
    (hres : K4FailEq W v₀ v₁ v₂ →
      (((BadF5 W v₀ ∩ BadF5 W v₁).card = 0
        ∧ (BadF5 W v₀ ∩ BadF5 W v₂).card = 0
        ∧ (BadF5 W v₁ ∩ BadF5 W v₂).card = 0
        ∧ (W = 5 ∨ W = 10))
      ∨ (Even W ∧ ¬ (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂)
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
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ)   := by
  refine core_lonely5_v7 hW hv hne hmax (fun hEq => ?_)
  rcases hres hEq with (h | h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exfalso
    exact h.2 (fail_odd_twenty_dvd hW h.1 hEq)
  · exact Or.inr h

/-- **k=4 主定理（v9，支 (i) 二阶收窄）**：残差 = v8
残差，但奇支（支 (i)）收窄为二阶形
`Odd ∧ ¬ 20 ∣ (锚 + ΣgE5) − 5f − 10·oddPsi5`（见
`core_lonely5_v9` 说明）。其余各支与 v8 逐字相同。 -/
theorem h2_4_v9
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
          ∧ (w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10))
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
    H2_4 := by
  refine h2_4_v8 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with (h | h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exfalso
    exact h.2 (fail_odd_twenty_dvd (hpos _) h.1 hEq)
  · exact Or.inr h

/-- **残差覆盖（v8 ⟹ v9）**：v8 残差覆盖蕴含 v9
残差覆盖——奇支经 `20 ∣ (X − 10ψ) ⟹ 10 ∣ X` 路由，其余
原样。故 `h2_4_v9` 的收窄不丢任何构型：任何满足 v8 残差
覆盖的失败构型都满足 v9 残差覆盖。 -/
theorem residual_v9_of_residual_v8
    (h8 : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      (((BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∩ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
              ∩ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))).card = 0
          ∧ (w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))
        ∨ (Odd (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
              - 5 * pairParity5 (w (killerA4 w)) (w (killerB4 w))
                  (w (killerC4 w))))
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
          ∧ (w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10))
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
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w))))) := by
  intro w hpos hmono hgcd hEq
  rcases h8 w hpos hmono hgcd hEq with (h | h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · refine Or.inl (Or.inr (Or.inr ⟨h.1, ?_⟩))
    intro h20
    obtain ⟨k, hk⟩ := h20
    exact h.2 ⟨2 * k + oddPsi5 (w (anchorIdx4 w)) (w (killerA4 w))
      (w (killerB4 w)) (w (killerC4 w)), by omega⟩
  · exact Or.inr h

end LonelyRunner
