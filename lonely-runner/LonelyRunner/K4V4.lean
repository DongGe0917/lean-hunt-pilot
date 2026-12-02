/-
# Lonely Runner — k=4 主定理 v4（里程碑 10，W 奇间隙放电）

对应进展-10.md：在 v3（里程碑 9）的基础上，用 `K4Odd` 的 W 奇间隙
`fail_odd_gap` 放电又一类失败构型——`W` 奇且
`W + Σᵢ gᵢ·e5Ofᵢ − 5·f ≢ 0 (mod 10)`（`f = pairParity5`，由三名
杀手的奇偶决定）时对径失败不可能。残差假设因此弱化为三支析取：
对径失败 ⟹（三坏集两两不交 ∧ 锚 `W ∈ {5, 10}`）∨（`W` 偶 ∧
`10 ∤ (W + ΣgE5)`）∨（`W` 奇 ∧ `10 ∤ (W + ΣgE5 − 5f)`），
后两支分别由里程碑 9/10 的已证间隙知永假，精确标示放电范围。
其余残差与 v3 相同：`W` 奇 ∧ `10 ∣ (W + ΣgE5 − 5f)` 的带重叠失败
（K4-1a 剩余：探针内 W 奇带重叠 261 例全部满足该整除）与锚
`∉ {5, 10}` 的不交失败（K4-4c 分类观察）仍为显式假设。
-/

import LonelyRunner.K4V3
import LonelyRunner.K4Odd

namespace LonelyRunner

open Finset

/-- **k=4 核心（v4，W 奇间隙放电）**：残差假设比 v3 多一个由
`fail_odd_gap` 放电的析取支（见文件头）。 -/
theorem core_lonely5_v4 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ W ∧ v₁ ≠ W ∧ v₂ ≠ W)
    (hmax : (5 ∣ v₀ → v₀ ≤ W) ∧ (5 ∣ v₁ → v₁ ≤ W) ∧ (5 ∣ v₂ → v₂ ≤ W))
    (hres : K4FailEq W v₀ v₁ v₂ →
      ((BadF5 W v₀ ∩ BadF5 W v₁).card = 0
        ∧ (BadF5 W v₀ ∩ BadF5 W v₂).card = 0
        ∧ (BadF5 W v₁ ∩ BadF5 W v₂).card = 0
        ∧ (W = 5 ∨ W = 10))
      ∨ (Even W ∧ ¬ (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂)
      ∨ (Odd W ∧ ¬ (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
          - 5 * pairParity5 v₀ v₁ v₂)) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  refine core_lonely5_v3 hW hv hne hmax (fun hEq => ?_)
  rcases hres hEq with h | h | ⟨hOdd, hndvd⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (fail_odd_gap hW hOdd hEq) hndvd

/-- **k=4 主定理（v4）**：残差假设为 v3 残差与 W 奇间隙放电支的
析取（见文件头）；第三支永假，故本假设严格弱于 v3 的残差假设
（在 `W` 奇、`W + ΣgE5 − 5f ≢ 0 (mod 10)` 的速度构型上 v3 残差
可能不成立而 v4 残差仍成立——该类构型本期已被完全放电）。 -/
theorem h2_4_v4
    (hres : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
      Finset.univ.gcd w = 1 →
      K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w))
        (w (killerC4 w)) →
      ((BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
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
                  (w (killerC4 w)))) :
    H2_4 := by
  refine h2_4_v3 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with h | h | ⟨hOdd, hndvd⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (fail_odd_gap (hpos _) hOdd hEq) hndvd

end LonelyRunner
