/-
# Lonely Runner — k=4 主定理 v3（里程碑 9，残差假设再收窄）

对应进展-09.md：在 v2（里程碑 8）的基础上，用 `K4Parity` 的
W 偶间隙 `fail_ten_dvd_of_even` 放电一类新的失败构型——
`W` 偶且 `W + Σᵢ gᵢ·e5Ofᵢ ≢ 0 (mod 10)` 时对径失败不可能。
残差假设因此弱化为析取：对径失败 ⟹
（三坏集两两不交 ∧ 锚 `W ∈ {5, 10}`）∨（`W` 偶 ∧ `10 ∤ (W + ΣgE5)`），
其中第二支由已证间隙知永假，精确标示本期放电的范围。
其余残差与 v2 相同：`W` 奇支的带重叠失败（K4-1 主体）与锚
`∉ {5, 10}` 的不交失败（K4-4c 分类观察）仍为显式假设。
-/

import LonelyRunner.K4V2
import LonelyRunner.K4Parity

namespace LonelyRunner

open Finset

/-- **k=4 核心（v3，W 偶间隙放电）**：残差假设比 v2 多一个由
`fail_ten_dvd_of_even` 放电的析取支（见文件头）。 -/
theorem core_lonely5_v3 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ W ∧ v₁ ≠ W ∧ v₂ ≠ W)
    (hmax : (5 ∣ v₀ → v₀ ≤ W) ∧ (5 ∣ v₁ → v₁ ≤ W) ∧ (5 ∣ v₂ → v₂ ≤ W))
    (hres : K4FailEq W v₀ v₁ v₂ →
      ((BadF5 W v₀ ∩ BadF5 W v₁).card = 0
        ∧ (BadF5 W v₀ ∩ BadF5 W v₂).card = 0
        ∧ (BadF5 W v₁ ∩ BadF5 W v₂).card = 0
        ∧ (W = 5 ∨ W = 10))
      ∨ (Even W ∧ ¬ (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂)) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  refine core_lonely5_v2 hW hv hne hmax (fun hEq => ?_)
  rcases hres hEq with h | ⟨hEven, hndvd⟩
  · exact h
  · exact absurd (fail_ten_dvd_of_even hW hEven hEq) hndvd

/-- **k=4 主定理（v3）**：残差假设为 v2 残差与 W 偶间隙放电支的
析取（见文件头）；第二支永假，故本假设严格弱于 v2 的残差假设
（在 `W` 偶、`ΣgE5 ≢ 0 (mod 10)` 的速度构型上 v2 残差可能不成立
而 v3 残差仍成立——该类构型本期已被完全放电）。 -/
theorem h2_4_v3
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
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w)))) :
    H2_4 := by
  refine h2_4_v2 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with h | ⟨hEven, hndvd⟩
  · exact h
  · exact absurd
      (fail_ten_dvd_of_even (hpos _) hEven hEq) hndvd

end LonelyRunner
