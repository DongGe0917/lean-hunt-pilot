import LonelyRunner.K4V13
import LonelyRunner.K4PC

namespace LonelyRunner

/-- **k = 4 核心（v14）**：v13 残差的支 (iii) 内层析取加宽第四支
(d) `5 ∣ (W / d₀)`（d₀ 为全 gcd 约化分母）后，结论不变。
支 (iii)(d) 在证明内经 `K4PC.branch_iii_pc`（M21 约化 + M30 下降机器
+ M31 三族定理 + M32 2 幂定理的组装）放电为支 (iii)(c)
`W / d₀ = 5 ∨ W / d₀ = 10`，其余各支原样注入 v13。 -/
theorem core_lonely5_v14 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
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
            ∨ W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)) = 10)
          ∨ 5 ∣ (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))))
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
      ∨ (Even W ∧ ¬ (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
          ∧ ((5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W)
            ∨ (¬ 5 ∣ v₀.gcd W ∧ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W)
            ∨ (¬ 5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ 5 ∣ v₂.gcd W)))
      ∨ (Even W ∧ ¬ (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
          ∧ ((5 ∣ v₀.gcd W ∧ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W)
            ∨ (5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ 5 ∣ v₂.gcd W)
            ∨ (¬ 5 ∣ v₀.gcd W ∧ 5 ∣ v₁.gcd W ∧ 5 ∣ v₂.gcd W))
          ∧ Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ W)) = 1)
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
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ)  := by
  refine core_lonely5_v13 hW hv hne hmax (fun hEq => ?_)
  rcases hres hEq with (h | h | h | h | h | h | h) | h
  · obtain ⟨hd01, hd02, hd12, hrest⟩ := h
    rcases hrest with (hsm | hmix | hdil | h5d)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inl hsm⟩)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inr (Or.inl hmix)⟩)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inr (Or.inr hdil)⟩)
    · have hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂
          = Finset.range W := (antipodal5_fail_iff hW).mpr hEq
      have hc := branch_iii_pc hW hd01 hd02 hd12 hcov h5d
      exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inr (Or.inr hc)⟩)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr h

/-- **H2 情形（v14）**：`h2_4_v13` 的 v14 对应物，残差覆盖的支 (iii)
同样加宽 (d) 支并在证明内放电。 -/
theorem h2_4_v14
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
                    (w (killerC4 w)))) = 10)
            ∨ 5 ∣ (w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))))))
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
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))))
            ∧ Nat.gcd (w (killerA4 w)) (Nat.gcd (w (killerB4 w))
                (Nat.gcd (w (killerC4 w)) (w (anchorIdx4 w)))) = 1)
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
    H2_4  := by
  refine h2_4_v13 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with (h | h | h | h | h | h | h) | h
  · obtain ⟨hd01, hd02, hd12, hrest⟩ := h
    rcases hrest with (hsm | hmix | hdil | h5d)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inl hsm⟩)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inr (Or.inl hmix)⟩)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inr (Or.inr hdil)⟩)
    · have hcov : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
          ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
          ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
          = Finset.range (w (anchorIdx4 w)) :=
        (antipodal5_fail_iff (hpos (anchorIdx4 w))).mpr hEq
      have hc := branch_iii_pc (hpos (anchorIdx4 w)) hd01 hd02 hd12 hcov h5d
      exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inr (Or.inr hc)⟩)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr h

/-- **残差覆盖（v13 ⟹ v14）**：v13 残差覆盖蕴含 v14 残差覆盖——
各支原样注入，支 (iii) 的内层三支注入加宽后的四支析取
（(a)↦(a)、混合支↦混合支、(c)↦(c)），(d) 支为新增放电支、
路由不需要。故 `h2_4_v14` 的加宽不丢任何构型。 -/
theorem residual_v14_of_residual_v13
    (h13 : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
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
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))))
            ∧ Nat.gcd (w (killerA4 w)) (Nat.gcd (w (killerB4 w))
                (Nat.gcd (w (killerC4 w)) (w (anchorIdx4 w)))) = 1)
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
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w)))))) : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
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
                    (w (killerC4 w)))) = 10)
            ∨ 5 ∣ (w (anchorIdx4 w) / Nat.gcd (w (anchorIdx4 w))
                  ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
                    (w (killerC4 w)))))))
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
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))))
        ∨ (Even (w (anchorIdx4 w))
            ∧ ¬ (10 : ℤ) ∣ (w (anchorIdx4 w) : ℤ)
              + ((w (killerA4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerA4 w))
              + ((w (killerB4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerB4 w))
              + ((w (killerC4 w)).gcd (w (anchorIdx4 w)) : ℤ)
                * e5Of (w (anchorIdx4 w)) (w (killerC4 w))
            ∧ ((5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w)))
              ∨ (¬ 5 ∣ (w (killerA4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ 5 ∣ (w (killerC4 w)).gcd (w (anchorIdx4 w))))
            ∧ Nat.gcd (w (killerA4 w)) (Nat.gcd (w (killerB4 w))
                (Nat.gcd (w (killerC4 w)) (w (anchorIdx4 w)))) = 1)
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
  rcases h13 w hpos hmono hgcd hEq with (h | h | h | h | h | h | h) | h
  · obtain ⟨hd01, hd02, hd12, hrest⟩ := h
    rcases hrest with (hsm | hmix | hdil)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inl hsm⟩)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inr (Or.inl hmix)⟩)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, Or.inr (Or.inr (Or.inl hdil))⟩)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr h

end LonelyRunner
