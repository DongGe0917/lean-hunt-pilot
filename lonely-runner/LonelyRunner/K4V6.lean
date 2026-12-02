import LonelyRunner.K4V5
import LonelyRunner.K4Inf

/-!
# 里程碑 15 组装：主定理 v6（开放族放电）

v5 残余支 (iv)（深缺陷 ∧ 混合 ∧ ¬行匹配）中的无限开放族
K4-1b′-L3∞ —— 均匀同伴型 `(3, vu)`（`vu ∈ {1, 5}`）配任意
大非均匀同伴（`5 ∣ Wn`、`55 ≤ Wn`）—— 由 `K4Inf.family_discharge`
逐类平铺计数关闭（纸面证明见 `K4Inf` 文件头；进展-15）。
v6 = v5 残余再析取该族（两个朝向），故 v6 假设严格弱于 v5：
支 (iv) 残余收窄为「深缺陷 ∧ 混合 ∧ ¬行匹配 ∧ ¬族」，即
(a) 无限族已清除；(b) 有限密度存活混合对（其密度层排除尚未
形式化）仍在残余内。见进展-15 §4。
-/

namespace LonelyRunner

/-- **k=4 核心（v6，开放族放电）**：残差 = v5 残差，第四支
的朝向析取再加开放族两朝向（由 `family_discharge` 永假）。 -/
theorem core_lonely5_v6 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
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
      ∨ (Odd W ∧ ¬ (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
          + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
          - 5 * pairParity5 v₀ v₁ v₂))
      ∨ (W / v₀.gcd W = 5 ∧ e5Of W v₀ = -5 ∧
        ((¬ 5 ∣ (W / v₁.gcd W) ∧ 5 ∣ (W / v₂.gcd W) ∧
          ∃ m : ℕ, (W / v₁.gcd W, v₁ / v₁.gcd W, W / v₂.gcd W,
            v₂ / v₂.gcd W, v₀ / (W / 5),
            Nat.lcm (Nat.lcm 5 (W / v₁.gcd W)) (W / v₂.gcd W),
            m) ∈ l3Data)
        ∨ (5 ∣ (W / v₁.gcd W) ∧ ¬ 5 ∣ (W / v₂.gcd W) ∧
          ∃ m : ℕ, (W / v₂.gcd W, v₂ / v₂.gcd W, W / v₁.gcd W,
            v₁ / v₁.gcd W, v₀ / (W / 5),
            Nat.lcm (Nat.lcm 5 (W / v₂.gcd W)) (W / v₁.gcd W),
            m) ∈ l3Data)
        ∨ (W / v₁.gcd W = 3 ∧ (v₁ / v₁.gcd W = 1 ∨ v₁ / v₁.gcd W = 5)
            ∧ 5 ∣ (W / v₂.gcd W) ∧ 55 ≤ W / v₂.gcd W)
        ∨ (W / v₂.gcd W = 3 ∧ (v₂ / v₂.gcd W = 1 ∨ v₂ / v₂.gcd W = 5)
            ∧ 5 ∣ (W / v₁.gcd W) ∧ 55 ≤ W / v₁.gcd W)))) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ)  := by
  refine core_lonely5_v5 hW hv hne hmax (fun hEq => ?_)
  rcases hres hEq with h | ⟨hWp, he, horient⟩
  · exact Or.inl h
  · rcases horient with hmix | hmix | hfam | hfam
    · exact Or.inr ⟨hWp, he, Or.inl hmix⟩
    · exact Or.inr ⟨hWp, he, Or.inr hmix⟩
    · exfalso
      obtain ⟨hu3, huv, h5n, h55⟩ := hfam
      have h5W : 5 ∣ W := by
        have h1 : W = v₀.gcd W * (W / v₀.gcd W) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        rw [hWp] at h1
        exact ⟨v₀.gcd W, by omega⟩
      have hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂
          = Finset.range W := (antipodal5_fail_iff hW).mpr hEq
      exact family_discharge hW h5W hWp he hu3 huv rfl h5n h55 hfail
    · exfalso
      obtain ⟨hu3, huv, h5n, h55⟩ := hfam
      have h5W : 5 ∣ W := by
        have h1 : W = v₀.gcd W * (W / v₀.gcd W) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        rw [hWp] at h1
        exact ⟨v₀.gcd W, by omega⟩
      have hfail : BadF5 W v₀ ∪ BadF5 W v₂ ∪ BadF5 W v₁
          = Finset.range W := by
        have h : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂
            = Finset.range W := (antipodal5_fail_iff hW).mpr hEq
        rw [Finset.union_assoc,
          Finset.union_comm (BadF5 W v₂) (BadF5 W v₁),
          ← Finset.union_assoc, h]
      exact family_discharge hW h5W hWp he hu3 huv rfl h5n h55 hfail

/-- **k=4 主定理（v6）**：残差 = v5 残差，混合支朝向析取
再加开放族两朝向（永假）。 -/
theorem h2_4_v6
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
          ∧ 5 ∣ (w (anchorIdx4 w))
              / (w (killerB4 w)).gcd (w (anchorIdx4 w))
          ∧ 5 ∣ (w (anchorIdx4 w))
              / (w (killerC4 w)).gcd (w (anchorIdx4 w)))
        ∨ ((w (anchorIdx4 w)) / (w (killerA4 w)).gcd (w (anchorIdx4 w)) = 5
          ∧ e5Of (w (anchorIdx4 w)) (w (killerA4 w)) = -5
          ∧ ((¬ 5 ∣ (w (anchorIdx4 w))
                / (w (killerB4 w)).gcd (w (anchorIdx4 w))
              ∧ 5 ∣ (w (anchorIdx4 w))
                  / (w (killerC4 w)).gcd (w (anchorIdx4 w))
              ∧ ∃ m : ℕ, ((w (anchorIdx4 w))
                  / (w (killerB4 w)).gcd (w (anchorIdx4 w)),
                  (w (killerB4 w)) / (w (killerB4 w)).gcd (w (anchorIdx4 w)),
                  (w (anchorIdx4 w))
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w)),
                  (w (killerC4 w)) / (w (killerC4 w)).gcd (w (anchorIdx4 w)),
                  (w (killerA4 w)) / ((w (anchorIdx4 w)) / 5),
                  Nat.lcm (Nat.lcm 5 ((w (anchorIdx4 w))
                    / (w (killerB4 w)).gcd (w (anchorIdx4 w))))
                    ((w (anchorIdx4 w))
                      / (w (killerC4 w)).gcd (w (anchorIdx4 w))),
                  m) ∈ l3Data)
            ∨ (5 ∣ (w (anchorIdx4 w))
                  / (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (anchorIdx4 w))
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w))
                ∧ ∃ m : ℕ, ((w (anchorIdx4 w))
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w)),
                    (w (killerC4 w)) / (w (killerC4 w)).gcd (w (anchorIdx4 w)),
                    (w (anchorIdx4 w))
                      / (w (killerB4 w)).gcd (w (anchorIdx4 w)),
                    (w (killerB4 w)) / (w (killerB4 w)).gcd (w (anchorIdx4 w)),
                    (w (killerA4 w)) / ((w (anchorIdx4 w)) / 5),
                    Nat.lcm (Nat.lcm 5 ((w (anchorIdx4 w))
                      / (w (killerC4 w)).gcd (w (anchorIdx4 w))))
                      ((w (anchorIdx4 w))
                        / (w (killerB4 w)).gcd (w (anchorIdx4 w))),
                    m) ∈ l3Data)
                ∨ ((w (anchorIdx4 w)) / (w (killerB4 w)).gcd (w (anchorIdx4 w)) = 3 ∧ ((w (killerB4 w)) / (w (killerB4 w)).gcd (w (anchorIdx4 w)) = 1 ∨ (w (killerB4 w)) / (w (killerB4 w)).gcd (w (anchorIdx4 w)) = 5)
                  ∧ 5 ∣ (w (anchorIdx4 w)) / (w (killerC4 w)).gcd (w (anchorIdx4 w)) ∧ 55 ≤ (w (anchorIdx4 w)) / (w (killerC4 w)).gcd (w (anchorIdx4 w)))
                ∨ ((w (anchorIdx4 w)) / (w (killerC4 w)).gcd (w (anchorIdx4 w)) = 3 ∧ ((w (killerC4 w)) / (w (killerC4 w)).gcd (w (anchorIdx4 w)) = 1 ∨ (w (killerC4 w)) / (w (killerC4 w)).gcd (w (anchorIdx4 w)) = 5)
                  ∧ 5 ∣ (w (anchorIdx4 w)) / (w (killerB4 w)).gcd (w (anchorIdx4 w)) ∧ 55 ≤ (w (anchorIdx4 w)) / (w (killerB4 w)).gcd (w (anchorIdx4 w)))))) :
    H2_4 := by
  refine h2_4_v5 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with h | hD4 | hD4
  · exact Or.inl h
  · exact Or.inr (Or.inl hD4)
  · obtain ⟨hWp, he, horient⟩ := hD4
    rcases horient with hmix | hmix | hfam | hfam
    · exact Or.inr (Or.inr ⟨hWp, he, Or.inl hmix⟩)
    · exact Or.inr (Or.inr ⟨hWp, he, Or.inr hmix⟩)
    · exfalso
      obtain ⟨hu3, huv, h5n, h55⟩ := hfam
      have hW : 0 < w (anchorIdx4 w) := hpos _
      have h5W : 5 ∣ w (anchorIdx4 w) := by
        have h1 : w (anchorIdx4 w)
            = (w (killerA4 w)).gcd (w (anchorIdx4 w))
              * (w (anchorIdx4 w)
                / (w (killerA4 w)).gcd (w (anchorIdx4 w))) :=
          (Nat.mul_div_cancel'
            (Nat.gcd_dvd_right _ _)).symm
        rw [hWp] at h1
        exact ⟨(w (killerA4 w)).gcd (w (anchorIdx4 w)), by omega⟩
      have hfail : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
          = Finset.range (w (anchorIdx4 w)) :=
        (antipodal5_fail_iff hW).mpr hEq
      exact family_discharge hW h5W hWp he hu3 huv rfl h5n h55 hfail
    · exfalso
      obtain ⟨hu3, huv, h5n, h55⟩ := hfam
      have hW : 0 < w (anchorIdx4 w) := hpos _
      have h5W : 5 ∣ w (anchorIdx4 w) := by
        have h1 : w (anchorIdx4 w)
            = (w (killerA4 w)).gcd (w (anchorIdx4 w))
              * (w (anchorIdx4 w)
                / (w (killerA4 w)).gcd (w (anchorIdx4 w))) :=
          (Nat.mul_div_cancel'
            (Nat.gcd_dvd_right _ _)).symm
        rw [hWp] at h1
        exact ⟨(w (killerA4 w)).gcd (w (anchorIdx4 w)), by omega⟩
      have hfail : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
          = Finset.range (w (anchorIdx4 w)) :=
        (antipodal5_fail_iff hW).mpr hEq
      have hfail' : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
          = Finset.range (w (anchorIdx4 w)) := by
        rw [← hfail]
        ext x
        simp only [Finset.mem_union]
        tauto
      exact family_discharge hW h5W hWp he hu3 huv rfl h5n h55 hfail'

end LonelyRunner
