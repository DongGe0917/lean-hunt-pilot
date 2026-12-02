import LonelyRunner.K4V6
import LonelyRunner.K4Mix

/-!
# 里程碑 16 组装：主定理 v7（支 (iv) 混合部分全放电）

v6 残余支 (iv) 的混合部分——深缺陷锚 + 一均匀一非均匀同伴，
且 (a) 有限密度存活混合对（544 对）不与见证行匹配、(b) 不属
开放族——在 v6 里只能以「行匹配 ∨ 族」析取承接。里程碑 16
（`K4Mix.deep_mixed_impossible`）证明：深缺陷 + 全覆盖 + 混合
双同伴（均匀侧速度 `< W`）本身即不可能——密度必要条件把混合
型对分类为「544 存活名单内 ∨ 开放族形状」（帽 (i)(ii) 两道
算术封顶 + 分带 decide 核查），存活对经推广见证行放电
（`mixed_discharge_gen`：深侧类 2 转移 + 图样转移引理），
开放族经 `family_discharge_gen`（图样只依赖 `vu % 6`）放电。
故 v7 支 (iv) 只剩：(4a) 双非均匀 (N,N)（原样保留）与
(4b) 裸混合条件（无行、无族附加条件）。残余 (i)(ii)(iii)
与 v6 相同。见进展-16。
-/

namespace LonelyRunner

/-- **5 整除的非锚速度严格小于锚值**
（`anchorIdx4_max` + `StrictMono` 单射）。 -/
theorem lt_anchor_of_dvd_ne {w : Fin 4 → ℕ} (hmono : StrictMono w)
    {j : Fin 4} (hj : j ≠ anchorIdx4 w) (h5 : 5 ∣ w j) :
    w j < w (anchorIdx4 w) :=
  lt_of_le_of_ne (anchorIdx4_max hmono j h5)
    (fun hEq => hj (hmono.injective hEq))

/-- 杀手 B 下标异于锚下标（四构型核查）。 -/
theorem killerB_ne_anchor (w : Fin 4 → ℕ) : killerB4 w ≠ anchorIdx4 w := by
  rcases anchor_killer_indices w with ⟨h1, -, h2, -⟩ | ⟨h1, -, h2, -⟩ |
    ⟨h1, -, h2, -⟩ | ⟨h1, -, h2, -⟩ <;> rw [h1, h2] <;> decide

/-- 杀手 C 下标异于锚下标（四构型核查）。 -/
theorem killerC_ne_anchor (w : Fin 4 → ℕ) : killerC4 w ≠ anchorIdx4 w := by
  rcases anchor_killer_indices w with ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ |
    ⟨h1, -, -, h2⟩ | ⟨h1, -, -, h2⟩ <;> rw [h1, h2] <;> decide

/-- 约化型 `5 ∤ W / v.gcd W` 且 `5 ∣ W` 时 `5 ∣ v`
（5 素数整除乘积）。 -/
theorem five_dvd_of_not_dvd_div {W v : ℕ} (h5W : 5 ∣ W)
    (hnd : ¬ 5 ∣ (W / v.gcd W)) : 5 ∣ v := by
  have h1 : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have h2 : 5 ∣ v.gcd W := by
    have hd : 5 ∣ v.gcd W * (W / v.gcd W) := by
      rw [← h1]; exact h5W
    rcases (Nat.Prime.dvd_mul Nat.prime_five).mp hd with h | h
    · exact h
    · exact absurd h hnd
  exact dvd_trans h2 (Nat.gcd_dvd_left v W)


/-- **k=4 核心（v7，支 (iv) 混合全放电）**：残差 = v6 残差，
但第四支的混合析取（行匹配两朝向 ∨ 开放族两朝向）由裸混合
条件（恰一同伴均匀）取代——`deep_mixed_impossible` 使其永假。
残余支 (i)(ii)(iii) 与 v6 相同。 -/
theorem core_lonely5_v7 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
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
        ((¬ 5 ∣ (W / v₁.gcd W) ∧ 5 ∣ (W / v₂.gcd W))
        ∨ (5 ∣ (W / v₁.gcd W) ∧ ¬ 5 ∣ (W / v₂.gcd W))))) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ)  := by
  refine core_lonely5_v6 hW hv hne hmax (fun hEq => ?_)
  rcases hres hEq with h | ⟨hWp, he, hmix⟩
  · exact Or.inl h
  · exfalso
    have h5W : 5 ∣ W := by
      have h1 : W = v₀.gcd W * (W / v₀.gcd W) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      rw [hWp] at h1
      exact ⟨v₀.gcd W, by omega⟩
    have hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂
        = Finset.range W := (antipodal5_fail_iff hW).mpr hEq
    rcases hmix with ⟨hu5, hn5⟩ | ⟨hn5, hu5⟩
    · have h5u : 5 ∣ v₁ := five_dvd_of_not_dvd_div h5W hu5
      have huW : v₁ < W := lt_of_le_of_ne (hmax.2.1 h5u) hne.2.1
      exact deep_mixed_impossible hW h5W hWp he hu5 hn5 hv.2.1 huW hfail
    · have h5u : 5 ∣ v₂ := five_dvd_of_not_dvd_div h5W hu5
      have huW : v₂ < W := lt_of_le_of_ne (hmax.2.2 h5u) hne.2.2
      have hfail' : BadF5 W v₀ ∪ BadF5 W v₂ ∪ BadF5 W v₁
          = Finset.range W := by
        rw [Finset.union_assoc,
          Finset.union_comm (BadF5 W v₂) (BadF5 W v₁),
          ← Finset.union_assoc, hfail]
      exact deep_mixed_impossible hW h5W hWp he hu5 hn5 hv.2.2 huW hfail'

/-- **k=4 主定理（v7）**：残差 = v6 残差，但混合支
的行匹配/开放族析取由裸混合条件取代——`deep_mixed_impossible`
使其永假。(N,N) 支与 (i)(ii)(iii) 不变。 -/
theorem h2_4_v7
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
                  / (w (killerC4 w)).gcd (w (anchorIdx4 w)))
            ∨ (5 ∣ (w (anchorIdx4 w))
                  / (w (killerB4 w)).gcd (w (anchorIdx4 w))
                ∧ ¬ 5 ∣ (w (anchorIdx4 w))
                    / (w (killerC4 w)).gcd (w (anchorIdx4 w)))))) :
    H2_4 := by
  refine h2_4_v6 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with h | hD4 | hD4
  · exact Or.inl h
  · exact Or.inr (Or.inl hD4)
  · exfalso
    obtain ⟨hWp, he, hmix⟩ := hD4
    have hW : 0 < w (anchorIdx4 w) := hpos _
    have h5W : 5 ∣ w (anchorIdx4 w) := by
      have h1 : w (anchorIdx4 w)
          = (w (killerA4 w)).gcd (w (anchorIdx4 w))
            * (w (anchorIdx4 w)
              / (w (killerA4 w)).gcd (w (anchorIdx4 w))) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      rw [hWp] at h1
      exact ⟨(w (killerA4 w)).gcd (w (anchorIdx4 w)), by omega⟩
    have hfail : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
          ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
          ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
        = Finset.range (w (anchorIdx4 w)) :=
      (antipodal5_fail_iff hW).mpr hEq
    rcases hmix with ⟨hu5, hn5⟩ | ⟨hn5, hu5⟩
    · have h5u : 5 ∣ w (killerB4 w) := five_dvd_of_not_dvd_div h5W hu5
      have huW : w (killerB4 w) < w (anchorIdx4 w) :=
        lt_anchor_of_dvd_ne hmono (killerB_ne_anchor w) h5u
      exact deep_mixed_impossible hW h5W hWp he hu5 hn5 (hpos _) huW hfail
    · have h5u : 5 ∣ w (killerC4 w) := five_dvd_of_not_dvd_div h5W hu5
      have huW : w (killerC4 w) < w (anchorIdx4 w) :=
        lt_anchor_of_dvd_ne hmono (killerC_ne_anchor w) h5u
      have hfail' : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
          = Finset.range (w (anchorIdx4 w)) := by
        rw [← hfail]
        ext x
        simp only [Finset.mem_union]
        tauto
      exact deep_mixed_impossible hW h5W hWp he hu5 hn5 (hpos _) huW hfail'

end LonelyRunner
