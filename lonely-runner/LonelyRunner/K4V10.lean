/-
# Lonely Runner — k=4 主定理 v10：支 (iii) 组装收口（里程碑 21）

v9 的支 (iii)（不交支）残差为「两两不交 ∧ 锚 W ∈ {5, 10}」。
里程碑 21（K4Disj）补上三块拼图：

1. **混合 FC 不交覆盖不可能**（`disjoint_cover_mixed_fc_impossible`）：
   `5 ∣ W` 时不交覆盖的三个杀手不能 FC/F2 混合——计数 1 由
   M20 `not_cover_of_one_fc` 排除，计数 2 由缺陷和算术筛
   （`sum_e5Of_eq_neg_of_disjoint_fail` 给出 Σge = −W，
   而 2-FC 不交迫使两 FC 缺陷和 = +W，余下一个 F2 缺陷
   被迫 = −2W，与 F2 纤维界 `−W ≤ ge ≤ 0` 矛盾）排除。
2. **膨胀恒等式与原始下降**（`badF5_dilation_iff`、
   `disjoint_cover_primitive_descent`）：BadF5 层不交覆盖
   ⟺ 原始（gcd(W, v₀, v₁, v₂) = 1）不交覆盖的膨胀。
3. 据此支 (iii) 收窄为：两两不交 ∧（锚 ∈ {5,10} ∨ 混合 FC
   ∨ 原始约化锚 W/d₀ ∈ {5,10}），其中混合支在 `K4FailEq`
   下永假、膨胀支经原始下降 + v9 于原始构型 + 时间缩放
   `t₀/d₀` 放电。h2 层再由 `gcd w = 1` 迫使 d₀ = 1，
   膨胀支在 h2 残差中与小锚支合并。

陈述由脚本自 K4V9 原文抽取改写（`notes/gen_m21_k4v10.py`），
与 v9 的差异恰为支 (iii) 一处（括号净差断言 + diff 核对）。
`residual_v10_of_residual_v9` 给出 v9 残差覆盖 ⟹ v10
残差覆盖（纯路由），即收窄不丢构型。假设 (ii) 仍未用
（如实记录，与此前一致）。见进展-21。
-/

import LonelyRunner.K4V9
import LonelyRunner.K4Disj

namespace LonelyRunner

/-- **k=4 核心定理（v10，支 (iii) 组装收口）**：支 (iii)
由 v9 的「不交 ∧ W ∈ {5, 10}」收窄为「不交 ∧（W ∈ {5,10}
∨ 混合 FC ∨ W/d₀ ∈ {5,10}）」，`d₀ = gcd(W, v₀, v₁, v₂)`。
混合支在 `K4FailEq` 下永假（K4Disj 组装引理），膨胀支
经原始下降约化到原始构型后由 v9 放电（孤独点取
`t₀/d₀`）。其余各支与 v9 逐字相同。 -/
theorem core_lonely5_v10 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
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
  · have hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂
        = Finset.range W := (antipodal5_fail_iff hW).mpr hEq
    rcases hres hEq with (h | h | h) | h
    · rcases h with ⟨hd01, hd02, hd12, hrest⟩
      rcases hrest with (hsm | hmix | hdil)
      · exact core_lonely5_v9 hW hv hne hmax
          (fun _ => Or.inl (Or.inl ⟨hd01, hd02, hd12, hsm⟩))
      · exact (disjoint_cover_mixed_fc_impossible hW hv hne hmax
          hcov hd01 hd02 hd12 hmix).elim
      · set d₀ := Nat.gcd W (v₀.gcd (v₁.gcd v₂)) with hd₀def
        have hd₀pos : 0 < d₀ := by
          rw [hd₀def]
          exact Nat.pos_of_ne_zero (fun h =>
            hW.ne' (Nat.gcd_eq_zero_iff.mp h).1)
        have hdW : d₀ ∣ W := Nat.gcd_dvd_left _ _
        have hd0 : d₀ ∣ v₀ :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        have hd1 : d₀ ∣ v₁ :=
          dvd_trans (Nat.gcd_dvd_right _ _)
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        have hd2 : d₀ ∣ v₂ :=
          dvd_trans (Nat.gcd_dvd_right _ _)
            (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
        obtain ⟨-, hq1, hq2, hq3, -⟩ :=
          disjoint_cover_primitive_descent hW hcov hd01 hd02 hd12
        have hW0 : 0 < W / d₀ :=
          Nat.div_pos (Nat.le_of_dvd hW hdW) hd₀pos
        have hv0 : 0 < v₀ / d₀ ∧ 0 < v₁ / d₀ ∧ 0 < v₂ / d₀ :=
          ⟨Nat.div_pos (Nat.le_of_dvd hv.1 hd0) hd₀pos,
           Nat.div_pos (Nat.le_of_dvd hv.2.1 hd1) hd₀pos,
           Nat.div_pos (Nat.le_of_dvd hv.2.2 hd2) hd₀pos⟩
        have hne0 : v₀ / d₀ ≠ W / d₀ ∧ v₁ / d₀ ≠ W / d₀
            ∧ v₂ / d₀ ≠ W / d₀ := by
          have hne_of : ∀ {a : ℕ}, d₀ ∣ a → a ≠ W
              → a / d₀ ≠ W / d₀ := by
            intro a hda ha h
            exact ha (by rw [← Nat.mul_div_cancel' hda, h,
              Nat.mul_div_cancel' hdW])
          exact ⟨hne_of hd0 hne.1, hne_of hd1 hne.2.1,
            hne_of hd2 hne.2.2⟩
        have hmax0 : (5 ∣ v₀ / d₀ → v₀ / d₀ ≤ W / d₀)
            ∧ (5 ∣ v₁ / d₀ → v₁ / d₀ ≤ W / d₀)
            ∧ (5 ∣ v₂ / d₀ → v₂ / d₀ ≤ W / d₀) := by
          have hmax_of : ∀ {a : ℕ}, d₀ ∣ a → (5 ∣ a → a ≤ W)
              → (5 ∣ a / d₀ → a / d₀ ≤ W / d₀) := by
            intro a hda ha h5d
            exact Nat.div_le_div_right
              (ha (dvd_trans h5d (Nat.div_dvd_of_dvd hda)))
          exact ⟨hmax_of hd0 hmax.1, hmax_of hd1 hmax.2.1,
            hmax_of hd2 hmax.2.2⟩
        obtain ⟨t₀, ht₀, gW, g0, g1, g2⟩ := core_lonely5_v9 hW0 hv0
          hne0 hmax0 (fun _ => Or.inl (Or.inl ⟨hq1, hq2, hq3, hdil⟩))
        have hdℝ : (d₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀pos.ne'
        have hscale : ∀ (a : ℕ), (a : ℝ)
            = (d₀ : ℝ) * ((a / d₀ : ℕ) : ℝ) → ∀ t : ℝ,
            t / (d₀ : ℝ) * (a : ℝ) = t * ((a / d₀ : ℕ) : ℝ) := by
          intro a ha t
          rw [ha, div_mul_eq_mul_div,
            mul_comm (d₀ : ℝ) ((a / d₀ : ℕ) : ℝ), ← mul_assoc,
            mul_div_assoc, div_self hdℝ, mul_one]
        have hWℝ : (W : ℝ) = (d₀ : ℝ) * ((W / d₀ : ℕ) : ℝ) := by
          have h : d₀ * (W / d₀) = W := Nat.mul_div_cancel' hdW
          calc (W : ℝ) = ((d₀ * (W / d₀) : ℕ) : ℝ) := by rw [h]
          _ = (d₀ : ℝ) * ((W / d₀ : ℕ) : ℝ) := by push_cast; ring
        have hv0ℝ : (v₀ : ℝ) = (d₀ : ℝ) * ((v₀ / d₀ : ℕ) : ℝ) := by
          have h : d₀ * (v₀ / d₀) = v₀ := Nat.mul_div_cancel' hd0
          calc (v₀ : ℝ) = ((d₀ * (v₀ / d₀) : ℕ) : ℝ) := by rw [h]
          _ = (d₀ : ℝ) * ((v₀ / d₀ : ℕ) : ℝ) := by push_cast; ring
        have hv1ℝ : (v₁ : ℝ) = (d₀ : ℝ) * ((v₁ / d₀ : ℕ) : ℝ) := by
          have h : d₀ * (v₁ / d₀) = v₁ := Nat.mul_div_cancel' hd1
          calc (v₁ : ℝ) = ((d₀ * (v₁ / d₀) : ℕ) : ℝ) := by rw [h]
          _ = (d₀ : ℝ) * ((v₁ / d₀ : ℕ) : ℝ) := by push_cast; ring
        have hv2ℝ : (v₂ : ℝ) = (d₀ : ℝ) * ((v₂ / d₀ : ℕ) : ℝ) := by
          have h : d₀ * (v₂ / d₀) = v₂ := Nat.mul_div_cancel' hd2
          calc (v₂ : ℝ) = ((d₀ * (v₂ / d₀) : ℕ) : ℝ) := by rw [h]
          _ = (d₀ : ℝ) * ((v₂ / d₀ : ℕ) : ℝ) := by push_cast; ring
        refine ⟨t₀ / (d₀ : ℝ), div_nonneg ht₀ (Nat.cast_nonneg d₀),
          ?_, ?_, ?_, ?_⟩
        · rw [hscale W hWℝ]; exact gW
        · rw [hscale v₀ hv0ℝ]; exact g0
        · rw [hscale v₁ hv1ℝ]; exact g1
        · rw [hscale v₂ hv2ℝ]; exact g2
    · exact core_lonely5_v9 hW hv hne hmax
        (fun _ => Or.inl (Or.inr (Or.inl h)))
    · exact core_lonely5_v9 hW hv hne hmax
        (fun _ => Or.inl (Or.inr (Or.inr h)))
    · exact core_lonely5_v9 hW hv hne hmax (fun _ => Or.inr h)
  · exact core_lonely5_v9 hW hv hne hmax (fun hEq' => (hEq hEq').elim)

/-- **k=4 主定理（v10，支 (iii) 组装收口）**：残差 = v9
残差，但支 (iii) 收窄为「不交 ∧（锚 ∈ {5,10} ∨ 混合 FC
∨ 约化锚 ∈ {5,10}）」（见 `core_lonely5_v10` 说明）。
h2 层混合支由组装引理排除、膨胀支由 `Finset.univ.gcd
w = 1` 迫使膨胀因子 d₀ = 1 而并入小锚支。其余各支与
v9 逐字相同。 -/
theorem h2_4_v10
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
  refine h2_4_v9 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with (h | h | h) | h
  · rcases h with ⟨hd01, hd02, hd12, hrest⟩
    rcases hrest with (hsm | hmix | hdil)
    · exact Or.inl (Or.inl ⟨hd01, hd02, hd12, hsm⟩)
    · exfalso
      have hcov : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
          ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
          ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
          = Finset.range (w (anchorIdx4 w)) :=
        (antipodal5_fail_iff (hpos _)).mpr hEq
      have hneA : w (killerA4 w) ≠ w (anchorIdx4 w) := by
        rcases anchor_killer_indices w with ⟨ha, hA, _, _⟩
          | ⟨ha, hA, _, _⟩ | ⟨ha, hA, _, _⟩ | ⟨ha, hA, _, _⟩ <;>
          rw [hA, ha] <;> exact hmono.injective.ne (by decide)
      have hneB : w (killerB4 w) ≠ w (anchorIdx4 w) := by
        rcases anchor_killer_indices w with ⟨ha, _, hB, _⟩
          | ⟨ha, _, hB, _⟩ | ⟨ha, _, hB, _⟩ | ⟨ha, _, hB, _⟩ <;>
          rw [hB, ha] <;> exact hmono.injective.ne (by decide)
      have hneC : w (killerC4 w) ≠ w (anchorIdx4 w) := by
        rcases anchor_killer_indices w with ⟨ha, _, _, hC⟩
          | ⟨ha, _, _, hC⟩ | ⟨ha, _, _, hC⟩ | ⟨ha, _, _, hC⟩ <;>
          rw [hC, ha] <;> exact hmono.injective.ne (by decide)
      exact disjoint_cover_mixed_fc_impossible (hpos _)
        ⟨hpos _, hpos _, hpos _⟩ ⟨hneA, hneB, hneC⟩
        ⟨fun hj => anchorIdx4_max hmono _ hj,
         fun hj => anchorIdx4_max hmono _ hj,
         fun hj => anchorIdx4_max hmono _ hj⟩
        hcov hd01 hd02 hd12 hmix
    · set d₀ := Nat.gcd (w (anchorIdx4 w))
        ((w (killerA4 w)).gcd ((w (killerB4 w)).gcd
          (w (killerC4 w)))) with hd₀def
      have hdW : d₀ ∣ w (anchorIdx4 w) := Nat.gcd_dvd_left _ _
      have hdA : d₀ ∣ w (killerA4 w) :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      have hdB : d₀ ∣ w (killerB4 w) :=
        dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      have hdC : d₀ ∣ w (killerC4 w) :=
        dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      have hmem : ∀ i : Fin 4, i = anchorIdx4 w ∨ i = killerA4 w
          ∨ i = killerB4 w ∨ i = killerC4 w := by
        intro i
        rcases anchor_killer_indices w with ⟨ha, hA, hB, hC⟩
          | ⟨ha, hA, hB, hC⟩ | ⟨ha, hA, hB, hC⟩
          | ⟨ha, hA, hB, hC⟩ <;>
          · rw [ha, hA, hB, hC]; fin_cases i <;> decide
      have hdvd : ∀ i : Fin 4, d₀ ∣ w i := by
        intro i
        rcases hmem i with rfl | rfl | rfl | rfl
        · exact hdW
        · exact hdA
        · exact hdB
        · exact hdC
      have hd1 : d₀ ∣ Finset.univ.gcd w :=
        Finset.dvd_gcd (fun i _ => hdvd i)
      rw [hgcd] at hd1
      have hd₀eq : d₀ = 1 := Nat.dvd_one.mp hd1
      rw [hd₀eq, Nat.div_one] at hdil
      exact Or.inl (Or.inl ⟨hd01, hd02, hd12, hdil⟩)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr h

/-- **残差覆盖（v9 ⟹ v10）**：v9 残差覆盖蕴含 v10
残差覆盖——支 (iii) 的锚条件并入 v10 支 (iii) 的第一
分量，其余各支原样。故 `h2_4_v10` 的收窄不丢任何
构型。 -/
theorem residual_v10_of_residual_v9
    (h9 : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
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
  rcases h9 w hpos hmono hgcd hEq with (h | h | h) | h
  · exact Or.inl (Or.inl ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2⟩)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr h))
  · exact Or.inr h

end LonelyRunner
