/-
# K4V13 — k=4 支 (ii) 整体关闭（里程碑 29）

v13 = v12 + 支 (ii) 的 2-FC 层关闭：残差追加永假析取支
(ii-e)「Even W ∧ ¬ 10 ∣ (W + Σge) ∧ 恰两 FC 杀手 ∧
整体 gcd = 1」。放电链（`not_k4FailEq_of_two_fc`）：
K4FailEq ⟹ 覆盖；分类定理 `two_fc_classif` 迫约化交集
为空、即 t = 0（`two_fc_t_eq_zero`，K4-1d-T 的强形式）；
偶 W 版 `bad2_card_four_dvd_of_even`（K4-1d-B；M28 原
陈述缺 Even W 假设、奇 W 有反例，勘误见进展-29）给
4 ∣ |Bad₂|；经 `two_fc_four_dvd_iff` 得 4 ∣ R5，联立
K4FailEq 的 5R = W + Σge 得 20 ∣ (W + Σge)，与
¬ 10 ∣ · 矛盾。三模式（FC 对的三种选法）经 R5 的置换
引理 `R5_swap_mid` / `R5_cyc` 归约到主模式。
假设 (ii) 全程未使用。
-/

import LonelyRunner.K4V12
import LonelyRunner.K4Classif
import LonelyRunner.K4Bad2

namespace LonelyRunner

/-- `R5` 对后两个杀手对称。 -/
theorem R5_swap_mid {W a b c : ℕ} : R5 W a b c = R5 W a c b := by
  unfold R5
  rw [Finset.inter_comm (BadF5 W b) (BadF5 W c),
    Finset.inter_right_comm (BadF5 W a) (BadF5 W b) (BadF5 W c)]
  ring

/-- `R5` 对三个杀手循环对称。 -/
theorem R5_cyc {W a b c : ℕ} : R5 W a b c = R5 W b c a := by
  unfold R5
  rw [Finset.inter_comm ((BadF5 W b) ∩ (BadF5 W c)) (BadF5 W a),
    ← Finset.inter_assoc,
    Finset.inter_comm (BadF5 W b) (BadF5 W a),
    Finset.inter_comm (BadF5 W c) (BadF5 W a)]
  ring

/-- **支 (ii) 的 2-FC 层关闭（核心层）**：核心语境下，
失败方程与「偶 W + 恰两 FC 杀手 + 整体 gcd = 1 +
¬ 10 ∣ (W + Σge)」不相容。机制见文件头。 -/
theorem not_k4FailEq_of_two_fc {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ W ∧ v₁ ≠ W ∧ v₂ ≠ W)
    (hmax : (5 ∣ v₀ → v₀ ≤ W) ∧ (5 ∣ v₁ → v₁ ≤ W) ∧ (5 ∣ v₂ → v₂ ≤ W))
    (hEq : K4FailEq W v₀ v₁ v₂) :
    ¬ (Even W ∧ ¬ (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
        + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
      ∧ ((5 ∣ v₀.gcd W ∧ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W)
        ∨ (5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ 5 ∣ v₂.gcd W)
        ∨ (¬ 5 ∣ v₀.gcd W ∧ 5 ∣ v₁.gcd W ∧ 5 ∣ v₂.gcd W))
      ∧ Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ W)) = 1) := by
  intro hbr
  obtain ⟨hEven, hndvd, hmodes, hgcdEq⟩ := hbr
  have hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W :=
    (antipodal5_fail_iff hW).mpr hEq
  have hgcd : ∀ d : ℕ, d ∣ v₀ → d ∣ v₁ → d ∣ v₂ → d ∣ W → d ≤ 1 := by
    intro d hd0 hd1 hd2 hdW
    have hdvd : d ∣ Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ W)) :=
      Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 (Nat.dvd_gcd hd2 hdW))
    rw [hgcdEq] at hdvd
    exact Nat.le_of_dvd (by norm_num) hdvd
  have hlt : ∀ {v : ℕ}, 5 ∣ v.gcd W → v ≠ W → (5 ∣ v → v ≤ W) → v < W := by
    intro v hg hnev hmaxv
    exact lt_of_le_of_ne (hmaxv (dvd_trans hg (Nat.gcd_dvd_left v W))) hnev
  have hsum : 5 * R5 W v₀ v₁ v₂ = (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
      + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂ := hEq
  have finish : (4 : ℤ) ∣ R5 W v₀ v₁ v₂ → False := by
    intro h4R
    obtain ⟨k, hk⟩ := h4R
    exact hndvd ⟨2 * k, by rw [← hsum, hk]; ring⟩
  rcases hmodes with ⟨hfc0, hfc1, h2⟩ | ⟨hfc0, h1, hfc2⟩ | ⟨h0, hfc1, hfc2⟩
  · -- 模式 1：FC = (v₀, v₁)，F2 = v₂
    have h5 : 5 ∣ W := dvd_trans hfc0 (Nat.gcd_dvd_right v₀ W)
    have hv0 : 0 < v₀ ∧ v₀ < W := ⟨hv.1, hlt hfc0 hne.1 hmax.1⟩
    have hv1 : 0 < v₁ ∧ v₁ < W := ⟨hv.2.1, hlt hfc1 hne.2.1 hmax.2.1⟩
    have hB : 4 ∣ (BadF5 W v₂).card :=
      bad2_card_four_dvd_of_even hW hEven hcov hfc0 hfc1 h2 hv0 hv1 hgcd
    exact finish ((two_fc_four_dvd_iff hW h5 hcov hfc0 hfc1 h2).mpr (by
      rw [two_fc_t_eq_zero hW h5 hcov hfc0 hfc1 h2 hv0 hv1]
      simp only [Nat.cast_zero, zero_add]
      exact_mod_cast hB))
  · -- 模式 2：FC = (v₀, v₂)，F2 = v₁；置换到 (v₀, v₂, v₁)
    have h5 : 5 ∣ W := dvd_trans hfc0 (Nat.gcd_dvd_right v₀ W)
    have hv0 : 0 < v₀ ∧ v₀ < W := ⟨hv.1, hlt hfc0 hne.1 hmax.1⟩
    have hv2 : 0 < v₂ ∧ v₂ < W := ⟨hv.2.2, hlt hfc2 hne.2.2 hmax.2.2⟩
    have hcov' : BadF5 W v₀ ∪ BadF5 W v₂ ∪ BadF5 W v₁ = Finset.range W := by
      rw [← hcov]; ext x; simp only [Finset.mem_union]; tauto
    have hB : 4 ∣ (BadF5 W v₁).card :=
      bad2_card_four_dvd_of_even hW hEven hcov' hfc0 hfc2 h1 hv0 hv2
        (fun d a b c e => hgcd d a c b e)
    have h4R' : (4 : ℤ) ∣ R5 W v₀ v₂ v₁ :=
      (two_fc_four_dvd_iff hW h5 hcov' hfc0 hfc2 h1).mpr (by
        rw [two_fc_t_eq_zero hW h5 hcov' hfc0 hfc2 h1 hv0 hv2]
        simp only [Nat.cast_zero, zero_add]
        exact_mod_cast hB)
    exact finish (by rw [R5_swap_mid]; exact h4R')
  · -- 模式 3：FC = (v₁, v₂)，F2 = v₀；循环到 (v₁, v₂, v₀)
    have h5 : 5 ∣ W := dvd_trans hfc1 (Nat.gcd_dvd_right v₁ W)
    have hv1 : 0 < v₁ ∧ v₁ < W := ⟨hv.2.1, hlt hfc1 hne.2.1 hmax.2.1⟩
    have hv2 : 0 < v₂ ∧ v₂ < W := ⟨hv.2.2, hlt hfc2 hne.2.2 hmax.2.2⟩
    have hcov' : BadF5 W v₁ ∪ BadF5 W v₂ ∪ BadF5 W v₀ = Finset.range W := by
      rw [← hcov]; ext x; simp only [Finset.mem_union]; tauto
    have hB : 4 ∣ (BadF5 W v₀).card :=
      bad2_card_four_dvd_of_even hW hEven hcov' hfc1 hfc2 h0 hv1 hv2
        (fun d a b c e => hgcd d c a b e)
    have h4R' : (4 : ℤ) ∣ R5 W v₁ v₂ v₀ :=
      (two_fc_four_dvd_iff hW h5 hcov' hfc1 hfc2 h0).mpr (by
        rw [two_fc_t_eq_zero hW h5 hcov' hfc1 hfc2 h0 hv1 hv2]
        simp only [Nat.cast_zero, zero_add]
        exact_mod_cast hB)
    exact finish (by rw [R5_cyc]; exact h4R')

/-- **支 (ii) 的 2-FC 层关闭（h2 层）**：h2 语境下，锚
四元组的失败方程与 (ii-e) 支不相容。边条件读法与
`not_k4FailEq_of_one_fc_h2` 同款（四情形 `key` 机器）；
整体 gcd 条件由支本身携带，无需 `Finset.univ.gcd`。 -/
theorem not_k4FailEq_of_two_fc_h2 {w : Fin 4 → ℕ}
    (hpos : ∀ i, 0 < w i) (hmono : StrictMono w)
    (hEq : K4FailEq (w (anchorIdx4 w)) (w (killerA4 w))
      (w (killerB4 w)) (w (killerC4 w))) :
    ¬ (Even (w (anchorIdx4 w))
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
          (Nat.gcd (w (killerC4 w)) (w (anchorIdx4 w)))) = 1) := by
  intro hbr
  have key : ∀ {a k0 k1 k2 : Fin 4}, anchorIdx4 w = a → killerA4 w = k0 →
      killerB4 w = k1 → killerC4 w = k2 →
      w k0 ≠ w a → w k1 ≠ w a → w k2 ≠ w a →
      (5 ∣ w k0 → w k0 ≤ w a) → (5 ∣ w k1 → w k1 ≤ w a) →
      (5 ∣ w k2 → w k2 ≤ w a) → False := by
    intro a k0 k1 k2 ha hA hB hC hne0 hne1 hne2 hm0 hm1 hm2
    rw [ha, hA, hB, hC] at hEq hbr
    exact not_k4FailEq_of_two_fc (hpos a) ⟨hpos k0, hpos k1, hpos k2⟩
      ⟨hne0, hne1, hne2⟩ ⟨hm0, hm1, hm2⟩ hEq hbr
  by_cases h3 : (4 + 1) ∣ w 3
  · exact key (by unfold anchorIdx4; rw [if_pos h3])
      (by unfold killerA4; rw [if_pos h3])
      (by unfold killerB4; rw [if_pos h3])
      (by unfold killerC4; rw [if_pos h3])
      (hmono (show (0 : Fin 4) < 3 by decide)).ne
      (hmono (show (1 : Fin 4) < 3 by decide)).ne
      (hmono (show (2 : Fin 4) < 3 by decide)).ne
      (fun _ => le_of_lt (hmono (show (0 : Fin 4) < 3 by decide)))
      (fun _ => le_of_lt (hmono (show (1 : Fin 4) < 3 by decide)))
      (fun _ => le_of_lt (hmono (show (2 : Fin 4) < 3 by decide)))
  · by_cases h2 : (4 + 1) ∣ w 2
    · exact key (by unfold anchorIdx4; rw [if_neg h3, if_pos h2])
        (by unfold killerA4; rw [if_neg h3, if_pos h2])
        (by unfold killerB4; rw [if_neg h3, if_pos h2])
        (by unfold killerC4; rw [if_neg h3, if_pos h2])
        (hmono (show (0 : Fin 4) < 2 by decide)).ne
        (hmono (show (1 : Fin 4) < 2 by decide)).ne
        (hmono (show (2 : Fin 4) < 3 by decide)).ne'
        (fun _ => le_of_lt (hmono (show (0 : Fin 4) < 2 by decide)))
        (fun _ => le_of_lt (hmono (show (1 : Fin 4) < 2 by decide)))
        (fun h => absurd h h3)
    · by_cases h1 : (4 + 1) ∣ w 1
      · exact key (by unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_pos h1])
          (by unfold killerA4; rw [if_neg h3, if_neg h2, if_pos h1])
          (by unfold killerB4; rw [if_neg h3, if_neg h2, if_pos h1])
          (by unfold killerC4; rw [if_neg h3, if_neg h2, if_pos h1])
          (hmono (show (0 : Fin 4) < 1 by decide)).ne
          (hmono (show (1 : Fin 4) < 2 by decide)).ne'
          (hmono (show (1 : Fin 4) < 3 by decide)).ne'
          (fun _ => le_of_lt (hmono (show (0 : Fin 4) < 1 by decide)))
          (fun h => absurd h h2)
          (fun h => absurd h h3)
      · exact key (by unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_neg h1])
          (by unfold killerA4; rw [if_neg h3, if_neg h2, if_neg h1])
          (by unfold killerB4; rw [if_neg h3, if_neg h2, if_neg h1])
          (by unfold killerC4; rw [if_neg h3, if_neg h2, if_neg h1])
          (hmono (show (0 : Fin 4) < 1 by decide)).ne'
          (hmono (show (0 : Fin 4) < 2 by decide)).ne'
          (hmono (show (0 : Fin 4) < 3 by decide)).ne'
          (fun h => absurd h h1)
          (fun h => absurd h h2)
          (fun h => absurd h h3)

/-- **k=4 核心定理（v13，支 (ii) 的 2-FC 层关闭、支 (ii)
整体关闭）**：支 (ii) 由 v12 的 (ii-a)–(ii-d) 扩为五支：
追加 2-FC 层的永假析取支 (ii-e)「Even ∧ ¬10∣(W + Σge)
∧ 恰两 FC 杀手 ∧ 整体 gcd = 1」，由
`not_k4FailEq_of_two_fc` 放电（分类定理迫 t = 0 +
偶 W 版 K4-1d-B，M29）。其余各支与 v12 逐字相同。 -/
theorem core_lonely5_v13 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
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
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  by_cases hEq : K4FailEq W v₀ v₁ v₂
  · rcases hres hEq with (h | h | h | h | h | h | h) | h
    · exact core_lonely5_v11 hW hv hne hmax
        (fun _ => Or.inl (Or.inl h))
    · exact core_lonely5_v11 hW hv hne hmax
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
    · exact (not_k4FailEq_of_one_fc hW hv hne hmax hEq h.2.2).elim
    · exact (not_k4FailEq_of_two_fc hW hv hne hmax hEq h).elim
    · exact core_lonely5_v11 hW hv hne hmax
        (fun _ => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact core_lonely5_v11 hW hv hne hmax (fun _ => Or.inr h)
  · exact core_lonely5_v11 hW hv hne hmax (fun hEq' => (hEq hEq').elim)

/-- **k=4 主定理（v13，支 (ii) 的 2-FC 层关闭、支 (ii)
整体关闭）**：残差 = v12 残差，但支 (ii) 追加 2-FC 层的
永假析取支 (ii-e)（见 `core_lonely5_v13` 说明），由
`not_k4FailEq_of_two_fc_h2` 在 h2 语境放电。其余各支
与 v12 逐字相同。 -/
theorem h2_4_v13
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
    H2_4 := by
  refine h2_4_v12 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with (h | h | h | h | h | h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact (not_k4FailEq_of_two_fc_h2 hpos hmono hEq h).elim
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inr h

/-- **残差覆盖（v12 ⟹ v13）**：v12 残差覆盖蕴含 v13
残差覆盖——各支原样注入，支 (ii) 的 (ii-a)–(ii-d) 原样、
奇支注入加深一层（(ii-e) 为永假析取支，路由不需要）。
故 `h2_4_v13` 的收窄不丢任何构型。 -/
theorem residual_v13_of_residual_v12
    (h12 : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w →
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
  rcases h12 w hpos hmono hgcd hEq with (h | h | h | h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr h

end LonelyRunner
