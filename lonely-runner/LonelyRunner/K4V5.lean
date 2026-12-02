/-
# Lonely Runner — k=4 主定理 v5（里程碑 14，深缺陷支放电）

对应进展-14.md：在 v4 的基础上放电深缺陷杀手（`W' = 5`、
`e5Of = −5`）的两类同伴构型——

* **(N,N)**：两同伴皆非均匀（`5 ∣ W'ᵢ`）。由 `K4NN` 的分类
  （`nn_classification`：逐类密度等号 + 类 2 双消失 +
  `W' ∈ {5, 10}`）组装出两两不交（`deep_nn_disjoint`）与公共
  因子（`deep_nn_common_dvd`）；在 h2 层与 `gcd = 1` 合成锚
  `W ∈ {5, 10}`，即 v4 残差第一支。故 (N,N) 不再出现在 v5
  残差中（核心层以引理形式保留，h2 层路由进第一支）。
* **混合且行匹配**：一同伴均匀、一同伴非均匀，且约化型组
  `(Wu, vu, Wn, vn, v₀/(W/5), lcm(5, Wu, Wn))` 命中 `K4Lift`
  的 1088 行见证表 `l3Data` 中某行。由周期提升
  （`l3_spec_lifted`）+ 杀手速度缩放恒等式，该行见证点在
  尺度 `W` 下仍被三名杀手全漏——与全覆盖矛盾
  （`mixed_discharge`），故该支永假。

v5 残差 = v4 残差 ∨ 上述混合行匹配支（核心层）；h2 层残差
= v4 残差 ∨ ((N,N) 支 ∨ 混合行匹配支)。仍未放电的深缺陷
残余：深缺陷 ∧ 混合 ∧ ¬行匹配（含开放族
`U ∈ {(3,1),(3,5)}` 配大 `W'` 的非均匀同伴，卡点
K4-1b′-L3∞；及密度不存活有限对的混合构型，其密度排除仅在
探针层核验、未形式化）。深缺陷角色固定为 killerA（`v₀`），
其余置换结构相同但未折入。
-/

import LonelyRunner.K4V4
import LonelyRunner.K4NN
import LonelyRunner.K4Lift

namespace LonelyRunner

open Finset

/-- **混合行匹配放电**：深缺陷杀手 `v₀`（`W' = 5`）+ 均匀
同伴 `u` + 非均匀同伴 `n`，若约化型组命中见证表 `l3Data`
某行，则全覆盖不可能：见证点 `m` 在尺度 `L = lcm(5, Wu, Wn)`
下被三名杀手全漏，周期提升到尺度 `W`（`L ∣ W`）后仍全漏，
而三名杀手在尺度 `W` 下的速度恰为提升后的速度。 -/
theorem mixed_discharge {W v₀ u n m : ℕ} (hW : 0 < W)
    (hWp : W / v₀.gcd W = 5)
    (hrow : (W / u.gcd W, u / u.gcd W, W / n.gcd W, n / n.gcd W,
        v₀ / (W / 5),
        Nat.lcm (Nat.lcm 5 (W / u.gcd W)) (W / n.gcd W), m) ∈ l3Data)
    (hfail : BadF5 W v₀ ∪ BadF5 W u ∪ BadF5 W n = Finset.range W) :
    False := by
  classical
  set Wu := W / u.gcd W with hWu_def
  set Wn := W / n.gcd W with hWn_def
  set L := Nat.lcm (Nat.lcm 5 Wu) Wn with hL_def
  have hWu_pos : 0 < Wu :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right u W))
      (Nat.gcd_pos_of_pos_right u hW)
  have hWn_pos : 0 < Wn :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right n W))
      (Nat.gcd_pos_of_pos_right n hW)
  have h5W : 5 ∣ W := by
    have h1 : W = v₀.gcd W * (W / v₀.gcd W) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
    rw [hWp] at h1
    exact ⟨v₀.gcd W, by omega⟩
  have hWuW : Wu ∣ W := by
    have h1 : W = u.gcd W * Wu :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right u W)).symm
    exact ⟨u.gcd W, h1.trans (Nat.mul_comm _ _)⟩
  have hWnW : Wn ∣ W := by
    have h1 : W = n.gcd W * Wn :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right n W)).symm
    exact ⟨n.gcd W, h1.trans (Nat.mul_comm _ _)⟩
  have hLW : L ∣ W := Nat.lcm_dvd (Nat.lcm_dvd h5W hWuW) hWnW
  have h5L : 5 ∣ L :=
    dvd_trans (Nat.dvd_lcm_left 5 Wu) (Nat.dvd_lcm_left _ Wn)
  have hWuL : Wu ∣ L :=
    dvd_trans (Nat.dvd_lcm_right 5 Wu) (Nat.dvd_lcm_left _ Wn)
  have hWnL : Wn ∣ L := Nat.dvd_lcm_right _ Wn
  have hLpos : 0 < L := by
    have h1 : 0 < Nat.lcm 5 Wu := by
      unfold Nat.lcm
      exact Nat.div_pos
        (Nat.le_trans (Nat.gcd_le_left Wu (by norm_num))
          (Nat.le_mul_of_pos_right 5 hWu_pos))
        (Nat.gcd_pos_of_pos_left Wu (by norm_num))
    rw [hL_def]
    unfold Nat.lcm
    exact Nat.div_pos
      (Nat.le_trans (Nat.gcd_le_left Wn h1)
        (Nat.le_mul_of_pos_right (Nat.lcm 5 Wu) hWn_pos))
      (Nat.gcd_pos_of_pos_left Wn h1)
  have hk : 0 < W / L := Nat.div_pos (Nat.le_of_dvd hW hLW) hLpos
  have ddm : ∀ a : ℕ, a ∣ L → (W / L) * (L / a) = W / a := by
    intro a ha
    have hapos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        exact absurd (Nat.zero_dvd.mp ha) (by omega)
      · exact h
    calc (W / L) * (L / a)
        = ((W / L) * (L / a) * a) / a := by
          rw [Nat.mul_div_cancel _ hapos]
      _ = ((W / L) * L) / a := by
          rw [mul_assoc, Nat.div_mul_cancel ha]
      _ = W / a := by
          rw [Nat.div_mul_cancel hLW]
  have hg₀ : v₀.gcd W = W / 5 := by
    have h1 : W = v₀.gcd W * (W / v₀.gcd W) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
    rw [hWp] at h1
    have h2 : W = 5 * (W / 5) := (Nat.mul_div_cancel' h5W).symm
    omega
  have hv₀dvd : W / 5 ∣ v₀ := by
    rw [← hg₀]
    exact Nat.gcd_dvd_left v₀ W
  have hsp0 : (W / L) * ((L / 5) * (v₀ / (W / 5))) = v₀ := by
    calc (W / L) * ((L / 5) * (v₀ / (W / 5)))
        = ((W / L) * (L / 5)) * (v₀ / (W / 5)) := by rw [mul_assoc]
      _ = (W / 5) * (v₀ / (W / 5)) := by rw [ddm 5 h5L]
      _ = v₀ := Nat.mul_div_cancel' hv₀dvd
  have hspu : (W / L) * ((L / Wu) * (u / u.gcd W)) = u := by
    calc (W / L) * ((L / Wu) * (u / u.gcd W))
        = ((W / L) * (L / Wu)) * (u / u.gcd W) := by rw [mul_assoc]
      _ = (W / Wu) * (u / u.gcd W) := by rw [ddm Wu hWuL]
      _ = u.gcd W * (u / u.gcd W) := by
          rw [show W / Wu = u.gcd W from by
            have h1 : W = u.gcd W * Wu :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right u W)).symm
            conv_lhs => rw [h1]
            exact Nat.mul_div_cancel _ hWu_pos]
      _ = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u W)
  have hspn : (W / L) * ((L / Wn) * (n / n.gcd W)) = n := by
    calc (W / L) * ((L / Wn) * (n / n.gcd W))
        = ((W / L) * (L / Wn)) * (n / n.gcd W) := by rw [mul_assoc]
      _ = (W / Wn) * (n / n.gcd W) := by rw [ddm Wn hWnL]
      _ = n.gcd W * (n / n.gcd W) := by
          rw [show W / Wn = n.gcd W from by
            have h1 : W = n.gcd W * Wn :=
              (Nat.mul_div_cancel' (Nat.gcd_dvd_right n W)).symm
            conv_lhs => rw [h1]
            exact Nat.mul_div_cancel _ hWn_pos]
      _ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n W)
  obtain ⟨hmk, hd, hu, hn⟩ := l3_spec_lifted hk hrow
  rw [Nat.div_mul_cancel hLW] at hmk hd hu hn
  rw [hsp0] at hd
  rw [hspu] at hu
  rw [hspn] at hn
  have hmW : m ∈ Finset.range W := Finset.mem_range.mpr hmk
  rw [← hfail] at hmW
  rcases Finset.mem_union.mp hmW with h | h
  · rcases Finset.mem_union.mp h with h0 | hu'
    · exact hd h0
    · exact hu hu'
  · exact hn h

/-- **k=4 核心（v5，深缺陷混合支放电）**：残差假设比 v4 多
一个由 `mixed_discharge` 放电的析取支（见文件头）：深缺陷
`v₀` + 混合双同伴 + 见证行匹配。 -/
theorem core_lonely5_v5 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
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
            m) ∈ l3Data)))) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  refine core_lonely5_v4 hW hv hne hmax (fun hEq => ?_)
  rcases hres hEq with h | ⟨hWp, -, horient⟩
  · exact h
  · exfalso
    have hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂
        = Finset.range W := (antipodal5_fail_iff hW).mpr hEq
    rcases horient with ⟨-, -, m, hrow⟩ | ⟨-, -, m, hrow⟩
    · exact mixed_discharge hW hWp hrow hfail
    · have hfail' : BadF5 W v₀ ∪ BadF5 W v₂ ∪ BadF5 W v₁
          = Finset.range W := by
        rw [Finset.union_assoc,
          Finset.union_comm (BadF5 W v₂) (BadF5 W v₁),
          ← Finset.union_assoc, hfail]
      exact mixed_discharge hW hWp hrow hfail'

/-- **k=4 主定理（v5）**：残差假设为 v4 残差与深缺陷放电支
的析取（见文件头）。深缺陷支含两部分：(N,N)（路由进 v4
第一支：不交 + 锚）与混合行匹配（`mixed_discharge` 永假）。
故本假设严格弱于 v4 残差。 -/
theorem h2_4_v5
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
                    m) ∈ l3Data)))) :
    H2_4 := by
  refine h2_4_v4 (fun w hpos hmono hgcd hEq => ?_)
  rcases hres w hpos hmono hgcd hEq with h | hD4 | hD4
  · exact h
  · -- (N,N)：路由进 v4 第一支
    obtain ⟨hWp, he, h5₁, h5₂⟩ := hD4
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
    obtain ⟨h01, h02, h12⟩ :=
      deep_nn_disjoint hW h5W hWp he hfail h5₁ h5₂
    obtain ⟨d, hdW, hd0, hd1, hd2, hWd⟩ :=
      deep_nn_common_dvd hW h5W hWp he hfail h5₁ h5₂
    have hdvd : d ∣ Finset.univ.gcd w := by
      apply Finset.dvd_gcd
      intro i _
      by_cases h3 : (4 + 1) ∣ w 3
      · have ha : anchorIdx4 w = 3 := by
          unfold anchorIdx4; rw [if_pos h3]
        have hA : killerA4 w = 0 := by
          unfold killerA4; rw [if_pos h3]
        have hB : killerB4 w = 1 := by
          unfold killerB4; rw [if_pos h3]
        have hC : killerC4 w = 2 := by
          unfold killerC4; rw [if_pos h3]
        rw [ha] at hdW
        rw [hA] at hd0
        rw [hB] at hd1
        rw [hC] at hd2
        fin_cases i
        · exact hd0
        · exact hd1
        · exact hd2
        · exact hdW
      · by_cases h2 : (4 + 1) ∣ w 2
        · have ha : anchorIdx4 w = 2 := by
            unfold anchorIdx4; rw [if_neg h3, if_pos h2]
          have hA : killerA4 w = 0 := by
            unfold killerA4; rw [if_neg h3, if_pos h2]
          have hB : killerB4 w = 1 := by
            unfold killerB4; rw [if_neg h3, if_pos h2]
          have hC : killerC4 w = 3 := by
            unfold killerC4; rw [if_neg h3, if_pos h2]
          rw [ha] at hdW
          rw [hA] at hd0
          rw [hB] at hd1
          rw [hC] at hd2
          fin_cases i
          · exact hd0
          · exact hd1
          · exact hdW
          · exact hd2
        · by_cases h1 : (4 + 1) ∣ w 1
          · have ha : anchorIdx4 w = 1 := by
              unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_pos h1]
            have hA : killerA4 w = 0 := by
              unfold killerA4; rw [if_neg h3, if_neg h2, if_pos h1]
            have hB : killerB4 w = 2 := by
              unfold killerB4; rw [if_neg h3, if_neg h2, if_pos h1]
            have hC : killerC4 w = 3 := by
              unfold killerC4; rw [if_neg h3, if_neg h2, if_pos h1]
            rw [ha] at hdW
            rw [hA] at hd0
            rw [hB] at hd1
            rw [hC] at hd2
            fin_cases i
            · exact hd0
            · exact hdW
            · exact hd1
            · exact hd2
          · have ha : anchorIdx4 w = 0 := by
              unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_neg h1]
            have hA : killerA4 w = 1 := by
              unfold killerA4; rw [if_neg h3, if_neg h2, if_neg h1]
            have hB : killerB4 w = 2 := by
              unfold killerB4; rw [if_neg h3, if_neg h2, if_neg h1]
            have hC : killerC4 w = 3 := by
              unfold killerC4; rw [if_neg h3, if_neg h2, if_neg h1]
            rw [ha] at hdW
            rw [hA] at hd0
            rw [hB] at hd1
            rw [hC] at hd2
            fin_cases i
            · exact hdW
            · exact hd0
            · exact hd1
            · exact hd2
    rw [hgcd] at hdvd
    have hd1' : d = 1 := Nat.dvd_one.mp hdvd
    have hanchor : w (anchorIdx4 w) = 5 ∨ w (anchorIdx4 w) = 10 := by
      rcases hWd with h | h
      · left
        rw [hd1'] at h
        simpa using h
      · right
        rw [hd1'] at h
        simpa using h
    exact Or.inl ⟨h01, h02, h12, hanchor⟩
  · -- 混合行匹配：永假
    exfalso
    obtain ⟨hWp, -, horient⟩ := hD4
    have hW : 0 < w (anchorIdx4 w) := hpos _
    have hfail : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
          ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
          ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
        = Finset.range (w (anchorIdx4 w)) :=
      (antipodal5_fail_iff hW).mpr hEq
    rcases horient with ⟨-, -, m, hrow⟩ | ⟨-, -, m, hrow⟩
    · exact mixed_discharge hW hWp hrow hfail
    · have hfail' : BadF5 (w (anchorIdx4 w)) (w (killerA4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerC4 w))
            ∪ BadF5 (w (anchorIdx4 w)) (w (killerB4 w))
          = Finset.range (w (anchorIdx4 w)) := by
        rw [← hfail]
        ext x
        simp only [Finset.mem_union]
        tauto
      exact mixed_discharge hW hWp hrow hfail'

end LonelyRunner
