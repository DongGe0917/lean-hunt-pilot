/-
# Lonely Runner — k=4 支 (iii) K4-4c：不交失败的联立分类（里程碑 21）

把 M20 的纤维缺陷和算术筛（`K4Fiber`）与失败方程 `K4FailEq`
联立，对「两两不交 ∧ 全覆盖」的失败构型做 FC 计数分层分类：

- **纤维划分和与 F2 筛**：坏集基数 = 各纤维交集基数之和
  （`badF5_card_eq_sum_fiber`）；F2 杀手每纤维 1–2 坏点
  ⟹ `W/5 ≤ |Bad| ≤ 2(W/5)`（`f2_badF5_card_bounds`），等价地
  整数筛 `−W ≤ g·e5Of ≤ 0`（`f2_ge_bounds`）——FC=0 不交构型
  中每名杀手的缺陷贡献被算术层钉死在此带内。
- **2-FC 不交覆盖不可能**（`not_disjoint_cover_of_two_fc`
  及 F2 位置的两个置换型）：M20 精确平铺 `g₀e₀+g₁e₁ = W`
  与不交失败 `Σge = −W` 联立迫使 F2 杀手 `g₂e₂ = −2W`、
  坏集基数 0，与纤维界 `≥ W/5 ≥ 1` 矛盾。连同 M20 的
  `not_cover_of_one_fc`（1-FC 根本不可覆盖），混合 FC
  （恰 1 或 2 个 FC）的不交覆盖构型全部排除
  （`disjoint_cover_mixed_fc_impossible`，核心层组装引理）。
- **膨胀恒等式与下降**：`m ∈ BadF5 (dW) (dv) ⟺ m < dW ∧
  m % W ∈ BadF5 W v`（`badF5_dilation_iff`）；不交覆盖在
  膨胀下下降（`disjoint_cover_dilation_descent`），并可约化
  到原始构型（除以 `d₀ = gcd(W, v₀, v₁, v₂)`，约化后 gcd = 1，
  `disjoint_cover_primitive_descent`）。于是 BadF5 层分类：
  不交覆盖 ⟺ 原始不交覆盖的膨胀；探针（W₀ ≤ 75）原始锚
  集合为 {3,4,5,6,7,8,10,12}，其中 5∣W₀ 者恰 {5, 10}
  （一般情形的原始分类 = 卡点 K4-4c-P，见进展-21）。

假设 (ii) 全程未用（如实记录）。见进展-21。
-/

import LonelyRunner.K4Fiber

namespace LonelyRunner

/-! ## 纤维划分和与 F2 算术筛 -/

/-- **纤维划分和**：`5 ∣ W` 时坏集被 `W/5` 条纤维划分，
基数 = 各纤维交集基数之和。 -/
theorem badF5_card_eq_sum_fiber {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W) :
    (BadF5 W v).card
      = ∑ a ∈ Finset.range (W / 5), (BadF5 W v ∩ fiber5 W a).card := by
  classical
  have hq : 0 < W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
  have hset : BadF5 W v = (Finset.range (W / 5)).biUnion
      (fun a => BadF5 W v ∩ fiber5 W a) := by
    ext m
    constructor
    · intro hm
      have hmW : m < W := (mem_badF5.mp hm).1
      refine Finset.mem_biUnion.mpr
        ⟨m % (W / 5), Finset.mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
      exact Finset.mem_inter.mpr ⟨hm, mem_fiber5_self h5 hmW⟩
    · intro hm
      obtain ⟨a, -, hmfib⟩ := Finset.mem_biUnion.mp hm
      exact (Finset.mem_inter.mp hmfib).1
  have hdisj : ∀ x ∈ Finset.range (W / 5), ∀ y ∈ Finset.range (W / 5),
      x ≠ y → Disjoint (BadF5 W v ∩ fiber5 W x)
        (BadF5 W v ∩ fiber5 W y) := by
    intro x hx y hy hne
    have hxlt : x < W / 5 := Finset.mem_range.mp hx
    have hylt : y < W / 5 := Finset.mem_range.mp hy
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hmod : ∀ {a : ℕ}, a < W / 5 → z ∈ fiber5 W a → z % (W / 5) = a := by
      intro a ha hz
      obtain ⟨k, -, rfl⟩ := mem_fiber5.mp hz
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    exact hne ((hmod hxlt (Finset.mem_inter.mp hz1).2).symm.trans
      (hmod hylt (Finset.mem_inter.mp hz2).2))
  conv_lhs => rw [hset]
  rw [Finset.card_biUnion hdisj]

/-- **F2 纤维界**：`5 ∣ W` 时 F2 杀手每纤维恰 1–2 个坏点，
故总基数介于 `W/5` 与 `2(W/5)` 之间。 -/
theorem f2_badF5_card_bounds {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hf2 : ¬ 5 ∣ v.gcd W) :
    W / 5 ≤ (BadF5 W v).card ∧ (BadF5 W v).card ≤ 2 * (W / 5) := by
  classical
  rw [badF5_card_eq_sum_fiber hW h5]
  constructor
  · calc W / 5 = ∑ a ∈ Finset.range (W / 5), 1 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    _ ≤ ∑ a ∈ Finset.range (W / 5), (BadF5 W v ∩ fiber5 W a).card := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          have ha' : a < W / 5 := Finset.mem_range.mp ha
          rcases badF5_inter_fiber5_card_of_f2 hW h5 hf2 ha' with h | h <;> omega
  · calc ∑ a ∈ Finset.range (W / 5), (BadF5 W v ∩ fiber5 W a).card
        ≤ ∑ a ∈ Finset.range (W / 5), 2 := by
          refine Finset.sum_le_sum (fun a ha => ?_)
          have ha' : a < W / 5 := Finset.mem_range.mp ha
          rcases badF5_inter_fiber5_card_of_f2 hW h5 hf2 ha' with h | h <;> omega
    _ = 2 * (W / 5) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

/-- **FC=0 算术筛（纤维形式）**：`5 ∣ W` 时任一 F2 杀手满足
整数界 `−W ≤ g·e5Of ≤ 0`。特别地，`e5Of > 0` 的杀手在
`5 ∣ W` 时必为 FC 型——不交覆盖的算术筛第一层。 -/
theorem f2_ge_bounds {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hf2 : ¬ 5 ∣ v.gcd W) :
    -(W : ℤ) ≤ (v.gcd W : ℤ) * e5Of W v
      ∧ (v.gcd W : ℤ) * e5Of W v ≤ 0 := by
  have hb := f2_badF5_card_bounds hW h5 hf2
  have h5eq := five_mul_badF5_card (v := v) hW
  have hbz : ((W / 5 : ℕ) : ℤ) ≤ ((BadF5 W v).card : ℤ)
      ∧ ((BadF5 W v).card : ℤ) ≤ 2 * ((W / 5 : ℕ) : ℤ) := by
    constructor
    · exact_mod_cast hb.1
    · exact_mod_cast hb.2
  have hW5 : (5 : ℤ) * ((W / 5 : ℕ) : ℤ) = (W : ℤ) := by
    have h : 5 * (W / 5) = W := Nat.mul_div_cancel' h5
    calc (5 : ℤ) * ((W / 5 : ℕ) : ℤ) = ((5 * (W / 5) : ℕ) : ℤ) := by
          push_cast; ring
    _ = (W : ℤ) := by rw [h]
  omega

/-! ## 2-FC 不交覆盖不可能（与 M20 的 1-FC 定理合组混合 FC 排除） -/

/-- **2-FC 不交覆盖不可能**：覆盖 + 两两不交 + 两 FC + 一 F2
时，M20 的精确平铺 `g₀e₀ + g₁e₁ = W`
（`fc_pair_sum_eq_of_two_fc_o1`，用不交 ⟹ `Ω₀₁₂ = 0`）
与不交失败的 `Σge = −W`
（`sum_e5Of_eq_neg_of_disjoint_fail`）联立迫使 F2 杀手
`g₂e₂ = −2W`，即 `5·|Bad₂| = 2W + g₂e₂ = 0`，与 F2 纤维界
`|Bad₂| ≥ W/5 ≥ 1` 矛盾。 -/
theorem not_disjoint_cover_of_two_fc {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (hf2 : ¬ 5 ∣ v₂.gcd W) :
    False := by
  have htri : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card = 0 := by
    have hle : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card
        ≤ (BadF5 W v₀ ∩ BadF5 W v₁).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  have hsum := fc_pair_sum_eq_of_two_fc_o1 hW h5 hcov hfc0 hfc1 hf2 htri
  have hSig := sum_e5Of_eq_neg_of_disjoint_fail hW hcov h01 h02 h12
  have h5eq := five_mul_badF5_card (v := v₂) hW
  have hb := (f2_badF5_card_bounds hW h5 hf2).1
  have hbz : ((W / 5 : ℕ) : ℤ) ≤ ((BadF5 W v₂).card : ℤ) := by
    exact_mod_cast hb
  have hW5 : (5 : ℤ) * ((W / 5 : ℕ) : ℤ) = (W : ℤ) := by
    have h : 5 * (W / 5) = W := Nat.mul_div_cancel' h5
    calc (5 : ℤ) * ((W / 5 : ℕ) : ℤ) = ((5 * (W / 5) : ℕ) : ℤ) := by
          push_cast; ring
    _ = (W : ℤ) := by rw [h]
  have hq : (1 : ℤ) ≤ ((W / 5 : ℕ) : ℤ) := by
    have h : 1 ≤ W / 5 := Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)
    exact_mod_cast h
  omega

/-- 2-FC 不交覆盖不可能（F2 在首位）。 -/
theorem not_disjoint_cover_of_two_fc_f2_first {W v₀ v₁ v₂ : ℕ}
    (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hf2 : ¬ 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (hfc2 : 5 ∣ v₂.gcd W) :
    False := by
  have hcov' : BadF5 W v₁ ∪ BadF5 W v₂ ∪ BadF5 W v₀ = Finset.range W := by
    rw [Finset.union_comm (BadF5 W v₁ ∪ BadF5 W v₂) (BadF5 W v₀),
      ← Finset.union_assoc]
    exact hcov
  have h10 : (BadF5 W v₁ ∩ BadF5 W v₀).card = 0 := by
    rw [Finset.inter_comm]; exact h01
  have h20 : (BadF5 W v₂ ∩ BadF5 W v₀).card = 0 := by
    rw [Finset.inter_comm]; exact h02
  exact not_disjoint_cover_of_two_fc hW h5 hcov' h12 h10 h20 hfc1 hfc2 hf2

/-- 2-FC 不交覆盖不可能（F2 在中位）。 -/
theorem not_disjoint_cover_of_two_fc_f2_mid {W v₀ v₁ v₂ : ℕ}
    (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hfc0 : 5 ∣ v₀.gcd W) (hf2 : ¬ 5 ∣ v₁.gcd W) (hfc2 : 5 ∣ v₂.gcd W) :
    False := by
  have hcov' : BadF5 W v₀ ∪ BadF5 W v₂ ∪ BadF5 W v₁ = Finset.range W := by
    rw [Finset.union_right_comm]
    exact hcov
  have h21 : (BadF5 W v₂ ∩ BadF5 W v₁).card = 0 := by
    rw [Finset.inter_comm]; exact h12
  exact not_disjoint_cover_of_two_fc hW h5 hcov' h02 h01 h21 hfc0 hfc2 hf2

/-- **混合 FC 不交覆盖不可能（核心层组装引理）**：正性、
不等锚、锚最大性之下，覆盖 + 两两不交 + FC 计数恰 1 或 2
（即 ¬全FC ∧ ¬全F2）不可能。计数 1 由 M20
`not_cover_of_one_fc`（FC 杀手 `< W` 由 `5 ∣ v`、锚最大性、
不等锚读出），计数 2 由 `not_disjoint_cover_of_two_fc`
及其置换型。 -/
theorem disjoint_cover_mixed_fc_impossible {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ W ∧ v₁ ≠ W ∧ v₂ ≠ W)
    (hmax : (5 ∣ v₀ → v₀ ≤ W) ∧ (5 ∣ v₁ → v₁ ≤ W) ∧ (5 ∣ v₂ → v₂ ≤ W))
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hmix : ¬ (5 ∣ v₀.gcd W ∧ 5 ∣ v₁.gcd W ∧ 5 ∣ v₂.gcd W)
      ∧ ¬ (¬ 5 ∣ v₀.gcd W ∧ ¬ 5 ∣ v₁.gcd W ∧ ¬ 5 ∣ v₂.gcd W)) :
    False := by
  have h5W : ∀ {v : ℕ}, 5 ∣ v.gcd W → 5 ∣ W := by
    intro v hv
    exact dvd_trans hv (Nat.gcd_dvd_right v W)
  have hlt : ∀ {v : ℕ}, 5 ∣ v.gcd W → v ≠ W → (5 ∣ v → v ≤ W) → v < W := by
    intro v hg hne hmax
    exact lt_of_le_of_ne (hmax (dvd_trans hg (Nat.gcd_dvd_left v W))) hne
  by_cases h0 : 5 ∣ v₀.gcd W <;> by_cases h1 : 5 ∣ v₁.gcd W <;>
    by_cases h2 : 5 ∣ v₂.gcd W
  · exact (hmix.1 ⟨h0, h1, h2⟩).elim
  · exact not_disjoint_cover_of_two_fc hW (h5W h0) hcov h01 h02 h12 h0 h1 h2
  · exact not_disjoint_cover_of_two_fc_f2_mid hW (h5W h0) hcov h01 h02 h12
      h0 h1 h2
  · exact (not_cover_of_one_fc hW (h5W h0) h0 hv.1
      (hlt h0 hne.1 hmax.1) h1 h2) hcov
  · exact not_disjoint_cover_of_two_fc_f2_first hW (h5W h1) hcov h01 h02 h12
      h0 h1 h2
  · have hcov' : BadF5 W v₁ ∪ BadF5 W v₀ ∪ BadF5 W v₂
        = Finset.range W := by
      rw [Finset.union_comm (BadF5 W v₁) (BadF5 W v₀)]
      exact hcov
    exact (not_cover_of_one_fc hW (h5W h1) h1 hv.2.1
      (hlt h1 hne.2.1 hmax.2.1) h0 h2) hcov'
  · have hcov' : BadF5 W v₂ ∪ BadF5 W v₀ ∪ BadF5 W v₁
        = Finset.range W := by
      rw [Finset.union_right_comm,
        Finset.union_comm (BadF5 W v₂ ∪ BadF5 W v₁) (BadF5 W v₀),
        Finset.union_comm (BadF5 W v₂) (BadF5 W v₁),
        ← Finset.union_assoc]
      exact hcov
    exact (not_cover_of_one_fc hW (h5W h2) h2 hv.2.2
      (hlt h2 hne.2.2 hmax.2.2) h0 h1) hcov'
  · exact (hmix.2 ⟨h0, h1, h2⟩).elim

/-! ## 膨胀恒等式与下降 -/

/-- **膨胀恒等式**：`m ∈ BadF5 (d*W) (d*v)` 当且仅当
`m < d*W` 且 `m % W ∈ BadF5 W v`。两边经 `mem_badF5_mod`
约化到同一 `Bpat5` 条件（`gcd (d*v) (d*W) = d * gcd v W`、
约化参数不变、`m % (W/g) = (m % W) % (W/g)`）。 -/
theorem badF5_dilation_iff {W v d m : ℕ} (hW : 0 < W) (hd : 0 < d) :
    m ∈ BadF5 (d * W) (d * v) ↔ m < d * W ∧ m % W ∈ BadF5 W v := by
  classical
  have hgcd : (d * v).gcd (d * W) = d * v.gcd W := Nat.gcd_mul_left d v W
  have hdiv1 : d * W / (d * v.gcd W) = W / v.gcd W :=
    Nat.mul_div_mul_left _ _ hd
  have hdiv2 : d * v / (d * v.gcd W) = v / v.gcd W :=
    Nat.mul_div_mul_left _ _ hd
  have hdvd : W / v.gcd W ∣ W :=
    ⟨v.gcd W, by rw [mul_comm]; exact (Nat.mul_div_cancel'
      (Nat.gcd_dvd_right v W)).symm⟩
  rw [mem_badF5_mod (Nat.mul_pos hd hW), hgcd, hdiv1, hdiv2,
    mem_badF5_mod hW]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ⟨Nat.mod_lt _ hW, ?_⟩⟩
    rw [Nat.mod_mod_of_dvd _ hdvd]
    exact h2
  · rintro ⟨h1, -, h3⟩
    refine ⟨h1, ?_⟩
    rwa [Nat.mod_mod_of_dvd _ hdvd] at h3

/-- **膨胀下降**：膨胀构型 `(dW; dv₀, dv₁, dv₂)` 覆盖 +
两两不交 ⟹ 原构型 `(W; v₀, v₁, v₂)` 覆盖 + 两两不交。 -/
theorem disjoint_cover_dilation_descent {W v₀ v₁ v₂ d : ℕ} (hW : 0 < W)
    (hd : 0 < d)
    (hcov : BadF5 (d * W) (d * v₀) ∪ BadF5 (d * W) (d * v₁)
      ∪ BadF5 (d * W) (d * v₂) = Finset.range (d * W))
    (h01 : (BadF5 (d * W) (d * v₀) ∩ BadF5 (d * W) (d * v₁)).card = 0)
    (h02 : (BadF5 (d * W) (d * v₀) ∩ BadF5 (d * W) (d * v₂)).card = 0)
    (h12 : (BadF5 (d * W) (d * v₁) ∩ BadF5 (d * W) (d * v₂)).card = 0) :
    BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W
    ∧ (BadF5 W v₀ ∩ BadF5 W v₁).card = 0
    ∧ (BadF5 W v₀ ∩ BadF5 W v₂).card = 0
    ∧ (BadF5 W v₁ ∩ BadF5 W v₂).card = 0 := by
  classical
  have hmem : ∀ (v x : ℕ), x < W
      → (x ∈ BadF5 W v ↔ x ∈ BadF5 (d * W) (d * v)) := by
    intro v x hx
    rw [badF5_dilation_iff hW hd, Nat.mod_eq_of_lt hx]
    constructor
    · intro h
      exact ⟨Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left W hd), h⟩
    · intro h
      exact h.2
  have hdisj : ∀ {v u : ℕ},
      (BadF5 (d * W) (d * v) ∩ BadF5 (d * W) (d * u)).card = 0
      → (BadF5 W v ∩ BadF5 W u).card = 0 := by
    intro v u hcard
    refine Finset.card_eq_zero.mpr
      (Finset.eq_empty_of_forall_notMem (fun x hx => ?_))
    have hxW : x < W := (mem_badF5.mp (Finset.mem_inter.mp hx).1).1
    have hxbig : x ∈ BadF5 (d * W) (d * v) ∩ BadF5 (d * W) (d * u) :=
      Finset.mem_inter.mpr ⟨(hmem v x hxW).mp (Finset.mem_inter.mp hx).1,
        (hmem u x hxW).mp (Finset.mem_inter.mp hx).2⟩
    have hpos : 0 < (BadF5 (d * W) (d * v) ∩ BadF5 (d * W) (d * u)).card :=
      Finset.card_pos.mpr ⟨x, hxbig⟩
    omega
  refine ⟨?_, hdisj h01, hdisj h02, hdisj h12⟩
  ext x
  simp only [Finset.mem_union, Finset.mem_range]
  constructor
  · rintro ((h | h) | h)
    · exact (mem_badF5.mp h).1
    · exact (mem_badF5.mp h).1
    · exact (mem_badF5.mp h).1
  · intro hx
    have hx2 : x < d * W :=
      Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left W hd)
    have hxU : x ∈ BadF5 (d * W) (d * v₀) ∪ BadF5 (d * W) (d * v₁)
        ∪ BadF5 (d * W) (d * v₂) := by
      rw [hcov]; exact Finset.mem_range.mpr hx2
    simp only [Finset.mem_union] at hxU
    rcases hxU with (h | h) | h
    · exact Or.inl (Or.inl ((hmem v₀ x hx).mpr h))
    · exact Or.inl (Or.inr ((hmem v₁ x hx).mpr h))
    · exact Or.inr ((hmem v₂ x hx).mpr h)

/-- **gcd 除法引理**：`gcd (a/k) (b/k) = gcd a b / k`
（由 `Nat.gcd_mul_left` 两边乘 `k` 读出）。 -/
theorem gcd_div_gcd_div {a b k : ℕ} (hk : 0 < k) (hka : k ∣ a)
    (hkb : k ∣ b) :
    Nat.gcd (a / k) (b / k) = Nat.gcd a b / k := by
  have hkg : k ∣ Nat.gcd a b := Nat.dvd_gcd hka hkb
  have key : k * Nat.gcd (a / k) (b / k) = k * (Nat.gcd a b / k) := by
    rw [Nat.mul_div_cancel' hkg, ← Nat.gcd_mul_left,
      Nat.mul_div_cancel' hka, Nat.mul_div_cancel' hkb]
  exact Nat.eq_of_mul_eq_mul_left hk key

/-- **原始下降**：不交覆盖构型除以
`d₀ = gcd(W, v₀, v₁, v₂)` 后仍是不交覆盖，且约化构型
的 gcd 恰为 1（原始性）。与膨胀恒等式合读：BadF5 层
不交覆盖 ⟺ 原始不交覆盖的膨胀。 -/
theorem disjoint_cover_primitive_descent {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0) :
    BadF5 (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
        (v₀ / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
      ∪ BadF5 (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
          (v₁ / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
      ∪ BadF5 (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
          (v₂ / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
      = Finset.range (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
    ∧ (BadF5 (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
          (v₀ / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
        ∩ BadF5 (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
          (v₁ / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))).card = 0
    ∧ (BadF5 (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
          (v₀ / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
        ∩ BadF5 (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
          (v₂ / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))).card = 0
    ∧ (BadF5 (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
          (v₁ / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
        ∩ BadF5 (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
          (v₂ / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))).card = 0
    ∧ Nat.gcd (W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)))
        ((v₀ / Nat.gcd W (v₀.gcd (v₁.gcd v₂))).gcd
          ((v₁ / Nat.gcd W (v₀.gcd (v₁.gcd v₂))).gcd
            (v₂ / Nat.gcd W (v₀.gcd (v₁.gcd v₂))))) = 1 := by
  set d₀ := Nat.gcd W (v₀.gcd (v₁.gcd v₂)) with hd₀def
  have hd₀pos : 0 < d₀ := Nat.gcd_pos_of_pos_left _ hW
  have hdW : d₀ ∣ W := Nat.gcd_dvd_left _ _
  have hd0' : d₀ ∣ v₀.gcd (v₁.gcd v₂) := Nat.gcd_dvd_right _ _
  have hd12 : d₀ ∣ v₁.gcd v₂ :=
    dvd_trans hd0' (Nat.gcd_dvd_right _ _)
  have hd0 : d₀ ∣ v₀ := dvd_trans hd0' (Nat.gcd_dvd_left _ _)
  have hd1 : d₀ ∣ v₁ := dvd_trans hd12 (Nat.gcd_dvd_left _ _)
  have hd2 : d₀ ∣ v₂ := dvd_trans hd12 (Nat.gcd_dvd_right _ _)
  have hWeq : W = d₀ * (W / d₀) := (Nat.mul_div_cancel' hdW).symm
  have hv0eq : v₀ = d₀ * (v₀ / d₀) := (Nat.mul_div_cancel' hd0).symm
  have hv1eq : v₁ = d₀ * (v₁ / d₀) := (Nat.mul_div_cancel' hd1).symm
  have hv2eq : v₂ = d₀ * (v₂ / d₀) := (Nat.mul_div_cancel' hd2).symm
  rw [hWeq, hv0eq, hv1eq, hv2eq] at hcov
  rw [hWeq, hv0eq, hv1eq] at h01
  rw [hWeq, hv0eq, hv2eq] at h02
  rw [hWeq, hv1eq, hv2eq] at h12
  obtain ⟨hc, hq1, hq2, hq3⟩ := disjoint_cover_dilation_descent
    (Nat.div_pos (Nat.le_of_dvd hW hdW) hd₀pos) hd₀pos hcov h01 h02 h12
  refine ⟨hc, hq1, hq2, hq3, ?_⟩
  have e1 : Nat.gcd (v₁ / d₀) (v₂ / d₀) = (v₁.gcd v₂) / d₀ :=
    gcd_div_gcd_div hd₀pos (dvd_trans hd12 (Nat.gcd_dvd_left _ _))
      (dvd_trans hd12 (Nat.gcd_dvd_right _ _))
  have e2 : Nat.gcd (v₀ / d₀) ((v₁.gcd v₂) / d₀)
      = (v₀.gcd (v₁.gcd v₂)) / d₀ :=
    gcd_div_gcd_div hd₀pos (dvd_trans hd0' (Nat.gcd_dvd_left _ _))
      (dvd_trans hd0' (Nat.gcd_dvd_right _ _))
  have e3 : Nat.gcd (W / d₀) ((v₀.gcd (v₁.gcd v₂)) / d₀)
      = (W.gcd (v₀.gcd (v₁.gcd v₂))) / d₀ :=
    gcd_div_gcd_div hd₀pos hdW hd0'
  rw [e1, e2, e3]
  exact Nat.div_self hd₀pos

end LonelyRunner
