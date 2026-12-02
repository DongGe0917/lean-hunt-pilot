/-
# Lonely Runner — k=5 果实 5：不交层型分类（里程碑 43）

对应进展-43.md：不交失败层的型分类形式化关闭 + 逐型处置。
记号：`g = gcd(v, W)`、`W' = W/g`、`v' = v/g`、乘积 `p = g · e6Of W v`；
不交失败的第一层等式 `Σ pᵢ = -2W` 已由 M39
`sum_e6Of_eq_neg_two_mul_of_disjoint_fail` 给出。

- **单杀手层**：`killer_cells`（九格分类，K5Class 两表的合并重述）、
  `ge6Of_ge` / `ge6Of_le_four_mul_g`（乘积界）、`six_dvd_ge6Of_add`
  （`6 ∣ p + 2W`）、`ge6Of_pos_cases`（正乘积格）、
  `ge6Of_eq_neg_two_mul_cases`（载体刻画）、`ge6Of_eq_zero_cases`
  （零乘积刻画）、`ge6Of_eq_four_mul_cases`（`4W` 乘积刻画）与坏集读出
  `badF6_eq_empty_of_carrier` / `six_mul_badF6_card_of_ge6Of_eq_zero` /
  `badF6_eq_range_of_ge6Of_eq_four_mul`；
- **全局层**：`two_nonpos_of_sum`（纯算术）、`ge6Of_companion_of_nonpos`
  （同伴论证）、`two_carrier_cases_gen`（双载体三分）、
  `disjoint_fail_product_cases`（五族分类 S/T/D/M/N，19 析取支）、
  `disjoint_fail_two_nonpos`、`single_carrier_shape`（S 型指标 0 形状）；
- **残差登记**：`K5UnionBound` 与逐族救援残差 `K5RescueS/D/T/M/N`
  （逐字 Prop，未证），及 S 型的条件放电接线 `lonely_of_single_carrier`。
-/

import LonelyRunner.K5G6

namespace LonelyRunner

open Finset

/-! ## 单杀手层 -/

/-- **单杀手九格分类**：`e6Of` 由 `(W' % 6, v' 奇偶)` 决定
（K5Class 两张分类表的合并重述，是格型与乘积处置的唯一入口）。 -/
theorem killer_cells {W v : ℕ} (hW : 0 < W) :
    ((W / v.gcd W) % 6 = 0 ∧ e6Of W v = 0)
    ∨ ((W / v.gcd W) % 6 = 1 ∧ Odd (v / v.gcd W) ∧ e6Of W v = -2)
    ∨ ((W / v.gcd W) % 6 = 1 ∧ Even (v / v.gcd W) ∧ e6Of W v = 4)
    ∨ ((W / v.gcd W) % 6 = 2 ∧ e6Of W v = -4)
    ∨ ((W / v.gcd W) % 6 = 3 ∧ Odd (v / v.gcd W) ∧ e6Of W v = -6)
    ∨ ((W / v.gcd W) % 6 = 3 ∧ Even (v / v.gcd W) ∧ e6Of W v = 0)
    ∨ ((W / v.gcd W) % 6 = 4 ∧ e6Of W v = 4)
    ∨ ((W / v.gcd W) % 6 = 5 ∧ Odd (v / v.gcd W) ∧ e6Of W v = 2)
    ∨ ((W / v.gcd W) % 6 = 5 ∧ Even (v / v.gcd W) ∧ e6Of W v = -4) := by
  rcases Nat.even_or_odd (v / v.gcd W) with hv | hv
  · -- v' 偶：偶表三格 → 析取支 3、6、9
    have ht := e6Of_even_table hW hv
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, hv, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hv, h2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, hv, h2⟩)))))))
  · -- v' 奇：奇表六格 → 析取支 1、2、4、5、7、8
    have ht := e6Of_odd_table hW hv
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, hv, h2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hv, h2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, hv, h2⟩)))))))

/-- **乘积下界**：`-2W ≤ g · e6Of`（坏集基数非负）。 -/
theorem ge6Of_ge {W v : ℕ} (hW : 0 < W) :
    -2 * (W : ℤ) ≤ (v.gcd W : ℤ) * e6Of W v := by
  have h := six_mul_badF6_card (W := W) (v := v) hW
  have hnn : (0 : ℤ) ≤ ((BadF6 W v).card : ℤ) := by exact_mod_cast Nat.zero_le _
  omega

/-- **乘积上界**：`g · e6Of ≤ 4g`（由 `e6Of ≤ 4`）。 -/
theorem ge6Of_le_four_mul_g {W v : ℕ} (hW : 0 < W) :
    (v.gcd W : ℤ) * e6Of W v ≤ 4 * (v.gcd W : ℤ) := by
  have hb := (e6Of_bounds (W := W) (v := v) hW).2
  have hg : (0 : ℤ) ≤ (v.gcd W : ℤ) := by exact_mod_cast Nat.zero_le _
  calc (v.gcd W : ℤ) * e6Of W v ≤ (v.gcd W : ℤ) * 4 :=
        mul_le_mul_of_nonneg_left hb hg
    _ = 4 * (v.gcd W : ℤ) := by ring

/-- **乘积同余**：`6 ∣ g · e6Of + 2W`（mod-3 同余 `3 ∣ e/2 + W'` 乘 `2g`）。 -/
theorem six_dvd_ge6Of_add {W v : ℕ} (hW : 0 < W) :
    (6 : ℤ) ∣ (v.gcd W : ℤ) * e6Of W v + 2 * (W : ℤ) := by
  obtain ⟨k, hk⟩ := three_dvd_e6Of_half_add (W := W) (v := v) hW
  have he2 : e6Of W v = 2 * (e6Of W v / 2) := by
    obtain ⟨m, hm⟩ := e6Of_even W v
    omega
  have hWg : (W : ℤ) = (v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have key : (v.gcd W : ℤ) * (e6Of W v / 2)
      + (v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ) = (v.gcd W : ℤ) * (3 * k) := by
    have h := congrArg (fun x : ℤ => (v.gcd W : ℤ) * x) hk
    rwa [mul_add] at h
  refine ⟨(v.gcd W : ℤ) * k, ?_⟩
  calc (v.gcd W : ℤ) * e6Of W v + 2 * (W : ℤ)
      = (v.gcd W : ℤ) * (2 * (e6Of W v / 2))
        + 2 * ((v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ)) := by conv_lhs => rw [he2, hWg]
    _ = 2 * ((v.gcd W : ℤ) * (e6Of W v / 2)
        + (v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ)) := by ring
    _ = 2 * ((v.gcd W : ℤ) * (3 * k)) := by rw [key]
    _ = 6 * ((v.gcd W : ℤ) * k) := by ring

/-- **正乘积格**：`g · e6Of > 0` 迫使
`(e = 4 ∧ W' % 6 ∈ {1, 4}) ∨ (e = 2 ∧ W' % 6 = 5)`。 -/
theorem ge6Of_pos_cases {W v : ℕ} (hW : 0 < W)
    (hpos : 0 < (v.gcd W : ℤ) * e6Of W v) :
    (e6Of W v = 4 ∧ ((W / v.gcd W) % 6 = 1 ∨ (W / v.gcd W) % 6 = 4))
    ∨ (e6Of W v = 2 ∧ (W / v.gcd W) % 6 = 5) := by
  have hg : (0 : ℤ) ≤ (v.gcd W : ℤ) := by exact_mod_cast Nat.zero_le _
  rcases killer_cells (W := W) (v := v) hW with
    ⟨h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -, h2⟩ |
    ⟨h1, -, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
  · exfalso; rw [h2] at hpos; omega
  · exfalso; rw [h2] at hpos; omega
  · exact Or.inl ⟨h2, Or.inl h1⟩
  · exfalso; rw [h2] at hpos; omega
  · exfalso; rw [h2] at hpos; omega
  · exfalso; rw [h2] at hpos; omega
  · exact Or.inl ⟨h2, Or.inr h1⟩
  · exact Or.inr ⟨h2, h1⟩
  · exfalso; rw [h2] at hpos; omega

/-- **载体刻画**：`g · e6Of = -2W` 迫使 `(W', v' 奇偶, e)` 为
`(1, 奇, -2)`、`(2, -, -4)`、`(3, 奇, -6)` 之一。 -/
theorem ge6Of_eq_neg_two_mul_cases {W v : ℕ} (hW : 0 < W)
    (hp : (v.gcd W : ℤ) * e6Of W v = -2 * (W : ℤ)) :
    ((W / v.gcd W) = 1 ∧ Odd (v / v.gcd W) ∧ e6Of W v = -2)
    ∨ ((W / v.gcd W) = 2 ∧ e6Of W v = -4)
    ∨ ((W / v.gcd W) = 3 ∧ Odd (v / v.gcd W) ∧ e6Of W v = -6) := by
  have hgpos : (0 : ℤ) < (v.gcd W : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right v hW
  have hWg : (W : ℤ) = (v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have he : e6Of W v = -2 * ((W / v.gcd W : ℕ) : ℤ) := by
    apply mul_left_cancel₀ (ne_of_gt hgpos)
    calc (v.gcd W : ℤ) * e6Of W v = -2 * (W : ℤ) := hp
      _ = (v.gcd W : ℤ) * (-2 * ((W / v.gcd W : ℕ) : ℤ)) := by rw [hWg]; ring
  have hb := e6Of_bounds (W := W) (v := v) hW
  have hW'pos : 0 < W / v.gcd W :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v W)) (Nat.gcd_pos_of_pos_right v hW)
  rcases killer_cells (W := W) (v := v) hW with
    ⟨h1, h2⟩ | ⟨h1, hpar, h2⟩ | ⟨h1, hpar, h2⟩ | ⟨h1, h2⟩ | ⟨h1, hpar, h2⟩ |
    ⟨h1, hpar, h2⟩ | ⟨h1, h2⟩ | ⟨h1, hpar, h2⟩ | ⟨h1, hpar, h2⟩
  · exfalso; omega
  · exact Or.inl ⟨by omega, hpar, h2⟩
  · exfalso; omega
  · exact Or.inr (Or.inl ⟨by omega, h2⟩)
  · exact Or.inr (Or.inr ⟨by omega, hpar, h2⟩)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- **零乘积刻画**：`g · e6Of = 0` 迫使 `e = 0` 且
`W' % 6 = 0 ∨ (W' % 6 = 3 ∧ v' 偶)`。 -/
theorem ge6Of_eq_zero_cases {W v : ℕ} (hW : 0 < W)
    (hp : (v.gcd W : ℤ) * e6Of W v = 0) :
    e6Of W v = 0 ∧ ((W / v.gcd W) % 6 = 0
      ∨ ((W / v.gcd W) % 6 = 3 ∧ Even (v / v.gcd W))) := by
  have hgpos : (0 : ℤ) < (v.gcd W : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right v hW
  have he : e6Of W v = 0 := by
    rcases mul_eq_zero.mp hp with h | h
    · exfalso; exact ne_of_gt hgpos h
    · exact h
  refine ⟨he, ?_⟩
  rcases killer_cells (W := W) (v := v) hW with
    ⟨h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -, h2⟩ |
    ⟨h1, hpar, h2⟩ | ⟨h1, h2⟩ | ⟨h1, -, h2⟩ | ⟨h1, -, h2⟩
  · exact Or.inl h1
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr ⟨h1, hpar⟩
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- **载体坏集为空**：`g · e6Of = -2W ⟹ BadF6 W v = ∅`。 -/
theorem badF6_eq_empty_of_carrier {W v : ℕ} (hW : 0 < W)
    (hp : (v.gcd W : ℤ) * e6Of W v = -2 * (W : ℤ)) : BadF6 W v = ∅ := by
  have h := six_mul_badF6_card (W := W) (v := v) hW
  have hcard : (BadF6 W v).card = 0 := by
    have h' : ((BadF6 W v).card : ℤ) = 0 := by omega
    exact_mod_cast h'
  exact Finset.card_eq_zero.mp hcard

/-- **零乘积杀手基数**：`g · e6Of = 0 ⟹ 6 · |BadF6 W v| = 2W`（ℤ 式）。 -/
theorem six_mul_badF6_card_of_ge6Of_eq_zero {W v : ℕ} (hW : 0 < W)
    (hp : (v.gcd W : ℤ) * e6Of W v = 0) :
    (6 : ℤ) * ((BadF6 W v).card : ℤ) = 2 * (W : ℤ) := by
  have h := six_mul_badF6_card (W := W) (v := v) hW
  omega

/-- **`4W` 乘积刻画**：`g · e6Of = 4W` 迫使 `g = W ∧ e = 4`
（由 `p ≤ 4g` 与 `g ≤ W` 夹逼）。 -/
theorem ge6Of_eq_four_mul_cases {W v : ℕ} (hW : 0 < W)
    (hp : (v.gcd W : ℤ) * e6Of W v = 4 * (W : ℤ)) :
    v.gcd W = W ∧ e6Of W v = 4 := by
  have hgpos : (0 : ℤ) < (v.gcd W : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right v hW
  have hle := ge6Of_le_four_mul_g (W := W) (v := v) hW
  have hgW : (v.gcd W : ℤ) ≤ (W : ℤ) := by
    exact_mod_cast Nat.le_of_dvd hW (Nat.gcd_dvd_right v W)
  have h' : (v.gcd W : ℤ) = (W : ℤ) := by omega
  refine ⟨by exact_mod_cast h', ?_⟩
  apply mul_left_cancel₀ (ne_of_gt hgpos)
  calc (v.gcd W : ℤ) * e6Of W v = 4 * (W : ℤ) := hp
    _ = (v.gcd W : ℤ) * 4 := by rw [← h']; ring

/-- **`4W` 杀手独力覆盖**：`g · e6Of = 4W ⟹ BadF6 W v = range W`。 -/
theorem badF6_eq_range_of_ge6Of_eq_four_mul {W v : ℕ} (hW : 0 < W)
    (hp : (v.gcd W : ℤ) * e6Of W v = 4 * (W : ℤ)) :
    BadF6 W v = Finset.range W := by
  have h := six_mul_badF6_card (W := W) (v := v) hW
  have hcard : (BadF6 W v).card = W := by
    have h' : ((BadF6 W v).card : ℤ) = (W : ℤ) := by omega
    exact_mod_cast h'
  apply Finset.eq_of_subset_of_card_le
  · intro m hm
    rw [mem_badF6] at hm
    exact Finset.mem_range.mpr hm.1
  · have hcr : (Finset.range W).card = W := Finset.card_range W
    omega

/-! ## 全局层：算术引理与同伴论证 -/

/-- **纯算术引理**：四数和 `-2W`、各 `≥ -2W` ⟹ 至少两个 `≤ 0`。 -/
theorem two_nonpos_of_sum {a b c d W : ℤ} (hsum : a + b + c + d = -2 * W)
    (ha : -2 * W ≤ a) (hb : -2 * W ≤ b) (hc : -2 * W ≤ c) (hd : -2 * W ≤ d) :
    (a ≤ 0 ∧ b ≤ 0) ∨ (a ≤ 0 ∧ c ≤ 0) ∨ (a ≤ 0 ∧ d ≤ 0)
    ∨ (b ≤ 0 ∧ c ≤ 0) ∨ (b ≤ 0 ∧ d ≤ 0) ∨ (c ≤ 0 ∧ d ≤ 0) := by omega

/-- **同伴论证**：非正乘积 `a` 与一名杀手乘积和为 `2W` 时，杀手乘积
必为 `4W`、`a = -2W`。机制：杀手乘积 `≥ 2W > 0`，正乘积格迫
`W' ≤ 2`（`e=2` 格给 `W' ≥ 5` 先排除），格表再迫 `W' = 1`、`g = W`。 -/
theorem ge6Of_companion_of_nonpos {W v : ℕ} (hW : 0 < W) {a : ℤ} (ha : a ≤ 0)
    (hsum : a + (v.gcd W : ℤ) * e6Of W v = 2 * (W : ℤ)) :
    (v.gcd W : ℤ) * e6Of W v = 4 * (W : ℤ) ∧ a = -2 * (W : ℤ) := by
  have hgpos : (0 : ℤ) < (v.gcd W : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right v hW
  have hW1 : (1 : ℤ) ≤ (W : ℤ) := by exact_mod_cast hW
  have hpge : 2 * (W : ℤ) ≤ (v.gcd W : ℤ) * e6Of W v := by omega
  have hpos : 0 < (v.gcd W : ℤ) * e6Of W v := by omega
  have hWg : (W : ℤ) = (v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  rcases ge6Of_pos_cases (W := W) (v := v) hW hpos with ⟨he, hmod⟩ | ⟨he, hmod⟩
  · -- e = 4 格：W' ≤ 2 且 W' % 6 ∈ {1, 4} ⟹ W' = 1 ⟹ g = W
    have hp_eq : (v.gcd W : ℤ) * e6Of W v = (v.gcd W : ℤ) * 4 := by rw [he]
    have hle : (v.gcd W : ℤ) * (2 * ((W / v.gcd W : ℕ) : ℤ)) ≤ (v.gcd W : ℤ) * 4 := by
      have e1 : (v.gcd W : ℤ) * (2 * ((W / v.gcd W : ℕ) : ℤ)) = 2 * (W : ℤ) := by
        calc (v.gcd W : ℤ) * (2 * ((W / v.gcd W : ℕ) : ℤ))
            = 2 * ((v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ)) := by ring
          _ = 2 * (W : ℤ) := by rw [← hWg]
      omega
    have hW'le : 2 * ((W / v.gcd W : ℕ) : ℤ) ≤ 4 := le_of_mul_le_mul_left hle hgpos
    have hW'pos : 0 < W / v.gcd W :=
      Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v W)) (Nat.gcd_pos_of_pos_right v hW)
    have hW'1 : W / v.gcd W = 1 := by omega
    have hgW : (v.gcd W : ℤ) = (W : ℤ) := by
      rw [hW'1] at hWg
      simpa using hWg.symm
    constructor
    · omega
    · omega
  · -- e = 2 格：W' % 6 = 5 ⟹ W' ≥ 5 ⟹ W ≥ 5g ⟹ p = 2g < 2W，矛盾
    exfalso
    have hp_eq : (v.gcd W : ℤ) * e6Of W v = (v.gcd W : ℤ) * 2 := by rw [he]
    have hW'ge : (5 : ℤ) ≤ ((W / v.gcd W : ℕ) : ℤ) := by
      have h5 : 5 ≤ W / v.gcd W := hmod ▸ Nat.mod_le (W / v.gcd W) 6
      exact_mod_cast h5
    have hge : (v.gcd W : ℤ) * 5 ≤ (W : ℤ) := by
      rw [hWg]
      exact mul_le_mul_of_nonneg_left hW'ge (le_of_lt hgpos)
    omega

/-- **双载体三分**：两名载体之外，余二乘积或为（第三载体, `4W`）
（两种指标序），或皆正。 -/
theorem two_carrier_cases_gen {W vₐ v_b v_c v_d : ℕ} (hW : 0 < W)
    (hsum : (vₐ.gcd W : ℤ) * e6Of W vₐ + (v_b.gcd W : ℤ) * e6Of W v_b
      + (v_c.gcd W : ℤ) * e6Of W v_c + (v_d.gcd W : ℤ) * e6Of W v_d = -2 * (W : ℤ))
    (hₐ : (vₐ.gcd W : ℤ) * e6Of W vₐ = -2 * (W : ℤ))
    (h_b : (v_b.gcd W : ℤ) * e6Of W v_b = -2 * (W : ℤ)) :
    ((v_c.gcd W : ℤ) * e6Of W v_c = -2 * (W : ℤ)
      ∧ (v_d.gcd W : ℤ) * e6Of W v_d = 4 * (W : ℤ))
    ∨ ((v_d.gcd W : ℤ) * e6Of W v_d = -2 * (W : ℤ)
      ∧ (v_c.gcd W : ℤ) * e6Of W v_c = 4 * (W : ℤ))
    ∨ (0 < (v_c.gcd W : ℤ) * e6Of W v_c ∧ 0 < (v_d.gcd W : ℤ) * e6Of W v_d) := by
  have hcd : (v_c.gcd W : ℤ) * e6Of W v_c + (v_d.gcd W : ℤ) * e6Of W v_d
      = 2 * (W : ℤ) := by omega
  by_cases hc : (v_c.gcd W : ℤ) * e6Of W v_c ≤ 0
  · have h := ge6Of_companion_of_nonpos (W := W) (v := v_d) hW hc hcd
    exact Or.inl ⟨h.2, h.1⟩
  · by_cases hd : (v_d.gcd W : ℤ) * e6Of W v_d ≤ 0
    · have hsum' : (v_d.gcd W : ℤ) * e6Of W v_d + (v_c.gcd W : ℤ) * e6Of W v_c
          = 2 * (W : ℤ) := by omega
      have h := ge6Of_companion_of_nonpos (W := W) (v := v_c) hW hd hsum'
      exact Or.inr (Or.inl ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-! ## 全局层：五族分类 -/

/-- **不交层五族分类**：不交失败 ⟹ 乘积四元组 `(p₀, p₁, p₂, p₃)`
（`pᵢ = gᵢ · e6Of W vᵢ`）落入五族之一（逐指标展开共 19 支）：
S 单载体（4 支）、T 三载体 + `4W`（4 支）、D 双载体 + 双正（6 支）、
M 单载体混合（4 支）、N 无载体（1 支）。
证明：载体个数四分 `by_cases`，双载体以上用 `two_carrier_cases_gen`，
单载体用总和直接读，零载体用乘积下界。 -/
theorem disjoint_fail_product_cases {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0) :
    -- S 型（单载体，余三乘积皆 0）
    ((v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = 0
      ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = 0 ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = 0)
    ∨ ((v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) ∧ (v₀.gcd W : ℤ) * e6Of W v₀ = 0
      ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = 0 ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = 0)
    ∨ ((v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ) ∧ (v₀.gcd W : ℤ) * e6Of W v₀ = 0
      ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = 0 ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = 0)
    ∨ ((v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ) ∧ (v₀.gcd W : ℤ) * e6Of W v₀ = 0
      ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = 0 ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = 0)
    -- T 型（三载体 + 一个 4W）
    ∨ ((v₀.gcd W : ℤ) * e6Of W v₀ = 4 * (W : ℤ) ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ)
      ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ) ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ))
    ∨ ((v₁.gcd W : ℤ) * e6Of W v₁ = 4 * (W : ℤ) ∧ (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ)
      ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ) ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ))
    ∨ ((v₂.gcd W : ℤ) * e6Of W v₂ = 4 * (W : ℤ) ∧ (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ)
      ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ))
    ∨ ((v₃.gcd W : ℤ) * e6Of W v₃ = 4 * (W : ℤ) ∧ (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ)
      ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ))
    -- D 型（双载体 + 双正乘积）
    ∨ ((v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ)
      ∧ 0 < (v₂.gcd W : ℤ) * e6Of W v₂ ∧ 0 < (v₃.gcd W : ℤ) * e6Of W v₃)
    ∨ ((v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ)
      ∧ 0 < (v₁.gcd W : ℤ) * e6Of W v₁ ∧ 0 < (v₃.gcd W : ℤ) * e6Of W v₃)
    ∨ ((v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ)
      ∧ 0 < (v₁.gcd W : ℤ) * e6Of W v₁ ∧ 0 < (v₂.gcd W : ℤ) * e6Of W v₂)
    ∨ ((v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ)
      ∧ 0 < (v₀.gcd W : ℤ) * e6Of W v₀ ∧ 0 < (v₃.gcd W : ℤ) * e6Of W v₃)
    ∨ ((v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ)
      ∧ 0 < (v₀.gcd W : ℤ) * e6Of W v₀ ∧ 0 < (v₂.gcd W : ℤ) * e6Of W v₂)
    ∨ ((v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ) ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ)
      ∧ 0 < (v₀.gcd W : ℤ) * e6Of W v₀ ∧ 0 < (v₁.gcd W : ℤ) * e6Of W v₁)
    -- M 型（单载体 + 余三和 0 且不全零）
    ∨ ((v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ)
      ∧ (v₁.gcd W : ℤ) * e6Of W v₁ + (v₂.gcd W : ℤ) * e6Of W v₂
        + (v₃.gcd W : ℤ) * e6Of W v₃ = 0
      ∧ ((v₁.gcd W : ℤ) * e6Of W v₁ ≠ 0 ∨ (v₂.gcd W : ℤ) * e6Of W v₂ ≠ 0
        ∨ (v₃.gcd W : ℤ) * e6Of W v₃ ≠ 0))
    ∨ ((v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ)
      ∧ (v₀.gcd W : ℤ) * e6Of W v₀ + (v₂.gcd W : ℤ) * e6Of W v₂
        + (v₃.gcd W : ℤ) * e6Of W v₃ = 0
      ∧ ((v₀.gcd W : ℤ) * e6Of W v₀ ≠ 0 ∨ (v₂.gcd W : ℤ) * e6Of W v₂ ≠ 0
        ∨ (v₃.gcd W : ℤ) * e6Of W v₃ ≠ 0))
    ∨ ((v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ)
      ∧ (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁
        + (v₃.gcd W : ℤ) * e6Of W v₃ = 0
      ∧ ((v₀.gcd W : ℤ) * e6Of W v₀ ≠ 0 ∨ (v₁.gcd W : ℤ) * e6Of W v₁ ≠ 0
        ∨ (v₃.gcd W : ℤ) * e6Of W v₃ ≠ 0))
    ∨ ((v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ)
      ∧ (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁
        + (v₂.gcd W : ℤ) * e6Of W v₂ = 0
      ∧ ((v₀.gcd W : ℤ) * e6Of W v₀ ≠ 0 ∨ (v₁.gcd W : ℤ) * e6Of W v₁ ≠ 0
        ∨ (v₂.gcd W : ℤ) * e6Of W v₂ ≠ 0))
    -- N 型（无载体）
    ∨ (-2 * (W : ℤ) < (v₀.gcd W : ℤ) * e6Of W v₀
      ∧ -2 * (W : ℤ) < (v₁.gcd W : ℤ) * e6Of W v₁
      ∧ -2 * (W : ℤ) < (v₂.gcd W : ℤ) * e6Of W v₂
      ∧ -2 * (W : ℤ) < (v₃.gcd W : ℤ) * e6Of W v₃) := by
  have hsum := sum_e6Of_eq_neg_two_mul_of_disjoint_fail hW hfail h01 h02 h03 h12 h13 h23
  have hW1 : (1 : ℤ) ≤ (W : ℤ) := by exact_mod_cast hW
  have hb0 := ge6Of_ge (W := W) (v := v₀) hW
  have hb1 := ge6Of_ge (W := W) (v := v₁) hW
  have hb2 := ge6Of_ge (W := W) (v := v₂) hW
  have hb3 := ge6Of_ge (W := W) (v := v₃) hW
  by_cases c0 : (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) <;>
  by_cases c1 : (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) <;>
  by_cases c2 : (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ) <;>
  by_cases c3 : (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ)
  · -- 四载体：总和矛盾
    exfalso; omega
  · -- 载体 0,1,2
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₀) (v_b := v₁) (v_c := v₂) (v_d := v₃)
      hW hsum c0 c1
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, c0, c1, hA⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, c0, c1, hA⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, hA, hB⟩))))))))
  · -- 载体 0,1,3
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₀) (v_b := v₁) (v_c := v₂) (v_d := v₃)
      hW hsum c0 c1
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, c0, c1, hA⟩))))))
    · exfalso; omega
  · -- 载体 0,1
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₀) (v_b := v₁) (v_c := v₂) (v_d := v₃)
      hW hsum c0 c1
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c1, hA, hB⟩))))))))
  · -- 载体 0,2,3
    have hsum' : (v₀.gcd W : ℤ) * e6Of W v₀ + (v₂.gcd W : ℤ) * e6Of W v₂
        + (v₁.gcd W : ℤ) * e6Of W v₁ + (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ) := by omega
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₀) (v_b := v₂) (v_c := v₁) (v_d := v₃)
      hW hsum' c0 c2
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, c0, c2, hA⟩)))))
    · exfalso; omega
  · -- 载体 0,2
    have hsum' : (v₀.gcd W : ℤ) * e6Of W v₀ + (v₂.gcd W : ℤ) * e6Of W v₂
        + (v₁.gcd W : ℤ) * e6Of W v₁ + (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ) := by omega
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₀) (v_b := v₂) (v_c := v₁) (v_d := v₃)
      hW hsum' c0 c2
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c2, hA, hB⟩)))))))))
  · -- 载体 0,3
    have hsum' : (v₀.gcd W : ℤ) * e6Of W v₀ + (v₃.gcd W : ℤ) * e6Of W v₃
        + (v₁.gcd W : ℤ) * e6Of W v₁ + (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ) := by omega
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₀) (v_b := v₃) (v_c := v₁) (v_d := v₂)
      hW hsum' c0 c3
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, c3, hA, hB⟩))))))))))
  · -- 载体 0（S0 / M0）
    have hrest : (v₁.gcd W : ℤ) * e6Of W v₁ + (v₂.gcd W : ℤ) * e6Of W v₂
        + (v₃.gcd W : ℤ) * e6Of W v₃ = 0 := by omega
    by_cases hz : (v₁.gcd W : ℤ) * e6Of W v₁ = 0 ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = 0
        ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = 0
    · exact Or.inl ⟨c0, hz.1, hz.2.1, hz.2.2⟩
    · have hne : (v₁.gcd W : ℤ) * e6Of W v₁ ≠ 0 ∨ (v₂.gcd W : ℤ) * e6Of W v₂ ≠ 0
          ∨ (v₃.gcd W : ℤ) * e6Of W v₃ ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hz hcon
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, hrest, hne⟩))))))))))))))
  · -- 载体 1,2,3
    have hsum' : (v₁.gcd W : ℤ) * e6Of W v₁ + (v₂.gcd W : ℤ) * e6Of W v₂
        + (v₀.gcd W : ℤ) * e6Of W v₀ + (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ) := by omega
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₁) (v_b := v₂) (v_c := v₀) (v_d := v₃)
      hW hsum' c1 c2
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, c1, c2, hA⟩))))
    · exfalso; omega
  · -- 载体 1,2
    have hsum' : (v₁.gcd W : ℤ) * e6Of W v₁ + (v₂.gcd W : ℤ) * e6Of W v₂
        + (v₀.gcd W : ℤ) * e6Of W v₀ + (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ) := by omega
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₁) (v_b := v₂) (v_c := v₀) (v_d := v₃)
      hW hsum' c1 c2
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c2, hA, hB⟩)))))))))))
  · -- 载体 1,3
    have hsum' : (v₁.gcd W : ℤ) * e6Of W v₁ + (v₃.gcd W : ℤ) * e6Of W v₃
        + (v₀.gcd W : ℤ) * e6Of W v₀ + (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ) := by omega
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₁) (v_b := v₃) (v_c := v₀) (v_d := v₂)
      hW hsum' c1 c3
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, c3, hA, hB⟩))))))))))))
  · -- 载体 1（S1 / M1）
    have hrest : (v₀.gcd W : ℤ) * e6Of W v₀ + (v₂.gcd W : ℤ) * e6Of W v₂
        + (v₃.gcd W : ℤ) * e6Of W v₃ = 0 := by omega
    by_cases hz : (v₀.gcd W : ℤ) * e6Of W v₀ = 0 ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = 0
        ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = 0
    · exact Or.inr (Or.inl ⟨c1, hz.1, hz.2.1, hz.2.2⟩)
    · have hne : (v₀.gcd W : ℤ) * e6Of W v₀ ≠ 0 ∨ (v₂.gcd W : ℤ) * e6Of W v₂ ≠ 0
          ∨ (v₃.gcd W : ℤ) * e6Of W v₃ ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hz hcon
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, hrest, hne⟩)))))))))))))))
  · -- 载体 2,3
    have hsum' : (v₂.gcd W : ℤ) * e6Of W v₂ + (v₃.gcd W : ℤ) * e6Of W v₃
        + (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) := by omega
    have hg := two_carrier_cases_gen (W := W) (vₐ := v₂) (v_b := v₃) (v_c := v₀) (v_d := v₁)
      hW hsum' c2 c3
    rcases hg with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c2, c3, hA, hB⟩)))))))))))))
  · -- 载体 2（S2 / M2）
    have hrest : (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁
        + (v₃.gcd W : ℤ) * e6Of W v₃ = 0 := by omega
    by_cases hz : (v₀.gcd W : ℤ) * e6Of W v₀ = 0 ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = 0
        ∧ (v₃.gcd W : ℤ) * e6Of W v₃ = 0
    · exact Or.inr (Or.inr (Or.inl ⟨c2, hz.1, hz.2.1, hz.2.2⟩))
    · have hne : (v₀.gcd W : ℤ) * e6Of W v₀ ≠ 0 ∨ (v₁.gcd W : ℤ) * e6Of W v₁ ≠ 0
          ∨ (v₃.gcd W : ℤ) * e6Of W v₃ ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hz hcon
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c2, hrest, hne⟩))))))))))))))))
  · -- 载体 3（S3 / M3）
    have hrest : (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁
        + (v₂.gcd W : ℤ) * e6Of W v₂ = 0 := by omega
    by_cases hz : (v₀.gcd W : ℤ) * e6Of W v₀ = 0 ∧ (v₁.gcd W : ℤ) * e6Of W v₁ = 0
        ∧ (v₂.gcd W : ℤ) * e6Of W v₂ = 0
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c3, hz.1, hz.2.1, hz.2.2⟩)))
    · have hne : (v₀.gcd W : ℤ) * e6Of W v₀ ≠ 0 ∨ (v₁.gcd W : ℤ) * e6Of W v₁ ≠ 0
          ∨ (v₂.gcd W : ℤ) * e6Of W v₂ ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hz hcon
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c3, hrest, hne⟩)))))))))))))))))
  · -- 无载体（N）
    have g0 : -2 * (W : ℤ) < (v₀.gcd W : ℤ) * e6Of W v₀ := by omega
    have g1 : -2 * (W : ℤ) < (v₁.gcd W : ℤ) * e6Of W v₁ := by omega
    have g2 : -2 * (W : ℤ) < (v₂.gcd W : ℤ) * e6Of W v₂ := by omega
    have g3 : -2 * (W : ℤ) < (v₃.gcd W : ℤ) * e6Of W v₃ := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨g0, g1, g2, g3⟩)))))))))))))))))

/-- **至少两个乘积非正**（不交失败的符号约束，分类的推论）。 -/
theorem disjoint_fail_two_nonpos {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0) :
    ((v₀.gcd W : ℤ) * e6Of W v₀ ≤ 0 ∧ (v₁.gcd W : ℤ) * e6Of W v₁ ≤ 0)
    ∨ ((v₀.gcd W : ℤ) * e6Of W v₀ ≤ 0 ∧ (v₂.gcd W : ℤ) * e6Of W v₂ ≤ 0)
    ∨ ((v₀.gcd W : ℤ) * e6Of W v₀ ≤ 0 ∧ (v₃.gcd W : ℤ) * e6Of W v₃ ≤ 0)
    ∨ ((v₁.gcd W : ℤ) * e6Of W v₁ ≤ 0 ∧ (v₂.gcd W : ℤ) * e6Of W v₂ ≤ 0)
    ∨ ((v₁.gcd W : ℤ) * e6Of W v₁ ≤ 0 ∧ (v₃.gcd W : ℤ) * e6Of W v₃ ≤ 0)
    ∨ ((v₂.gcd W : ℤ) * e6Of W v₂ ≤ 0 ∧ (v₃.gcd W : ℤ) * e6Of W v₃ ≤ 0) := by
  have hsum := sum_e6Of_eq_neg_two_mul_of_disjoint_fail hW hfail h01 h02 h03 h12 h13 h23
  exact two_nonpos_of_sum hsum (ge6Of_ge hW) (ge6Of_ge hW) (ge6Of_ge hW) (ge6Of_ge hW)

/-- **S 型形状（指标 0 代表）**：载体坏集为空，余三杀手坏集划分
`range W` 且各基数满足 `3 * card = W`。其余指标同构（证明逐字平行）。 -/
theorem single_carrier_shape {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (hp0 : (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ))
    (hp1 : (v₁.gcd W : ℤ) * e6Of W v₁ = 0)
    (hp2 : (v₂.gcd W : ℤ) * e6Of W v₂ = 0)
    (hp3 : (v₃.gcd W : ℤ) * e6Of W v₃ = 0) :
    BadF6 W v₀ = ∅
    ∧ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W
    ∧ 3 * (BadF6 W v₁).card = W
    ∧ 3 * (BadF6 W v₂).card = W
    ∧ 3 * (BadF6 W v₃).card = W := by
  have hB0 := badF6_eq_empty_of_carrier hW hp0
  have h1 := six_mul_badF6_card_of_ge6Of_eq_zero hW hp1
  have h2 := six_mul_badF6_card_of_ge6Of_eq_zero hW hp2
  have h3 := six_mul_badF6_card_of_ge6Of_eq_zero hW hp3
  refine ⟨hB0, ?_, ?_, ?_, ?_⟩
  · rw [hB0] at hfail
    simpa using hfail
  · have h' : (3 : ℤ) * ((BadF6 W v₁).card : ℤ) = (W : ℤ) := by omega
    exact_mod_cast h'
  · have h' : (3 : ℤ) * ((BadF6 W v₂).card : ℤ) = (W : ℤ) := by omega
    exact_mod_cast h'
  · have h' : (3 : ℤ) * ((BadF6 W v₃).card : ℤ) = (W : ℤ) := by omega
    exact_mod_cast h'

/-! ## 残差登记：逐族 G6 救援并集界（逐字 Prop，未证） -/

/-- **G6 并集界**（救援桥 `exists_lonely_of_badG6_union_lt` 的输入形状）。 -/
def K5UnionBound (W v₀ v₁ v₂ v₃ : ℕ) : Prop :=
  (badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃).card < 5 * W

/-- **K5 版救援残差（S 型，逐字登记，未证）**：S 型不交失败构型
（指标 0 为载体代表）满足 G6 并集界。W=6 层已由 M42
`w6_modal_lonely` 以有限核查放电，本残差是 W > 6 的一般形状。 -/
def K5RescueS : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    (BadF6 W v₀ ∩ BadF6 W v₁).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₂ ∩ BadF6 W v₃).card = 0 →
    (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) →
    (v₁.gcd W : ℤ) * e6Of W v₁ = 0 →
    (v₂.gcd W : ℤ) * e6Of W v₂ = 0 →
    (v₃.gcd W : ℤ) * e6Of W v₃ = 0 →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **K5 版救援残差（D 型，逐字登记，未证）**：D 型不交失败构型
（指标 0、1 为载体代表）满足 G6 并集界。 -/
def K5RescueD : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    (BadF6 W v₀ ∩ BadF6 W v₁).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₂ ∩ BadF6 W v₃).card = 0 →
    (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) →
    (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) →
    0 < (v₂.gcd W : ℤ) * e6Of W v₂ →
    0 < (v₃.gcd W : ℤ) * e6Of W v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **K5 版救援残差（T 型，逐字登记，未证）**：T 型不交失败构型
（指标 3 为 `4W` 杀手代表）满足 G6 并集界。注：装配口径下该型为空
——`4W` 杀手有 `g = W`（`ge6Of_eq_four_mul_cases`），即 `W ∣ v₃`、
速度 `≥ 2W` 且被 6 整除，与锚的极大性矛盾；本残差只登记组合层形状。 -/
def K5RescueT : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    (BadF6 W v₀ ∩ BadF6 W v₁).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₂ ∩ BadF6 W v₃).card = 0 →
    (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) →
    (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ) →
    (v₂.gcd W : ℤ) * e6Of W v₂ = -2 * (W : ℤ) →
    (v₃.gcd W : ℤ) * e6Of W v₃ = 4 * (W : ℤ) →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **K5 版救援残差（M 型，逐字登记，未证）**：M 型不交失败构型
（指标 0 为载体代表）满足 G6 并集界。 -/
def K5RescueM : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    (BadF6 W v₀ ∩ BadF6 W v₁).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₂ ∩ BadF6 W v₃).card = 0 →
    (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ) →
    (v₁.gcd W : ℤ) * e6Of W v₁ + (v₂.gcd W : ℤ) * e6Of W v₂
      + (v₃.gcd W : ℤ) * e6Of W v₃ = 0 →
    ((v₁.gcd W : ℤ) * e6Of W v₁ ≠ 0 ∨ (v₂.gcd W : ℤ) * e6Of W v₂ ≠ 0
      ∨ (v₃.gcd W : ℤ) * e6Of W v₃ ≠ 0) →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **K5 版救援残差（N 型，逐字登记，未证）**：N 型（无载体）
不交失败构型满足 G6 并集界。普查范围内该族 0 例，但算术层
不排除（见进展-43 §1.4 的 W=18 见证讨论）。 -/
def K5RescueN : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    (BadF6 W v₀ ∩ BadF6 W v₁).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₀ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₂).card = 0 →
    (BadF6 W v₁ ∩ BadF6 W v₃).card = 0 →
    (BadF6 W v₂ ∩ BadF6 W v₃).card = 0 →
    -2 * (W : ℤ) < (v₀.gcd W : ℤ) * e6Of W v₀ →
    -2 * (W : ℤ) < (v₁.gcd W : ℤ) * e6Of W v₁ →
    -2 * (W : ℤ) < (v₂.gcd W : ℤ) * e6Of W v₂ →
    -2 * (W : ℤ) < (v₃.gcd W : ℤ) * e6Of W v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **S 型条件放电接线**：任意构型在 G6 并集界下经救援桥给出
孤独时刻——逐型处置中「并集界 ⟹ 放电」的一步已通，缺口只在
并集界本身（残差 `K5RescueS` 等）。 -/
theorem lonely_of_union_bound {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hub : K5UnionBound W v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  exists_lonely_of_badG6_union_lt W v₀ v₁ v₂ v₃ hW hub

end LonelyRunner
