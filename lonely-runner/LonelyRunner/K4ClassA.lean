/-
# Lonely Runner — k=4 支 (i) 三班分类的算术层（里程碑 19）

进展-18 的探针分类（w₃ ≤ 65）把支 (i)（奇 W 带重叠失败）分成三班：
A 班 e 型 `(−5,0,0)`、B 班 `(−5,−1,4)`、C 班 `(−1,0,4)`；进展-19
探针扩到 w₃ ≤ 75 并定向核查锚 W = 85：三班分类与 A 班刚性全量
延续、B/C 在 W = 75 以同伴 g = W/3 = 25 再现（预测命中）。
本文件形式化该分类的**算术层**：

- `5 ∣ W'` 时图样基数的奇偶闭式（接 `K4Closed` 的
  `bpat5_card_of_odd` / `bpat5_card_of_even`），从而 `e5Of` 的
  奇偶分类：`v'` 奇 ⟹ `e5Of = 0`、`v'` 偶 ⟹ `e5Of = −5`；
- 反之 `e5Of ∈ {0, −5}` ⟹ `5 ∣ W'`；`e5Of ∈ {4, −1}` ⟹
  `W' % 5 = 3`（B/C 同伴的算术必要条件）；
- A 班算术：`e` 型 `(−5,0,0)` + `K4FailEq` ⟹ 失败方程化为
  `5·R = W − 5·g₀`、锚界 `5·g₀ ≤ W`、`e = −5` 杀手必为偶杀手、
  二阶奇偶 `Odd (g₀ + f)`；
- B/C 同伴的精确缺陷值：锚 `3m` 的同伴速度 `m`、`2m` 满足
  `e5Of = 4`、`e5Of = −1`，从而 B/C 形构型的
  `ΣgE5 = g₀·e5Of₀ + W`（算术恒等式）。

**未形式化（如实记录）**：A 班的 `g = (1,1,1)` 与 Ω 精细劈分、
B/C 同伴的 `W' = 3` 刚性（算术只给 `W' ≡ 3 (mod 5)`）都住在
图样层（坏集在模 5 类上的精确平铺/交集），与卡点 K4-1c 同源，
列为子卡点 K4-1g-A / K4-1g-BC（见进展-19）。本文件的算术层
不放电支 (i) 的任何构型，主定理维持 v9。假设 (ii) 仍未用。
-/

import LonelyRunner.K4Main
import LonelyRunner.K4Closed
import LonelyRunner.K4Odd

namespace LonelyRunner

/-- **`5 ∣ W'` 时图样基数闭式（`v'` 奇）**：`B5 = 2·(W'/5)`。
由 `K4Closed.bpat5_card_of_odd` 的一般闭式
`2·(((2W'+4)/5)/2)` 在 `W' = 5s` 时化简。 -/
theorem bset5_card_of_dvd_five_odd {W' v' : ℕ} (h5 : 5 ∣ W')
    (hodd : Odd v') (hcop : Nat.Coprime v' W') :
    (Bset5 W' v').card = 2 * (W' / 5) := by
  rw [← bpat5_card_eq, bpat5_card_of_odd hodd hcop]
  obtain ⟨s, rfl⟩ := h5
  omega

/-- **`5 ∣ W'` 时图样基数闭式（`v'` 偶）**：`B5 = 2·(W'/5) − 1`。
由 `K4Closed.bpat5_card_of_even` 的一般闭式 `2·((W'+4)/5) − 1`
在 `W' = 5s`（`s ≥ 1`）时化简。 -/
theorem bset5_card_of_dvd_five_even {W' v' : ℕ} (h5 : 5 ∣ W')
    (hW' : 0 < W') (hev : Even v') (hcop : Nat.Coprime v' W') :
    (Bset5 W' v').card = 2 * (W' / 5) - 1 := by
  rw [← bpat5_card_eq, bpat5_card_of_even hev hcop]
  obtain ⟨s, rfl⟩ := h5
  omega

/-- **缺陷分类（`5 ∣ W'`，`v'` 奇）**：`e5Of W v = 0`。 -/
theorem e5Of_eq_zero_of_dvd_five_odd {W v : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W / v.gcd W) (hodd : Odd (v / v.gcd W)) : e5Of W v = 0 := by
  have hcop : Nat.Coprime (v / v.gcd W) (W / v.gcd W) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v hW)
  have hcard := bset5_card_of_dvd_five_odd h5 hodd hcop
  obtain ⟨s, hs⟩ := h5
  have hs5 : (W / v.gcd W) / 5 = s := by
    rw [hs]; exact Nat.mul_div_cancel_left s (by norm_num)
  rw [hs5] at hcard
  unfold e5Of
  rw [hcard, hs]
  push_cast
  ring

/-- **缺陷分类（`5 ∣ W'`，`v'` 偶）**：`e5Of W v = −5`。 -/
theorem e5Of_eq_neg_five_of_dvd_five_even {W v : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W / v.gcd W) (hev : Even (v / v.gcd W)) : e5Of W v = -5 := by
  have hcop : Nat.Coprime (v / v.gcd W) (W / v.gcd W) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v hW)
  have hW'pos : 0 < W / v.gcd W :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v W))
      (Nat.gcd_pos_of_pos_right v hW)
  have hcard := bset5_card_of_dvd_five_even h5 hW'pos hev hcop
  obtain ⟨s, hs⟩ := h5
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · rw [h0, Nat.mul_zero] at hs; omega
    · exact hpos
  have hs5 : (W / v.gcd W) / 5 = s := by
    rw [hs]; exact Nat.mul_div_cancel_left s (by norm_num)
  rw [hs5] at hcard
  unfold e5Of
  rw [hcard, hs]
  have hcast : (((2 * s - 1 : ℕ)) : ℤ) = 2 * (s : ℤ) - 1 := by
    rw [Int.ofNat_sub (by omega : 1 ≤ 2 * s)]; push_cast; ring
  rw [hcast]
  push_cast
  ring

/-- **缺陷分类的逆向（算术）**：`e5Of ∈ {0, −5}` ⟹ `5 ∣ W'`。
由定义 `e5Of = 5·B5 − 2W'`：两种情形都给 `5 ∣ 2W'`，而
`gcd(5, 2) = 1`。 -/
theorem five_dvd_div_of_e5Of_eq_zero_or_neg_five {W v : ℕ}
    (h : e5Of W v = 0 ∨ e5Of W v = -5) : 5 ∣ W / v.gcd W := by
  unfold e5Of at h
  rcases h with h | h <;> omega

/-- **B/C 同伴的算术必要条件**：`e5Of ∈ {4, −1}` ⟹ `W' % 5 = 3`。
由 `2W' = 5·B5 − e5Of` 在 mod 5 下读出（两值同给 `2W' ≡ 1`）。 -/
theorem div_mod_five_of_e5Of_eq_four_or_neg_one {W v : ℕ}
    (h : e5Of W v = 4 ∨ e5Of W v = -1) : (W / v.gcd W) % 5 = 3 := by
  unfold e5Of at h
  rcases h with h | h <;> omega

/-- **`e5Of = −5`（且 `5 ∣ W'`）⟹ `v'` 偶**：缺陷分类的逆否
（`v'` 奇时 `e5Of = 0 ≠ −5`）。 -/
theorem even_div_of_e5Of_eq_neg_five {W v : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W / v.gcd W) (h : e5Of W v = -5) : Even (v / v.gcd W) := by
  rcases Nat.even_or_odd (v / v.gcd W) with he | ho
  · exact he
  · exfalso
    have h0 := e5Of_eq_zero_of_dvd_five_odd hW h5 ho
    omega

/-- **`e5Of = −5`（且 `5 ∣ W'`）⟹ `v` 偶**：A 班中 `e = −5` 的
杀手必为偶杀手（`v = g·v'`，`v'` 偶）。 -/
theorem even_of_e5Of_eq_neg_five {W v : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W / v.gcd W) (h : e5Of W v = -5) : Even v := by
  have hdiv := even_div_of_e5Of_eq_neg_five hW h5 h
  obtain ⟨r, hr⟩ := hdiv
  refine ⟨v.gcd W * r, ?_⟩
  have hvg : v.gcd W * (v / v.gcd W) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)
  calc v = v.gcd W * (v / v.gcd W) := hvg.symm
    _ = v.gcd W * (r + r) := by rw [hr]
    _ = v.gcd W * r + v.gcd W * r := by ring

/-- **A 班算术（失败方程化简）**：`e` 型 `(−5, 0, 0)` 时
`K4FailEq` 化为 `5·R = W − 5·g₀`，其中 `R` 是方程左端的
重叠组合 `Ω₀₁ + Ω₀₂ + Ω₁₂ − Ω₀₁₂`。 -/
theorem a_class_fail_eq {W v₀ v₁ v₂ : ℕ} (hEq : K4FailEq W v₀ v₁ v₂)
    (h0 : e5Of W v₀ = -5) (h1 : e5Of W v₁ = 0) (h2 : e5Of W v₂ = 0) :
    (5 : ℤ) * (((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ)
        + ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ)
        + ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
        - ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ))
      = (W : ℤ) - 5 * (v₀.gcd W : ℤ) := by
  unfold K4FailEq at hEq
  rw [h0, h1, h2] at hEq
  linarith

/-- **A 班算术（锚界）**：`e` 型 `(−5, 0, 0)` 的失败构型满足
`5·g₀ ≤ W`（由 `Ω₀₁₂ ≤ Ω₀₁` 得 `R ≥ 0`，再用
`a_class_fail_eq`）。 -/
theorem a_class_anchor_ge {W v₀ v₁ v₂ : ℕ} (hEq : K4FailEq W v₀ v₁ v₂)
    (h0 : e5Of W v₀ = -5) (h1 : e5Of W v₁ = 0) (h2 : e5Of W v₂ = 0) :
    5 * (v₀.gcd W : ℤ) ≤ (W : ℤ) := by
  have hR := a_class_fail_eq hEq h0 h1 h2
  have hle : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
      ≤ ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have h01 : (0 : ℤ) ≤ ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ) :=
    Int.natCast_nonneg _
  have h02 : (0 : ℤ) ≤ ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ) :=
    Int.natCast_nonneg _
  have h12 : (0 : ℤ) ≤ ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) :=
    Int.natCast_nonneg _
  linarith

/-- **A 班算术（三杀手 `5 ∣ W'`）**：`e` 型 `(−5, 0, 0)` 的每个
杀手都满足 `5 ∣ W'`（`five_dvd_div_of_e5Of_eq_zero_or_neg_five`
的三份应用）。 -/
theorem a_class_five_dvd_divs {W v₀ v₁ v₂ : ℕ}
    (h0 : e5Of W v₀ = -5) (h1 : e5Of W v₁ = 0) (h2 : e5Of W v₂ = 0) :
    5 ∣ W / v₀.gcd W ∧ 5 ∣ W / v₁.gcd W ∧ 5 ∣ W / v₂.gcd W :=
  ⟨five_dvd_div_of_e5Of_eq_zero_or_neg_five (Or.inr h0),
   five_dvd_div_of_e5Of_eq_zero_or_neg_five (Or.inl h1),
   five_dvd_div_of_e5Of_eq_zero_or_neg_five (Or.inl h2)⟩

/-- **A 班算术（二阶奇偶）**：奇 `W`、`e` 型 `(−5, 0, 0)` 的失败
构型满足 `Odd (g₀ + f)`，`f = pairParity5`——由
`fail_odd_gap` 的 `10 ∣ W − 5(g₀ + f)` 与 `W ≡ 5 (mod 10)`
（奇且 `5 ∣ W`，后者由 `a_class_five_dvd_divs` 经 `W' ∣ W`
推出）联立。 -/
theorem a_class_gcd_add_f_odd {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (hOdd : Odd W)
    (hEq : K4FailEq W v₀ v₁ v₂)
    (h0 : e5Of W v₀ = -5) (h1 : e5Of W v₁ = 0) (h2 : e5Of W v₂ = 0) :
    Odd ((v₀.gcd W : ℤ) + pairParity5 v₀ v₁ v₂) := by
  have hg := fail_odd_gap hW hOdd hEq
  rw [h0, h1, h2] at hg
  have h5' : 5 ∣ W / v₀.gcd W :=
    five_dvd_div_of_e5Of_eq_zero_or_neg_five (Or.inr h0)
  have hdvd : W / v₀.gcd W ∣ W :=
    ⟨v₀.gcd W, by
      rw [Nat.mul_comm]
      exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm⟩
  have h5W : (5 : ℤ) ∣ (W : ℤ) := by exact_mod_cast h5'.trans hdvd
  -- 手工奇偶论证（本环境 omega 不处理 ℤ 上的 Odd/Even 命题）：
  -- 由 `10 ∣ W − 5(g₀ + f)` 与 `W = 5e`、`W = 2t + 1` 直接给见证。
  obtain ⟨k, hk⟩ := hg
  obtain ⟨e, he⟩ := h5W
  obtain ⟨t, ht⟩ := hOdd
  have ht' : (W : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
  have hgf : (v₀.gcd W : ℤ) + pairParity5 v₀ v₁ v₂ = e - 2 * k := by
    have h5eq : (5 : ℤ) * ((v₀.gcd W : ℤ) + pairParity5 v₀ v₁ v₂)
        = 5 * (e - 2 * k) := by linarith
    exact mul_left_cancel₀ (by norm_num) h5eq
  rw [hgf]
  exact ⟨(t : ℤ) - 2 * e - k, by linarith⟩

/-- 同伴 gcd（一）：`gcd(m, 3m) = m`。 -/
theorem gcd_self_three_mul {m : ℕ} : Nat.gcd m (3 * m) = m :=
  Nat.gcd_eq_left ⟨3, by ring⟩

/-- 同伴 gcd（二）：`gcd(2m, 3m) = m`。 -/
theorem gcd_two_mul_three_mul {m : ℕ} : Nat.gcd (2 * m) (3 * m) = m := by
  have h2 : (2 * m) = m * 2 := by ring
  have h3 : (3 * m) = m * 3 := by ring
  rw [h2, h3, Nat.gcd_mul_left]
  simp

/-- **B/C 同伴的精确缺陷值**：锚 `3m`（`m ≥ 1`）的两名同伴速度
`m` 与 `2m`（即锚 `W = 15m₀` 时的 `W/3` 与 `2W/3`）满足
`e5Of = 4` 与 `e5Of = −1`——`W' = 3`、`v' = 1`/`2`，图样基数
`B5(3,1) = 2`、`B5(3,2) = 1` 由内核计算（`decide`，与
`K4Closed` 闭式一致）。 -/
theorem e5Of_companions {m : ℕ} (hm : 0 < m) :
    e5Of (3 * m) m = 4 ∧ e5Of (3 * m) (2 * m) = -1 := by
  constructor
  · have hW' : 3 * m / Nat.gcd m (3 * m) = 3 := by
      rw [gcd_self_three_mul, Nat.mul_comm 3 m]
      exact Nat.mul_div_cancel_left 3 hm
    have hv' : m / Nat.gcd m (3 * m) = 1 := by
      rw [gcd_self_three_mul]; exact Nat.div_self hm
    have hcard : (Bset5 3 1).card = 2 := by decide
    unfold e5Of
    rw [hW', hv', hcard]
    norm_num
  · have hW' : 3 * m / Nat.gcd (2 * m) (3 * m) = 3 := by
      rw [gcd_two_mul_three_mul, Nat.mul_comm 3 m]
      exact Nat.mul_div_cancel_left 3 hm
    have hv' : 2 * m / Nat.gcd (2 * m) (3 * m) = 2 := by
      rw [gcd_two_mul_three_mul, Nat.mul_comm 2 m]
      exact Nat.mul_div_cancel_left 2 hm
    have hcard : (Bset5 3 2).card = 1 := by decide
    unfold e5Of
    rw [hW', hv', hcard]
    norm_num

/-- **B/C 形构型的缺陷和（算术恒等式）**：杀手为
`(v₀, m, 2m)`、锚 `3m` 时，
`Σᵢ gᵢ·e5Ofᵢ = g₀·e5Of₀ + 3m`——即 B/C 班探针恒等式
`ΣgE5 = g₀·e₀ + W` 的算术层（B 班 `e₀ = −5` 时
`ΣgE5 = W − 5g₀`、C 班 `e₀ = 0` 时 `ΣgE5 = W`）。 -/
theorem bc_class_sum {m v₀ : ℕ} (hm : 0 < m) :
    (v₀.gcd (3 * m) : ℤ) * e5Of (3 * m) v₀
        + (m.gcd (3 * m) : ℤ) * e5Of (3 * m) m
        + ((2 * m).gcd (3 * m) : ℤ) * e5Of (3 * m) (2 * m)
      = (v₀.gcd (3 * m) : ℤ) * e5Of (3 * m) v₀ + 3 * m := by
  obtain ⟨h4, h1⟩ := e5Of_companions hm
  rw [gcd_self_three_mul, gcd_two_mul_three_mul, h4, h1]
  ring

end LonelyRunner
