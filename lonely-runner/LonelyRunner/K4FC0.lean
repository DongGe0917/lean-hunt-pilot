/-
# Lonely Runner — k=4 支 (ii) 的 FC0 层 Diophantine 约化（里程碑 25）

FC0 层：三个杀手均无整纤维（`¬ 5 ∣ gᵢ`，`gᵢ = gcd(vᵢ, W)`），
占支 (ii) 偶 W 失败的 2,478/2,781 ≈ 89%（进展-24），纤维机制
（K4-1d-F）在该层无新抓手。本文件走进展-13 §2 路线 (a)：把
`e5Of` 闭式代入精确方程组，纯算术地约化 (★)。

- **e 值坍缩**：`5∣W ∧ ¬5∣g` 迫使 `5∣W'`，故 `W' % 10 ∈ {0,5}`；
  由 F14 两张分类表读出：`v'` 奇 ⟹ `e5Of = 0`；`v'` 偶 ⟹
  `W' % 10 = 5` ⟹ `e5Of = -5`。于是 `Σ gᵢe5Ofᵢ = -5·S`，其中
  `S = fc0S` 为「深杀手」（`v'` 偶）的 `gᵢ` 之和；失败方程随之
  坍缩为 `R = W/5 - S`（`R5_eq_of_fc0`），(★) ⟺ `S ≡ W/5 (mod 4)`
  （`star_iff_fc0S_of_fc0`）。
- **t ≥ 2 层关闭（算术层）**：`20∣W` 时深杀手的 `gᵢ` 均被 4
  整除（`v'` 偶 ⟹ `W'` 奇 ⟹ `v₂(g) = v₂(W)`），`S ≡ 0 (mod 4)`，
  且 `W/5 ≡ 0 (mod 4)`，故 (★) 无条件成立
  （`twenty_dvd_of_fc0_of_twenty_dvd`，不需要 `K4FailEq`）。
- **t = 1 层精确约化**：`W % 4 = 2` 时深杀手 ⟺ `4∣vᵢ`
  （`even_div_gcd_iff`），每个深 `gᵢ % 4 = 2`，故
  (★) ⟺ 深杀手个数为奇（`twenty_dvd_iff_odd_deep_of_fc0`）。
  其中个数 = 3 的情形被对公式排除（`fc0_not_all_deep`：
  三对重叠各 `≡ 2 (mod 4)` 而 `Ω₀₁₂ = 0`，与桥 `4∣R` 矛盾）；
  个数 ∈ {0, 2} 的排除是剩余命题 **K4-1d-FC0**（进展-25），
  探针在 BadF5 层穷举（W ≤ 130、任意 gcd）下覆盖构型恒有
  个数 = 1。假设 (ii) 本文件全程未用。
- **与 K4-1d-F 的衔接**：`fibHalf_even_of_fc0_of_twenty_dvd`
  把 20∣W 层的 (★) 经 M24 的等价形送回纤维半和偶性——两命题
  在 FC0 层是同一比特（进展-25 §4）。

探针：`notes/probe_m25.py`（本地与 insta-dgnew 双跑 md5 一致
`1217af637e723b27bdadea28aac95199`）。既有文件陈述零改动，
`Statement.lean` 一字节未动。
-/

import LonelyRunner.K4Even
import LonelyRunner.K4Half

namespace LonelyRunner

/-- 辅助：`5∣W ∧ ¬5∣gcd` 迫使 `5 ∣ W' = W / gcd`（素数整除乘积）。 -/
theorem five_dvd_div_gcd_of_not_dvd {W v : ℕ} (h5 : 5 ∣ W)
    (hg : ¬ 5 ∣ v.gcd W) : 5 ∣ W / v.gcd W := by
  have hgW : v.gcd W * (W / v.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
  have h : 5 ∣ v.gcd W * (W / v.gcd W) := by rw [hgW]; exact h5
  rcases (Nat.prime_five.dvd_mul).mp h with h1 | h2
  · exact absurd h1 hg
  · exact h2

/-- **FC0 e 值坍缩（v' 奇）**：`5∣W ∧ ¬5∣g` 时 `W' % 10 ∈ {0, 5}`，
F14 奇表两格均给 `e5Of = 0`。 -/
theorem e5Of_eq_zero_of_fc0_odd {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hg : ¬ 5 ∣ v.gcd W) (hv : Odd (v / v.gcd W)) : e5Of W v = 0 := by
  have h5' : 5 ∣ W / v.gcd W := five_dvd_div_gcd_of_not_dvd h5 hg
  have h10 : (W / v.gcd W) % 10 = 0 ∨ (W / v.gcd W) % 10 = 5 := by
    obtain ⟨m, hm⟩ := h5'
    omega
  rcases e5Of_odd_table hW hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **FC0 e 值坍缩（v' 偶）**：`v'` 偶迫使 `W'` 奇，连同 `5∣W'`
得 `W' % 10 = 5`，F14 偶表给出 `e5Of = -5`（深缺陷）。 -/
theorem e5Of_eq_neg_five_of_fc0_even {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hg : ¬ 5 ∣ v.gcd W) (hv : Even (v / v.gcd W)) : e5Of W v = -5 := by
  have h5' : 5 ∣ W / v.gcd W := five_dvd_div_gcd_of_not_dvd h5 hg
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have hcop : Nat.Coprime (v / v.gcd W) (W / v.gcd W) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have hodd : Odd (W / v.gcd W) := by
    rcases Nat.even_or_odd (W / v.gcd W) with hev | hodd
    · exfalso
      obtain ⟨a, ha⟩ := hev
      obtain ⟨b, hb⟩ := hv
      have hdvd : 2 ∣ Nat.gcd (v / v.gcd W) (W / v.gcd W) :=
        Nat.dvd_gcd ⟨b, by omega⟩ ⟨a, by omega⟩
      have hcop1 : Nat.gcd (v / v.gcd W) (W / v.gcd W) = 1 := hcop
      rw [hcop1] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
    · exact hodd
  have h10 : (W / v.gcd W) % 10 = 5 := by
    obtain ⟨m, hm⟩ := h5'
    obtain ⟨m', hm'⟩ := hodd
    omega
  rcases e5Of_even_table hW hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ <;> omega

/-- **单杀手 FC0 恒等式**：`g·e5Of = -5·(深 ? g : 0)`。 -/
theorem gcd_mul_e5Of_of_fc0 {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hg : ¬ 5 ∣ v.gcd W) :
    (v.gcd W : ℤ) * e5Of W v
      = -5 * (if Even (v / v.gcd W) then (v.gcd W : ℤ) else 0) := by
  rcases Nat.even_or_odd (v / v.gcd W) with hv | hv
  · rw [if_pos hv, e5Of_eq_neg_five_of_fc0_even hW h5 hg hv]; ring
  · rw [if_neg (Nat.not_even_iff_odd.mpr hv),
      e5Of_eq_zero_of_fc0_odd hW h5 hg hv]; ring

/-- FC0 的 `S`：深杀手（`v'` 偶）的 `gᵢ` 之和（ℤ）。 -/
def fc0S (W v₀ v₁ v₂ : ℕ) : ℤ :=
  (if Even (v₀ / v₀.gcd W) then (v₀.gcd W : ℤ) else 0)
    + (if Even (v₁ / v₁.gcd W) then (v₁.gcd W : ℤ) else 0)
    + (if Even (v₂ / v₂.gcd W) then (v₂.gcd W : ℤ) else 0)

/-- **FC0 求和坍缩**：`Σ gᵢe5Ofᵢ = -5·S`。 -/
theorem sum_e5Of_eq_of_fc0 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
      + (v₂.gcd W : ℤ) * e5Of W v₂ = -5 * fc0S W v₀ v₁ v₂ := by
  rw [gcd_mul_e5Of_of_fc0 hW h5 h0, gcd_mul_e5Of_of_fc0 hW h5 h1,
    gcd_mul_e5Of_of_fc0 hW h5 h2]
  unfold fc0S
  ring

/-- **深杀手的 `g` 被 4 整除（`4∣W` 时）**：`v'` 偶 ⟹ `W'` 奇
（互素），而 `g·W' = W` 被 4 整除、`(4, W')` 互素 ⟹ `4∣g`。 -/
theorem four_dvd_gcd_of_even_div {W v : ℕ} (hW : 0 < W) (h4 : 4 ∣ W)
    (hv : Even (v / v.gcd W)) : 4 ∣ v.gcd W := by
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have hcop : Nat.Coprime (v / v.gcd W) (W / v.gcd W) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have hW'odd : Odd (W / v.gcd W) := by
    rcases Nat.even_or_odd (W / v.gcd W) with hev | hodd
    · exfalso
      obtain ⟨a, ha⟩ := hev
      obtain ⟨b, hb⟩ := hv
      have hdvd : 2 ∣ Nat.gcd (v / v.gcd W) (W / v.gcd W) :=
        Nat.dvd_gcd ⟨b, by omega⟩ ⟨a, by omega⟩
      have hcop1 : Nat.gcd (v / v.gcd W) (W / v.gcd W) = 1 := hcop
      rw [hcop1] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
    · exact hodd
  have hcop4 : Nat.Coprime 4 (W / v.gcd W) := by
    have h2 : Nat.Coprime 2 (W / v.gcd W) :=
      (Nat.prime_two.coprime_iff_not_dvd).mpr
        (fun hd => by
          obtain ⟨r, hr⟩ := hW'odd
          obtain ⟨s, hs⟩ := hd
          omega)
    simpa using h2.pow_left 2
  have hgW : v.gcd W * (W / v.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
  have h4' : 4 ∣ v.gcd W * (W / v.gcd W) := by rw [hgW]; exact h4
  exact hcop4.dvd_of_dvd_mul_right h4'

/-- **FC0 层 (★) 的 `20∣W` 子层（算术关闭）**：`20∣W` 且三杀手
均 FC0 时 `20 ∣ (W + Σgᵢe5Ofᵢ)`——纯算术，不需要 `K4FailEq`：
`Σ = -5S`，`S` 的每项或为 0 或被 4 整除，`W` 被 20 整除。 -/
theorem twenty_dvd_of_fc0_of_twenty_dvd {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h20 : 20 ∣ W)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
      + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂ := by
  have h5 : 5 ∣ W := dvd_trans (by norm_num : 5 ∣ 20) h20
  have h4 : 4 ∣ W := dvd_trans (by norm_num : 4 ∣ 20) h20
  have hsum := sum_e5Of_eq_of_fc0 hW h5 h0 h1 h2
  have hterm : ∀ v : ℕ,
      (4 : ℤ) ∣ (if Even (v / v.gcd W) then (v.gcd W : ℤ) else 0) := by
    intro v
    by_cases hv : Even (v / v.gcd W)
    · rw [if_pos hv]
      exact_mod_cast four_dvd_gcd_of_even_div hW h4 hv
    · rw [if_neg hv]; exact dvd_zero _
  have hS4 : (4 : ℤ) ∣ fc0S W v₀ v₁ v₂ := by
    unfold fc0S
    exact dvd_add (dvd_add (hterm v₀) (hterm v₁)) (hterm v₂)
  obtain ⟨t, ht⟩ : (20 : ℤ) ∣ (W : ℤ) := by exact_mod_cast h20
  obtain ⟨u, hu⟩ := hS4
  exact ⟨t - u, by omega⟩

/-- **深杀手的 `g % 4 = 2`（`W % 4 = 2` 时）**：`2∣g`（`v` 偶、
`W` 偶）且 `¬4∣g`（`g∣W`、`W % 4 = 2`）。 -/
theorem gcd_mod_four_of_deep {W v : ℕ} (hW4 : W % 4 = 2)
    (hv : Even (v / v.gcd W)) : v.gcd W % 4 = 2 := by
  have h2v : 2 ∣ v := by
    have h : v.gcd W * (v / v.gcd W) = v :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)
    obtain ⟨b, hb⟩ := hv
    rw [hb] at h
    exact h ▸ dvd_mul_of_dvd_right (by omega : (2:ℕ) ∣ (b + b)) (v.gcd W)
  have h2g : 2 ∣ v.gcd W := Nat.dvd_gcd h2v (by omega)
  have h4g : ¬ 4 ∣ v.gcd W := fun h => by
    have h4W : 4 ∣ W := dvd_trans h (Nat.gcd_dvd_right v W)
    omega
  omega

/-- **t=1 桥（深 ⟹ `4∣v`）**：`W % 4 = 2` 时 `v'` 偶迫使
`4∣v`（`g % 4 = 2` 且 `v = g·v'`、`v'` 偶）。 -/
theorem four_dvd_of_even_div_gcd {W v : ℕ} (hW4 : W % 4 = 2)
    (hv : Even (v / v.gcd W)) : 4 ∣ v := by
  have hg4 : v.gcd W % 4 = 2 := gcd_mod_four_of_deep hW4 hv
  have h : v.gcd W * (v / v.gcd W) = v :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)
  obtain ⟨b, hb⟩ := hv
  rw [hb] at h
  obtain ⟨q, hq⟩ : ∃ q, v.gcd W = 4 * q + 2 := ⟨v.gcd W / 4, by omega⟩
  have key : (4:ℕ) ∣ v.gcd W * (b + b) :=
    ⟨q * (2 * b) + b, by rw [hq]; ring⟩
  exact h ▸ key

/-- **t=1 桥（`4∣v` ⟹ 深）**：`W % 4 = 2` 时 `4∣v` 迫使 `v'`
偶（`g % 4 = 2`，`v = g·v'` 被 4 整除只能来自 `v'` 偶）。 -/
theorem even_div_gcd_of_four_dvd {W v : ℕ} (hW4 : W % 4 = 2)
    (hv : 4 ∣ v) : Even (v / v.gcd W) := by
  have h2g : 2 ∣ v.gcd W :=
    Nat.dvd_gcd (dvd_trans (by norm_num : 2 ∣ 4) hv) (by omega)
  have h4g : ¬ 4 ∣ v.gcd W := fun h => by
    have h4W : 4 ∣ W := dvd_trans h (Nat.gcd_dvd_right v W)
    omega
  have hg : v.gcd W = 2 * (v.gcd W / 2) := by omega
  have hg4 : v.gcd W % 4 = 2 := by omega
  have hodd : Odd (v.gcd W / 2) := ⟨v.gcd W / 4, by
    have h4 := Nat.div_add_mod (v.gcd W) 4
    have h2 := Nat.div_add_mod (v.gcd W) 2
    omega⟩
  have h : v.gcd W * (v / v.gcd W) = v :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)
  have h4' : 4 ∣ (2 * (v.gcd W / 2)) * (v / v.gcd W) := by
    have hgg : (2 * (v.gcd W / 2)) * (v / v.gcd W) = v := by
      conv_lhs => rw [← hg]
      exact h
    rw [hgg]; exact hv
  obtain ⟨c, hc⟩ := h4'
  have hc2 : 2 * ((v.gcd W / 2) * (v / v.gcd W)) = 4 * c := by
    rw [← hc]; ring
  have h2 : 2 ∣ (v.gcd W / 2) * (v / v.gcd W) := ⟨c, by omega⟩
  rcases (Nat.prime_two.dvd_mul).mp h2 with h21 | h22
  · exfalso
    obtain ⟨r, hr⟩ := hodd
    obtain ⟨s, hs⟩ := h21
    omega
  · exact even_iff_two_dvd.mpr h22

/-- **t=1 桥（合）**：`W % 4 = 2` 时深 ⟺ `4∣v`。 -/
theorem even_div_gcd_iff {W v : ℕ} (hW4 : W % 4 = 2) :
    Even (v / v.gcd W) ↔ 4 ∣ v :=
  ⟨four_dvd_of_even_div_gcd hW4, even_div_gcd_of_four_dvd hW4⟩

/-- FC0 深杀手个数。 -/
def deepCount (W v₀ v₁ v₂ : ℕ) : ℕ :=
  (if Even (v₀ / v₀.gcd W) then 1 else 0)
    + (if Even (v₁ / v₁.gcd W) then 1 else 0)
    + (if Even (v₂ / v₂.gcd W) then 1 else 0)

/-- `deepCount` 的 ℤ 指示和展开（供同余计算）。 -/
theorem deepCount_cast {W v₀ v₁ v₂ : ℕ} :
    (deepCount W v₀ v₁ v₂ : ℤ)
      = (if Even (v₀ / v₀.gcd W) then (1 : ℤ) else 0)
        + (if Even (v₁ / v₁.gcd W) then (1 : ℤ) else 0)
        + (if Even (v₂ / v₂.gcd W) then (1 : ℤ) else 0) := by
  unfold deepCount
  by_cases h0 : Even (v₀ / v₀.gcd W) <;> by_cases h1 : Even (v₁ / v₁.gcd W)
    <;> by_cases h2 : Even (v₂ / v₂.gcd W) <;> simp [h0, h1, h2]

/-- **t=1 层 (★) 的精确约化**：FC0 ∧ `W % 4 = 2` 时
`20 ∣ (W + Σgᵢe5Ofᵢ)` ⟺ 深杀手个数为奇。机制：`W % 20 = 10`、
`S = 2·(个数) + 4·(余项)`（深 `gᵢ = 4·(gᵢ/4) + 2`），
`W - 5S ≡ 10 - 10·(个数) (mod 20)`。纯算术，不需要 `K4FailEq`。 -/
theorem twenty_dvd_iff_odd_deep_of_fc0 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W) (hW4 : W % 4 = 2)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
        + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
      ↔ Odd (deepCount W v₀ v₁ v₂) := by
  have hsum := sum_e5Of_eq_of_fc0 hW h5 h0 h1 h2
  have hW20 : W % 20 = 10 := by
    obtain ⟨m, hm⟩ := h5
    omega
  have hterm : ∀ v : ℕ, (if Even (v / v.gcd W) then (v.gcd W : ℤ) else 0)
      = 2 * (if Even (v / v.gcd W) then (1 : ℤ) else 0)
        + 4 * (if Even (v / v.gcd W) then (v.gcd W / 4 : ℤ) else 0) := by
    intro v
    by_cases hv : Even (v / v.gcd W)
    · rw [if_pos hv, if_pos hv, if_pos hv]
      have hg4 : v.gcd W % 4 = 2 := gcd_mod_four_of_deep hW4 hv
      have hg : (v.gcd W : ℤ) = 4 * (v.gcd W / 4 : ℤ) + 2 := by
        have hgn : v.gcd W = 4 * (v.gcd W / 4) + v.gcd W % 4 :=
          (Nat.div_add_mod _ _).symm
        omega
      omega
    · rw [if_neg hv, if_neg hv, if_neg hv]
      norm_num
  have hSeq : fc0S W v₀ v₁ v₂
      = 2 * (deepCount W v₀ v₁ v₂ : ℤ)
        + 4 * ((if Even (v₀ / v₀.gcd W) then (v₀.gcd W / 4 : ℤ) else 0)
          + (if Even (v₁ / v₁.gcd W) then (v₁.gcd W / 4 : ℤ) else 0)
          + (if Even (v₂ / v₂.gcd W) then (v₂.gcd W / 4 : ℤ) else 0)) := by
    rw [deepCount_cast]
    unfold fc0S
    rw [hterm v₀, hterm v₁, hterm v₂]
    ring
  have hWz : (W : ℤ) = 20 * (W / 20 : ℤ) + 10 := by
    have h : W = 20 * (W / 20) + W % 20 := (Nat.div_add_mod _ _).symm
    rw [hW20] at h
    exact_mod_cast h
  have hgoal : (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
        + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
      = (W : ℤ) - 5 * fc0S W v₀ v₁ v₂ := by omega
  rw [hgoal]
  constructor
  · intro h
    rcases Nat.even_or_odd (deepCount W v₀ v₁ v₂) with hev | hodd
    · exfalso
      obtain ⟨c, hc⟩ := h
      obtain ⟨r, hr⟩ := hev
      have hrc : (deepCount W v₀ v₁ v₂ : ℤ) = 2 * (r : ℤ) := by
        have hr' : deepCount W v₀ v₁ v₂ = 2 * r := by omega
        exact_mod_cast hr'
      omega
    · exact hodd
  · intro hodd
    obtain ⟨r, hr⟩ := hodd
    have hrc : (deepCount W v₀ v₁ v₂ : ℤ) = 2 * (r : ℤ) + 1 := by
      have hr' : deepCount W v₀ v₁ v₂ = 2 * r + 1 := hr
      exact_mod_cast hr'
    refine ⟨(W / 20 : ℤ) - (r : ℤ)
      - ((if Even (v₀ / v₀.gcd W) then (v₀.gcd W / 4 : ℤ) else 0)
        + (if Even (v₁ / v₁.gcd W) then (v₁.gcd W / 4 : ℤ) else 0)
        + (if Even (v₂ / v₂.gcd W) then (v₂.gcd W / 4 : ℤ) else 0)), ?_⟩
    omega

/-- **FC0 失败方程坍缩**：`K4FailEq` 在 FC0 层即
`R = W/5 - S`（`R5` 为 M24 的全局缺陷量）。 -/
theorem R5_eq_of_fc0 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hEq : K4FailEq W v₀ v₁ v₂)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    R5 W v₀ v₁ v₂ = (W / 5 : ℤ) - fc0S W v₀ v₁ v₂ := by
  have hsum := sum_e5Of_eq_of_fc0 hW h5 h0 h1 h2
  have h5W : (W : ℤ) = 5 * (W / 5 : ℤ) := by
    have h : 5 * (W / 5) = W := Nat.mul_div_cancel' h5
    exact_mod_cast h.symm
  unfold K4FailEq at hEq
  unfold R5
  omega

/-- **(★) ⟺ `S ≡ W/5 (mod 4)`（FC0 层）**：经桥
`star_iff_four_dvd_R5` 与坍缩恒等式 `R = W/5 - S`。 -/
theorem star_iff_fc0S_of_fc0 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hEq : K4FailEq W v₀ v₁ v₂)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
        + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
      ↔ fc0S W v₀ v₁ v₂ ≡ (W / 5 : ℤ) [ZMOD 4] := by
  rw [star_iff_four_dvd_R5 hEq, R5_eq_of_fc0 hW h5 hEq h0 h1 h2,
    Int.modEq_iff_dvd]

/-- **k=3 排除（核心层）**：FC0 ∧ `W % 4 = 2` ∧ `K4FailEq` 时
三个杀手不能全深——全深则算术层给 (★)（个数 3 为奇），但三对
重叠各 `≡ 2 (mod 4)`（`overlap5_mod_four_of_even_even`，深 ⟹
`4∣v`）且 `Ω₀₁₂ = 0`（0-FC 鸽笼），`R % 4 = 2` 与桥矛盾。 -/
theorem fc0_not_all_deep {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hW4 : W % 4 = 2) (hEq : K4FailEq W v₀ v₁ v₂)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    (hd0 : Even (v₀ / v₀.gcd W)) (hd1 : Even (v₁ / v₁.gcd W))
    (hd2 : Even (v₂ / v₂.gcd W)) : False := by
  have hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W :=
    (antipodal5_fail_iff hW).mpr hEq
  have h012 : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card = 0 :=
    triple_card_eq_zero_of_no_fc hW h5 hcov h0 h1 h2
  have hWe : Even W := even_iff_two_dvd.mpr (by omega)
  have hpair : ∀ {a b : ℕ}, Even (a / a.gcd W) → Even (b / b.gcd W) →
      ((BadF5 W a ∩ BadF5 W b).card) % 4 = 2 := by
    intro a b ha hb
    have hea : Even a := by
      have h : a.gcd W * (a / a.gcd W) = a :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left a W)
      obtain ⟨bb, hbb⟩ := ha
      have h2 : a.gcd W * (a / a.gcd W)
          = a.gcd W * bb + a.gcd W * bb := by rw [hbb]; ring
      rw [h2] at h
      exact ⟨a.gcd W * bb, h.symm⟩
    have heb : Even b := by
      have h : b.gcd W * (b / b.gcd W) = b :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left b W)
      obtain ⟨bb, hbb⟩ := hb
      have h2 : b.gcd W * (b / b.gcd W)
          = b.gcd W * bb + b.gcd W * bb := by rw [hbb]; ring
      rw [h2] at h
      exact ⟨b.gcd W * bb, h.symm⟩
    have h4a : 4 ∣ a := four_dvd_of_even_div_gcd hW4 ha
    have h4b : 4 ∣ b := four_dvd_of_even_div_gcd hW4 hb
    have h := overlap5_mod_four_of_even_even hW hWe hea heb
    rwa [if_pos ⟨hW4, h4a, h4b⟩] at h
  have hp01 := hpair hd0 hd1
  have hp02 := hpair hd0 hd2
  have hp12 := hpair hd1 hd2
  have hstar : (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
      + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂ := by
    have hodd3 : Odd (deepCount W v₀ v₁ v₂) := by
      unfold deepCount
      rw [if_pos hd0, if_pos hd1, if_pos hd2]
      exact ⟨1, by norm_num⟩
    exact (twenty_dvd_iff_odd_deep_of_fc0 hW h5 hW4 h0 h1 h2).mpr hodd3
  have h4R : (4 : ℤ) ∣ R5 W v₀ v₁ v₂ := (star_iff_four_dvd_R5 hEq).mp hstar
  have hR : R5 W v₀ v₁ v₂ % 4 = 2 := by
    unfold R5
    have e1 : ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ) % 4 = 2 := by omega
    have e2 : ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ) % 4 = 2 := by omega
    have e3 : ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) % 4 = 2 := by omega
    have e0 : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) % 4 = 0 := by
      rw [h012]; norm_num
    omega
  omega

/-- **与 K4-1d-F 的衔接（20∣W 层）**：FC0 ∧ `20∣W` ∧ `K4FailEq`
时 M24 的纤维半和为偶——Diophantine 层与纤维层在 FC0 是同一
比特（`twenty_dvd_iff_fibHalf_even` 的 ⟸ 方向经本文件算术层）。 -/
theorem fibHalf_even_of_fc0_of_twenty_dvd {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h20 : 20 ∣ W) (hEq : K4FailEq W v₀ v₁ v₂)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    Even (∑ a ∈ Finset.range (W / 10), fibS W v₀ v₁ v₂ a) :=
  (twenty_dvd_iff_fibHalf_even hW (dvd_trans (by norm_num : 10 ∣ 20) h20)
    hEq).mp (twenty_dvd_of_fc0_of_twenty_dvd hW h20 h0 h1 h2)

end LonelyRunner
