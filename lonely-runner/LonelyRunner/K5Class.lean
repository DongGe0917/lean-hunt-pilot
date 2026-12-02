/-
# Lonely Runner — k=5 低垂果实第一批（里程碑 40）

对应进展-40.md：按进展-39 §4.3 清单自最易起采摘——

- **果实 1（F14 的 N=6 类似物）**：`e6Of_odd_table` / `e6Of_even_table` /
  `e6Of_bounds`——缺陷 `e6Of` 的 mod-6 分类表（探针 M39 自检 F 在
  `W' ≤ 240` 全量核对；由 `bset6_card_odd` / `bset6_card_even` 闭式
  逐案读出，机制与 `e5Of_odd_table` / `e5Of_even_table` 逐字同构）；
- **果实 2（mod 3 同余）**：`three_dvd_e6Of_half_add`——每名杀手
  `3 ∣ e6Of/2 + W'`（由分类表逐案读出：两分表中 `e6Of/2 ≡ −W' (mod 3)`
  恒成立）；`sum_e6Of_half_mod_three`——四杀手求和得
  `Σ gᵢ·(e6Ofᵢ/2) ≡ −W (mod 3)`。注：探针 M39 自检 D 只在失败人口上
  记录此同余；分类表给出的是**无条件**版本（不需失败假设），更强；
- **果实 3（F13 的 N=6 类似物）**：`Bpat6` / `mem_badF6_mod` /
  `bpat6_card_eq` 基础设施与 `gcd_dvd_overlap6_card` /
  `gcd_dvd_overlap6_triple_card` / `gcd_dvd_overlap6_quad_card`——
  两两/三重/四重重叠基数被 `gcd` 整除（纤维计数 + `gcd_mul_lcm_div`，
  与 `gcd_dvd_overlap5_card` 同机制；四重版是 K5FailEq 的 Ω四 项
  所需的 N=6 新增格，N=5 原版只到三重）。
-/

import LonelyRunner.K5

namespace LonelyRunner

open Finset

/-! ## 果实 1：`e6Of` 的 mod-6 分类表（F14 的 N=6 类似物） -/

/-- **F14（N=6，`v'` 奇表）**：`e6Of` 只依赖 `W' = W / gcd v W` 模 6
（探针 M39 自检 F 全量核对，闭式 `bset6_card_odd` 逐案读出）。 -/
theorem e6Of_odd_table {W v : ℕ} (hW : 0 < W) (hv : Odd (v / v.gcd W)) :
    ((W / v.gcd W) % 6 = 0 ∧ e6Of W v = 0)
    ∨ ((W / v.gcd W) % 6 = 1 ∧ e6Of W v = -2)
    ∨ ((W / v.gcd W) % 6 = 2 ∧ e6Of W v = -4)
    ∨ ((W / v.gcd W) % 6 = 3 ∧ e6Of W v = -6)
    ∨ ((W / v.gcd W) % 6 = 4 ∧ e6Of W v = 4)
    ∨ ((W / v.gcd W) % 6 = 5 ∧ e6Of W v = 2) := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'
  set v' := v / g with hv'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hcop : Nat.Coprime v' W' := Nat.coprime_div_gcd_div_gcd hgpos
  have he6 : e6Of W v = 6 * ((Bset6 W' v').card : ℤ) - 2 * (W' : ℤ) := rfl
  rw [bset6_card_odd hW'pos hv hcop] at he6
  have h6 : W' % 6 = 0 ∨ W' % 6 = 1 ∨ W' % 6 = 2 ∨ W' % 6 = 3 ∨ W' % 6 = 4
      ∨ W' % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr (Or.inl ⟨h, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by omega⟩))))

/-- **F14（N=6，`v'` 偶表）**：`v'` 偶迫使 `W'` 奇，`e6Of` 只依赖
`W' mod 6 ∈ {1, 3, 5}`（闭式 `bset6_card_even` 逐案读出）。 -/
theorem e6Of_even_table {W v : ℕ} (hW : 0 < W) (hv : Even (v / v.gcd W)) :
    ((W / v.gcd W) % 6 = 1 ∧ e6Of W v = 4)
    ∨ ((W / v.gcd W) % 6 = 3 ∧ e6Of W v = 0)
    ∨ ((W / v.gcd W) % 6 = 5 ∧ e6Of W v = -4) := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'
  set v' := v / g with hv'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hcop : Nat.Coprime v' W' := Nat.coprime_div_gcd_div_gcd hgpos
  have hW'odd : W' % 2 = 1 := by
    rcases Nat.even_or_odd W' with hev | hodd
    · exfalso
      obtain ⟨a, ha⟩ := hev
      obtain ⟨b, hb⟩ := hv
      have hdvd : 2 ∣ Nat.gcd v' W' := Nat.dvd_gcd ⟨b, by omega⟩ ⟨a, by omega⟩
      have hcop1 : Nat.gcd v' W' = 1 := hcop
      rw [hcop1] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
    · exact Nat.odd_iff.mp hodd
  have he6 : e6Of W v = 6 * ((Bset6 W' v').card : ℤ) - 2 * (W' : ℤ) := rfl
  rw [bset6_card_even hW'pos hv hcop] at he6
  have h6 : W' % 6 = 0 ∨ W' % 6 = 1 ∨ W' % 6 = 2 ∨ W' % 6 = 3 ∨ W' % 6 = 4
      ∨ W' % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h
  · exfalso; omega
  · exact Or.inl ⟨h, by omega⟩
  · exfalso; omega
  · exact Or.inr (Or.inl ⟨h, by omega⟩)
  · exfalso; omega
  · exact Or.inr (Or.inr ⟨h, by omega⟩)

/-- **F14（N=6，界）**：`−6 ≤ e6Of W v ≤ 4`（由两张分类表直接读出）。 -/
theorem e6Of_bounds {W v : ℕ} (hW : 0 < W) : -6 ≤ e6Of W v ∧ e6Of W v ≤ 4 := by
  rcases Nat.even_or_odd (v / v.gcd W) with hv | hv
  · have h := e6Of_even_table hW hv
    rcases h with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
  · have h := e6Of_odd_table hW hv
    rcases h with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega

/-! ## 果实 2：mod 3 同余（探针 M39 自检 D 的无条件版） -/

/-- **mod 3 同余（单杀手）**：`3 ∣ e6Of(W, v)/2 + W'`，其中
`W' = W / gcd v W`。由果实 1 两张分类表逐案读出：奇表
`e6Of/2 = 0,−1,−2,−3,2,1` 对 `W' % 6 = 0..5`，偶表
`e6Of/2 = 2,0,−2` 对 `W' % 6 = 1,3,5`，两表皆 `e6Of/2 ≡ −W' (mod 3)`。 -/
theorem three_dvd_e6Of_half_add {W v : ℕ} (hW : 0 < W) :
    (3 : ℤ) ∣ e6Of W v / 2 + ((W / v.gcd W : ℕ) : ℤ) := by
  rcases Nat.even_or_odd (v / v.gcd W) with hv | hv
  · have ht := e6Of_even_table hW hv
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · have ht := e6Of_odd_table hW hv
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **mod 3 同余（四杀手求和）**：`Σᵢ gᵢ·(e6Ofᵢ/2) ≡ −W (mod 3)`
（探针 M39 自检 D 的形式化；由单杀手版乘 `gᵢ` 求和，
`gᵢ·W'ᵢ = W` 四次给出 `−4W ≡ −W`）。**无条件**：不需失败假设。 -/
theorem sum_e6Of_half_mod_three {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) :
    (3 : ℤ) ∣ ((v₀.gcd W : ℤ) * (e6Of W v₀ / 2) + (v₁.gcd W : ℤ) * (e6Of W v₁ / 2)
      + (v₂.gcd W : ℤ) * (e6Of W v₂ / 2) + (v₃.gcd W : ℤ) * (e6Of W v₃ / 2))
      + (W : ℤ) := by
  obtain ⟨k₀, hk₀⟩ := three_dvd_e6Of_half_add (W := W) (v := v₀) hW
  obtain ⟨k₁, hk₁⟩ := three_dvd_e6Of_half_add (W := W) (v := v₁) hW
  obtain ⟨k₂, hk₂⟩ := three_dvd_e6Of_half_add (W := W) (v := v₂) hW
  obtain ⟨k₃, hk₃⟩ := three_dvd_e6Of_half_add (W := W) (v := v₃) hW
  have hW₀ : (v₀.gcd W : ℤ) * ((W / v₀.gcd W : ℕ) : ℤ) = (W : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)
  have hW₁ : (v₁.gcd W : ℤ) * ((W / v₁.gcd W : ℕ) : ℤ) = (W : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)
  have hW₂ : (v₂.gcd W : ℤ) * ((W / v₂.gcd W : ℕ) : ℤ) = (W : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)
  have hW₃ : (v₃.gcd W : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ) = (W : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right v₃ W)
  have e0 : (v₀.gcd W : ℤ) * (e6Of W v₀ / 2) = 3 * ((v₀.gcd W : ℤ) * k₀) - (W : ℤ) := by
    have hsub : e6Of W v₀ / 2 = 3 * k₀ - ((W / v₀.gcd W : ℕ) : ℤ) := by omega
    rw [hsub]
    have h2 : (v₀.gcd W : ℤ) * (3 * k₀ - ((W / v₀.gcd W : ℕ) : ℤ))
        = 3 * ((v₀.gcd W : ℤ) * k₀) - (v₀.gcd W : ℤ) * ((W / v₀.gcd W : ℕ) : ℤ) := by ring
    rw [h2, hW₀]
  have e1 : (v₁.gcd W : ℤ) * (e6Of W v₁ / 2) = 3 * ((v₁.gcd W : ℤ) * k₁) - (W : ℤ) := by
    have hsub : e6Of W v₁ / 2 = 3 * k₁ - ((W / v₁.gcd W : ℕ) : ℤ) := by omega
    rw [hsub]
    have h2 : (v₁.gcd W : ℤ) * (3 * k₁ - ((W / v₁.gcd W : ℕ) : ℤ))
        = 3 * ((v₁.gcd W : ℤ) * k₁) - (v₁.gcd W : ℤ) * ((W / v₁.gcd W : ℕ) : ℤ) := by ring
    rw [h2, hW₁]
  have e2 : (v₂.gcd W : ℤ) * (e6Of W v₂ / 2) = 3 * ((v₂.gcd W : ℤ) * k₂) - (W : ℤ) := by
    have hsub : e6Of W v₂ / 2 = 3 * k₂ - ((W / v₂.gcd W : ℕ) : ℤ) := by omega
    rw [hsub]
    have h2 : (v₂.gcd W : ℤ) * (3 * k₂ - ((W / v₂.gcd W : ℕ) : ℤ))
        = 3 * ((v₂.gcd W : ℤ) * k₂) - (v₂.gcd W : ℤ) * ((W / v₂.gcd W : ℕ) : ℤ) := by ring
    rw [h2, hW₂]
  have e3 : (v₃.gcd W : ℤ) * (e6Of W v₃ / 2) = 3 * ((v₃.gcd W : ℤ) * k₃) - (W : ℤ) := by
    have hsub : e6Of W v₃ / 2 = 3 * k₃ - ((W / v₃.gcd W : ℕ) : ℤ) := by omega
    rw [hsub]
    have h2 : (v₃.gcd W : ℤ) * (3 * k₃ - ((W / v₃.gcd W : ℕ) : ℤ))
        = 3 * ((v₃.gcd W : ℤ) * k₃) - (v₃.gcd W : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ) := by ring
    rw [h2, hW₃]
  refine ⟨(v₀.gcd W : ℤ) * k₀ + (v₁.gcd W : ℤ) * k₁ + (v₂.gcd W : ℤ) * k₂
    + (v₃.gcd W : ℤ) * k₃ - (W : ℤ), ?_⟩
  rw [e0, e1, e2, e3]
  ring

/-- `sum_e6Of_half_mod_three` 的 `Int.ModEq` 形态（探针自检 D 的原句式）。 -/
theorem sum_e6Of_half_modEq_three {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) :
    ((v₀.gcd W : ℤ) * (e6Of W v₀ / 2) + (v₁.gcd W : ℤ) * (e6Of W v₁ / 2)
      + (v₂.gcd W : ℤ) * (e6Of W v₂ / 2) + (v₃.gcd W : ℤ) * (e6Of W v₃ / 2))
      ≡ -(W : ℤ) [ZMOD 3] := by
  rw [Int.modEq_iff_dvd]
  have h := sum_e6Of_half_mod_three (W := W) (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃) hW
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by omega⟩

/-! ## 果实 3 基础设施：约化坏图样（N=6） -/

/-- 约化坏图样：`Bset6` 的 `m`-坐标版（`badF6_card_eq` 证明中的过滤集）。 -/
def Bpat6 (W' v' : ℕ) : Finset ℕ :=
  (Finset.range W').filter (fun r => badCond6 (2 * W') (((2 * r + 1) * v') % (2 * W')))

theorem mem_Bpat6 {W' v' r : ℕ} : r ∈ Bpat6 W' v' ↔
    r < W' ∧ badCond6 (2 * W') (((2 * r + 1) * v') % (2 * W')) := by
  simp [Bpat6, Finset.mem_filter, Finset.mem_range]

/-- `Bpat6` 与 `Bset6` 基数相等（`r ↦ 2r+1` 双射）。 -/
theorem bpat6_card_eq (W' v' : ℕ) : (Bpat6 W' v').card = (Bset6 W' v').card := by
  classical
  refine Finset.card_bij' (i := fun r _ => 2 * r + 1) (j := fun σ _ => σ / 2)
    (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
  · intro r hr
    rw [mem_Bpat6] at hr
    rw [mem_Bset6]
    refine ⟨?_, ?_, hr.2⟩
    · show 2 * r + 1 < 2 * W'
      omega
    · exact ⟨r, rfl⟩
  · intro σ hσ
    rw [mem_Bset6] at hσ
    obtain ⟨hσlt, hσodd, hσbad⟩ := hσ
    rw [mem_Bpat6]
    refine ⟨by omega, ?_⟩
    have hσeq : 2 * (σ / 2) + 1 = σ := by
      obtain ⟨s, hs⟩ := hσodd
      omega
    rw [hσeq]
    exact hσbad
  · intro r _
    show (2 * r + 1) / 2 = r
    omega
  · intro σ hσ
    rw [mem_Bset6] at hσ
    obtain ⟨s, hs⟩ := hσ.2.1
    show 2 * (σ / 2) + 1 = σ
    omega

/-- 成员约化：`m ∈ BadF6 W v` 只依赖 `m % W'`（`W' = W / gcd v W`）。 -/
theorem mem_badF6_mod {W v m : ℕ} (hW : 0 < W) :
    m ∈ BadF6 W v ↔ m < W ∧ (m % (W / v.gcd W)) ∈ Bpat6 (W / v.gcd W) (v / v.gcd W) := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'
  set v' := v / g with hv'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hWeq : W = g * W' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)).symm
  have hmod : ((2 * m + 1) * v) % (2 * W)
      = g * (((2 * (m % W') + 1) * v') % (2 * W')) := by
    have hoddmod : (2 * m + 1) % (2 * W') = 2 * (m % W') + 1 := by
      have e1 : 2 * m + 1 = (2 * (m % W') + 1) + (2 * W') * (m / W') := by
        have h := Nat.div_add_mod m W'
        have e2 : (2 * W') * (m / W') = 2 * (W' * (m / W')) := by ring
        omega
      rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have := Nat.mod_lt m hW'pos
      omega
    have hmodeq : (2 * m + 1) ≡ (2 * (m % W') + 1) [MOD 2 * W'] := by
      have hlt : 2 * (m % W') + 1 < 2 * W' := by
        have := Nat.mod_lt m hW'pos
        omega
      show (2 * m + 1) % (2 * W') = (2 * (m % W') + 1) % (2 * W')
      rw [hoddmod, Nat.mod_eq_of_lt hlt]
    have step1 : ((2 * m + 1) * v') % (2 * W') = ((2 * (m % W') + 1) * v') % (2 * W') :=
      hmodeq.mul_right v'
    have h2W : 2 * W = g * (2 * W') := by rw [hWeq]; ring
    calc ((2 * m + 1) * v) % (2 * W)
        = (g * ((2 * m + 1) * v')) % (g * (2 * W')) := by rw [h2W]; congr 1; rw [hveq]; ring
      _ = g * (((2 * m + 1) * v') % (2 * W')) := Nat.mul_mod_mul_left _ _ _
      _ = g * (((2 * (m % W') + 1) * v') % (2 * W')) := by rw [step1]
  have hbad : badCond6 (2 * W) (((2 * m + 1) * v) % (2 * W))
      ↔ badCond6 (2 * W') (((2 * (m % W') + 1) * v') % (2 * W')) := by
    have h2W : 2 * W = g * (2 * W') := by rw [hWeq]; ring
    have hsub : 2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W'))
        = g * (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W')) := by
      rw [h2W, Nat.mul_sub_left_distrib]
    have hkey : 6 * min (g * (((2 * (m % W') + 1) * v') % (2 * W')))
          (2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W')))
        = g * (6 * min (((2 * (m % W') + 1) * v') % (2 * W'))
            (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W'))) := by
      rw [hsub, ← mul_min g _ _]; ring
    rw [hmod]
    unfold badCond6
    rw [hkey, h2W]
    exact Nat.mul_lt_mul_left hgpos
  rw [mem_badF6, mem_Bpat6]
  constructor
  · rintro ⟨hm, hb⟩
    exact ⟨hm, Nat.mod_lt m hW'pos, hbad.mp hb⟩
  · rintro ⟨hm, -, hb⟩
    exact ⟨hm, hbad.mpr hb⟩

/-! ## 果实 3：F13（N=6）——重叠基数的 gcd 整除 -/

/-- **F13（N=6，两两版）**：两坏集交集的基数被 `gcd(g₀, g₁)` 整除。
机制与 `gcd_dvd_overlap5_card` 逐字同构：交集成员资格只依赖
`m % lcm(W₀', W₁')`，纤维计数给出 `W / lcm(W₀', W₁') = gcd(g₀, g₁)`。 -/
theorem gcd_dvd_overlap6_card {W v₀ v₁ : ℕ} (hW : 0 < W) :
    (v₀.gcd W).gcd (v₁.gcd W) ∣ (BadF6 W v₀ ∩ BadF6 W v₁).card := by
  classical
  set g₀ := v₀.gcd W with hg₀
  set g₁ := v₁.gcd W with hg₁
  set W₀' := W / g₀ with hW₀'
  set W₁' := W / g₁ with hW₁'
  have hg₀pos : 0 < g₀ := Nat.gcd_pos_of_pos_right v₀ hW
  have hg₁pos : 0 < g₁ := Nat.gcd_pos_of_pos_right v₁ hW
  have hW₀'pos : 0 < W₀' := Nat.div_pos (Nat.gcd_le_right v₀ hW) hg₀pos
  have hW₁'pos : 0 < W₁' := Nat.div_pos (Nat.gcd_le_right v₁ hW) hg₁pos
  set L := Nat.lcm W₀' W₁' with hL
  have hLpos : 0 < L := Nat.lcm_pos hW₀'pos hW₁'pos
  have hW₀'L : W₀' ∣ L := Nat.dvd_lcm_left W₀' W₁'
  have hW₁'L : W₁' ∣ L := Nat.dvd_lcm_right W₀' W₁'
  have hW₀'dvd : W₀' ∣ W :=
    ⟨g₀, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm⟩
  have hW₁'dvd : W₁' ∣ W :=
    ⟨g₁, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm⟩
  have hLW : L ∣ W := Nat.lcm_dvd hW₀'dvd hW₁'dvd
  have hWeq : W = (W / L) * L := by
    rw [Nat.mul_comm (W / L) L]
    exact (Nat.mul_div_cancel' hLW).symm
  have hset : BadF6 W v₀ ∩ BadF6 W v₁
      = (Finset.range W).filter
        (fun m => (m % L) % W₀' ∈ Bpat6 W₀' (v₀ / g₀) ∧ (m % L) % W₁' ∈ Bpat6 W₁' (v₁ / g₁)) := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    rw [mem_badF6_mod hW, mem_badF6_mod hW]
    constructor
    · rintro ⟨⟨hm, h0⟩, ⟨-, h1⟩⟩
      refine ⟨hm, ?_, ?_⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L]
      · rwa [Nat.mod_mod_of_dvd m hW₁'L]
    · rintro ⟨hm, h0, h1⟩
      refine ⟨⟨hm, ?_⟩, ⟨hm, ?_⟩⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L] at h0
      · rwa [Nat.mod_mod_of_dvd m hW₁'L] at h1
  have hcard : (BadF6 W v₀ ∩ BadF6 W v₁).card
      = (W / L) * ((Finset.range L).filter
        (fun x => x % W₀' ∈ Bpat6 W₀' (v₀ / g₀) ∧ x % W₁' ∈ Bpat6 W₁' (v₁ / g₁))).card := by
    rw [hset]
    conv_lhs => rw [hWeq]
    exact card_filter_mod_fiber_gen
      (P := fun x => x % W₀' ∈ Bpat6 W₀' (v₀ / g₀) ∧ x % W₁' ∈ Bpat6 W₁' (v₁ / g₁))
      hLpos (W / L)
  have hWL : W / L = (v₀.gcd W).gcd (v₁.gcd W) := by
    have h := gcd_mul_lcm_div hW (Nat.gcd_dvd_right v₀ W) (Nat.gcd_dvd_right v₁ W)
    have h' : (v₀.gcd W).gcd (v₁.gcd W) * L = W := h
    conv_lhs => rw [← h']
    rw [Nat.mul_comm ((v₀.gcd W).gcd (v₁.gcd W)) L]
    exact Nat.mul_div_cancel_left _ hLpos
  rw [hcard, hWL]
  exact Dvd.intro _ rfl

/-- **F13（N=6，三重版）**：三坏集交集的基数被 `gcd(g₀, g₁, g₂)` 整除。
`lcm` 恒等式由 `gcd_mul_lcm_div` 两次复合。 -/
theorem gcd_dvd_overlap6_triple_card {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) :
    ((v₀.gcd W).gcd (v₁.gcd W)).gcd (v₂.gcd W)
      ∣ (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂).card := by
  classical
  set g₀ := v₀.gcd W with hg₀
  set g₁ := v₁.gcd W with hg₁
  set g₂ := v₂.gcd W with hg₂
  set W₀' := W / g₀ with hW₀'
  set W₁' := W / g₁ with hW₁'
  set W₂' := W / g₂ with hW₂'
  have hg₀pos : 0 < g₀ := Nat.gcd_pos_of_pos_right v₀ hW
  have hg₁pos : 0 < g₁ := Nat.gcd_pos_of_pos_right v₁ hW
  have hg₂pos : 0 < g₂ := Nat.gcd_pos_of_pos_right v₂ hW
  have hW₀'pos : 0 < W₀' := Nat.div_pos (Nat.gcd_le_right v₀ hW) hg₀pos
  have hW₁'pos : 0 < W₁' := Nat.div_pos (Nat.gcd_le_right v₁ hW) hg₁pos
  have hW₂'pos : 0 < W₂' := Nat.div_pos (Nat.gcd_le_right v₂ hW) hg₂pos
  set L₂ := Nat.lcm W₀' W₁' with hL₂
  set L := Nat.lcm L₂ W₂' with hL
  have hL₂pos : 0 < L₂ := Nat.lcm_pos hW₀'pos hW₁'pos
  have hLpos : 0 < L := Nat.lcm_pos hL₂pos hW₂'pos
  have hW₀'L : W₀' ∣ L := dvd_trans (Nat.dvd_lcm_left W₀' W₁') (Nat.dvd_lcm_left L₂ W₂')
  have hW₁'L : W₁' ∣ L := dvd_trans (Nat.dvd_lcm_right W₀' W₁') (Nat.dvd_lcm_left L₂ W₂')
  have hW₂'L : W₂' ∣ L := Nat.dvd_lcm_right L₂ W₂'
  have hW₀'dvd : W₀' ∣ W :=
    ⟨g₀, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm⟩
  have hW₁'dvd : W₁' ∣ W :=
    ⟨g₁, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm⟩
  have hW₂'dvd : W₂' ∣ W :=
    ⟨g₂, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)).symm⟩
  have hLW : L ∣ W :=
    Nat.lcm_dvd (Nat.lcm_dvd hW₀'dvd hW₁'dvd) hW₂'dvd
  have hWeq : W = (W / L) * L := by
    rw [Nat.mul_comm (W / L) L]
    exact (Nat.mul_div_cancel' hLW).symm
  have hset : BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂
      = (Finset.range W).filter
        (fun m => (m % L) % W₀' ∈ Bpat6 W₀' (v₀ / g₀)
          ∧ (m % L) % W₁' ∈ Bpat6 W₁' (v₁ / g₁)
          ∧ (m % L) % W₂' ∈ Bpat6 W₂' (v₂ / g₂)) := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    rw [mem_badF6_mod hW, mem_badF6_mod hW, mem_badF6_mod hW]
    constructor
    · rintro ⟨⟨⟨hm, h0⟩, ⟨-, h1⟩⟩, ⟨-, h2⟩⟩
      refine ⟨hm, ?_, ?_, ?_⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L]
      · rwa [Nat.mod_mod_of_dvd m hW₁'L]
      · rwa [Nat.mod_mod_of_dvd m hW₂'L]
    · rintro ⟨hm, h0, h1, h2⟩
      refine ⟨⟨⟨hm, ?_⟩, ⟨hm, ?_⟩⟩, ⟨hm, ?_⟩⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L] at h0
      · rwa [Nat.mod_mod_of_dvd m hW₁'L] at h1
      · rwa [Nat.mod_mod_of_dvd m hW₂'L] at h2
  have hcard : (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂).card
      = (W / L) * ((Finset.range L).filter
        (fun x => x % W₀' ∈ Bpat6 W₀' (v₀ / g₀)
          ∧ x % W₁' ∈ Bpat6 W₁' (v₁ / g₁)
          ∧ x % W₂' ∈ Bpat6 W₂' (v₂ / g₂))).card := by
    rw [hset]
    conv_lhs => rw [hWeq]
    exact card_filter_mod_fiber_gen
      (P := fun x => x % W₀' ∈ Bpat6 W₀' (v₀ / g₀)
          ∧ x % W₁' ∈ Bpat6 W₁' (v₁ / g₁)
          ∧ x % W₂' ∈ Bpat6 W₂' (v₂ / g₂))
      hLpos (W / L)
  have hWL : W / L = ((v₀.gcd W).gcd (v₁.gcd W)).gcd (v₂.gcd W) := by
    have h1 : Nat.gcd g₀ g₁ * L₂ = W :=
      gcd_mul_lcm_div hW (Nat.gcd_dvd_right v₀ W) (Nat.gcd_dvd_right v₁ W)
    have hd01pos : 0 < Nat.gcd g₀ g₁ := Nat.gcd_pos_of_pos_left g₁ hg₀pos
    have hL₂eq : L₂ = W / Nat.gcd g₀ g₁ := by
      conv_rhs => rw [← h1]
      exact (Nat.mul_div_cancel_left _ hd01pos).symm
    have hg01dvd : Nat.gcd g₀ g₁ ∣ W :=
      dvd_trans (Nat.gcd_dvd_left g₀ g₁) (Nat.gcd_dvd_right v₀ W)
    have h2 : Nat.gcd (Nat.gcd g₀ g₁) g₂ * Nat.lcm (W / Nat.gcd g₀ g₁) W₂' = W :=
      gcd_mul_lcm_div hW hg01dvd (Nat.gcd_dvd_right v₂ W)
    rw [← hL₂eq] at h2
    have h' : ((v₀.gcd W).gcd (v₁.gcd W)).gcd (v₂.gcd W) * L = W := h2
    conv_lhs => rw [← h']
    rw [Nat.mul_comm (((v₀.gcd W).gcd (v₁.gcd W)).gcd (v₂.gcd W)) L]
    exact Nat.mul_div_cancel_left _ hLpos
  rw [hcard, hWL]
  exact Dvd.intro _ rfl

/-- **F13（N=6，四重版，新增格）**：四坏集交集的基数被
`gcd(g₀, g₁, g₂, g₃)` 整除——K5FailEq 的 Ω四 项所需，N=5 原版无此格。
`lcm` 恒等式由 `gcd_mul_lcm_div` 三次复合。 -/
theorem gcd_dvd_overlap6_quad_card {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) :
    (((v₀.gcd W).gcd (v₁.gcd W)).gcd (v₂.gcd W)).gcd (v₃.gcd W)
      ∣ (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card := by
  classical
  set g₀ := v₀.gcd W with hg₀
  set g₁ := v₁.gcd W with hg₁
  set g₂ := v₂.gcd W with hg₂
  set g₃ := v₃.gcd W with hg₃
  set W₀' := W / g₀ with hW₀'
  set W₁' := W / g₁ with hW₁'
  set W₂' := W / g₂ with hW₂'
  set W₃' := W / g₃ with hW₃'
  have hg₀pos : 0 < g₀ := Nat.gcd_pos_of_pos_right v₀ hW
  have hg₁pos : 0 < g₁ := Nat.gcd_pos_of_pos_right v₁ hW
  have hg₂pos : 0 < g₂ := Nat.gcd_pos_of_pos_right v₂ hW
  have hg₃pos : 0 < g₃ := Nat.gcd_pos_of_pos_right v₃ hW
  have hW₀'pos : 0 < W₀' := Nat.div_pos (Nat.gcd_le_right v₀ hW) hg₀pos
  have hW₁'pos : 0 < W₁' := Nat.div_pos (Nat.gcd_le_right v₁ hW) hg₁pos
  have hW₂'pos : 0 < W₂' := Nat.div_pos (Nat.gcd_le_right v₂ hW) hg₂pos
  have hW₃'pos : 0 < W₃' := Nat.div_pos (Nat.gcd_le_right v₃ hW) hg₃pos
  set L₃ := Nat.lcm W₀' W₁' with hL₃
  set L₂ := Nat.lcm L₃ W₂' with hL₂
  set L := Nat.lcm L₂ W₃' with hL
  have hL₃pos : 0 < L₃ := Nat.lcm_pos hW₀'pos hW₁'pos
  have hL₂pos : 0 < L₂ := Nat.lcm_pos hL₃pos hW₂'pos
  have hLpos : 0 < L := Nat.lcm_pos hL₂pos hW₃'pos
  have hW₀'L : W₀' ∣ L :=
    dvd_trans (dvd_trans (Nat.dvd_lcm_left W₀' W₁') (Nat.dvd_lcm_left L₃ W₂'))
      (Nat.dvd_lcm_left L₂ W₃')
  have hW₁'L : W₁' ∣ L :=
    dvd_trans (dvd_trans (Nat.dvd_lcm_right W₀' W₁') (Nat.dvd_lcm_left L₃ W₂'))
      (Nat.dvd_lcm_left L₂ W₃')
  have hW₂'L : W₂' ∣ L :=
    dvd_trans (Nat.dvd_lcm_right L₃ W₂') (Nat.dvd_lcm_left L₂ W₃')
  have hW₃'L : W₃' ∣ L := Nat.dvd_lcm_right L₂ W₃'
  have hW₀'dvd : W₀' ∣ W :=
    ⟨g₀, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm⟩
  have hW₁'dvd : W₁' ∣ W :=
    ⟨g₁, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm⟩
  have hW₂'dvd : W₂' ∣ W :=
    ⟨g₂, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)).symm⟩
  have hW₃'dvd : W₃' ∣ W :=
    ⟨g₃, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₃ W)).symm⟩
  have hLW : L ∣ W :=
    Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd hW₀'dvd hW₁'dvd) hW₂'dvd) hW₃'dvd
  have hWeq : W = (W / L) * L := by
    rw [Nat.mul_comm (W / L) L]
    exact (Nat.mul_div_cancel' hLW).symm
  have hset : BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃
      = (Finset.range W).filter
        (fun m => (m % L) % W₀' ∈ Bpat6 W₀' (v₀ / g₀)
          ∧ (m % L) % W₁' ∈ Bpat6 W₁' (v₁ / g₁)
          ∧ (m % L) % W₂' ∈ Bpat6 W₂' (v₂ / g₂)
          ∧ (m % L) % W₃' ∈ Bpat6 W₃' (v₃ / g₃)) := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    rw [mem_badF6_mod hW, mem_badF6_mod hW, mem_badF6_mod hW, mem_badF6_mod hW]
    constructor
    · rintro ⟨⟨⟨⟨hm, h0⟩, ⟨-, h1⟩⟩, ⟨-, h2⟩⟩, ⟨-, h3⟩⟩
      refine ⟨hm, ?_, ?_, ?_, ?_⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L]
      · rwa [Nat.mod_mod_of_dvd m hW₁'L]
      · rwa [Nat.mod_mod_of_dvd m hW₂'L]
      · rwa [Nat.mod_mod_of_dvd m hW₃'L]
    · rintro ⟨hm, h0, h1, h2, h3⟩
      refine ⟨⟨⟨⟨hm, ?_⟩, ⟨hm, ?_⟩⟩, ⟨hm, ?_⟩⟩, ⟨hm, ?_⟩⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L] at h0
      · rwa [Nat.mod_mod_of_dvd m hW₁'L] at h1
      · rwa [Nat.mod_mod_of_dvd m hW₂'L] at h2
      · rwa [Nat.mod_mod_of_dvd m hW₃'L] at h3
  have hcard : (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card
      = (W / L) * ((Finset.range L).filter
        (fun x => x % W₀' ∈ Bpat6 W₀' (v₀ / g₀)
          ∧ x % W₁' ∈ Bpat6 W₁' (v₁ / g₁)
          ∧ x % W₂' ∈ Bpat6 W₂' (v₂ / g₂)
          ∧ x % W₃' ∈ Bpat6 W₃' (v₃ / g₃))).card := by
    rw [hset]
    conv_lhs => rw [hWeq]
    exact card_filter_mod_fiber_gen
      (P := fun x => x % W₀' ∈ Bpat6 W₀' (v₀ / g₀)
          ∧ x % W₁' ∈ Bpat6 W₁' (v₁ / g₁)
          ∧ x % W₂' ∈ Bpat6 W₂' (v₂ / g₂)
          ∧ x % W₃' ∈ Bpat6 W₃' (v₃ / g₃))
      hLpos (W / L)
  have hWL : W / L = (((v₀.gcd W).gcd (v₁.gcd W)).gcd (v₂.gcd W)).gcd (v₃.gcd W) := by
    have h1 : Nat.gcd g₀ g₁ * L₃ = W :=
      gcd_mul_lcm_div hW (Nat.gcd_dvd_right v₀ W) (Nat.gcd_dvd_right v₁ W)
    have hd01pos : 0 < Nat.gcd g₀ g₁ := Nat.gcd_pos_of_pos_left g₁ hg₀pos
    have hL₃eq : L₃ = W / Nat.gcd g₀ g₁ := by
      conv_rhs => rw [← h1]
      exact (Nat.mul_div_cancel_left _ hd01pos).symm
    have hg01dvd : Nat.gcd g₀ g₁ ∣ W :=
      dvd_trans (Nat.gcd_dvd_left g₀ g₁) (Nat.gcd_dvd_right v₀ W)
    have h2 : Nat.gcd (Nat.gcd g₀ g₁) g₂ * Nat.lcm (W / Nat.gcd g₀ g₁) W₂' = W :=
      gcd_mul_lcm_div hW hg01dvd (Nat.gcd_dvd_right v₂ W)
    rw [← hL₃eq] at h2
    have hd012pos : 0 < Nat.gcd (Nat.gcd g₀ g₁) g₂ := Nat.gcd_pos_of_pos_left g₂ hd01pos
    have hL₂eq : L₂ = W / Nat.gcd (Nat.gcd g₀ g₁) g₂ := by
      conv_rhs => rw [← h2]
      exact (Nat.mul_div_cancel_left _ hd012pos).symm
    have hg012dvd : Nat.gcd (Nat.gcd g₀ g₁) g₂ ∣ W :=
      dvd_trans (Nat.gcd_dvd_left (Nat.gcd g₀ g₁) g₂) hg01dvd
    have h3 : Nat.gcd (Nat.gcd (Nat.gcd g₀ g₁) g₂) g₃
        * Nat.lcm (W / Nat.gcd (Nat.gcd g₀ g₁) g₂) W₃' = W :=
      gcd_mul_lcm_div hW hg012dvd (Nat.gcd_dvd_right v₃ W)
    rw [← hL₂eq] at h3
    have h' : (((v₀.gcd W).gcd (v₁.gcd W)).gcd (v₂.gcd W)).gcd (v₃.gcd W) * L = W := h3
    conv_lhs => rw [← h']
    rw [Nat.mul_comm ((((v₀.gcd W).gcd (v₁.gcd W)).gcd (v₂.gcd W)).gcd (v₃.gcd W)) L]
    exact Nat.mul_div_cancel_left _ hLpos
  rw [hcard, hWL]
  exact Dvd.intro _ rfl

end LonelyRunner
