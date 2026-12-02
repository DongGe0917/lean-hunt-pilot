/-
# Lonely Runner — k=5 果实 4：W=6 模态类两层（里程碑 41）

对应进展-41.md：按进展-40 §5 排单采摘果实 4——锚 `W = 6` 的不交
失败（模态签名 `(ΣgE6, X) = (−12, 0)`，探针 M39/M41 普查 4,802 例、
占不交失败 88.1%）的两层关闭：

- **算术层**：`W = 6` 时每名杀手（`¬ 6 ∣ v`，装配口径下自动成立：
  锚是最大 6 倍数、其余速度被 6 整除者只能更小而不存在）
  `g·e6Of ∈ {0, −12}`（`ge6Of_six_mem`，由 M40 的 e6Of 全表按
  `g = gcd(v, 6) ∈ {1, 2, 3}` 逐案读出）；结合不交失败第一层等式
  `Σ gᵢe6Ofᵢ = −12`（M39 已证），迫**恰一名**杀手承担 `−12` 且其
  坏集为空、余三名各 `|BadF6| = 2`（`w6_disjoint_fail_cases`）。
- **覆盖层**：`|BadF6 6 v| = 2` 的坏集经对径对称性必为对径轨道
  `{0,5}` / `{1,4}` / `{2,3}` 之一（`badF6_six_orbit`）；三覆盖坏集
  两两不交故互不相等，即三轨道的满射钉死（`w6_modal_rigid`），
  特别轨道 `{1,4}` 必被占用（`w6_modal_orbit14`）。类型钉死：
  `g = 1` 的杀手坏集 ∈ `{{0,5}, {2,3}}`（`badF6_six_of_gcd_one`），
  `g = 2 ∧ v'` 偶的杀手坏集恰为 `{1,4}`（`badF6_six_eq_of_gcd_two_even`，
  经 `Bpat6` 的模同余 `bpat6_congr` 与有限核查 `Bpat6 3 2 = Bpat6 3 4 = {1}`）；
  合成得刚性构型中必有一名 `g = 2 ∧ v'` 偶的杀手占据 `{1,4}`
  （`w6_modal_has_typeB`）——与探针 M41 普查（覆盖杀手 g 组成恒
  `(1,1,2)`、`{1,4}` 占用者恒 `(2, 偶)`、空杀手恒 `(2, 奇)`/`(3, 奇)`
  各 2,401 例）逐项吻合。

装配差（逐字定位见进展-41 §3）：本文件关闭的是 W=6 模态类的
**形状**；该类构型满足 K5FailEq（真失败于对径族），`h2_5` 的放电
须对径族之外的孤独点（G6 救援，果实 6 / M42），不在本期范围。
-/

import LonelyRunner.K5Class

namespace LonelyRunner

open Finset

/-! ## 准备：`gcd(v, 6)` 的取值与单杀手 `e6Of` 案表 -/

/-- `gcd(v, 6) ∈ {1, 2, 3, 6}`（6 的因子表，有限核查）。 -/
theorem gcd_six_cases (v : ℕ) :
    v.gcd 6 = 1 ∨ v.gcd 6 = 2 ∨ v.gcd 6 = 3 ∨ v.gcd 6 = 6 := by
  have hdvd : v.gcd 6 ∣ 6 := Nat.gcd_dvd_right v 6
  have hmem : v.gcd 6 ∈ Nat.divisors 6 := Nat.mem_divisors.mpr ⟨hdvd, by norm_num⟩
  have hdiv : Nat.divisors 6 = {1, 2, 3, 6} := by decide
  rw [hdiv] at hmem
  simpa using hmem

/-- 单杀手案表（`g = 1`）：`W' = 6`、`v'` 与 6 互素迫 `v'` 奇，
奇表 `W' % 6 = 0` 格给出 `e6Of = 0`。 -/
theorem e6Of_six_of_gcd_eq_one {v : ℕ} (hg : v.gcd 6 = 1) : e6Of 6 v = 0 := by
  have hgpos : 0 < v.gcd 6 := Nat.gcd_pos_of_pos_right v (by norm_num)
  have hW' : 6 / v.gcd 6 = 6 := by rw [hg]
  have hodd : Odd (v / v.gcd 6) := by
    rcases Nat.even_or_odd (v / v.gcd 6) with hev | hodd
    · exfalso
      obtain ⟨a, ha⟩ := hev
      have hcop : Nat.Coprime (v / v.gcd 6) (6 / v.gcd 6) :=
        Nat.coprime_div_gcd_div_gcd hgpos
      rw [hW'] at hcop
      have hdvd : 2 ∣ Nat.gcd (v / v.gcd 6) 6 := Nat.dvd_gcd ⟨a, by omega⟩ ⟨3, by norm_num⟩
      have hcop1 : Nat.gcd (v / v.gcd 6) 6 = 1 := hcop
      rw [hcop1] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
    · exact hodd
  have ht := e6Of_odd_table (W := 6) (v := v) (by norm_num) hodd
  rw [hW'] at ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- 单杀手案表（`g = 3`）：`W' = 2`、`v'` 与 2 互素迫 `v'` 奇，
奇表 `W' % 6 = 2` 格给出 `e6Of = −4`。 -/
theorem e6Of_six_of_gcd_eq_three {v : ℕ} (hg : v.gcd 6 = 3) : e6Of 6 v = -4 := by
  have hgpos : 0 < v.gcd 6 := Nat.gcd_pos_of_pos_right v (by norm_num)
  have hW' : 6 / v.gcd 6 = 2 := by rw [hg]
  have hodd : Odd (v / v.gcd 6) := by
    rcases Nat.even_or_odd (v / v.gcd 6) with hev | hodd
    · exfalso
      obtain ⟨a, ha⟩ := hev
      have hcop : Nat.Coprime (v / v.gcd 6) (6 / v.gcd 6) :=
        Nat.coprime_div_gcd_div_gcd hgpos
      rw [hW'] at hcop
      have hdvd : 2 ∣ Nat.gcd (v / v.gcd 6) 2 := Nat.dvd_gcd ⟨a, by omega⟩ ⟨1, by norm_num⟩
      have hcop1 : Nat.gcd (v / v.gcd 6) 2 = 1 := hcop
      rw [hcop1] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
    · exact hodd
  have ht := e6Of_odd_table (W := 6) (v := v) (by norm_num) hodd
  rw [hW'] at ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- 单杀手案表（`g = 2`、`v'` 奇）：`W' = 3`，奇表 `W' % 6 = 3` 格
给出 `e6Of = −6`。 -/
theorem e6Of_six_of_gcd_eq_two_odd {v : ℕ} (hg : v.gcd 6 = 2)
    (hodd : Odd (v / v.gcd 6)) : e6Of 6 v = -6 := by
  have hW' : 6 / v.gcd 6 = 3 := by rw [hg]
  have ht := e6Of_odd_table (W := 6) (v := v) (by norm_num) hodd
  rw [hW'] at ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- 单杀手案表（`g = 2`、`v'` 偶）：`W' = 3`，偶表 `W' % 6 = 3` 格
给出 `e6Of = 0`。 -/
theorem e6Of_six_of_gcd_eq_two_even {v : ℕ} (hg : v.gcd 6 = 2)
    (heven : Even (v / v.gcd 6)) : e6Of 6 v = 0 := by
  have hW' : 6 / v.gcd 6 = 3 := by rw [hg]
  have ht := e6Of_even_table (W := 6) (v := v) (by norm_num) heven
  rw [hW'] at ht
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-! ## 果实 4 算术层 -/

/-- **算术层（单杀手）**：`W = 6`、`¬ 6 ∣ v` 时 `g·e6Of ∈ {0, −12}`。
由 `gcd_six_cases` 与单杀手案表逐案读出（`g = 6` 被 `¬ 6 ∣ v` 排除）。 -/
theorem ge6Of_six_mem {v : ℕ} (hv : ¬ 6 ∣ v) :
    (v.gcd 6 : ℤ) * e6Of 6 v = 0 ∨ (v.gcd 6 : ℤ) * e6Of 6 v = -12 := by
  rcases gcd_six_cases v with hg | hg | hg | hg
  · have he := e6Of_six_of_gcd_eq_one hg
    rw [hg, he]
    exact Or.inl (by norm_num)
  · rcases Nat.even_or_odd (v / v.gcd 6) with hev | hodd
    · have he := e6Of_six_of_gcd_eq_two_even hg hev
      rw [hg, he]
      exact Or.inl (by norm_num)
    · have he := e6Of_six_of_gcd_eq_two_odd hg hodd
      rw [hg, he]
      exact Or.inr (by norm_num)
  · have he := e6Of_six_of_gcd_eq_three hg
    rw [hg, he]
    exact Or.inr (by norm_num)
  · exfalso
    apply hv
    have h := Nat.gcd_dvd_left v 6
    rw [hg] at h
    exact h

/-- **算术层（单杀手，基数形态）**：`g·e6Of = 0` 时 `|BadF6 6 v| = 2`，
`g·e6Of = −12` 时坏集为空（经 `six_mul_badF6_card`：`6|Bad| = 12 + g·e`）。 -/
theorem killer_six_cases {v : ℕ} (hv : ¬ 6 ∣ v) :
    ((v.gcd 6 : ℤ) * e6Of 6 v = 0 ∧ (BadF6 6 v).card = 2)
    ∨ ((v.gcd 6 : ℤ) * e6Of 6 v = -12 ∧ BadF6 6 v = ∅) := by
  have hcard := six_mul_badF6_card (W := 6) (v := v) (by norm_num)
  rcases ge6Of_six_mem hv with h | h
  · refine Or.inl ⟨h, ?_⟩
    have h' : ((BadF6 6 v).card : ℤ) = 2 := by omega
    exact_mod_cast h'
  · refine Or.inr ⟨h, ?_⟩
    have h' : ((BadF6 6 v).card : ℤ) = 0 := by omega
    have h0 : (BadF6 6 v).card = 0 := by exact_mod_cast h'
    exact Finset.card_eq_zero.mp h0

/-- **算术层（主定理）**：`W = 6` 的不交失败迫使恰一名杀手坏集为空、
余三名各 `|BadF6| = 2`——模态签名 `(−12, 0)` 的算术骨架。
（探针 M41：4,802 例全量此形，空杀手 `(g, v' 奇偶)` 恒 `(2, 奇)` 或
`(3, 奇)`；该细化不在本定理陈述内，见覆盖层类型钉死。） -/
theorem w6_disjoint_fail_cases {v₀ v₁ v₂ v₃ : ℕ}
    (hv₀ : ¬ 6 ∣ v₀) (hv₁ : ¬ 6 ∣ v₁) (hv₂ : ¬ 6 ∣ v₂) (hv₃ : ¬ 6 ∣ v₃)
    (hfail : BadF6 6 v₀ ∪ BadF6 6 v₁ ∪ BadF6 6 v₂ ∪ BadF6 6 v₃ = Finset.range 6)
    (h01 : (BadF6 6 v₀ ∩ BadF6 6 v₁).card = 0)
    (h02 : (BadF6 6 v₀ ∩ BadF6 6 v₂).card = 0)
    (h03 : (BadF6 6 v₀ ∩ BadF6 6 v₃).card = 0)
    (h12 : (BadF6 6 v₁ ∩ BadF6 6 v₂).card = 0)
    (h13 : (BadF6 6 v₁ ∩ BadF6 6 v₃).card = 0)
    (h23 : (BadF6 6 v₂ ∩ BadF6 6 v₃).card = 0) :
    (BadF6 6 v₀ = ∅ ∧ (BadF6 6 v₁).card = 2 ∧ (BadF6 6 v₂).card = 2 ∧ (BadF6 6 v₃).card = 2)
    ∨ (BadF6 6 v₁ = ∅ ∧ (BadF6 6 v₀).card = 2 ∧ (BadF6 6 v₂).card = 2 ∧ (BadF6 6 v₃).card = 2)
    ∨ (BadF6 6 v₂ = ∅ ∧ (BadF6 6 v₀).card = 2 ∧ (BadF6 6 v₁).card = 2 ∧ (BadF6 6 v₃).card = 2)
    ∨ (BadF6 6 v₃ = ∅ ∧ (BadF6 6 v₀).card = 2 ∧ (BadF6 6 v₁).card = 2 ∧ (BadF6 6 v₂).card = 2) := by
  have hsum := sum_e6Of_eq_neg_two_mul_of_disjoint_fail (W := 6) (by norm_num)
    hfail h01 h02 h03 h12 h13 h23
  have hc0 := killer_six_cases hv₀
  have hc1 := killer_six_cases hv₁
  have hc2 := killer_six_cases hv₂
  have hc3 := killer_six_cases hv₃
  have h0 : (v₀.gcd 6 : ℤ) * e6Of 6 v₀ = 0 ∨ (v₀.gcd 6 : ℤ) * e6Of 6 v₀ = -12 :=
    hc0.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have h1 : (v₁.gcd 6 : ℤ) * e6Of 6 v₁ = 0 ∨ (v₁.gcd 6 : ℤ) * e6Of 6 v₁ = -12 :=
    hc1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have h2 : (v₂.gcd 6 : ℤ) * e6Of 6 v₂ = 0 ∨ (v₂.gcd 6 : ℤ) * e6Of 6 v₂ = -12 :=
    hc2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have h3 : (v₃.gcd 6 : ℤ) * e6Of 6 v₃ = 0 ∨ (v₃.gcd 6 : ℤ) * e6Of 6 v₃ = -12 :=
    hc3.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hp : ((v₀.gcd 6 : ℤ) * e6Of 6 v₀ = -12 ∧ (v₁.gcd 6 : ℤ) * e6Of 6 v₁ = 0
        ∧ (v₂.gcd 6 : ℤ) * e6Of 6 v₂ = 0 ∧ (v₃.gcd 6 : ℤ) * e6Of 6 v₃ = 0)
      ∨ ((v₀.gcd 6 : ℤ) * e6Of 6 v₀ = 0 ∧ (v₁.gcd 6 : ℤ) * e6Of 6 v₁ = -12
        ∧ (v₂.gcd 6 : ℤ) * e6Of 6 v₂ = 0 ∧ (v₃.gcd 6 : ℤ) * e6Of 6 v₃ = 0)
      ∨ ((v₀.gcd 6 : ℤ) * e6Of 6 v₀ = 0 ∧ (v₁.gcd 6 : ℤ) * e6Of 6 v₁ = 0
        ∧ (v₂.gcd 6 : ℤ) * e6Of 6 v₂ = -12 ∧ (v₃.gcd 6 : ℤ) * e6Of 6 v₃ = 0)
      ∨ ((v₀.gcd 6 : ℤ) * e6Of 6 v₀ = 0 ∧ (v₁.gcd 6 : ℤ) * e6Of 6 v₁ = 0
        ∧ (v₂.gcd 6 : ℤ) * e6Of 6 v₂ = 0 ∧ (v₃.gcd 6 : ℤ) * e6Of 6 v₃ = -12) := by
    omega
  have hempty : ∀ v : ℕ,
      ((v.gcd 6 : ℤ) * e6Of 6 v = 0 ∧ (BadF6 6 v).card = 2)
        ∨ ((v.gcd 6 : ℤ) * e6Of 6 v = -12 ∧ BadF6 6 v = ∅) →
      (v.gcd 6 : ℤ) * e6Of 6 v = -12 → BadF6 6 v = ∅ := by
    intro v hc hpv
    rcases hc with ⟨h, -⟩ | ⟨-, he⟩
    · omega
    · exact he
  have hcard2 : ∀ v : ℕ,
      ((v.gcd 6 : ℤ) * e6Of 6 v = 0 ∧ (BadF6 6 v).card = 2)
        ∨ ((v.gcd 6 : ℤ) * e6Of 6 v = -12 ∧ BadF6 6 v = ∅) →
      (v.gcd 6 : ℤ) * e6Of 6 v = 0 → (BadF6 6 v).card = 2 := by
    intro v hc hpv
    rcases hc with ⟨-, hc2⟩ | ⟨h, -⟩
    · exact hc2
    · omega
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩ | ⟨hp0, hp1, hp2, hp3⟩
    | ⟨hp0, hp1, hp2, hp3⟩ | ⟨hp0, hp1, hp2, hp3⟩
  · exact Or.inl ⟨hempty _ hc0 hp0, hcard2 _ hc1 hp1, hcard2 _ hc2 hp2, hcard2 _ hc3 hp3⟩
  · exact Or.inr (Or.inl ⟨hempty _ hc1 hp1, hcard2 _ hc0 hp0, hcard2 _ hc2 hp2,
      hcard2 _ hc3 hp3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hempty _ hc2 hp2, hcard2 _ hc0 hp0, hcard2 _ hc1 hp1,
      hcard2 _ hc3 hp3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hempty _ hc3 hp3, hcard2 _ hc0 hp0, hcard2 _ hc1 hp1,
      hcard2 _ hc2 hp2⟩))

/-! ## 果实 4 覆盖层 -/

/-- **覆盖层（轨道引理）**：`|BadF6 6 v| = 2` 的坏集必为对径轨道
`{0,5}` / `{1,4}` / `{2,3}` 之一——坏集在对径对合 `m ↦ 5 − m`
（`badF6_antipodal`）下封闭、无不动点，2 元封闭集必为单轨道。 -/
theorem badF6_six_orbit {v : ℕ} (hcard : (BadF6 6 v).card = 2) :
    BadF6 6 v = {0, 5} ∨ BadF6 6 v = {1, 4} ∨ BadF6 6 v = {2, 3} := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have ha_mem : a ∈ BadF6 6 v := by rw [hset]; simp
  have hb_mem : b ∈ BadF6 6 v := by rw [hset]; simp
  have ha6 : a < 6 := (mem_badF6.mp ha_mem).1
  have hb6 : b < 6 := (mem_badF6.mp hb_mem).1
  have hanti : (5 - a) ∈ BadF6 6 v := by
    have h := (badF6_antipodal (W := 6) (v := v) (by norm_num) (m := a) ha6).mpr ha_mem
    have e : 6 - 1 - a = 5 - a := by omega
    rwa [e] at h
  rw [hset] at hanti
  simp only [Finset.mem_insert, Finset.mem_singleton] at hanti
  have hne : 5 - a ≠ a := by omega
  have h5 : 5 - a = b := hanti.resolve_left hne
  have hab5 : a + b = 5 := by omega
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have ha012 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha012 with rfl | rfl | rfl
    · have hb : b = 5 := by omega
      rw [hset, hb]; decide
    · have hb : b = 4 := by omega
      rw [hset, hb]; decide
    · have hb : b = 3 := by omega
      rw [hset, hb]; decide
  · have hb012 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases hb012 with rfl | rfl | rfl
    · have ha : a = 5 := by omega
      rw [hset, ha]; decide
    · have ha : a = 4 := by omega
      rw [hset, ha]; decide
    · have ha : a = 3 := by omega
      rw [hset, ha]; decide

/-- `Bpat6` 只依赖 `v'` 模 `2W'`（成员条件中的取模吸收同余）。 -/
theorem bpat6_congr {W' v₁ v₂ : ℕ} (h : v₁ % (2 * W') = v₂ % (2 * W')) :
    Bpat6 W' v₁ = Bpat6 W' v₂ := by
  ext r
  rw [mem_Bpat6, mem_Bpat6]
  have hme : v₁ ≡ v₂ [MOD 2 * W'] := h
  have hmul : ((2 * r + 1) * v₁) % (2 * W') = ((2 * r + 1) * v₂) % (2 * W') :=
    hme.mul_left (2 * r + 1)
  rw [hmul]

/-- **覆盖层（类型钉死，`g = 2 ∧ v'` 偶）**：坏集恰为轨道 `{1, 4}`。
经 `mem_badF6_mod` 约化到 `Bpat6 3 v'`；`v'` 偶且与 3 互素迫
`v' % 6 ∈ {2, 4}`，而 `Bpat6 3 2 = Bpat6 3 4 = {1}`（有限核查），
故坏集 `= {m < 6 : m % 3 = 1} = {1, 4}`。 -/
theorem badF6_six_eq_of_gcd_two_even {v : ℕ} (hg : v.gcd 6 = 2)
    (heven : Even (v / v.gcd 6)) : BadF6 6 v = {1, 4} := by
  have hgpos : 0 < v.gcd 6 := Nat.gcd_pos_of_pos_right v (by norm_num)
  have hW' : 6 / v.gcd 6 = 3 := by rw [hg]
  have hcop : Nat.Coprime (v / v.gcd 6) (6 / v.gcd 6) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  rw [hW'] at hcop
  have hcop1 : Nat.gcd (v / v.gcd 6) 3 = 1 := hcop
  have h3 : ¬ 3 ∣ (v / v.gcd 6) := by
    intro hd
    have hdvd : (3 : ℕ) ∣ Nat.gcd (v / v.gcd 6) 3 := Nat.dvd_gcd hd (dvd_refl 3)
    rw [hcop1] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    omega
  have h2 : (v / v.gcd 6) % 2 = 0 := by
    obtain ⟨a, ha⟩ := heven
    omega
  have hmod : (v / v.gcd 6) % 6 = 2 ∨ (v / v.gcd 6) % 6 = 4 := by omega
  have hpat : Bpat6 3 (v / v.gcd 6) = {1} := by
    rcases hmod with hm | hm
    · have hc : Bpat6 3 (v / v.gcd 6) = Bpat6 3 2 :=
        bpat6_congr (by omega)
      rw [hc]
      decide
    · have hc : Bpat6 3 (v / v.gcd 6) = Bpat6 3 4 :=
        bpat6_congr (by omega)
      rw [hc]
      decide
  ext m
  rw [mem_badF6_mod (by norm_num : (0 : ℕ) < 6), hW', hpat]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hm, h1⟩
    have h14 : m = 1 ∨ m = 4 := by omega
    rcases h14 with rfl | rfl <;> simp
  · intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> norm_num

/-- **覆盖层（类型钉死，`g = 1`）**：坏集 ∈ `{{0,5}, {2,3}}`——
`W' = 6` 时坏集即 `Bpat6 6 v`，`v` 与 6 互素迫 `v % 12 ∈ {1,5,7,11}`，
四个有限核查值 `Bpat6 6 1 = Bpat6 6 11 = {0,5}`、
`Bpat6 6 5 = Bpat6 6 7 = {2,3}`。特别 `g = 1` 的杀手永不占据 `{1,4}`。 -/
theorem badF6_six_of_gcd_one {v : ℕ} (hg : v.gcd 6 = 1) :
    BadF6 6 v = {0, 5} ∨ BadF6 6 v = {2, 3} := by
  have hW' : 6 / v.gcd 6 = 6 := by rw [hg]
  have hv' : v / v.gcd 6 = v := by simp [hg]
  have hset : BadF6 6 v = Bpat6 6 v := by
    ext m
    rw [mem_badF6_mod (by norm_num : (0 : ℕ) < 6), hW', hv']
    constructor
    · rintro ⟨hm, h⟩
      rwa [Nat.mod_eq_of_lt hm] at h
    · intro h
      have hm : m < 6 := (mem_Bpat6.mp h).1
      exact ⟨hm, by rwa [Nat.mod_eq_of_lt hm]⟩
  have h2 : ¬ 2 ∣ v := by
    intro hd
    have hdvd : (2 : ℕ) ∣ Nat.gcd v 6 := Nat.dvd_gcd hd ⟨3, by norm_num⟩
    rw [hg] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    omega
  have h3 : ¬ 3 ∣ v := by
    intro hd
    have hdvd : (3 : ℕ) ∣ Nat.gcd v 6 := Nat.dvd_gcd hd ⟨2, by norm_num⟩
    rw [hg] at hdvd
    obtain ⟨c, hc⟩ := hdvd
    omega
  have hodd : v % 2 = 1 := by omega
  have hmod : v % 12 = 1 ∨ v % 12 = 5 ∨ v % 12 = 7 ∨ v % 12 = 11 := by omega
  rw [hset]
  rcases hmod with hm | hm | hm | hm
  · have hc : Bpat6 6 v = Bpat6 6 1 := bpat6_congr (by omega)
    rw [hc]
    exact Or.inl (by decide)
  · have hc : Bpat6 6 v = Bpat6 6 5 := bpat6_congr (by omega)
    rw [hc]
    exact Or.inr (by decide)
  · have hc : Bpat6 6 v = Bpat6 6 7 := bpat6_congr (by omega)
    rw [hc]
    exact Or.inr (by decide)
  · have hc : Bpat6 6 v = Bpat6 6 11 := bpat6_congr (by omega)
    rw [hc]
    exact Or.inl (by decide)

/-- **覆盖层（刚性主定理）**：`W = 6` 的不交失败中，空杀手之外的
三名覆盖杀手的坏集恰为三条对径轨道 `{0,5}` / `{1,4}` / `{2,3}`
的一个排列（每集为一轨道 + 两两不交迫互不相等 + 各 2 元，
即轨道划分被钉死）。与算术层 `w6_disjoint_fail_cases` 的合成。 -/
theorem w6_modal_rigid {v₀ v₁ v₂ v₃ : ℕ}
    (hv₀ : ¬ 6 ∣ v₀) (hv₁ : ¬ 6 ∣ v₁) (hv₂ : ¬ 6 ∣ v₂) (hv₃ : ¬ 6 ∣ v₃)
    (hfail : BadF6 6 v₀ ∪ BadF6 6 v₁ ∪ BadF6 6 v₂ ∪ BadF6 6 v₃ = Finset.range 6)
    (h01 : (BadF6 6 v₀ ∩ BadF6 6 v₁).card = 0)
    (h02 : (BadF6 6 v₀ ∩ BadF6 6 v₂).card = 0)
    (h03 : (BadF6 6 v₀ ∩ BadF6 6 v₃).card = 0)
    (h12 : (BadF6 6 v₁ ∩ BadF6 6 v₂).card = 0)
    (h13 : (BadF6 6 v₁ ∩ BadF6 6 v₃).card = 0)
    (h23 : (BadF6 6 v₂ ∩ BadF6 6 v₃).card = 0) :
    (BadF6 6 v₀ = ∅
      ∧ (BadF6 6 v₁ = {0, 5} ∨ BadF6 6 v₁ = {1, 4} ∨ BadF6 6 v₁ = {2, 3})
      ∧ (BadF6 6 v₂ = {0, 5} ∨ BadF6 6 v₂ = {1, 4} ∨ BadF6 6 v₂ = {2, 3})
      ∧ (BadF6 6 v₃ = {0, 5} ∨ BadF6 6 v₃ = {1, 4} ∨ BadF6 6 v₃ = {2, 3})
      ∧ BadF6 6 v₁ ≠ BadF6 6 v₂ ∧ BadF6 6 v₁ ≠ BadF6 6 v₃ ∧ BadF6 6 v₂ ≠ BadF6 6 v₃)
    ∨ (BadF6 6 v₁ = ∅
      ∧ (BadF6 6 v₀ = {0, 5} ∨ BadF6 6 v₀ = {1, 4} ∨ BadF6 6 v₀ = {2, 3})
      ∧ (BadF6 6 v₂ = {0, 5} ∨ BadF6 6 v₂ = {1, 4} ∨ BadF6 6 v₂ = {2, 3})
      ∧ (BadF6 6 v₃ = {0, 5} ∨ BadF6 6 v₃ = {1, 4} ∨ BadF6 6 v₃ = {2, 3})
      ∧ BadF6 6 v₀ ≠ BadF6 6 v₂ ∧ BadF6 6 v₀ ≠ BadF6 6 v₃ ∧ BadF6 6 v₂ ≠ BadF6 6 v₃)
    ∨ (BadF6 6 v₂ = ∅
      ∧ (BadF6 6 v₀ = {0, 5} ∨ BadF6 6 v₀ = {1, 4} ∨ BadF6 6 v₀ = {2, 3})
      ∧ (BadF6 6 v₁ = {0, 5} ∨ BadF6 6 v₁ = {1, 4} ∨ BadF6 6 v₁ = {2, 3})
      ∧ (BadF6 6 v₃ = {0, 5} ∨ BadF6 6 v₃ = {1, 4} ∨ BadF6 6 v₃ = {2, 3})
      ∧ BadF6 6 v₀ ≠ BadF6 6 v₁ ∧ BadF6 6 v₀ ≠ BadF6 6 v₃ ∧ BadF6 6 v₁ ≠ BadF6 6 v₃)
    ∨ (BadF6 6 v₃ = ∅
      ∧ (BadF6 6 v₀ = {0, 5} ∨ BadF6 6 v₀ = {1, 4} ∨ BadF6 6 v₀ = {2, 3})
      ∧ (BadF6 6 v₁ = {0, 5} ∨ BadF6 6 v₁ = {1, 4} ∨ BadF6 6 v₁ = {2, 3})
      ∧ (BadF6 6 v₂ = {0, 5} ∨ BadF6 6 v₂ = {1, 4} ∨ BadF6 6 v₂ = {2, 3})
      ∧ BadF6 6 v₀ ≠ BadF6 6 v₁ ∧ BadF6 6 v₀ ≠ BadF6 6 v₂ ∧ BadF6 6 v₁ ≠ BadF6 6 v₂) := by
  have hne : ∀ {a b : ℕ}, (BadF6 6 a ∩ BadF6 6 b).card = 0 → (BadF6 6 a).card = 2 →
      BadF6 6 a ≠ BadF6 6 b := by
    intro a b hab hcard heq
    have hcardb : (BadF6 6 b).card = 2 := heq ▸ hcard
    rw [heq, Finset.inter_self] at hab
    omega
  have hcases := w6_disjoint_fail_cases hv₀ hv₁ hv₂ hv₃ hfail h01 h02 h03 h12 h13 h23
  rcases hcases with ⟨he, hc1, hc2, hc3⟩ | ⟨he, hc0, hc2, hc3⟩
    | ⟨he, hc0, hc1, hc3⟩ | ⟨he, hc0, hc1, hc2⟩
  · exact Or.inl ⟨he, badF6_six_orbit hc1, badF6_six_orbit hc2, badF6_six_orbit hc3,
      hne h12 hc1, hne h13 hc1, hne h23 hc2⟩
  · exact Or.inr (Or.inl ⟨he, badF6_six_orbit hc0, badF6_six_orbit hc2,
      badF6_six_orbit hc3, hne h02 hc0, hne h03 hc0, hne h23 hc2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨he, badF6_six_orbit hc0, badF6_six_orbit hc1,
      badF6_six_orbit hc3, hne h01 hc0, hne h03 hc0, hne h13 hc1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨he, badF6_six_orbit hc0, badF6_six_orbit hc1,
      badF6_six_orbit hc2, hne h01 hc0, hne h02 hc0, hne h12 hc1⟩))

/-- 鸽巢：三个两两不等的集合各为三条轨道之一，则必有一条是 `{1, 4}`。 -/
theorem orbit_three_attain {x y z : Finset ℕ}
    (hx : x = {0, 5} ∨ x = {1, 4} ∨ x = {2, 3})
    (hy : y = {0, 5} ∨ y = {1, 4} ∨ y = {2, 3})
    (hz : z = {0, 5} ∨ z = {1, 4} ∨ z = {2, 3})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x = {1, 4} ∨ y = {1, 4} ∨ z = {1, 4} := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | (exfalso; exact hxy rfl)
      | (exfalso; exact hxz rfl)
      | (exfalso; exact hyz rfl)

/-- **覆盖层（`{1,4}` 必被占用）**：`W = 6` 不交失败中必有一名杀手
的坏集恰为轨道 `{1, 4}`（刚性 + 鸽巢）。 -/
theorem w6_modal_orbit14 {v₀ v₁ v₂ v₃ : ℕ}
    (hv₀ : ¬ 6 ∣ v₀) (hv₁ : ¬ 6 ∣ v₁) (hv₂ : ¬ 6 ∣ v₂) (hv₃ : ¬ 6 ∣ v₃)
    (hfail : BadF6 6 v₀ ∪ BadF6 6 v₁ ∪ BadF6 6 v₂ ∪ BadF6 6 v₃ = Finset.range 6)
    (h01 : (BadF6 6 v₀ ∩ BadF6 6 v₁).card = 0)
    (h02 : (BadF6 6 v₀ ∩ BadF6 6 v₂).card = 0)
    (h03 : (BadF6 6 v₀ ∩ BadF6 6 v₃).card = 0)
    (h12 : (BadF6 6 v₁ ∩ BadF6 6 v₂).card = 0)
    (h13 : (BadF6 6 v₁ ∩ BadF6 6 v₃).card = 0)
    (h23 : (BadF6 6 v₂ ∩ BadF6 6 v₃).card = 0) :
    BadF6 6 v₀ = {1, 4} ∨ BadF6 6 v₁ = {1, 4}
    ∨ BadF6 6 v₂ = {1, 4} ∨ BadF6 6 v₃ = {1, 4} := by
  rcases w6_modal_rigid hv₀ hv₁ hv₂ hv₃ hfail h01 h02 h03 h12 h13 h23 with
    ⟨-, o1, o2, o3, n12, n13, n23⟩ | ⟨-, o0, o2, o3, n02, n03, n23⟩
    | ⟨-, o0, o1, o3, n01, n03, n13⟩ | ⟨-, o0, o1, o2, n01, n02, n12⟩
  · rcases orbit_three_attain o1 o2 o3 n12 n13 n23 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases orbit_three_attain o0 o2 o3 n02 n03 n23 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases orbit_three_attain o0 o1 o3 n01 n03 n13 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases orbit_three_attain o0 o1 o2 n01 n02 n12 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

/-- **覆盖层（类型 B 必存在）**：`W = 6` 不交失败中必有一名杀手是
`g = 2 ∧ v'` 偶型且其坏集恰为 `{1, 4}`——`{1,4}` 的占用者不能是
`g = 1`（`badF6_six_of_gcd_one`）、不能是 `g = 3` 或 `g = 2 ∧ v'` 奇
（二者坏集为空）、不能是 `g = 6`（`¬ 6 ∣ v`）。
探针 M41 普查：此杀手在 4,802 例中恒存在且唯一（覆盖 g 组成恒
`(1, 1, 2)`）；唯一性不在本陈述内。 -/
theorem w6_modal_has_typeB {v₀ v₁ v₂ v₃ : ℕ}
    (hv₀ : ¬ 6 ∣ v₀) (hv₁ : ¬ 6 ∣ v₁) (hv₂ : ¬ 6 ∣ v₂) (hv₃ : ¬ 6 ∣ v₃)
    (hfail : BadF6 6 v₀ ∪ BadF6 6 v₁ ∪ BadF6 6 v₂ ∪ BadF6 6 v₃ = Finset.range 6)
    (h01 : (BadF6 6 v₀ ∩ BadF6 6 v₁).card = 0)
    (h02 : (BadF6 6 v₀ ∩ BadF6 6 v₂).card = 0)
    (h03 : (BadF6 6 v₀ ∩ BadF6 6 v₃).card = 0)
    (h12 : (BadF6 6 v₁ ∩ BadF6 6 v₂).card = 0)
    (h13 : (BadF6 6 v₁ ∩ BadF6 6 v₃).card = 0)
    (h23 : (BadF6 6 v₂ ∩ BadF6 6 v₃).card = 0) :
    (v₀.gcd 6 = 2 ∧ Even (v₀ / v₀.gcd 6) ∧ BadF6 6 v₀ = {1, 4})
    ∨ (v₁.gcd 6 = 2 ∧ Even (v₁ / v₁.gcd 6) ∧ BadF6 6 v₁ = {1, 4})
    ∨ (v₂.gcd 6 = 2 ∧ Even (v₂ / v₂.gcd 6) ∧ BadF6 6 v₂ = {1, 4})
    ∨ (v₃.gcd 6 = 2 ∧ Even (v₃ / v₃.gcd 6) ∧ BadF6 6 v₃ = {1, 4}) := by
  have key : ∀ v : ℕ, ¬ 6 ∣ v → BadF6 6 v = {1, 4} →
      v.gcd 6 = 2 ∧ Even (v / v.gcd 6) := by
    intro v hv hbad
    have hcard : (BadF6 6 v).card = 2 := by rw [hbad]; decide
    rcases gcd_six_cases v with hg | hg | hg | hg
    · have h := badF6_six_of_gcd_one hg
      rw [hbad] at h
      rcases h with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · refine ⟨hg, ?_⟩
      rcases Nat.even_or_odd (v / v.gcd 6) with hev | hodd
      · exact hev
      · have he := e6Of_six_of_gcd_eq_two_odd hg hodd
        have hcard6 := six_mul_badF6_card (W := 6) (v := v) (by norm_num)
        rw [hg, he] at hcard6
        omega
    · have he := e6Of_six_of_gcd_eq_three hg
      have hcard6 := six_mul_badF6_card (W := 6) (v := v) (by norm_num)
      rw [hg, he] at hcard6
      omega
    · exfalso
      apply hv
      have h := Nat.gcd_dvd_left v 6
      rw [hg] at h
      exact h
  rcases w6_modal_orbit14 hv₀ hv₁ hv₂ hv₃ hfail h01 h02 h03 h12 h13 h23 with h | h | h | h
  · exact Or.inl ⟨(key _ hv₀ h).1, (key _ hv₀ h).2, h⟩
  · exact Or.inr (Or.inl ⟨(key _ hv₁ h).1, (key _ hv₁ h).2, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(key _ hv₂ h).1, (key _ hv₂ h).2, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨(key _ hv₃ h).1, (key _ hv₃ h).2, h⟩))

end LonelyRunner
