/-
# Lonely Runner — k=4 不交失败类的刚性（里程碑 8，K4-4a / K4-4c）

对应进展-08.md：把进展-07 §3.1 刚性链的第 3–5 步与 W=10 旁系刚性落进 Lean：

- **W=5 模态类**：锚最大性 ⟹ 每名杀手 `gcd(v, 5) = 1`；F14 表在 `W' = 5`
  读出 `(e5Of, |Bad|) ∈ {(0, 2), (−5, 1)}`（奇/偶）；`Σe5Of = −5` 迫使
  恰一杀手为偶；Z₅ 图样（`BadF5 5 v` 只依赖 `v mod 10`，`decide` 定值）
  迫使两奇杀手分属 `±1` 型与 `±3` 型（`rigid5`）。
- **W=10 类**：`gcd(v, 10) ∈ {1, 2, 5, 10}` 逐案读 F14 表得
  `(g, e5Of)` 贡献表（`killer10_table`）；锚最大性排除 `g = 10`、
  `Σge = −10` 的算术排除 `g = 5` 与多 `−5` 组合，剩唯一刚性型：
  恰一名 `(2, −5)` 杀手（约化 `v'` 偶）+ 两名 0 杀手
  （`g = 1` 或 `g = 2, v'` 奇）（`rigid10`，结论以残差类成员资格表述）。
- 残差成员桥：杀手事实 ⟹ 其 `mod 50` / `mod 100` 残差落入
  `K4Check` 的核查残差类，供组装层调用。
-/

import LonelyRunner.K4Check

namespace LonelyRunner

open Finset

/-! ## Z₅ 图样：`BadF5 5 v` 只依赖 `v mod 10` -/

theorem badF5_five_mod10 (v : ℕ) : BadF5 5 v = BadF5 5 (v % 10) := by
  ext m
  simp only [mem_badF5]
  have hmod : ((2 * m + 1) * v) % (2 * 5) = ((2 * m + 1) * (v % 10)) % (2 * 5) := by
    show ((2 * m + 1) * v) % 10 = ((2 * m + 1) * (v % 10)) % 10
    calc ((2 * m + 1) * v) % 10
        = (((2 * m + 1) % 10) * (v % 10)) % 10 := Nat.mul_mod _ _ _
      _ = (((2 * m + 1) % 10) * ((v % 10) % 10)) % 10 := by rw [Nat.mod_mod]
      _ = ((2 * m + 1) * (v % 10)) % 10 := (Nat.mul_mod _ _ _).symm
  rw [hmod]

theorem badF5_five_eq_of_mod10 {v r : ℕ} {S : Finset ℕ} (hr : v % 10 = r)
    (h : BadF5 5 r = S) : BadF5 5 v = S := by
  rw [badF5_five_mod10, hr]
  exact h

theorem badF5_five_one : BadF5 5 1 = {0, 4} := by decide
theorem badF5_five_nine : BadF5 5 9 = {0, 4} := by decide
theorem badF5_five_three : BadF5 5 3 = {1, 3} := by decide
theorem badF5_five_seven : BadF5 5 7 = {1, 3} := by decide
theorem badF5_five_two : BadF5 5 2 = {2} := by decide
theorem badF5_five_four : BadF5 5 4 = {2} := by decide
theorem badF5_five_six : BadF5 5 6 = {2} := by decide
theorem badF5_five_eight : BadF5 5 8 = {2} := by decide

/-- `±1` 型奇杀手的 Z₅ 图样为 `{0, 4}`。 -/
theorem badF5_five_pattern_b {v : ℕ} (h : v % 10 = 1 ∨ v % 10 = 9) :
    BadF5 5 v = {0, 4} := by
  rcases h with h | h
  · exact badF5_five_eq_of_mod10 h badF5_five_one
  · exact badF5_five_eq_of_mod10 h badF5_five_nine

/-- `±3` 型奇杀手的 Z₅ 图样为 `{1, 3}`。 -/
theorem badF5_five_pattern_c {v : ℕ} (h : v % 10 = 3 ∨ v % 10 = 7) :
    BadF5 5 v = {1, 3} := by
  rcases h with h | h
  · exact badF5_five_eq_of_mod10 h badF5_five_three
  · exact badF5_five_eq_of_mod10 h badF5_five_seven

/-! ## F14 表读出助手 -/

theorem e5Of_eq_neg_five_of_mod {W v : ℕ} (hW : 0 < W)
    (hmod : (W / v.gcd W) % 10 = 5) (hev : Even (v / v.gcd W)) :
    e5Of W v = -5 := by
  have ht := e5Of_even_table hW hev
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem e5Of_eq_zero_of_mod {W v : ℕ} (hW : 0 < W)
    (hmod : (W / v.gcd W) % 10 = 5) (hodd : Odd (v / v.gcd W)) :
    e5Of W v = 0 := by
  have ht := e5Of_odd_table hW hodd
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem e5Of_eq_zero_of_mod0 {W v : ℕ} (hW : 0 < W)
    (hmod : (W / v.gcd W) % 10 = 0) (hodd : Odd (v / v.gcd W)) :
    e5Of W v = 0 := by
  have ht := e5Of_odd_table hW hodd
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem e5Of_eq_neg_four_of_mod2 {W v : ℕ} (hW : 0 < W)
    (hmod : (W / v.gcd W) % 10 = 2) (hodd : Odd (v / v.gcd W)) :
    e5Of W v = -4 := by
  have ht := e5Of_odd_table hW hodd
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem e5Of_eq_neg_two_of_mod1 {W v : ℕ} (hW : 0 < W)
    (hmod : (W / v.gcd W) % 10 = 1) (hodd : Odd (v / v.gcd W)) :
    e5Of W v = -2 := by
  have ht := e5Of_odd_table hW hodd
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem e5Of_eq_three_of_mod1 {W v : ℕ} (hW : 0 < W)
    (hmod : (W / v.gcd W) % 10 = 1) (hev : Even (v / v.gcd W)) :
    e5Of W v = 3 := by
  have ht := e5Of_even_table hW hev
  rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-! ## W=5 刚性链第 3–4 步：单杀手型 -/

/-- **刚性链第 3–4 步（单杀手）**：锚 `W = 5`、锚最大性之下，每名杀手
`gcd(v, 5) = 1`，且按奇偶二分：奇 ⟹ `(e5Of, |Bad|) = (0, 2)`、
偶 ⟹ `(e5Of, |Bad|) = (−5, 1)`。 -/
theorem killer5_type {v : ℕ} (hv : 0 < v) (hne : v ≠ 5)
    (hmax : 5 ∣ v → v ≤ 5) :
    Nat.gcd v 5 = 1 ∧
      ((Odd v ∧ e5Of 5 v = 0 ∧ (BadF5 5 v).card = 2)
        ∨ (Even v ∧ e5Of 5 v = -5 ∧ (BadF5 5 v).card = 1)) := by
  have hg : Nat.gcd v 5 = 1 ∨ Nat.gcd v 5 = 5 :=
    (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (Nat.gcd_dvd_right v 5)
  rcases hg with hg | hg
  · refine ⟨hg, ?_⟩
    have hmod : (5 / v.gcd 5) % 10 = 5 := by rw [hg]
    have hv' : v / v.gcd 5 = v := by rw [hg]; exact Nat.div_one v
    have hcard : ∀ e : ℤ, e5Of 5 v = e → (5 * (BadF5 5 v).card : ℤ) = 10 + e := by
      intro e he
      have h := five_mul_badF5_card (W := 5) (v := v) (by norm_num)
      rw [hg, he] at h
      omega
    rcases Nat.even_or_odd v with hev | hodd
    · have he : e5Of 5 v = -5 :=
        e5Of_eq_neg_five_of_mod (by norm_num) hmod (by rwa [hv'])
      exact Or.inr ⟨hev, he, by have h5 := hcard (-5) he; omega⟩
    · have he : e5Of 5 v = 0 :=
        e5Of_eq_zero_of_mod (by norm_num) hmod (by rwa [hv'])
      exact Or.inl ⟨hodd, he, by have h5 := hcard 0 he; omega⟩
  · exfalso
    have h5v : 5 ∣ v := hg ▸ Nat.gcd_dvd_left v 5
    have hle := hmax h5v
    obtain ⟨k, hk⟩ := h5v
    omega

/-! ## W=5 刚性链第 5 步：奇杀手对的图样分裂 -/

/-- **图样分裂**：两名奇杀手（均不被 5 整除）若对径坏集不交，
则其 `mod 10` 残差分属 `±1` 型与 `±3` 型（同型 ⟹ 坏集相等、交集基数 2）。 -/
theorem odd_pair_split {x y : ℕ} (hx : Odd x) (hy : Odd y)
    (hx5 : ¬ 5 ∣ x) (hy5 : ¬ 5 ∣ y)
    (hxy : (BadF5 5 x ∩ BadF5 5 y).card = 0) :
    ((x % 10 = 1 ∨ x % 10 = 9) ∧ (y % 10 = 3 ∨ y % 10 = 7))
    ∨ ((x % 10 = 3 ∨ x % 10 = 7) ∧ (y % 10 = 1 ∨ y % 10 = 9)) := by
  have hx10 : x % 10 = 1 ∨ x % 10 = 3 ∨ x % 10 = 7 ∨ x % 10 = 9 := by
    have h1 : x % 2 = 1 := Nat.odd_iff.mp hx
    have h2 : x % 10 % 2 = x % 2 := Nat.mod_mod_of_dvd x (show 2 ∣ 10 by norm_num)
    have h3 : x % 10 ≠ 5 := by
      intro h5
      exact hx5 (by omega)
    have h4 : x % 10 < 10 := Nat.mod_lt _ (by norm_num)
    omega
  have hy10 : y % 10 = 1 ∨ y % 10 = 3 ∨ y % 10 = 7 ∨ y % 10 = 9 := by
    have h1 : y % 2 = 1 := Nat.odd_iff.mp hy
    have h2 : y % 10 % 2 = y % 2 := Nat.mod_mod_of_dvd y (show 2 ∣ 10 by norm_num)
    have h3 : y % 10 ≠ 5 := by
      intro h5
      exact hy5 (by omega)
    have h4 : y % 10 < 10 := Nat.mod_lt _ (by norm_num)
    omega
  by_cases hxB : x % 10 = 1 ∨ x % 10 = 9
  · refine Or.inl ⟨hxB, ?_⟩
    by_contra hyC
    have hyB : y % 10 = 1 ∨ y % 10 = 9 := by omega
    have hBx := badF5_five_pattern_b hxB
    have hBy := badF5_five_pattern_b hyB
    rw [hBx, hBy, Finset.inter_self] at hxy
    have h2 : ({0, 4} : Finset ℕ).card = 2 := by decide
    omega
  · have hxC : x % 10 = 3 ∨ x % 10 = 7 := by omega
    refine Or.inr ⟨hxC, ?_⟩
    by_contra hyB
    have hyC : y % 10 = 3 ∨ y % 10 = 7 := by omega
    have hBx := badF5_five_pattern_c hxC
    have hBy := badF5_five_pattern_c hyC
    rw [hBx, hBy, Finset.inter_self] at hxy
    have h2 : ({1, 3} : Finset ℕ).card = 2 := by decide
    omega

/-! ## W=5 刚性组装 -/

/-- **W=5 模态刚性（组装）**：不交失败在 `W = 5` 时，恰一名杀手为偶，
另两名奇杀手分属 `±1`/`±3` 型（三种位置 × 两型序，共六种构型，
以三条析取打包）。 -/
theorem rigid5 {v₀ v₁ v₂ : ℕ} (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ 5 ∧ v₁ ≠ 5 ∧ v₂ ≠ 5)
    (hmax : (5 ∣ v₀ → v₀ ≤ 5) ∧ (5 ∣ v₁ → v₁ ≤ 5) ∧ (5 ∣ v₂ → v₂ ≤ 5))
    (hS : (v₀.gcd 5 : ℤ) * e5Of 5 v₀ + (v₁.gcd 5 : ℤ) * e5Of 5 v₁
      + (v₂.gcd 5 : ℤ) * e5Of 5 v₂ = -5)
    (h01 : (BadF5 5 v₀ ∩ BadF5 5 v₁).card = 0)
    (h02 : (BadF5 5 v₀ ∩ BadF5 5 v₂).card = 0)
    (h12 : (BadF5 5 v₁ ∩ BadF5 5 v₂).card = 0) :
    (Even v₀ ∧ ((v₁ % 10 = 1 ∨ v₁ % 10 = 9) ∧ (v₂ % 10 = 3 ∨ v₂ % 10 = 7)
        ∨ (v₁ % 10 = 3 ∨ v₁ % 10 = 7) ∧ (v₂ % 10 = 1 ∨ v₂ % 10 = 9)))
    ∨ (Even v₁ ∧ ((v₀ % 10 = 1 ∨ v₀ % 10 = 9) ∧ (v₂ % 10 = 3 ∨ v₂ % 10 = 7)
        ∨ (v₀ % 10 = 3 ∨ v₀ % 10 = 7) ∧ (v₂ % 10 = 1 ∨ v₂ % 10 = 9)))
    ∨ (Even v₂ ∧ ((v₀ % 10 = 1 ∨ v₀ % 10 = 9) ∧ (v₁ % 10 = 3 ∨ v₁ % 10 = 7)
        ∨ (v₀ % 10 = 3 ∨ v₀ % 10 = 7) ∧ (v₁ % 10 = 1 ∨ v₁ % 10 = 9))) := by
  obtain ⟨hg0, ht0⟩ := killer5_type hv.1 hne.1 hmax.1
  obtain ⟨hg1, ht1⟩ := killer5_type hv.2.1 hne.2.1 hmax.2.1
  obtain ⟨hg2, ht2⟩ := killer5_type hv.2.2 hne.2.2 hmax.2.2
  have hn5₀ : ¬ 5 ∣ v₀ := fun h5 => hne.1 (by
    have h1 := hmax.1 h5
    have h2 := Nat.le_of_dvd hv.1 h5
    omega)
  have hn5₁ : ¬ 5 ∣ v₁ := fun h5 => hne.2.1 (by
    have h1 := hmax.2.1 h5
    have h2 := Nat.le_of_dvd hv.2.1 h5
    omega)
  have hn5₂ : ¬ 5 ∣ v₂ := fun h5 => hne.2.2 (by
    have h1 := hmax.2.2 h5
    have h2 := Nat.le_of_dvd hv.2.2 h5
    omega)
  have key0 : (Odd v₀ ∧ e5Of 5 v₀ = 0) ∨ (Even v₀ ∧ e5Of 5 v₀ = -5) :=
    ht0.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  have key1 : (Odd v₁ ∧ e5Of 5 v₁ = 0) ∨ (Even v₁ ∧ e5Of 5 v₁ = -5) :=
    ht1.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  have key2 : (Odd v₂ ∧ e5Of 5 v₂ = 0) ∨ (Even v₂ ∧ e5Of 5 v₂ = -5) :=
    ht2.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  rcases key0 with ⟨hp0, he0⟩ | ⟨hp0, he0⟩ <;>
    rcases key1 with ⟨hp1, he1⟩ | ⟨hp1, he1⟩ <;>
    rcases key2 with ⟨hp2, he2⟩ | ⟨hp2, he2⟩ <;>
    rw [hg0, hg1, hg2, he0, he1, he2] at hS <;> norm_num at hS
  · -- (Odd, Odd, Even)：偶杀手 v₂
    obtain ⟨hA, hB⟩ | ⟨hA, hB⟩ := odd_pair_split hp0 hp1 hn5₀ hn5₁ h01
    · exact Or.inr (Or.inr ⟨hp2, Or.inl ⟨hA, hB⟩⟩)
    · exact Or.inr (Or.inr ⟨hp2, Or.inr ⟨hA, hB⟩⟩)
  · -- (Odd, Even, Odd)：偶杀手 v₁
    obtain ⟨hA, hB⟩ | ⟨hA, hB⟩ := odd_pair_split hp0 hp2 hn5₀ hn5₂ h02
    · exact Or.inr (Or.inl ⟨hp1, Or.inl ⟨hA, hB⟩⟩)
    · exact Or.inr (Or.inl ⟨hp1, Or.inr ⟨hA, hB⟩⟩)
  · -- (Even, Odd, Odd)：偶杀手 v₀
    obtain ⟨hA, hB⟩ | ⟨hA, hB⟩ := odd_pair_split hp1 hp2 hn5₁ hn5₂ h12
    · exact Or.inl ⟨hp0, Or.inl ⟨hA, hB⟩⟩
    · exact Or.inl ⟨hp0, Or.inr ⟨hA, hB⟩⟩

/-! ## 残差成员桥（W=5） -/

theorem mem_resA5_of {v : ℕ} (he : Even v) (h5 : ¬ 5 ∣ v) : v % 50 ∈ resA5 := by
  simp only [resA5, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ (by norm_num), ?_, ?_⟩
  · obtain ⟨k, hk⟩ := he
    refine ⟨(v % 50) / 2, ?_⟩
    have h2 : (v % 50) % 2 = 0 := by
      rw [Nat.mod_mod_of_dvd v (show 2 ∣ 50 by norm_num)]
      omega
    omega
  · rwa [Nat.dvd_mod_iff (show 5 ∣ 50 by norm_num)]

theorem mem_resB5_of {v : ℕ} (h : v % 10 = 1 ∨ v % 10 = 9) : v % 50 ∈ resB5 := by
  simp only [resB5, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  have h2 : (v % 50) % 10 = v % 10 := Nat.mod_mod_of_dvd v (show 10 ∣ 50 by norm_num)
  omega

theorem mem_resC5_of {v : ℕ} (h : v % 10 = 3 ∨ v % 10 = 7) : v % 50 ∈ resC5 := by
  simp only [resC5, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  have h2 : (v % 50) % 10 = v % 10 := Nat.mod_mod_of_dvd v (show 10 ∣ 50 by norm_num)
  omega

/-! ## W=10 刚性（K4-4c）：贡献表与组装 -/

private theorem gcd_mod100_10 (v : ℕ) : Nat.gcd (v % 100) 10 = Nat.gcd v 10 := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd (v % 100) 10 ∣ v % 100 := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (v % 100) 10 ∣ 10 := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd (v % 100) 10 ∣ 100 := dvd_trans h2 (by norm_num)
      exact (Nat.dvd_mod_iff h3).mp h1
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd v 10 ∣ v := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd v 10 ∣ 10 := Nat.gcd_dvd_right _ _
      have h3 : Nat.gcd v 10 ∣ 100 := dvd_trans h2 (by norm_num)
      exact (Nat.dvd_mod_iff h3).mpr h1
    · exact Nat.gcd_dvd_right _ _

private theorem even_div2_iff {v : ℕ} (h2 : 2 ∣ v) : Even (v / 2) ↔ v % 4 = 0 := by
  have hv : v = 2 * (v / 2) := (Nat.mul_div_cancel' h2).symm
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    have h4 : (4 : ℕ) ∣ v := ⟨k, by rw [hv, hk]; ring⟩
    exact (Nat.dvd_iff_mod_eq_zero).mp h4
  · intro h
    have h4 : (4 : ℕ) ∣ v := (Nat.dvd_iff_mod_eq_zero).mpr h
    obtain ⟨k, hk⟩ := h4
    exact ⟨k, by rw [hk]; omega⟩

private theorem odd_div2_iff {v : ℕ} (h2 : 2 ∣ v) : Odd (v / 2) ↔ v % 4 = 2 := by
  have hv : v = 2 * (v / 2) := (Nat.mul_div_cancel' h2).symm
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    have h4 : v = 4 * k + 2 := by rw [hv, hk]; ring
    rw [h4]
    omega
  · intro h
    have h5 : v = 4 * (v / 4) + 2 := by
      have h6 := Nat.div_add_mod v 4
      omega
    exact ⟨v / 4, by omega⟩

theorem mem_resNeg10_of {v : ℕ} (hg : Nat.gcd v 10 = 2) (he : Even (v / 2)) :
    v % 100 ∈ resNeg10 := by
  have h2v : 2 ∣ v := by rw [← hg]; exact Nat.gcd_dvd_left v 10
  have h2r : 2 ∣ v % 100 := (Nat.dvd_mod_iff (show 2 ∣ 100 by norm_num)).mpr h2v
  simp only [resNeg10, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ (by norm_num), by rw [gcd_mod100_10]; exact hg, ?_⟩
  rw [even_div2_iff h2r, Nat.mod_mod_of_dvd v (show 4 ∣ 100 by norm_num)]
  exact (even_div2_iff h2v).mp he

theorem mem_resA10_of {v : ℕ} (hg : Nat.gcd v 10 = 1) : v % 100 ∈ resA10 := by
  simp only [resA10, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ (by norm_num), by rw [gcd_mod100_10]; exact hg⟩

theorem mem_resB10_of {v : ℕ} (hg : Nat.gcd v 10 = 2) (ho : Odd (v / 2)) :
    v % 100 ∈ resB10 := by
  have h2v : 2 ∣ v := by rw [← hg]; exact Nat.gcd_dvd_left v 10
  have h2r : 2 ∣ v % 100 := (Nat.dvd_mod_iff (show 2 ∣ 100 by norm_num)).mpr h2v
  simp only [resB10, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨Nat.mod_lt _ (by norm_num), by rw [gcd_mod100_10]; exact hg, ?_⟩
  rw [odd_div2_iff h2r, Nat.mod_mod_of_dvd v (show 4 ∣ 100 by norm_num)]
  exact (odd_div2_iff h2v).mp ho

theorem mem_resZero10_left {v : ℕ} (h : v % 100 ∈ resA10) : v % 100 ∈ resZero10 := by
  show v % 100 ∈ resA10 ++ resB10
  exact List.mem_append_left _ h

theorem mem_resZero10_right {v : ℕ} (h : v % 100 ∈ resB10) : v % 100 ∈ resZero10 := by
  show v % 100 ∈ resA10 ++ resB10
  exact List.mem_append_right _ h

theorem mem_resZero10_of_table {v : ℕ}
    (h : (Nat.gcd v 10 = 1 ∧ e5Of 10 v = 0)
      ∨ (Nat.gcd v 10 = 2 ∧ e5Of 10 v = 0 ∧ Odd (v / Nat.gcd v 10))) :
    v % 100 ∈ resZero10 := by
  rcases h with ⟨hg, -⟩ | ⟨hg, -, ho⟩
  · exact mem_resZero10_left (mem_resA10_of hg)
  · exact mem_resZero10_right (mem_resB10_of hg (by rwa [hg] at ho))

theorem mem_resNeg10_of_table {v : ℕ}
    (h : Nat.gcd v 10 = 2 ∧ e5Of 10 v = -5 ∧ Even (v / Nat.gcd v 10)) :
    v % 100 ∈ resNeg10 := by
  have he := h.2.2
  rw [h.1] at he
  exact mem_resNeg10_of h.1 he

/-- `gcd(v, 10)` 的取值只有四种。 -/
theorem gcd_10_cases {v : ℕ} :
    Nat.gcd v 10 = 1 ∨ Nat.gcd v 10 = 2 ∨ Nat.gcd v 10 = 5 ∨ Nat.gcd v 10 = 10 := by
  have key : ∀ g : ℕ, 0 < g → g ≤ 10 → g ∣ 10 →
      g = 1 ∨ g = 2 ∨ g = 5 ∨ g = 10 := by
    intro g hg0 hgle hgdvd
    interval_cases g
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · norm_num at hgdvd
    · norm_num at hgdvd
    · exact Or.inr (Or.inr (Or.inl rfl))
    · norm_num at hgdvd
    · norm_num at hgdvd
    · norm_num at hgdvd
    · norm_num at hgdvd
    · exact Or.inr (Or.inr (Or.inr rfl))
  exact key _ (Nat.gcd_pos_of_pos_right v (by norm_num))
    (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right v 10)) (Nat.gcd_dvd_right v 10)

/-- **W=10 单杀手贡献表**：`gcd(v, 10)` 四案逐一读 F14 表
（`W' = 10/g` 分别为 10、5、2、1）得 `(g, e5Of)` 的全部可能。 -/
theorem killer10_table {v : ℕ} :
    (Nat.gcd v 10 = 1 ∧ e5Of 10 v = 0)
    ∨ (Nat.gcd v 10 = 2 ∧ ((Odd (v / Nat.gcd v 10) ∧ e5Of 10 v = 0)
        ∨ (Even (v / Nat.gcd v 10) ∧ e5Of 10 v = -5)))
    ∨ (Nat.gcd v 10 = 5 ∧ e5Of 10 v = -4)
    ∨ (Nat.gcd v 10 = 10 ∧ ((Odd (v / Nat.gcd v 10) ∧ e5Of 10 v = -2)
        ∨ (Even (v / Nat.gcd v 10) ∧ e5Of 10 v = 3))) := by
  rcases gcd_10_cases (v := v) with hg | hg | hg | hg
  · -- g = 1：W' = 10，v' 与 10 互素 ⟹ v' 奇，表读 e = 0
    refine Or.inl ⟨hg, ?_⟩
    have hmod : (10 / v.gcd 10) % 10 = 0 := by rw [hg]
    have hcop : Nat.Coprime (v / v.gcd 10) (10 / v.gcd 10) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v (by norm_num))
    have hodd : Odd (v / v.gcd 10) := by
      rcases Nat.even_or_odd (v / v.gcd 10) with hev | hodd
      · exfalso
        obtain ⟨k, hk⟩ := hev
        have hdvd : 2 ∣ Nat.gcd (v / v.gcd 10) (10 / v.gcd 10) :=
          Nat.dvd_gcd ⟨k, by omega⟩ (by norm_num [hg])
        have h1 : Nat.gcd (v / v.gcd 10) (10 / v.gcd 10) = 1 := hcop
        rw [h1] at hdvd
        norm_num at hdvd
      · exact hodd
    exact e5Of_eq_zero_of_mod0 (by norm_num) hmod hodd
  · -- g = 2：W' = 5，v' 奇 ⟹ e = 0、v' 偶 ⟹ e = −5
    refine Or.inr (Or.inl ⟨hg, ?_⟩)
    have hmod : (10 / v.gcd 10) % 10 = 5 := by rw [hg]
    rcases Nat.even_or_odd (v / v.gcd 10) with hev | hodd
    · exact Or.inr ⟨hev, e5Of_eq_neg_five_of_mod (by norm_num) hmod hev⟩
    · exact Or.inl ⟨hodd, e5Of_eq_zero_of_mod (by norm_num) hmod hodd⟩
  · -- g = 5：W' = 2，v' 与 2 互素 ⟹ v' 奇，表读 e = −4
    refine Or.inr (Or.inr (Or.inl ⟨hg, ?_⟩))
    have hmod : (10 / v.gcd 10) % 10 = 2 := by rw [hg]
    have hcop : Nat.Coprime (v / v.gcd 10) (10 / v.gcd 10) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v (by norm_num))
    have hodd : Odd (v / v.gcd 10) := by
      rcases Nat.even_or_odd (v / v.gcd 10) with hev | hodd
      · exfalso
        obtain ⟨k, hk⟩ := hev
        have hdvd : 2 ∣ Nat.gcd (v / v.gcd 10) (10 / v.gcd 10) :=
          Nat.dvd_gcd ⟨k, by omega⟩ (by norm_num [hg])
        have h1 : Nat.gcd (v / v.gcd 10) (10 / v.gcd 10) = 1 := hcop
        rw [h1] at hdvd
        norm_num at hdvd
      · exact hodd
    exact e5Of_eq_neg_four_of_mod2 (by norm_num) hmod hodd
  · -- g = 10：W' = 1，v' 奇 ⟹ e = −2、v' 偶 ⟹ e = 3
    refine Or.inr (Or.inr (Or.inr ⟨hg, ?_⟩))
    have hmod : (10 / v.gcd 10) % 10 = 1 := by rw [hg]
    rcases Nat.even_or_odd (v / v.gcd 10) with hev | hodd
    · exact Or.inr ⟨hev, e5Of_eq_three_of_mod1 (by norm_num) hmod hev⟩
    · exact Or.inl ⟨hodd, e5Of_eq_neg_two_of_mod1 (by norm_num) hmod hodd⟩

/-- **W=10 刚性（组装）**：不交失败在 `W = 10` 时（经
`Σ gᵢe5Ofᵢ = −10`），恰一名杀手为 `(g, e5Of) = (2, −5)` 型
（残差入 `resNeg10`），另两名为 0 杀手（残差入 `resZero10`）。
`g = 10` 被锚最大性排除、`g = 5`（贡献 `−20`）与其余组合被求和算术排除。 -/
theorem rigid10 {v₀ v₁ v₂ : ℕ} (hv : 0 < v₀ ∧ 0 < v₁ ∧ 0 < v₂)
    (hne : v₀ ≠ 10 ∧ v₁ ≠ 10 ∧ v₂ ≠ 10)
    (hmax : (5 ∣ v₀ → v₀ ≤ 10) ∧ (5 ∣ v₁ → v₁ ≤ 10) ∧ (5 ∣ v₂ → v₂ ≤ 10))
    (hS : (v₀.gcd 10 : ℤ) * e5Of 10 v₀ + (v₁.gcd 10 : ℤ) * e5Of 10 v₁
      + (v₂.gcd 10 : ℤ) * e5Of 10 v₂ = -10) :
    (v₀ % 100 ∈ resNeg10 ∧ v₁ % 100 ∈ resZero10 ∧ v₂ % 100 ∈ resZero10)
    ∨ (v₀ % 100 ∈ resZero10 ∧ v₁ % 100 ∈ resNeg10 ∧ v₂ % 100 ∈ resZero10)
    ∨ (v₀ % 100 ∈ resZero10 ∧ v₁ % 100 ∈ resZero10 ∧ v₂ % 100 ∈ resNeg10) := by
  have hx0 : Nat.gcd v₀ 10 ≠ 10 := by
    intro hg
    have h5v : 5 ∣ v₀ :=
      dvd_trans (by norm_num : 5 ∣ 10) (hg ▸ Nat.gcd_dvd_left v₀ 10)
    have hge : 10 ≤ v₀ := Nat.le_of_dvd hv.1 (hg ▸ Nat.gcd_dvd_left v₀ 10)
    exact hne.1 (by have hle := hmax.1 h5v; omega)
  have hx1 : Nat.gcd v₁ 10 ≠ 10 := by
    intro hg
    have h5v : 5 ∣ v₁ :=
      dvd_trans (by norm_num : 5 ∣ 10) (hg ▸ Nat.gcd_dvd_left v₁ 10)
    have hge : 10 ≤ v₁ := Nat.le_of_dvd hv.2.1 (hg ▸ Nat.gcd_dvd_left v₁ 10)
    exact hne.2.1 (by have hle := hmax.2.1 h5v; omega)
  have hx2 : Nat.gcd v₂ 10 ≠ 10 := by
    intro hg
    have h5v : 5 ∣ v₂ :=
      dvd_trans (by norm_num : 5 ∣ 10) (hg ▸ Nat.gcd_dvd_left v₂ 10)
    have hge : 10 ≤ v₂ := Nat.le_of_dvd hv.2.2 (hg ▸ Nat.gcd_dvd_left v₂ 10)
    exact hne.2.2 (by have hle := hmax.2.2 h5v; omega)
  have norm0 : (Nat.gcd v₀ 10 = 1 ∧ e5Of 10 v₀ = 0)
      ∨ (Nat.gcd v₀ 10 = 2 ∧ e5Of 10 v₀ = 0 ∧ Odd (v₀ / Nat.gcd v₀ 10))
      ∨ (Nat.gcd v₀ 10 = 2 ∧ e5Of 10 v₀ = -5 ∧ Even (v₀ / Nat.gcd v₀ 10))
      ∨ (Nat.gcd v₀ 10 = 5 ∧ e5Of 10 v₀ = -4) := by
    rcases killer10_table (v := v₀) with h | h | h | h
    · exact Or.inl h
    · rcases h.2 with ⟨ho, he⟩ | ⟨hev, he⟩
      · exact Or.inr (Or.inl ⟨h.1, he, ho⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, he, hev⟩))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h.1 hx0
  have norm1 : (Nat.gcd v₁ 10 = 1 ∧ e5Of 10 v₁ = 0)
      ∨ (Nat.gcd v₁ 10 = 2 ∧ e5Of 10 v₁ = 0 ∧ Odd (v₁ / Nat.gcd v₁ 10))
      ∨ (Nat.gcd v₁ 10 = 2 ∧ e5Of 10 v₁ = -5 ∧ Even (v₁ / Nat.gcd v₁ 10))
      ∨ (Nat.gcd v₁ 10 = 5 ∧ e5Of 10 v₁ = -4) := by
    rcases killer10_table (v := v₁) with h | h | h | h
    · exact Or.inl h
    · rcases h.2 with ⟨ho, he⟩ | ⟨hev, he⟩
      · exact Or.inr (Or.inl ⟨h.1, he, ho⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, he, hev⟩))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h.1 hx1
  have norm2 : (Nat.gcd v₂ 10 = 1 ∧ e5Of 10 v₂ = 0)
      ∨ (Nat.gcd v₂ 10 = 2 ∧ e5Of 10 v₂ = 0 ∧ Odd (v₂ / Nat.gcd v₂ 10))
      ∨ (Nat.gcd v₂ 10 = 2 ∧ e5Of 10 v₂ = -5 ∧ Even (v₂ / Nat.gcd v₂ 10))
      ∨ (Nat.gcd v₂ 10 = 5 ∧ e5Of 10 v₂ = -4) := by
    rcases killer10_table (v := v₂) with h | h | h | h
    · exact Or.inl h
    · rcases h.2 with ⟨ho, he⟩ | ⟨hev, he⟩
      · exact Or.inr (Or.inl ⟨h.1, he, ho⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, he, hev⟩))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact absurd h.1 hx2
  rcases norm0 with ⟨hg0, he0⟩ | ⟨hg0, he0, ho0⟩ | ⟨hg0, he0, hev0⟩ | ⟨hg0, he0⟩ <;>
    rcases norm1 with ⟨hg1, he1⟩ | ⟨hg1, he1, ho1⟩ | ⟨hg1, he1, hev1⟩ | ⟨hg1, he1⟩ <;>
    rcases norm2 with ⟨hg2, he2⟩ | ⟨hg2, he2, ho2⟩ | ⟨hg2, he2, hev2⟩ | ⟨hg2, he2⟩ <;>
    rw [hg0, hg1, hg2, he0, he1, he2] at hS <;> norm_num at hS
  · exact Or.inr (Or.inr ⟨mem_resZero10_of_table (Or.inl ⟨hg0, he0⟩),
      mem_resZero10_of_table (Or.inl ⟨hg1, he1⟩), mem_resNeg10_of_table ⟨hg2, he2, hev2⟩⟩)
  · exact Or.inr (Or.inr ⟨mem_resZero10_of_table (Or.inl ⟨hg0, he0⟩),
      mem_resZero10_of_table (Or.inr ⟨hg1, he1, ho1⟩), mem_resNeg10_of_table ⟨hg2, he2, hev2⟩⟩)
  · exact Or.inr (Or.inl ⟨mem_resZero10_of_table (Or.inl ⟨hg0, he0⟩),
      mem_resNeg10_of_table ⟨hg1, he1, hev1⟩, mem_resZero10_of_table (Or.inl ⟨hg2, he2⟩)⟩)
  · exact Or.inr (Or.inl ⟨mem_resZero10_of_table (Or.inl ⟨hg0, he0⟩),
      mem_resNeg10_of_table ⟨hg1, he1, hev1⟩, mem_resZero10_of_table (Or.inr ⟨hg2, he2, ho2⟩)⟩)
  · exact Or.inr (Or.inr ⟨mem_resZero10_of_table (Or.inr ⟨hg0, he0, ho0⟩),
      mem_resZero10_of_table (Or.inl ⟨hg1, he1⟩), mem_resNeg10_of_table ⟨hg2, he2, hev2⟩⟩)
  · exact Or.inr (Or.inr ⟨mem_resZero10_of_table (Or.inr ⟨hg0, he0, ho0⟩),
      mem_resZero10_of_table (Or.inr ⟨hg1, he1, ho1⟩), mem_resNeg10_of_table ⟨hg2, he2, hev2⟩⟩)
  · exact Or.inr (Or.inl ⟨mem_resZero10_of_table (Or.inr ⟨hg0, he0, ho0⟩),
      mem_resNeg10_of_table ⟨hg1, he1, hev1⟩, mem_resZero10_of_table (Or.inl ⟨hg2, he2⟩)⟩)
  · exact Or.inr (Or.inl ⟨mem_resZero10_of_table (Or.inr ⟨hg0, he0, ho0⟩),
      mem_resNeg10_of_table ⟨hg1, he1, hev1⟩, mem_resZero10_of_table (Or.inr ⟨hg2, he2, ho2⟩)⟩)
  · exact Or.inl ⟨mem_resNeg10_of_table ⟨hg0, he0, hev0⟩,
      mem_resZero10_of_table (Or.inl ⟨hg1, he1⟩), mem_resZero10_of_table (Or.inl ⟨hg2, he2⟩)⟩
  · exact Or.inl ⟨mem_resNeg10_of_table ⟨hg0, he0, hev0⟩,
      mem_resZero10_of_table (Or.inl ⟨hg1, he1⟩), mem_resZero10_of_table (Or.inr ⟨hg2, he2, ho2⟩)⟩
  · exact Or.inl ⟨mem_resNeg10_of_table ⟨hg0, he0, hev0⟩,
      mem_resZero10_of_table (Or.inr ⟨hg1, he1, ho1⟩), mem_resZero10_of_table (Or.inl ⟨hg2, he2⟩)⟩
  · exact Or.inl ⟨mem_resNeg10_of_table ⟨hg0, he0, hev0⟩,
      mem_resZero10_of_table (Or.inr ⟨hg1, he1, ho1⟩), mem_resZero10_of_table (Or.inr ⟨hg2, he2, ho2⟩)⟩


end LonelyRunner
