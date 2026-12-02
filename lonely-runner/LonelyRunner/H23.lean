/-
# Lonely Runner — k=3 主拼合（里程碑 3b：进展-03 §1 的 F10/F11 与主定理）

- F10 `lonely_of_tight`：紧角构型经刚性引理 + `F+` 计数闭合；
- F11 `core_lonely`：对径族计数论证——失败时亏量 `D2val` 被 4 整除，
  故在显式缺口构型 K1（`D=0` 非紧角）/ K2（`D≥4`）之外必紧角或直接成功；
- 主定理 `h2_3_outside_gaps`：`H2k 3` 的陈述在 K1/K2 显式边界之外成立。
  纸面缺口 K1/K2 以命名谓词 `K1Config`/`K2Config` 出现在假设中，
  不以 sorry 或含糊陈述掩盖（验收边界，进展-03 §3）。
-/

import LonelyRunner.Quarter
import LonelyRunner.Split

namespace LonelyRunner

open Finset

/-- 模提升：`x % (4W)` 由 `x % (2W)` 决定到至多差一个 `2W`。 -/
theorem mod_four_two (x W : ℕ) (hW : 0 < W) :
    x % (4 * W) = x % (2 * W) ∨ x % (4 * W) = x % (2 * W) + 2 * W := by
  have h1 : (2 * W) * (x / (2 * W)) + x % (2 * W) = x := Nat.div_add_mod x (2 * W)
  have h2 : (4 * W) * (x / (4 * W)) + x % (4 * W) = x := Nat.div_add_mod x (4 * W)
  have h3 : x / (2 * W) = 2 * (x / (4 * W)) + (x / (2 * W)) % 2 := by
    have h4 : (x / (2 * W)) / 2 = x / (4 * W) := by
      rw [Nat.div_div_eq_div_mul]
      congr 1
      ring
    calc x / (2 * W) = 2 * ((x / (2 * W)) / 2) + (x / (2 * W)) % 2 :=
          (Nat.div_add_mod (x / (2 * W)) 2).symm
      _ = 2 * (x / (4 * W)) + (x / (2 * W)) % 2 := by rw [h4]
  have h5 : (2 * W) * ((x / (2 * W)) % 2) + x % (2 * W) = x % (4 * W) := by
    have e1 : (2 * W) * (x / (2 * W))
        = (4 * W) * (x / (4 * W)) + (2 * W) * ((x / (2 * W)) % 2) := by
      have h3' : (2 * W) * (x / (2 * W))
          = (2 * W) * (2 * (x / (4 * W)) + (x / (2 * W)) % 2) := by
        conv_lhs => rw [h3]
      rw [h3', Nat.mul_add, ← Nat.mul_assoc]
      congr 1 <;> ring
    omega
  have h6 : (x / (2 * W)) % 2 = 0 ∨ (x / (2 * W)) % 2 = 1 := by
    have hlt := Nat.mod_lt (x / (2 * W)) (by norm_num : 0 < 2)
    omega
  rcases h6 with h7 | h7
  · left
    rw [h7, mul_zero, zero_add] at h5
    exact h5.symm
  · right
    rw [h7, mul_one] at h5
    omega

/-- 唯一性：两个 `< n` 的残差与同一 `c < n` 相加后模 `n` 相等，则两残差相等。 -/
theorem eq_of_add_mod_eq {n a b c : ℕ} (hn : 0 < n) (ha : a < n) (hb : b < n) (hc : c < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  have h1 := Nat.div_add_mod (a + c) n
  have h2 := Nat.div_add_mod (b + c) n
  have hq1 : (a + c) / n = 0 ∨ (a + c) / n = 1 := by
    have hlt : (a + c) / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hnn : 0 ≤ (a + c) / n := Nat.zero_le _
    omega
  have hq2 : (b + c) / n = 0 ∨ (b + c) / n = 1 := by
    have hlt : (b + c) / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hnn : 0 ≤ (b + c) / n := Nat.zero_le _
    omega
  have hP1 : n * ((a + c) / n) = 0 ∨ n * ((a + c) / n) = n := by
    rcases hq1 with h' | h' <;> rw [h'] <;> simp
  have hP2 : n * ((b + c) / n) = 0 ∨ n * ((b + c) / n) = n := by
    rcases hq2 with h' | h' <;> rw [h'] <;> simp
  omega

/-- 奇数倍锚：`v` 奇时 `(v·W) % (2W) = W`。 -/
theorem mulW_mod {v W : ℕ} (hv : Odd v) (hW : 0 < W) : (v * W) % (2 * W) = W := by
  obtain ⟨t, ht⟩ := hv
  have e : v * W = W + (2 * W) * t := by rw [ht]; ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- 模 4 类相同且类奇，则本身奇。 -/
theorem odd_of_mod4_eq {v r : ℕ} (hv : Odd v) (h : r % 4 = v % 4) : Odd r := by
  have h2 : r % 2 = 1 := by
    calc r % 2 = (r % 4) % 2 := (Nat.mod_mod_of_dvd r ⟨2, rfl⟩).symm
      _ = (v % 4) % 2 := by rw [h]
      _ = v % 2 := Nat.mod_mod_of_dvd v ⟨2, rfl⟩
      _ = 1 := Nat.odd_iff.mp hv
  exact Nat.odd_iff.mpr h2

/-- 刚性引理的 `W = 4` 小情形（F7 要求 `W ≥ 8`）：`c ∈ {1, 7}` 被 `r = 1`
处的交换条件排除，余下 `c = 3 ∨ c = 5`。 -/
theorem zone_swap_rigidity_four {W c : ℕ} (hW : W = 4) (hc : c < 2 * W) (hcodd : Odd c)
    (hswap : ∀ r : ℕ, r < 2 * W → Odd r →
      (badCond (2 * W) ((r * c) % (2 * W)) ↔ ¬ badCond (2 * W) r)) :
    c = W - 1 ∨ c = W + 1 := by
  subst hW
  have hc8 : c < 8 := by omega
  have hb1 : badCond (2 * 4) 1 := by decide
  interval_cases c
  · obtain ⟨t, ht⟩ := hcodd; omega
  · have h1 := hswap 1 (by norm_num) ⟨0, rfl⟩
    exact absurd hb1 (h1.mp hb1)
  · obtain ⟨t, ht⟩ := hcodd; omega
  · exact Or.inl rfl
  · obtain ⟨t, ht⟩ := hcodd; omega
  · exact Or.inr rfl
  · obtain ⟨t, ht⟩ := hcodd; omega
  · have h1 := hswap 1 (by norm_num) ⟨0, rfl⟩
    have hb7 : badCond (2 * 4) ((1 * 7) % (2 * 4)) := by decide
    exact absurd hb1 (h1.mp hb7)

/-- 输送关系（差型、提升 `W`）：`v₁ ≡ v₀ + W (mod 4W)` 时
`ρ₁ = (ρ₀ + W) % (4W)`。 -/
theorem quarter_hrel_diff {W v₀ v₁ : ℕ} (hW : 0 < W)
    (hlift : v₁ % (4 * W) = (v₀ + W) % (4 * W)) (j : ℕ) :
    ((4 * j + 1) * v₁) % (4 * W) = (((4 * j + 1) * v₀) % (4 * W) + W) % (4 * W) := by
  have hWj : ((4 * j + 1) * W) % (4 * W) = W := by
    have e : (4 * j + 1) * W = W + (4 * W) * j := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hMeq : (4 * j + 1) * v₀ + (4 * j + 1) * W
      ≡ ((4 * j + 1) * v₀) % (4 * W) + W [MOD 4 * W] :=
    (Nat.mod_modEq _ _).symm.add
      (show (4 * j + 1) * W ≡ W [MOD 4 * W] from
        (show ((4 * j + 1) * W) % (4 * W) = W % (4 * W) by
          rw [hWj, Nat.mod_eq_of_lt (by omega : W < 4 * W)]))
  calc ((4 * j + 1) * v₁) % (4 * W) = ((4 * j + 1) * (v₁ % (4 * W))) % (4 * W) :=
        (mul_mod_mod).symm
    _ = ((4 * j + 1) * ((v₀ + W) % (4 * W))) % (4 * W) := by rw [hlift]
    _ = ((4 * j + 1) * (v₀ + W)) % (4 * W) := mul_mod_mod
    _ = ((4 * j + 1) * v₀ + (4 * j + 1) * W) % (4 * W) := by rw [mul_add]
    _ = (((4 * j + 1) * v₀) % (4 * W) + W) % (4 * W) := hMeq

/-- 输送关系（差型、提升 `3W`）：`v₁ ≡ v₀ + 3W (mod 4W)` 时
`ρ₁ = (ρ₀ + 3W) % (4W)`。 -/
theorem quarter_hrel_diff3 {W v₀ v₁ : ℕ} (hW : 0 < W)
    (hlift : v₁ % (4 * W) = (v₀ + 3 * W) % (4 * W)) (j : ℕ) :
    ((4 * j + 1) * v₁) % (4 * W) = (((4 * j + 1) * v₀) % (4 * W) + 3 * W) % (4 * W) := by
  have hWj : ((4 * j + 1) * (3 * W)) % (4 * W) = 3 * W := by
    have e : (4 * j + 1) * (3 * W) = 3 * W + (4 * W) * (3 * j) := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hMeq : (4 * j + 1) * v₀ + (4 * j + 1) * (3 * W)
      ≡ ((4 * j + 1) * v₀) % (4 * W) + 3 * W [MOD 4 * W] :=
    (Nat.mod_modEq _ _).symm.add
      (show (4 * j + 1) * (3 * W) ≡ 3 * W [MOD 4 * W] from
        (show ((4 * j + 1) * (3 * W)) % (4 * W) = (3 * W) % (4 * W) by
          rw [hWj, Nat.mod_eq_of_lt (by omega : 3 * W < 4 * W)]))
  calc ((4 * j + 1) * v₁) % (4 * W) = ((4 * j + 1) * (v₁ % (4 * W))) % (4 * W) :=
        (mul_mod_mod).symm
    _ = ((4 * j + 1) * ((v₀ + 3 * W) % (4 * W))) % (4 * W) := by rw [hlift]
    _ = ((4 * j + 1) * (v₀ + 3 * W)) % (4 * W) := mul_mod_mod
    _ = ((4 * j + 1) * v₀ + (4 * j + 1) * (3 * W)) % (4 * W) := by rw [mul_add]
    _ = (((4 * j + 1) * v₀) % (4 * W) + 3 * W) % (4 * W) := hMeq

/-- 输送关系（和型、提升 `W`）：`(v₀ + v₁) % (4W) = W` 时
`ρ₁ = (5W − ρ₀) % (4W)`。经「`ρ₁ + ρ₀ ≡ W` 的唯一性」读出。 -/
theorem quarter_hrel_sum {W v₀ v₁ : ℕ} (hW : 0 < W)
    (hS : (v₀ + v₁) % (4 * W) = W) (j : ℕ) :
    ((4 * j + 1) * v₁) % (4 * W)
      = (5 * W - ((4 * j + 1) * v₀) % (4 * W)) % (4 * W) := by
  set ρ₀ := ((4 * j + 1) * v₀) % (4 * W) with hρ₀
  set ρ₁ := ((4 * j + 1) * v₁) % (4 * W) with hρ₁
  have hρ₀lt : ρ₀ < 4 * W := Nat.mod_lt _ (by omega)
  have hρ₁lt : ρ₁ < 4 * W := Nat.mod_lt _ (by omega)
  have hFlt : (5 * W - ρ₀) % (4 * W) < 4 * W := Nat.mod_lt _ (by omega)
  have hWj : ((4 * j + 1) * W) % (4 * W) = W := by
    have e : (4 * j + 1) * W = W + (4 * W) * j := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hsum1 : (ρ₁ + ρ₀) % (4 * W) = W := by
    have e1 : (ρ₁ + ρ₀) % (4 * W) = ((4 * j + 1) * (v₀ + v₁)) % (4 * W) := by
      rw [hρ₁, hρ₀, ← Nat.add_mod, ← mul_add, add_comm v₁ v₀]
    have e2 : ((4 * j + 1) * (v₀ + v₁)) % (4 * W) = ((4 * j + 1) * W) % (4 * W) := by
      rw [← mul_mod_mod, hS]
    rw [e1, e2]
    exact hWj
  have hsum2 : ((5 * W - ρ₀) % (4 * W) + ρ₀) % (4 * W) = W := by
    have e1 : ((5 * W - ρ₀) % (4 * W) + ρ₀) % (4 * W) = ((5 * W - ρ₀) + ρ₀) % (4 * W) := by
      calc ((5 * W - ρ₀) % (4 * W) + ρ₀) % (4 * W)
          = (((5 * W - ρ₀) % (4 * W) + ρ₀ % (4 * W))) % (4 * W) := by
            rw [Nat.mod_eq_of_lt hρ₀lt]
        _ = ((5 * W - ρ₀) + ρ₀) % (4 * W) := (Nat.add_mod _ _ _).symm
    rw [e1, Nat.sub_add_cancel (by omega : ρ₀ ≤ 5 * W)]
    have e3 : 5 * W = W + (4 * W) * 1 := by ring
    rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact eq_of_add_mod_eq (by omega : 0 < 4 * W) hρ₁lt hFlt hρ₀lt (hsum1.trans hsum2.symm)

/-- 输送关系（和型、提升 `3W`）：`(v₀ + v₁) % (4W) = 3W` 时
`ρ₁ = (7W − ρ₀) % (4W)`。 -/
theorem quarter_hrel_sum3 {W v₀ v₁ : ℕ} (hW : 0 < W)
    (hS : (v₀ + v₁) % (4 * W) = 3 * W) (j : ℕ) :
    ((4 * j + 1) * v₁) % (4 * W)
      = (7 * W - ((4 * j + 1) * v₀) % (4 * W)) % (4 * W) := by
  set ρ₀ := ((4 * j + 1) * v₀) % (4 * W) with hρ₀
  set ρ₁ := ((4 * j + 1) * v₁) % (4 * W) with hρ₁
  have hρ₀lt : ρ₀ < 4 * W := Nat.mod_lt _ (by omega)
  have hρ₁lt : ρ₁ < 4 * W := Nat.mod_lt _ (by omega)
  have hFlt : (7 * W - ρ₀) % (4 * W) < 4 * W := Nat.mod_lt _ (by omega)
  have hWj : ((4 * j + 1) * (3 * W)) % (4 * W) = 3 * W := by
    have e : (4 * j + 1) * (3 * W) = 3 * W + (4 * W) * (3 * j) := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hsum1 : (ρ₁ + ρ₀) % (4 * W) = 3 * W := by
    have e1 : (ρ₁ + ρ₀) % (4 * W) = ((4 * j + 1) * (v₀ + v₁)) % (4 * W) := by
      rw [hρ₁, hρ₀, ← Nat.add_mod, ← mul_add, add_comm v₁ v₀]
    have e2 : ((4 * j + 1) * (v₀ + v₁)) % (4 * W) = ((4 * j + 1) * (3 * W)) % (4 * W) := by
      rw [← mul_mod_mod, hS]
    rw [e1, e2]
    exact hWj
  have hsum2 : ((7 * W - ρ₀) % (4 * W) + ρ₀) % (4 * W) = 3 * W := by
    have e1 : ((7 * W - ρ₀) % (4 * W) + ρ₀) % (4 * W) = ((7 * W - ρ₀) + ρ₀) % (4 * W) := by
      calc ((7 * W - ρ₀) % (4 * W) + ρ₀) % (4 * W)
          = (((7 * W - ρ₀) % (4 * W) + ρ₀ % (4 * W))) % (4 * W) := by
            rw [Nat.mod_eq_of_lt hρ₀lt]
        _ = ((7 * W - ρ₀) + ρ₀) % (4 * W) := (Nat.add_mod _ _ _).symm
    rw [e1, Nat.sub_add_cancel (by omega : ρ₀ ≤ 7 * W)]
    have e3 : 7 * W = 3 * W + (4 * W) * 1 := by ring
    rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact eq_of_add_mod_eq (by omega : 0 < 4 * W) hρ₁lt hFlt hρ₀lt (hsum1.trans hsum2.symm)

/-- **F10**：紧角构型闭合。刚性引理给出乘子 `c = W ± 1`，由此读出两杀手在
`F+` 输送下的四种残差关系之一；F8/F9 给出 `F+` 上坏集并的基数 `3W/4 < W`，
余下的 `j` 即孤独时刻 `(4j+1)/(4W)`（锚距离恰 `1/4`）。 -/
theorem lonely_of_tight {W v₀ v₁ : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (hv₀ : Odd v₀) (hv₁ : Odd v₁)
    (hg₀ : Nat.Coprime v₀ W) (hg₁ : Nat.Coprime v₁ W)
    (hcard₀ : (BadF W v₀).card = W / 2) (hcard₁ : (BadF W v₁).card = W / 2)
    (hdisj : BadF W v₀ ∩ BadF W v₁ = ∅) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) := by
  obtain ⟨c, hc2W, hcodd, hswap, hrelc⟩ :=
    zone_swap_of_tight hW hW4 hv₀ hv₁ hg₀ hg₁ hcard₀ hcard₁ hdisj
  have hcrig : c = W - 1 ∨ c = W + 1 := by
    by_cases hW8 : 8 ≤ W
    · exact zone_swap_rigidity hW8 hW4 hc2W hcodd hswap
    · have hW' : W = 4 := by omega
      exact zone_swap_rigidity_four hW' hc2W hcodd hswap
  have hcop₀4 : Nat.Coprime v₀ (4 * W) :=
    ((coprime_two_of_odd hv₀).mul_right (coprime_two_of_odd hv₀)).mul_right hg₀
  have hcop₁4 : Nat.Coprime v₁ (4 * W) :=
    ((coprime_two_of_odd hv₁).mul_right (coprime_two_of_odd hv₁)).mul_right hg₁
  have hq0 : (BadQ W v₀).card = W / 2 := quarter_bad_card hW hW4 hv₀ hcop₀4
  have hq1 : (BadQ W v₁).card = W / 2 := quarter_bad_card hW hW4 hv₁ hcop₁4
  have hv₀4 : v₀ % 4 ≠ 0 := by
    have h2 : v₀ % 2 = 1 := Nat.odd_iff.mp hv₀
    have h4 : v₀ % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have h24 : v₀ % 2 = (v₀ % 4) % 2 := (Nat.mod_mod_of_dvd v₀ ⟨2, rfl⟩).symm
    omega
  have hover : (BadQ W v₀ ∩ BadQ W v₁).card = W / 4 := by
    rcases hcrig with hcW | hcW
    · -- 和型：c = W - 1，即 v₀ + v₁ ≡ W (mod 2W)
      have hsum2 : (v₀ + v₁) % (2 * W) = W := by
        have h1 : ((v₀ * c : ℕ) : ZMod (2 * W)) = ((v₁ : ℕ) : ZMod (2 * W)) := by
          rw [ZMod.natCast_eq_natCast_iff]
          exact hrelc
        have h2 : ((v₀ * c : ℕ) : ZMod (2 * W))
            = (v₀ : ZMod (2 * W)) * ((c : ℕ) : ZMod (2 * W)) := by
          rw [Nat.cast_mul]
        have h3 : ((c : ℕ) : ZMod (2 * W)) = ((W : ℕ) : ZMod (2 * W)) - 1 := by
          rw [hcW, Nat.cast_sub (by omega : 1 ≤ W), Nat.cast_one]
        have h4 : (v₀ : ZMod (2 * W)) * ((W : ℕ) : ZMod (2 * W))
            = ((W : ℕ) : ZMod (2 * W)) := by
          have hm := mulW_mod hv₀ hW
          have hcast : ((v₀ * W : ℕ) : ZMod (2 * W)) = ((W : ℕ) : ZMod (2 * W)) := by
            rw [ZMod.natCast_eq_natCast_iff]
            exact hm.trans (Nat.mod_eq_of_lt (by omega : W < 2 * W)).symm
          calc (v₀ : ZMod (2 * W)) * ((W : ℕ) : ZMod (2 * W))
              = ((v₀ * W : ℕ) : ZMod (2 * W)) := by rw [Nat.cast_mul]
            _ = ((W : ℕ) : ZMod (2 * W)) := hcast
        have h5 : ((v₀ + v₁ : ℕ) : ZMod (2 * W))
            = ((v₀ * c : ℕ) : ZMod (2 * W)) + (v₀ : ZMod (2 * W)) := by
          rw [h1, Nat.cast_add, add_comm]
        have hZ : ((v₀ + v₁ : ℕ) : ZMod (2 * W)) = ((W : ℕ) : ZMod (2 * W)) := by
          rw [h5, h2, h3]
          have hrw : (v₀ : ZMod (2 * W)) * (((W : ℕ) : ZMod (2 * W)) - 1)
              + (v₀ : ZMod (2 * W))
              = (v₀ : ZMod (2 * W)) * ((W : ℕ) : ZMod (2 * W)) := by ring
          rw [hrw]
          exact h4
        have h6 : (v₀ + v₁) % (2 * W) = W % (2 * W) :=
          (ZMod.natCast_eq_natCast_iff (v₀ + v₁) W (2 * W)).mp hZ
        rwa [Nat.mod_eq_of_lt (by omega : W < 2 * W)] at h6
      have hS : (v₀ + v₁) % (4 * W) = W ∨ (v₀ + v₁) % (4 * W) = 3 * W := by
        have h42 := mod_four_two (v₀ + v₁) W hW
        rcases h42 with h | h
        · left
          rwa [hsum2] at h
        · right
          rw [hsum2] at h
          omega
      rcases hS with hS | hS
      · refine quarter_overlap_card_of_rel hW hW4 hv₀ hcop₀4
          (fun r => (5 * W - r) % (4 * W)) (fun r => r < W) ?_ ?_ ?_
        · intro j _
          exact quarter_hrel_sum hW hS j
        · intro r hrlt hr4
          exact both_bad_subW hW r hrlt (odd_of_mod4_eq hv₀ hr4)
        · exact card_class_low hW4 (v₀ % 4) (Nat.mod_lt _ (by norm_num))
      · refine quarter_overlap_card_of_rel hW hW4 hv₀ hcop₀4
          (fun r => (7 * W - r) % (4 * W)) (fun r => 3 * W < r) ?_ ?_ ?_
        · intro j _
          exact quarter_hrel_sum3 hW hS j
        · intro r hrlt _
          exact both_bad_sub3W hW r hrlt
        · exact card_class_high hW4 (v₀ % 4) (Nat.mod_lt _ (by norm_num)) hv₀4
    · -- 差型：c = W + 1，即 v₁ ≡ v₀ + W (mod 2W)
      have hdiff2 : v₁ % (2 * W) = (v₀ + W) % (2 * W) := by
        have e1 : (v₀ * c) % (2 * W) = (v₀ + W) % (2 * W) := by
          rw [hcW]
          have hMeq : v₀ * (W + 1) ≡ v₀ + W [MOD 2 * W] := by
            have e : v₀ * (W + 1) = v₀ + v₀ * W := by ring
            rw [e]
            refine Nat.ModEq.add_left _ (show v₀ * W ≡ W [MOD 2 * W] from ?_)
            exact (show (v₀ * W) % (2 * W) = W % (2 * W) by
              rw [mulW_mod hv₀ hW, Nat.mod_eq_of_lt (by omega : W < 2 * W)])
          exact hMeq
        rw [e1] at hrelc
        exact hrelc.symm
      have hlift : v₁ % (4 * W) = (v₀ + W) % (4 * W)
          ∨ v₁ % (4 * W) = (v₀ + 3 * W) % (4 * W) := by
        have h42a := mod_four_two v₁ W hW
        have h42b := mod_four_two (v₀ + W) W hW
        have h42c := mod_four_two (v₀ + 3 * W) W hW
        have h3W2 : (v₀ + 3 * W) % (2 * W) = (v₀ + W) % (2 * W) := by
          have e : v₀ + 3 * W = (v₀ + W) + (2 * W) * 1 := by ring
          rw [e, Nat.add_mul_mod_self_left]
        have hne : (v₀ + W) % (4 * W) ≠ (v₀ + 3 * W) % (4 * W) := by
          intro hEq
          have e1 := Nat.div_add_mod (v₀ + W) (4 * W)
          have e2 := Nat.div_add_mod (v₀ + 3 * W) (4 * W)
          have hq : (v₀ + 3 * W) / (4 * W) = (v₀ + W) / (4 * W)
              ∨ (v₀ + W) / (4 * W) + 1 ≤ (v₀ + 3 * W) / (4 * W)
              ∨ (v₀ + 3 * W) / (4 * W) + 1 ≤ (v₀ + W) / (4 * W) := by omega
          rcases hq with hqq | hqq | hqq
          · have hP : (4 * W) * ((v₀ + 3 * W) / (4 * W))
                = (4 * W) * ((v₀ + W) / (4 * W)) := by rw [hqq]
            omega
          · have hP : (4 * W) * ((v₀ + W) / (4 * W)) + 4 * W
                ≤ (4 * W) * ((v₀ + 3 * W) / (4 * W)) := by
              have hle := Nat.mul_le_mul_left (4 * W) hqq
              rwa [Nat.mul_succ] at hle
            omega
          · have hP : (4 * W) * ((v₀ + 3 * W) / (4 * W)) + 4 * W
                ≤ (4 * W) * ((v₀ + W) / (4 * W)) := by
              have hle := Nat.mul_le_mul_left (4 * W) hqq
              rwa [Nat.mul_succ] at hle
            omega
        rcases h42a with ha | ha
        all_goals rcases h42b with hb | hb
        all_goals rcases h42c with hc' | hc'
        all_goals omega
      rcases hlift with hlift | hlift
      · refine quarter_overlap_card_of_rel hW hW4 hv₀ hcop₀4
          (fun r => (r + W) % (4 * W)) (fun r => 3 * W < r) ?_ ?_ ?_
        · intro j _
          exact quarter_hrel_diff hW hlift j
        · intro r hrlt _
          exact both_bad_addW hW r hrlt
        · exact card_class_high hW4 (v₀ % 4) (Nat.mod_lt _ (by norm_num)) hv₀4
      · refine quarter_overlap_card_of_rel hW hW4 hv₀ hcop₀4
          (fun r => (r + 3 * W) % (4 * W)) (fun r => r < W) ?_ ?_ ?_
        · intro j _
          exact quarter_hrel_diff3 hW hlift j
        · intro r hrlt hr4
          exact both_bad_add3W hW r hrlt (odd_of_mod4_eq hv₀ hr4)
        · exact card_class_low hW4 (v₀ % 4) (Nat.mod_lt _ (by norm_num))
  obtain ⟨j, hjW, hj⟩ : ∃ j ∈ Finset.range W, j ∉ BadQ W v₀ ∪ BadQ W v₁ := by
    by_contra hcon
    have hall : ∀ j ∈ Finset.range W, j ∈ BadQ W v₀ ∪ BadQ W v₁ := by
      intro j hj
      by_contra hjnot
      exact hcon ⟨j, hj, hjnot⟩
    have hle : (Finset.range W).card ≤ (BadQ W v₀ ∪ BadQ W v₁).card :=
      Finset.card_le_card hall
    rw [Finset.card_range] at hle
    have hsum := Finset.card_union_add_card_inter (BadQ W v₀) (BadQ W v₁)
    rw [hq0, hq1, hover] at hsum
    omega
  rw [Finset.mem_range] at hjW
  have hj0 : j ∉ BadQ W v₀ := fun h => hj (Finset.mem_union_left _ h)
  have hj1 : j ∉ BadQ W v₁ := fun h => hj (Finset.mem_union_right _ h)
  have hcast : ((2 * (2 * W) : ℕ) : ℝ) = ((4 * W : ℕ) : ℝ) := by
    have hmod : (2 : ℕ) * (2 * W) = 4 * W := by ring
    rw [hmod]
  have hkill : ∀ v : ℕ, j ∉ BadQ W v →
      dist (((((4 * j + 1 : ℕ) : ℝ) / ((4 * W : ℕ) : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0
        ≥ 1 / ((4 : ℕ) : ℝ) := by
    intro v hjv
    rw [mem_badQ] at hjv
    have hnb : ¬ min (((4 * j + 1) * v) % (4 * W)) (4 * W - ((4 * j + 1) * v) % (4 * W)) < W :=
      fun h => hjv ⟨hjW, h⟩
    have hmin : W ≤ min (((4 * j + 1) * v) % (4 * W)) (4 * W - ((4 * j + 1) * v) % (4 * W)) := by
      omega
    have hge : dist (((((4 * j + 1 : ℕ) : ℝ) / ((2 * (2 * W) : ℕ) : ℝ)) * (v : ℝ) : ℝ)
        : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) := by
      refine (dist_candidate_ge_iff (4 * j + 1) v (2 * W) 4 (by omega) (by norm_num)).mpr ?_
      have hmod : (2 : ℕ) * (2 * W) = 4 * W := by ring
      rw [hmod]
      omega
    rwa [hcast] at hge
  have hanch : dist (((((4 * j + 1 : ℕ) : ℝ) / ((4 * W : ℕ) : ℝ)) * (W : ℝ) : ℝ)
      : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) := by
    have heq := dist_candidate_eq (4 * j + 1) W (2 * W) (by omega)
    rw [hcast] at heq
    have hmod : (2 : ℕ) * (2 * W) = 4 * W := by ring
    rw [hmod] at heq
    have hσ : ((4 * j + 1) * W) % (4 * W) = W := by
      have e : (4 * j + 1) * W = W + (4 * W) * j := by ring
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hσ, min_eq_left (by omega : W ≤ 4 * W - W)] at heq
    have hval : ((W : ℕ) : ℝ) / ((4 * W : ℕ) : ℝ) = 1 / ((4 : ℕ) : ℝ) := by
      have hW' : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
      have hb : (4 : ℝ) * (W : ℝ) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hW')
      have hd : (4 : ℝ) ≠ 0 := by norm_num
      rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_div_iff hb hd]
      ring
    have hfin : dist (((((4 * j + 1 : ℕ) : ℝ) / ((4 * W : ℕ) : ℝ)) * (W : ℝ) : ℝ)
        : UnitAddCircle) 0 = 1 / ((4 : ℕ) : ℝ) := by
      rw [heq, hval]
    exact hfin.ge
  exact ⟨((4 * j + 1 : ℕ) : ℝ) / ((4 * W : ℕ) : ℝ), by positivity, hanch,
    hkill v₀ hj0, hkill v₁ hj1⟩

/-- 亏量 `D = g₀δ₀ + g₁δ₁`（以 `2·|Bad| = W + g·eOf` 的记号，
`D2val = 2·D`；进展-03 §1.3）。 -/
def D2val (W v₀ v₁ : ℕ) : ℤ :=
  (v₀.gcd W : ℤ) * eOf W v₀ + (v₁.gcd W : ℤ) * eOf W v₁

/-- 紧角构型：两杀手亏量皆零且与锚互素（进展-03 §1.5）。 -/
def TightConfig (W v₀ v₁ : ℕ) : Prop :=
  eOf W v₀ = 0 ∧ eOf W v₁ = 0 ∧ v₀.gcd W = 1 ∧ v₁.gcd W = 1

/-- **纸面缺口 K1**：`D = 0` 但非紧角（混合符号抵消或某个 `gᵢ ≥ 2` 且
`δᵢ = 0`；进展-03 §5）。主定理以本谓词为显式排除条件。 -/
def K1Config (W v₀ v₁ : ℕ) : Prop :=
  D2val W v₀ v₁ = 0 ∧ ¬ TightConfig W v₀ v₁

/-- **纸面缺口 K2**：`D ≥ 2`（以 `D2val` 计 `4 ∣ D2val ∧ 4 ≤ D2val`；
进展-03 §5）。主定理以本谓词为显式排除条件。 -/
def K2Config (W v₀ v₁ : ℕ) : Prop :=
  4 ∣ D2val W v₀ v₁ ∧ 4 ≤ D2val W v₀ v₁

/-- 对径族的杀手桥：`m ∉ BadF W v` 时候选时刻 `(2m+1)/(2W)` 处
速度 `v` 的圆距离 `≥ 1/4`。 -/
theorem antipodal_kill {W v m : ℕ} (hW : 0 < W) (hmW : m < W) (hm : m ∉ BadF W v) :
    dist (((((2 * m + 1 : ℕ) : ℝ) / ((2 * W : ℕ) : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0
      ≥ 1 / ((4 : ℕ) : ℝ) := by
  rw [mem_badF] at hm
  have hnb : ¬ badCond (2 * W) (((2 * m + 1) * v) % (2 * W)) := fun h => hm ⟨hmW, h⟩
  have hnb' : ¬ (4 * min (((2 * m + 1) * v) % (2 * W))
      (2 * W - ((2 * m + 1) * v) % (2 * W)) < 2 * W) := hnb
  have hge : 2 * W ≤ 4 * min (((2 * m + 1) * v) % (2 * W))
      (2 * W - ((2 * m + 1) * v) % (2 * W)) := by omega
  exact (dist_candidate_ge_iff (2 * m + 1) v W 4 hW (by norm_num)).mpr hge

/-- **F11 + 核心拼合**：锚 `W`（`4 ∣ W`）与两杀手 `v₀, v₁` 在缺口构型
K1/K2 之外必有孤独时刻（对径族或四分之一族给出，距离 `≥ 1/4`，
锚的速度一并计入）。 -/
theorem core_lonely {W v₀ v₁ : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (hK1 : ¬ K1Config W v₀ v₁) (hK2 : ¬ K2Config W v₀ v₁) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) := by
  by_cases hfail : BadF W v₀ ∪ BadF W v₁ = Finset.range W
  · have hΩ : 2 * ((BadF W v₀ ∩ BadF W v₁).card : ℤ) = D2val W v₀ v₁ :=
      (antipodal_fail_iff hW).mp hfail
    have hΩeven : Even (BadF W v₀ ∩ BadF W v₁).card :=
      bad_overlap_even ⟨W / 2, by omega⟩
    obtain ⟨Ω, hΩc⟩ := hΩeven
    have hD4 : (4 : ℤ) ∣ D2val W v₀ v₁ := by
      rw [← hΩ, hΩc]
      use (Ω : ℤ)
      push_cast
      ring
    have hD0 : 0 ≤ D2val W v₀ v₁ := by
      rw [← hΩ]
      positivity
    by_cases hDz : D2val W v₀ v₁ = 0
    · have hTight : TightConfig W v₀ v₁ := by
        by_contra hnt
        exact hK1 ⟨hDz, hnt⟩
      obtain ⟨he₀, he₁, hg₀, hg₁⟩ := hTight
      have hcard₀ : (BadF W v₀).card = W / 2 := by
        have h := two_mul_badF_card (W := W) (v := v₀) hW
        rw [he₀, hg₀] at h
        omega
      have hcard₁ : (BadF W v₁).card = W / 2 := by
        have h := two_mul_badF_card (W := W) (v := v₁) hW
        rw [he₁, hg₁] at h
        omega
      have hdisj : BadF W v₀ ∩ BadF W v₁ = ∅ := by
        have h0 : (BadF W v₀ ∩ BadF W v₁).card = 0 := by
          rw [hDz] at hΩ
          omega
        exact Finset.card_eq_zero.mp h0
      have hodd₀ : Odd v₀ := by
        obtain ⟨h1, -⟩ := eOf_zero_imp hW he₀
        rwa [hg₀, Nat.div_one] at h1
      have hodd₁ : Odd v₁ := by
        obtain ⟨h1, -⟩ := eOf_zero_imp hW he₁
        rwa [hg₁, Nat.div_one] at h1
      exact lonely_of_tight hW hW4 hodd₀ hodd₁ hg₀ hg₁ hcard₀ hcard₁ hdisj
    · exfalso
      exact hK2 ⟨hD4, by omega⟩
  · obtain ⟨m, hmW, hm⟩ : ∃ m ∈ Finset.range W, m ∉ BadF W v₀ ∪ BadF W v₁ := by
      by_contra hcon
      refine hfail (Finset.eq_of_subset_of_card_le ?_ ?_)
      · exact Finset.union_subset
          (fun x hx => Finset.mem_range.mpr (mem_badF.mp hx).1)
          (fun x hx => Finset.mem_range.mpr (mem_badF.mp hx).1)
      · exact Finset.card_le_card
          (fun x hx => by_contra (fun hxnot => hcon ⟨x, hx, hxnot⟩))
    rw [Finset.mem_range] at hmW
    have hm0 : m ∉ BadF W v₀ := fun h => hm (Finset.mem_union_left _ h)
    have hm1 : m ∉ BadF W v₁ := fun h => hm (Finset.mem_union_right _ h)
    refine ⟨((2 * m + 1 : ℕ) : ℝ) / ((2 * W : ℕ) : ℝ), by positivity, ?_, ?_, ?_⟩
    · have h := dist_antipode_anchor (2 * m + 1) W hW ⟨m, rfl⟩
      have h14 : (1 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
      rw [h, h14]
      norm_num
    · exact antipodal_kill hW hmW hm0
    · exact antipodal_kill hW hmW hm1

/-- 锚下标：`Fin 3` 中最大的被 `3 + 1` 整除的速度下标（与 H2 陈述的
`(i)` 条件对齐）。 -/
def anchorIdx (w : Fin 3 → ℕ) : Fin 3 :=
  if (3 + 1) ∣ w 2 then 2 else if (3 + 1) ∣ w 1 then 1 else 0

/-- 第一个杀手下标（锚之外的最小下标）。 -/
def killerA (w : Fin 3 → ℕ) : Fin 3 :=
  if (3 + 1) ∣ w 2 then 0 else if (3 + 1) ∣ w 1 then 0 else 1

/-- 第二个杀手下标（锚之外的最大下标）。 -/
def killerB (w : Fin 3 → ℕ) : Fin 3 :=
  if (3 + 1) ∣ w 2 then 1 else if (3 + 1) ∣ w 1 then 2 else 2

/-- **k=3 主定理（带 K1/K2 显式边界）**：在 `H2k 3` 的全部前提下，
若锚三元组 `(W, v₀, v₁)` 不落在纸面缺口构型 K1/K2 中，则孤独时刻存在。
假设 (ii) 在闭合部分未被使用——它正是纸面分析中预期进入 K1/K2
缺口的入口（进展-03 §1），此处以 K1/K2 排除假设显式承接。 -/
theorem h2_3_outside_gaps (w : Fin 3 → ℕ)
    (hpos : ∀ i : Fin 3, 0 < w i)
    (hmono : StrictMono w)
    (hgcd : Finset.univ.gcd w = 1)
    (hi : ∃ i : Fin 3, (3 + 1) ∣ w i)
    (hii : ∃ i j : Fin 3, i.val + 1 = j.val ∧ j.val + 1 < 3 ∧ (3 - 1) * w j < 2 * 3 * w i)
    (hK1 : ¬ K1Config (w (anchorIdx w)) (w (killerA w)) (w (killerB w)))
    (hK2 : ¬ K2Config (w (anchorIdx w)) (w (killerA w)) (w (killerB w))) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 3,
      dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((3 + 1 : ℕ) : ℝ) := by
  have hdvd : (3 + 1) ∣ w (anchorIdx w) := by
    by_cases h2 : (3 + 1) ∣ w 2
    · rw [show anchorIdx w = 2 from by unfold anchorIdx; rw [if_pos h2]]
      exact h2
    · by_cases h1 : (3 + 1) ∣ w 1
      · rw [show anchorIdx w = 1 from by unfold anchorIdx; rw [if_neg h2, if_pos h1]]
        exact h1
      · rw [show anchorIdx w = 0 from by unfold anchorIdx; rw [if_neg h2, if_neg h1]]
        obtain ⟨i, hi'⟩ := hi
        fin_cases i
        · exact hi'
        · exact absurd hi' h1
        · exact absurd hi' h2
  have hW4 : w (anchorIdx w) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  obtain ⟨t, ht0, hWd, hv₀d, hv₁d⟩ := core_lonely (W := w (anchorIdx w))
    (v₀ := w (killerA w)) (v₁ := w (killerB w)) (hpos _) hW4 hK1 hK2
  have h14 : (1 : ℝ) / ((3 + 1 : ℕ) : ℝ) = 1 / ((4 : ℕ) : ℝ) := by norm_num
  refine ⟨t, ht0, fun i => ?_⟩
  rw [h14]
  by_cases h2 : (3 + 1) ∣ w 2
  · have ha : anchorIdx w = 2 := by unfold anchorIdx; rw [if_pos h2]
    have hA : killerA w = 0 := by unfold killerA; rw [if_pos h2]
    have hB : killerB w = 1 := by unfold killerB; rw [if_pos h2]
    fin_cases i
    · rwa [hA] at hv₀d
    · rwa [hB] at hv₁d
    · rwa [ha] at hWd
  · by_cases h1 : (3 + 1) ∣ w 1
    · have ha : anchorIdx w = 1 := by unfold anchorIdx; rw [if_neg h2, if_pos h1]
      have hA : killerA w = 0 := by unfold killerA; rw [if_neg h2, if_pos h1]
      have hB : killerB w = 2 := by unfold killerB; rw [if_neg h2, if_pos h1]
      fin_cases i
      · rwa [hA] at hv₀d
      · rwa [ha] at hWd
      · rwa [hB] at hv₁d
    · have ha : anchorIdx w = 0 := by unfold anchorIdx; rw [if_neg h2, if_neg h1]
      have hA : killerA w = 1 := by unfold killerA; rw [if_neg h2, if_neg h1]
      have hB : killerB w = 2 := by unfold killerB; rw [if_neg h2, if_neg h1]
      fin_cases i
      · rwa [ha] at hWd
      · rwa [hA] at hv₀d
      · rwa [hB] at hv₁d

/-- 拼合形：若一切 `Fin 3` 速度三元组的锚三元组都避开 K1/K2 缺口，
则 `H2_3` 成立。 -/
theorem h2_3_of_gapfree
    (hgap : ∀ w : Fin 3 → ℕ, (∀ i, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
      ¬ K1Config (w (anchorIdx w)) (w (killerA w)) (w (killerB w)) ∧
      ¬ K2Config (w (anchorIdx w)) (w (killerA w)) (w (killerB w))) : H2_3 := by
  intro w hpos hmono hgcd hi hii
  obtain ⟨hK1, hK2⟩ := hgap w hpos hmono hgcd
  exact h2_3_outside_gaps w hpos hmono hgcd hi hii hK1 hK2

end LonelyRunner
