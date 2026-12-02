/-
# Lonely Runner — k=3 紧角层（里程碑 3b：进展-03 §1.5–§1.6 的形式化）

- F6 `zone_swap_of_tight`：紧角构型（两杀手 `|Bad| = W/2` 且不交）下，
  存在奇数乘子 `c < 2W` 使坏区在 `×c` 下与好区交换；
- F7 `zone_swap_rigidity`：区域交换刚性 —— `W ≥ 8`、`4 ∣ W` 时 `c ≡ W ± 1`。
-/

import LonelyRunner.Counting

namespace LonelyRunner

open Finset

/-- 奇数与 2 互素。 -/
theorem coprime_two_of_odd {n : ℕ} (h : Odd n) : Nat.Coprime n 2 := by
  show Nat.gcd n 2 = 1
  rw [Nat.gcd_comm n 2, Nat.gcd_rec, Nat.odd_iff.mp h, Nat.gcd_one_left]

/-- 乘积取模的小恒等式：`(a * (b % M)) % M = (a * b) % M`。 -/
theorem mul_mod_mod {M a b : ℕ} : (a * (b % M)) % M = (a * b) % M :=
  (Nat.mod_modEq b M).mul_left a

/-- 乘积取模的小恒等式：`((a % M) * b) % M = (a * b) % M`。 -/
theorem mod_mul_mod {M a b : ℕ} : ((a % M) * b) % M = (a * b) % M :=
  (Nat.mod_modEq a M).mul_right b

/-- **F6**：紧角区域交换。紧角构型下坏集互补，经 `v₀` 的模逆换元得到
乘子 `c = v₁·v₀⁻¹ mod 2W`（奇、`< 2W`），使 `badCond ((r·c) % 2W) ↔ ¬ badCond r`
对一切奇 `r < 2W` 成立。 -/
theorem zone_swap_of_tight {W v₀ v₁ : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (hv₀odd : Odd v₀) (hv₁odd : Odd v₁)
    (hg₀ : Nat.Coprime v₀ W) (hg₁ : Nat.Coprime v₁ W)
    (hcard₀ : (BadF W v₀).card = W / 2) (hcard₁ : (BadF W v₁).card = W / 2)
    (hdisj : BadF W v₀ ∩ BadF W v₁ = ∅) :
    ∃ c : ℕ, c < 2 * W ∧ Odd c ∧
      (∀ r : ℕ, r < 2 * W → Odd r →
        (badCond (2 * W) ((r * c) % (2 * W)) ↔ ¬ badCond (2 * W) r)) ∧
      (v₀ * c) % (2 * W) = v₁ % (2 * W) := by
  have hunion : BadF W v₀ ∪ BadF W v₁ = Finset.range W := by
    have hcu : (BadF W v₀ ∪ BadF W v₁).card = W := by
      have h := Finset.card_union_add_card_inter (BadF W v₀) (BadF W v₁)
      rw [hdisj, Finset.card_empty, hcard₀, hcard₁] at h
      omega
    have hrc : (Finset.range W).card = W := Finset.card_range W
    exact Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (by omega)
  have hcomp_pt : ∀ r : ℕ, r < 2 * W → Odd r →
      (badCond (2 * W) ((r * v₁) % (2 * W)) ↔ ¬ badCond (2 * W) ((r * v₀) % (2 * W))) := by
    intro r hrlt hrodd
    have hm : r / 2 < W := by omega
    have hr2 : 2 * (r / 2) + 1 = r := by
      obtain ⟨s, hs⟩ := hrodd
      omega
    have hmem : ∀ v : ℕ, badCond (2 * W) ((r * v) % (2 * W)) ↔ (r / 2 ∈ BadF W v) := by
      intro v
      rw [mem_badF]
      exact ⟨fun hb => ⟨hm, by rw [hr2]; exact hb⟩,
        fun h => by rw [hr2] at h; exact h.2⟩
    have hmemU : r / 2 ∈ BadF W v₀ ∪ BadF W v₁ := by
      rw [hunion]
      exact Finset.mem_range.mpr hm
    rw [Finset.mem_union] at hmemU
    have hnotboth : ¬ (r / 2 ∈ BadF W v₀ ∧ r / 2 ∈ BadF W v₁) := by
      intro hboth
      have h2 : r / 2 ∈ BadF W v₀ ∩ BadF W v₁ := Finset.mem_inter.mpr hboth
      rw [hdisj] at h2
      simp at h2
    rw [hmem v₁, hmem v₀]
    constructor
    · intro h1 h0
      exact hnotboth ⟨h0, h1⟩
    · intro h1
      rcases hmemU with h0 | h1'
      · exact absurd h0 h1
      · exact h1'
  have hcop₀ : Nat.Coprime v₀ (2 * W) := (coprime_two_of_odd hv₀odd).mul_right hg₀
  obtain ⟨u₀, hu₀lt, hu₀⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop₀ (by omega : 1 < 2 * W)
  have hba : u₀ * v₀ ≡ 1 [MOD 2 * W] := by
    show u₀ * v₀ % (2 * W) = 1 % (2 * W)
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * W), mul_comm]
    exact hu₀
  have hu₀odd : Odd u₀ := by
    rw [Nat.odd_iff]
    have e1 : (v₀ * u₀) % (2 * W) % 2 = (v₀ * u₀) % 2 := Nat.mod_mod_of_dvd _ ⟨W, rfl⟩
    rw [hu₀] at e1
    have h3 : (v₀ * u₀) % 2 = u₀ % 2 := by
      rw [Nat.mul_mod, Nat.odd_iff.mp hv₀odd, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.mod_lt u₀ (by norm_num : 0 < 2))]
    omega
  refine ⟨(v₁ * u₀) % (2 * W), Nat.mod_lt _ (by omega), odd_mod_mul hv₁odd hu₀odd, ?_, ?_⟩
  · intro r hrlt hrodd
    have hres : (r * ((v₁ * u₀) % (2 * W))) % (2 * W) = ((r * u₀) % (2 * W) * v₁) % (2 * W) := by
      rw [mul_mod_mod, mod_mul_mod, mul_comm v₁ u₀, ← mul_assoc]
    have hρodd : Odd ((r * u₀) % (2 * W)) := odd_mod_mul hrodd hu₀odd
    have hρlt : (r * u₀) % (2 * W) < 2 * W := Nat.mod_lt _ (by omega)
    have hcomp := hcomp_pt ((r * u₀) % (2 * W)) hρlt hρodd
    rw [mod_inv_mul hba hrlt] at hcomp
    rwa [hres]
  · have e1 : v₀ * (v₁ * u₀) = v₁ * (v₀ * u₀) := by ring
    have e2 : (v₁ * (v₀ * u₀)) % (2 * W) = v₁ % (2 * W) := by
      rw [← mul_mod_mod, hu₀, mul_one]
    calc (v₀ * ((v₁ * u₀) % (2 * W))) % (2 * W) = (v₀ * (v₁ * u₀)) % (2 * W) := mul_mod_mod
      _ = (v₁ * (v₀ * u₀)) % (2 * W) := by rw [e1]
      _ = v₁ % (2 * W) := e2

/-- 穿越引理的 `j` 构造：`a ≥ 3`、`6a ≤ W` 时存在奇 `j` 使
`2j < W`、`W < 2·(j·a) < 3W`（进展-03 §1.6 的步长论证）。 -/
theorem exists_crossing_j {W a : ℕ} (hW : 8 ≤ W) (ha3 : 3 ≤ a) (h6a : 6 * a ≤ W) :
    ∃ j : ℕ, Odd j ∧ 2 * j < W ∧ W < 2 * (j * a) ∧ 2 * (j * a) < 3 * W := by
  set s := W / (2 * a) + 1 with hsdef
  have hdm : (2 * a) * (W / (2 * a)) + W % (2 * a) = W := Nat.div_add_mod W (2 * a)
  have hmlt : W % (2 * a) < 2 * a := Nat.mod_lt _ (by omega)
  have hsid : 2 * a * s = (2 * a) * (W / (2 * a)) + 2 * a := by rw [hsdef]; ring
  have hs1 : W < 2 * a * s := by omega
  have hs2 : 2 * a * s ≤ W + 2 * a := by
    have hle : W / (2 * a) * (2 * a) ≤ W := Nat.div_mul_le_self W (2 * a)
    have hle' : (2 * a) * (W / (2 * a)) ≤ W := by rwa [mul_comm] at hle
    omega
  have h6s : 6 * s ≤ 2 * a * s := Nat.mul_le_mul (by omega) (le_refl s)
  by_cases hsodd : Odd s
  · refine ⟨s, hsodd, by omega, ?_, ?_⟩
    · have e : 2 * (s * a) = 2 * a * s := by ring
      omega
    · have e : 2 * (s * a) = 2 * a * s := by ring
      omega
  · have hsodd' : Odd (s + 1) := by
      rcases Nat.even_or_odd s with hev | hodd
      · obtain ⟨q, hq⟩ := hev
        exact ⟨q, by omega⟩
      · exact absurd hodd hsodd
    refine ⟨s + 1, hsodd', by omega, ?_, ?_⟩
    · have e : 2 * ((s + 1) * a) = 2 * a * s + 2 * a := by ring
      omega
    · have e : 2 * ((s + 1) * a) = 2 * a * s + 2 * a := by ring
      omega

/-- 穿越引理（正号）：乘子 `W + a`（`a ≥ 3`、`6a ≤ W`）不可能实现区域交换。 -/
theorem crossing_plus {W a : ℕ} (hW : 8 ≤ W) (ha3 : 3 ≤ a) (h6a : 6 * a ≤ W)
    (hswap : ∀ r : ℕ, r < 2 * W → Odd r →
      (badCond (2 * W) ((r * (W + a)) % (2 * W)) ↔ ¬ badCond (2 * W) r)) : False := by
  obtain ⟨j, hjodd, hjW, hj1, hj2⟩ := exists_crossing_j hW ha3 h6a
  have hjj : badCond (2 * W) j := by
    show 4 * min j (2 * W - j) < 2 * W
    rw [min_eq_left (by omega : j ≤ 2 * W - j)]
    omega
  have hjc : badCond (2 * W) ((j * (W + a)) % (2 * W)) := by
    obtain ⟨t, ht⟩ := hjodd
    have hdec : j * (W + a) = (W + j * a) + (2 * W) * t := by rw [ht]; ring
    rw [hdec, Nat.add_mul_mod_self_left]
    by_cases hja : j * a < W
    · rw [Nat.mod_eq_of_lt (by omega : W + j * a < 2 * W)]
      show 4 * min (W + j * a) (2 * W - (W + j * a)) < 2 * W
      rw [show 2 * W - (W + j * a) = W - j * a by omega, min_eq_right (by omega)]
      omega
    · have hdeq : W + j * a = (j * a - W) + (2 * W) * 1 := by omega
      rw [hdeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : j * a - W < 2 * W)]
      show 4 * min (j * a - W) (2 * W - (j * a - W)) < 2 * W
      rw [min_eq_left (by omega)]
      omega
  exact (hswap j (by omega) hjodd).mp hjc hjj

/-- 穿越引理（负号）：乘子 `W − a`（`a ≥ 3`、`6a ≤ W`）不可能实现区域交换。 -/
theorem crossing_minus {W a : ℕ} (hW : 8 ≤ W) (ha3 : 3 ≤ a) (h6a : 6 * a ≤ W)
    (hswap : ∀ r : ℕ, r < 2 * W → Odd r →
      (badCond (2 * W) ((r * (W - a)) % (2 * W)) ↔ ¬ badCond (2 * W) r)) : False := by
  obtain ⟨j, hjodd, hjW, hj1, hj2⟩ := exists_crossing_j hW ha3 h6a
  have hjj : badCond (2 * W) j := by
    show 4 * min j (2 * W - j) < 2 * W
    rw [min_eq_left (by omega : j ≤ 2 * W - j)]
    omega
  have hjc : badCond (2 * W) ((j * (W - a)) % (2 * W)) := by
    obtain ⟨t, ht⟩ := hjodd
    by_cases hja : j * a ≤ W
    · have hdec : j * (W - a) = (W - j * a) + (2 * W) * t := by
        have e1 : j * (W - a) = j * W - j * a := Nat.mul_sub_left_distrib _ _ _
        have e2 : j * W = 2 * (t * W) + W := by rw [ht]; ring
        have e3 : (2 * W) * t = 2 * (t * W) := by ring
        rw [e1, e2, e3]
        omega
      rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : W - j * a < 2 * W)]
      show 4 * min (W - j * a) (2 * W - (W - j * a)) < 2 * W
      rw [show 2 * W - (W - j * a) = W + j * a by omega, min_eq_left (by omega)]
      omega
    · have ht1 : 1 ≤ t := by
        have hj6 : 6 ≤ j := by
          by_contra hcon
          push_neg at hcon
          have hle : j * a ≤ 5 * a := Nat.mul_le_mul (by omega) (le_refl a)
          omega
        omega
      have hdec : j * (W - a) = (3 * W - j * a) + (2 * W) * (t - 1) := by
        have e1 : j * (W - a) = j * W - j * a := Nat.mul_sub_left_distrib _ _ _
        have e2 : j * W = 2 * (t * W) + W := by rw [ht]; ring
        have e3 : (2 * W) * (t - 1) = 2 * (t * W) - 2 * W := by
          calc (2 * W) * (t - 1) = (2 * W) * t - (2 * W) * 1 := Nat.mul_sub_left_distrib _ _ _
            _ = 2 * (t * W) - 2 * W := by ring
        have hD : W ≤ t * W := by
          rw [mul_comm]
          exact Nat.le_mul_of_pos_right W ht1
        rw [e1, e2, e3]
        omega
      rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 3 * W - j * a < 2 * W)]
      show 4 * min (3 * W - j * a) (2 * W - (3 * W - j * a)) < 2 * W
      rw [show 2 * W - (3 * W - j * a) = j * a - W by omega, min_eq_right (by omega)]
      omega
  exact (hswap j (by omega) hjodd).mp hjc hjj

/-- **F7**：区域交换刚性。`W ≥ 8`、`4 ∣ W` 时实现区域交换的奇乘子
`c < 2W` 只能是 `c = W − 1` 或 `c = W + 1`（进展-03 §1.6 引理 4）。 -/
theorem zone_swap_rigidity {W c : ℕ} (hW : 8 ≤ W) (hW4 : W % 4 = 0) (hc : c < 2 * W)
    (hcodd : Odd c)
    (hswap : ∀ r : ℕ, r < 2 * W → Odd r →
      (badCond (2 * W) ((r * c) % (2 * W)) ↔ ¬ badCond (2 * W) r)) :
    c = W - 1 ∨ c = W + 1 := by
  obtain ⟨t', ht'⟩ := hcodd
  obtain ⟨q, hWq⟩ : ∃ q, W = 4 * q := ⟨W / 4, by omega⟩
  have h1 := hswap 1 (by omega) ⟨0, rfl⟩
  rw [Nat.one_mul, Nat.mod_eq_of_lt hc] at h1
  have hb1 : badCond (2 * W) 1 := by
    show 4 * min 1 (2 * W - 1) < 2 * W
    rw [min_eq_left (by omega : 1 ≤ 2 * W - 1)]
    omega
  have hnc : ¬ badCond (2 * W) c := fun ha => (h1.mp ha) hb1
  have hmin1 : 2 * W ≤ 4 * min c (2 * W - c) := by
    have h' : ¬ (4 * min c (2 * W - c) < 2 * W) := hnc
    omega
  have hcge : W ≤ 2 * c ∧ 2 * c ≤ 3 * W := by
    have e1 := min_choice c (2 * W - c)
    constructor <;> omega
  have h3 := hswap 3 (by omega) ⟨1, rfl⟩
  have hb3 : badCond (2 * W) 3 := by
    show 4 * min 3 (2 * W - 3) < 2 * W
    rw [min_eq_left (by omega : 3 ≤ 2 * W - 3)]
    omega
  have hnc3 : ¬ badCond (2 * W) ((3 * c) % (2 * W)) := fun ha => (h3.mp ha) hb3
  have hmin3 : 2 * W ≤ 4 * min ((3 * c) % (2 * W)) (2 * W - (3 * c) % (2 * W)) := by
    have h' : ¬ (4 * min ((3 * c) % (2 * W)) (2 * W - (3 * c) % (2 * W)) < 2 * W) := hnc3
    omega
  have hdecomp : 3 * c = 2 * W * ((3 * c) / (2 * W)) + (3 * c) % (2 * W) :=
    (Nat.div_add_mod (3 * c) (2 * W)).symm
  have hρlt : (3 * c) % (2 * W) < 2 * W := Nat.mod_lt _ (by omega)
  have hk2 : (3 * c) / (2 * W) ≤ 2 := by
    by_contra hcon
    push_neg at hcon
    have hPk : 2 * W * 3 ≤ 2 * W * ((3 * c) / (2 * W)) := Nat.mul_le_mul (le_refl _) hcon
    omega
  have hknn : 0 ≤ (3 * c) / (2 * W) := Nat.zero_le _
  have hkc : (3 * c) / (2 * W) = 0 ∨ (3 * c) / (2 * W) = 1 ∨ (3 * c) / (2 * W) = 2 := by omega
  by_cases hcW : W ≤ c
  · -- 情形 `c ≥ W`：记 `e = c − W`
    obtain ⟨e, he⟩ : ∃ e, c = W + e := ⟨c - W, by omega⟩
    have heodd : Odd e := ⟨t' - 2 * q, by omega⟩
    obtain ⟨se, hse⟩ := heodd
    have h6e : 6 * e ≤ W := by
      rcases hkc with hk | hk | hk
      · rw [hk] at hdecomp
        omega
      · rw [hk] at hdecomp
        omega
      · rw [hk] at hdecomp
        omega
    by_cases he1 : e = 1
    · exact Or.inr (by omega)
    · have he3 : 3 ≤ e := by omega
      have hswap' : ∀ r : ℕ, r < 2 * W → Odd r →
          (badCond (2 * W) ((r * (W + e)) % (2 * W)) ↔ ¬ badCond (2 * W) r) := by
        intro r hr hr2
        rw [← he]
        exact hswap r hr hr2
      exact False.elim (crossing_plus hW he3 h6e hswap')
  · -- 情形 `c < W`：记 `a = W − c`
    obtain ⟨a, ha⟩ : ∃ a, c = W - a := ⟨W - c, by omega⟩
    have haodd : Odd a := ⟨2 * q - t' - 1, by omega⟩
    obtain ⟨sa, hsa⟩ := haodd
    have h6a : 6 * a ≤ W := by
      rcases hkc with hk | hk | hk
      · rw [hk] at hdecomp
        omega
      · rw [hk] at hdecomp
        omega
      · rw [hk] at hdecomp
        omega
    by_cases ha1 : a = 1
    · exact Or.inl (by omega)
    · have ha3 : 3 ≤ a := by omega
      have hswap' : ∀ r : ℕ, r < 2 * W → Odd r →
          (badCond (2 * W) ((r * (W - a)) % (2 * W)) ↔ ¬ badCond (2 * W) r) := by
        intro r hr hr2
        rw [← ha]
        exact hswap r hr hr2
      exact False.elim (crossing_minus hW ha3 h6a hswap')

end LonelyRunner
