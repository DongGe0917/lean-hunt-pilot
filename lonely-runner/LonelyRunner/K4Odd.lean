/-
# Lonely Runner — k=4 反射奇偶性层（W 奇支，里程碑 10，K4-1a）

对应进展-10.md：`W` 奇时反射 `m ↦ W − 1 − m` 有唯一不动点
`m* = (W−1)/2`，里程碑 9 的无不动点配对失效（进展-09 断 3）。
本文件按 k=3 的 F5 修正思路（3b 记录：奇 `W` 反例、语境 `4 ∣ W`）
把不动点贡献单独计数：`m*` 被杀手 `v` 杀 ⟺ `v` 偶
（因 `2m*+1 = W`，`(2m*+1)·v ≡ 0 (mod 2W)` ⟺ `v` 偶，
`≡ W (mod 2W)` ⟺ `v` 奇、此时 `5·W < 2W` 不成立）。
于是反射封闭集基数模 2 由不动点成员资格决定，两两/三重重叠的
奇偶由杀手奇偶完全决定，失败方程给出 W 奇版间隙：
`10 ∣ (W + Σᵢ gᵢ·e5Ofᵢ) − 5·f`，其中
`f = x₀x₁ + x₀x₂ + x₁x₂ − x₀x₁x₂ ∈ {0, 1, 2}`，`xᵢ = [vᵢ 偶]`。
探针 `notes/probe_m10.py` 全量核对（81,653 例，A1–A4 违例 0）。
-/

import LonelyRunner.K4Parity

namespace LonelyRunner

open Finset

/-- 杀手奇偶指标：`v` 偶时 1、奇时 0。 -/
def killPar (v : ℕ) : ℕ := if v % 2 = 0 then 1 else 0

/-- W 奇间隙的修正项 `f = x₀x₁ + x₀x₂ + x₁x₂ − x₀x₁x₂`（ℤ 值，
`xᵢ = killPar vᵢ`；恰两名杀手为偶时 `f = 1`，三名全偶时 `f = 2`，
其余 `f = 0`，故失败重叠和 `R` 的奇偶由杀手奇偶决定）。 -/
def pairParity5 (v₀ v₁ v₂ : ℕ) : ℤ :=
  (killPar v₀ : ℤ) * (killPar v₁ : ℤ) + (killPar v₀ : ℤ) * (killPar v₂ : ℤ)
    + (killPar v₁ : ℤ) * (killPar v₂ : ℤ)
    - (killPar v₀ : ℤ) * (killPar v₁ : ℤ) * (killPar v₂ : ℤ)

theorem killPar_le (v : ℕ) : killPar v ≤ 1 := by
  unfold killPar; split <;> omega

theorem killPar_eq_one_iff {v : ℕ} : killPar v = 1 ↔ Even v := by
  unfold killPar
  rw [Nat.even_iff]
  split <;> simp_all

/-- **不动点判据**：`W` 奇时反射不动点 `m* = (W−1)/2` 被杀手 `v`
杀 ⟺ `v` 偶（`2m*+1 = W`，`W·v mod 2W` 在 `v` 偶时为 0、奇时为 `W`）。
探针 A1：全量 0 违例。 -/
theorem fixed_mem_badF5_iff {W v : ℕ} (hW : Odd W) :
    (W - 1) / 2 ∈ BadF5 W v ↔ Even v := by
  obtain ⟨k, hk⟩ := hW
  have hWpos : 0 < W := by omega
  have hm : 2 * ((W - 1) / 2) + 1 = W := by omega
  have hmlt : (W - 1) / 2 < W := by omega
  rw [mem_badF5]
  have hmod : ∀ u : ℕ, (W * u) % (2 * W) = if u % 2 = 0 then 0 else W := by
    intro u
    rcases Nat.even_or_odd u with hev | hodd
    · obtain ⟨q, hq⟩ := hev
      rw [if_pos (by omega : u % 2 = 0)]
      have h1 : W * u = (2 * W) * q := by rw [hq]; ring
      rw [h1, Nat.mul_mod_right]
    · obtain ⟨q, hq⟩ := hodd
      rw [if_neg (by omega : ¬ u % 2 = 0)]
      have h1 : W * u = W + (2 * W) * q := by rw [hq]; ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : W < 2 * W)]
  constructor
  · rintro ⟨-, hb⟩
    rw [hm, hmod] at hb
    by_contra hne
    rw [if_neg (fun h => hne (Nat.even_iff.mpr h))] at hb
    unfold badCond5 at hb
    omega
  · intro hev
    refine ⟨hmlt, ?_⟩
    rw [hm, hmod, if_pos (Nat.even_iff.mp hev)]
    show 5 * min 0 (2 * W - 0) < 2 * W
    rw [Nat.sub_zero, min_eq_left (Nat.zero_le _)]
    omega

/-- **反射配对引理（无不动点版）**：`range W` 内反射封闭且无反射
不动点的有限集基数为偶（里程碑 9 `card_even_of_reflect_closed`
的机制抽象，把「无不动点」由 `W` 偶改为显式假设）。 -/
theorem card_even_of_reflect_closed_of_no_fixed {W : ℕ} (hWpos : 0 < W)
    (A : Finset ℕ) (hsub : ∀ m ∈ A, m < W) (hrefl : ∀ m ∈ A, W - 1 - m ∈ A)
    (hnofix : ∀ m ∈ A, m ≠ W - 1 - m) :
    Even A.card := by
  classical
  set f : ℕ → ℕ := fun m => min m (W - 1 - m) with hf
  have hmaps : Set.MapsTo f ↑A ↑(A.image f) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
  have hfiber : ∀ x ∈ A.image f, (A.filter (fun m => f m = x)).card = 2 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨m, hmA, rfl⟩ := hx
    have hmW : m < W := hsub m hmA
    have hne : m ≠ W - 1 - m := hnofix m hmA
    have hfiber_set : A.filter (fun y => f y = f m) = {m, W - 1 - m} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hyA, hyf⟩
        have hyW : y < W := hsub y hyA
        have hyf' : min y (W - 1 - y) = min m (W - 1 - m) := hyf
        have e1 := min_choice y (W - 1 - y)
        have e2 := min_choice m (W - 1 - m)
        omega
      · rintro (rfl | rfl)
        · exact ⟨hmA, rfl⟩
        · refine ⟨hrefl m hmA, ?_⟩
          show min (W - 1 - m) (W - 1 - (W - 1 - m)) = min m (W - 1 - m)
          rw [Nat.sub_sub_self (by omega : m ≤ W - 1), min_comm]
    rw [hfiber_set, Finset.card_pair hne]
  refine ⟨(A.image f).card, ?_⟩
  calc A.card = ∑ x ∈ A.image f, (A.filter (fun m => f m = x)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _x ∈ A.image f, 2 := Finset.sum_congr rfl hfiber
    _ = (A.image f).card + (A.image f).card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]; ring

/-- **反射配对引理（W 奇版，不动点单独计数）**：`W` 奇时 `range W`
内反射封闭集的基数模 2 等于不动点 `m* = (W−1)/2` 的成员指标
（仿 k=3 的 F5 修正：擦除不动点后用无不动点配对）。
探针 A2/A3 的机制来源。 -/
theorem card_mod_two_of_reflect_closed_odd {W : ℕ} (hW : Odd W)
    (A : Finset ℕ) (hsub : ∀ m ∈ A, m < W) (hrefl : ∀ m ∈ A, W - 1 - m ∈ A) :
    A.card % 2 = if (W - 1) / 2 ∈ A then 1 else 0 := by
  obtain ⟨k, hk⟩ := hW
  have hWpos : 0 < W := by omega
  have hfix : W - 1 - (W - 1) / 2 = (W - 1) / 2 := by omega
  have hmid : ∀ m : ℕ, m = W - 1 - m → m = (W - 1) / 2 := by
    intro m hm; omega
  by_cases hmA : (W - 1) / 2 ∈ A
  · rw [if_pos hmA]
    have h1 : (A.erase ((W - 1) / 2)).card + 1 = A.card :=
      Finset.card_erase_add_one hmA
    have h2 : Even (A.erase ((W - 1) / 2)).card := by
      apply card_even_of_reflect_closed_of_no_fixed hWpos
      · intro m hm
        exact hsub m (Finset.mem_of_mem_erase hm)
      · intro m hm
        have hmA' : m ∈ A := Finset.mem_of_mem_erase hm
        have hne : m ≠ (W - 1) / 2 := (Finset.mem_erase.mp hm).1
        have hmW : m < W := hsub m hmA'
        refine Finset.mem_erase.mpr ⟨?_, hrefl m hmA'⟩
        intro hcon
        exact hne (hmid m (by omega))
      · intro m hm
        have hmA' : m ∈ A := Finset.mem_of_mem_erase hm
        have hne : m ≠ (W - 1) / 2 := (Finset.mem_erase.mp hm).1
        intro hcon
        exact hne (hmid m hcon)
    obtain ⟨r, hr⟩ := h2
    omega
  · rw [if_neg hmA]
    have h2 : Even A.card := by
      apply card_even_of_reflect_closed_of_no_fixed hWpos A hsub hrefl
      intro m hmA' hcon
      have hmA'' : (W - 1) / 2 ∈ A := by
        rwa [hmid m hcon] at hmA'
      exact hmA hmA''
    obtain ⟨r, hr⟩ := h2
    omega

/-- **F5 的 N=5 版（W 奇，两两）**：两两重叠的奇偶由两名杀手的
奇偶决定：`Ωᵢⱼ % 2 = [vᵢ 偶]·[vⱼ 偶]`。探针 A2：全量 0 违例。 -/
theorem overlap5_odd_mod_two {W v₀ v₁ : ℕ} (hW : Odd W) :
    ((BadF5 W v₀ ∩ BadF5 W v₁).card) % 2 = killPar v₀ * killPar v₁ := by
  obtain ⟨k, hk⟩ := hW
  have hWpos : 0 < W := by omega
  have h := card_mod_two_of_reflect_closed_odd (W := W) ⟨k, hk⟩
    (BadF5 W v₀ ∩ BadF5 W v₁)
    (by intro m hm
        rw [Finset.mem_inter, mem_badF5] at hm
        exact hm.1.1)
    (by intro m hm
        rw [Finset.mem_inter] at hm
        have hmW : m < W := (mem_badF5.mp hm.1).1
        rw [Finset.mem_inter]
        exact ⟨(badF5_reflect_mem hWpos hmW).mpr hm.1,
          (badF5_reflect_mem hWpos hmW).mpr hm.2⟩)
  rw [h]
  have hm : ((W - 1) / 2 ∈ BadF5 W v₀ ∩ BadF5 W v₁) ↔ (Even v₀ ∧ Even v₁) := by
    rw [Finset.mem_inter, fixed_mem_badF5_iff ⟨k, hk⟩, fixed_mem_badF5_iff ⟨k, hk⟩]
  by_cases h01 : Even v₀ ∧ Even v₁
  · rw [if_pos (hm.mpr h01)]
    obtain ⟨h0, h1⟩ := h01
    simp [killPar_eq_one_iff.mpr h0, killPar_eq_one_iff.mpr h1]
  · rw [if_neg (fun hmem => h01 (hm.mp hmem))]
    rw [not_and_or] at h01
    rcases h01 with h0 | h1
    · have : killPar v₀ = 0 := by
        unfold killPar
        rw [if_neg (fun h => h0 (Nat.even_iff.mpr h))]
      rw [this, Nat.zero_mul]
    · have : killPar v₁ = 0 := by
        unfold killPar
        rw [if_neg (fun h => h1 (Nat.even_iff.mpr h))]
      rw [this, Nat.mul_zero]

/-- **F5 的 N=5 版（W 奇，三重）**：`Ω₀₁₂ % 2 = [v₀ 偶]·[v₁ 偶]·[v₂ 偶]`。
探针 A2：全量 0 违例。 -/
theorem overlap5_triple_odd_mod_two {W v₀ v₁ v₂ : ℕ} (hW : Odd W) :
    ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card) % 2
      = killPar v₀ * killPar v₁ * killPar v₂ := by
  obtain ⟨k, hk⟩ := hW
  have hWpos : 0 < W := by omega
  have h := card_mod_two_of_reflect_closed_odd (W := W) ⟨k, hk⟩
    (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
    (by intro m hm
        rw [Finset.mem_inter, Finset.mem_inter, mem_badF5] at hm
        exact hm.1.1.1)
    (by intro m hm
        rw [Finset.mem_inter, Finset.mem_inter] at hm
        have hmW : m < W := (mem_badF5.mp hm.1.1).1
        rw [Finset.mem_inter, Finset.mem_inter]
        exact ⟨⟨(badF5_reflect_mem hWpos hmW).mpr hm.1.1,
            (badF5_reflect_mem hWpos hmW).mpr hm.1.2⟩,
          (badF5_reflect_mem hWpos hmW).mpr hm.2⟩)
  rw [h]
  have hm : ((W - 1) / 2 ∈ BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
      ↔ (Even v₀ ∧ Even v₁ ∧ Even v₂) := by
    rw [Finset.mem_inter, Finset.mem_inter, fixed_mem_badF5_iff ⟨k, hk⟩,
      fixed_mem_badF5_iff ⟨k, hk⟩, fixed_mem_badF5_iff ⟨k, hk⟩]
    tauto
  by_cases h012 : Even v₀ ∧ Even v₁ ∧ Even v₂
  · rw [if_pos (hm.mpr h012)]
    obtain ⟨h0, h1, h2⟩ := h012
    simp [killPar_eq_one_iff.mpr h0, killPar_eq_one_iff.mpr h1,
      killPar_eq_one_iff.mpr h2]
  · rw [if_neg (fun hmem => h012 (hm.mp hmem))]
    have h0 : killPar v₀ = 0 ∨ killPar v₁ = 0 ∨ killPar v₂ = 0 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨h0', h1', h2'⟩ := hcon
      have e0 : killPar v₀ = 1 := by have hle := killPar_le v₀; omega
      have e1 : killPar v₁ = 1 := by have hle := killPar_le v₁; omega
      have e2 : killPar v₂ = 1 := by have hle := killPar_le v₂; omega
      exact h012 ⟨killPar_eq_one_iff.mp e0, killPar_eq_one_iff.mp e1,
        killPar_eq_one_iff.mp e2⟩
    rcases h0 with h | h | h <;> rw [h] <;> simp

/-- **K4-1a 的 W 奇间隙（失败方程的 mod 10 弱化版）**：`W` 奇且对径
失败时 `10 ∣ (W + Σᵢ gᵢ·e5Ofᵢ) − 5·f`，`f = pairParity5 v₀ v₁ v₂`
由杀手奇偶决定——等价地 `(W + ΣgE5)/5 = R` 的奇偶被钉死为 `f` 的
奇偶。探针 A4：`w₃ ≤ 45` 的 W 奇失败例全量成立、0 违例。 -/
theorem fail_odd_gap {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (hOdd : Odd W)
    (hEq : K4FailEq W v₀ v₁ v₂) :
    (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
      + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
      - 5 * pairParity5 v₀ v₁ v₂ := by
  have ha : ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ) % 2
      = (killPar v₀ : ℤ) * (killPar v₁ : ℤ) := by
    have h := overlap5_odd_mod_two (v₀ := v₀) (v₁ := v₁) hOdd
    exact_mod_cast h
  have hb : ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ) % 2
      = (killPar v₀ : ℤ) * (killPar v₂ : ℤ) := by
    have h := overlap5_odd_mod_two (v₀ := v₀) (v₁ := v₂) hOdd
    exact_mod_cast h
  have hc : ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) % 2
      = (killPar v₁ : ℤ) * (killPar v₂ : ℤ) := by
    have h := overlap5_odd_mod_two (v₀ := v₁) (v₁ := v₂) hOdd
    exact_mod_cast h
  have hd : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) % 2
      = (killPar v₀ : ℤ) * (killPar v₁ : ℤ) * (killPar v₂ : ℤ) := by
    have h := overlap5_triple_odd_mod_two (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) hOdd
    exact_mod_cast h
  have h0 := killPar_le v₀
  have h1 := killPar_le v₁
  have h2 := killPar_le v₂
  unfold K4FailEq at hEq
  unfold pairParity5
  omega

end LonelyRunner
