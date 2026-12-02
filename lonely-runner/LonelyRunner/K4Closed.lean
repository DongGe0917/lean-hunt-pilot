/-
# Lonely Runner — k=4 图样基数闭式（里程碑 13：K4-1d-L′ 关闭）

对应进展-13.md。里程碑 12 把 `B5 % 4` 定位为 `(W' % 20, v' % 20)` 的
288 格型表并判为互反律层卡点（K4-1d-L′）；本文件证明型表实为
**置换不变性的推论**，且有闭式（探针 `notes/probe_m13.py` A 节：
`W' ≤ 600` 全量验证、与 288 格表逐格一致）：

* `v'` 奇：乘 `v'` 置换模 `2W'` 的奇剩余，`B5` 只依赖 `W'`：
  `B5 = 2·(((2W'+4)/5)/2)`（`bpat5_card_of_odd`）；
* `v'` 偶（此时 `W'` 奇）：剩余 `(2r+1)v' % 2W'` 恰为偶剩余
  `2y`（`y < W'`）的全体，`B5 = #{y < W' : badCond5 W' y}`
  `= 2·((W'+4)/5) − 1`（`bpat5_card_of_even`）。

推论：`e5Of = 5·B5 − 2W'` 的取值只依赖 `(W' % 5, v' % 2)`，十个值
恰为 `{0,−2,−4,4,2}`（`v'` 奇）与 `{−5,3,1,−1,−3}`（`v'` 偶）——
与里程碑 4 已证的 F14 分类表（`e5Of_even_table` / `e5Of_odd_table`，
K4-1b′-L2 实际已于彼时关闭）互相印证；`B5 % 4` 由 `(W' % 10, v' % 2)`
决定（闭式的直接读出），288 格型表退化为 20 格。(★) 的组装
（`Σgᵢeᵢ ≡ −W (mod 20)` 的升级位）仍未关闭，见进展-13 §2——
型表本身至此完全解决。
-/

import LonelyRunner.K4Types

namespace LonelyRunner

open Finset

/-- 奇数计数：`[0, t)` 中奇数个数 `= t / 2`（像 `i ↦ 2i+1`）。 -/
theorem card_filter_odd_range (t : ℕ) :
    ((Finset.range t).filter Odd).card = t / 2 := by
  classical
  have hset : (Finset.range t).filter Odd
      = (Finset.range (t / 2)).image (fun i => 2 * i + 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, hodd⟩
      obtain ⟨i, hi⟩ := hodd
      exact ⟨x / 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨by omega, ⟨i, rfl⟩⟩
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := by
    intro a b hab
    change 2 * a + 1 = 2 * b + 1 at hab
    omega
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- 坏条件的弧形式：`badCond5 M r ⟺ 5r < M ∨ 5(M−r) < M`。 -/
theorem badCond5_iff {M r : ℕ} :
    badCond5 M r ↔ 5 * r < M ∨ 5 * (M - r) < M := by
  unfold badCond5
  rcases le_total r (M - r) with h | h
  · rw [min_eq_left h]; omega
  · rw [min_eq_right h]; omega

/-- 模偶数不改变奇偶：`(x % n) % 2 = x % 2`（`n` 偶）。 -/
theorem mod_two_mod_of_even {x n : ℕ} (hn : Even n) : (x % n) % 2 = x % 2 := by
  have h := Nat.mod_add_div x n
  obtain ⟨k, hk⟩ := hn.mul_right (x / n)
  omega

/-- 互素乘法消去（`Nat.ModEq.cancel_left_div_gcd` 在 `gcd = 1` 时的形态）。 -/
theorem modEq_cancel_of_coprime {n c a b : ℕ} (hn : 0 < n) (h : Nat.Coprime c n)
    (hab : c * a ≡ c * b [MOD n]) : a ≡ b [MOD n] := by
  have h2 := Nat.ModEq.cancel_left_div_gcd hn hab
  rwa [Nat.gcd_comm n c, h, Nat.div_one] at h2

/-- 有限集上单射 + 保持范围 ⟹ 像为全集（满射性来源）。 -/
theorem image_range_eq_of_injOn {f : ℕ → ℕ} {n : ℕ}
    (hinj : Set.InjOn f (Finset.range n)) (hmaps : ∀ x < n, f x < n) :
    (Finset.range n).image f = Finset.range n := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨a, ha, rfl⟩ := hx
    exact hmaps a ha
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- **图样基数闭式（`v' = 1` 目标集）**：奇剩余中坏者的个数
`= 2·(((2W'+4)/5)/2)`（反射 `σ ↦ 2W'−σ` 把上弧对折到下弧，
下弧即奇数计数）。 -/
theorem bset5_one_card (W' : ℕ) :
    (Bset5 W' 1).card = 2 * (((2 * W' + 4) / 5) / 2) := by
  classical
  have hset : Bset5 W' 1 = (Finset.range (2 * W')).filter
      (fun σ => Odd σ ∧ badCond5 (2 * W') σ) := by
    ext σ
    rw [mem_Bset5]
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rwa [Nat.mul_one, Nat.mod_eq_of_lt h1] at h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, ?_⟩
      rwa [Nat.mul_one, Nat.mod_eq_of_lt h1]
  rw [hset]
  have hunion : (Finset.range (2 * W')).filter (fun σ => Odd σ ∧ badCond5 (2 * W') σ)
      = ((Finset.range (2 * W')).filter (fun σ => Odd σ ∧ 5 * σ < 2 * W'))
        ∪ ((Finset.range (2 * W')).filter
            (fun σ => Odd σ ∧ 5 * (2 * W' - σ) < 2 * W')) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases (badCond5_iff.mp h3) with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, badCond5_iff.mpr (Or.inl h3)⟩
      · exact ⟨h1, h2, badCond5_iff.mpr (Or.inr h3)⟩
  have hdisj : Disjoint ((Finset.range (2 * W')).filter
        (fun σ => Odd σ ∧ 5 * σ < 2 * W'))
      ((Finset.range (2 * W')).filter
        (fun σ => Odd σ ∧ 5 * (2 * W' - σ) < 2 * W')) := by
    rw [Finset.disjoint_left]
    intro σ hσ1 hσ2
    simp only [Finset.mem_filter] at hσ1 hσ2
    omega
  have hcardB : ((Finset.range (2 * W')).filter
        (fun σ => Odd σ ∧ 5 * (2 * W' - σ) < 2 * W')).card
      = ((Finset.range (2 * W')).filter
          (fun σ => Odd σ ∧ 5 * σ < 2 * W')).card := by
    refine Finset.card_bij' (i := fun σ _ => 2 * W' - σ) (j := fun σ _ => 2 * W' - σ)
      ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_range] at hσ ⊢
      obtain ⟨h1, h2, h3⟩ := hσ
      obtain ⟨a, ha⟩ := h2
      refine ⟨by omega, ⟨W' - a - 1, by omega⟩, h3⟩
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_range] at hσ ⊢
      obtain ⟨h1, h2, h3⟩ := hσ
      obtain ⟨a, ha⟩ := h2
      refine ⟨by omega, ⟨W' - a - 1, by omega⟩,
        by rw [Nat.sub_sub_self (le_of_lt h1)]; exact h3⟩
    · intro σ hσ
      simp only [Finset.mem_filter] at hσ
      exact Nat.sub_sub_self (le_of_lt (Finset.mem_range.mp hσ.1))
    · intro σ hσ
      simp only [Finset.mem_filter] at hσ
      exact Nat.sub_sub_self (le_of_lt (Finset.mem_range.mp hσ.1))
  have hcardA : ((Finset.range (2 * W')).filter
        (fun σ => Odd σ ∧ 5 * σ < 2 * W')).card = ((2 * W' + 4) / 5) / 2 := by
    have hsetA : (Finset.range (2 * W')).filter (fun σ => Odd σ ∧ 5 * σ < 2 * W')
        = (Finset.range ((2 * W' + 4) / 5)).filter Odd := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2, by omega⟩
    rw [hsetA, card_filter_odd_range]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardB, hcardA]
  omega

/-- **图样基数在互素乘法下不变**：`gcd(v', 2W') = 1` 时乘 `v'`
置换模 `2W'` 的剩余（消去律给单射、有限像给满射），故
`Bset5 W' v'` 与 `Bset5 W' 1` 等基数。 -/
theorem bset5_card_eq_of_coprime {W' v' : ℕ} (h : Nat.Coprime v' (2 * W')) :
    (Bset5 W' v').card = (Bset5 W' 1).card := by
  classical
  have hv'odd : Odd v' := by
    rcases Nat.even_or_odd v' with hev | hodd
    · exfalso
      obtain ⟨a, ha⟩ := hev
      have h2dvd : 2 ∣ Nat.gcd v' (2 * W') :=
        Nat.dvd_gcd ⟨a, by omega⟩ (dvd_mul_right 2 W')
      rw [h] at h2dvd
      omega
    · exact hodd
  have hinj : Set.InjOn (fun σ => (σ * v') % (2 * W')) (Finset.range (2 * W')) := by
    intro a ha b hb hab
    have ha' : a < 2 * W' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < 2 * W' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    have hEq : v' * a ≡ v' * b [MOD 2 * W'] := by
      show (v' * a) % (2 * W') = (v' * b) % (2 * W')
      rw [Nat.mul_comm v' a, Nat.mul_comm v' b]
      exact hab
    have hcan := modEq_cancel_of_coprime (n := 2 * W') (c := v')
      (by omega) h hEq
    have : a % (2 * W') = b % (2 * W') := hcan
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
  have himage := image_range_eq_of_injOn hinj
    (fun x hx => Nat.mod_lt _ (by omega : 0 < 2 * W'))
  refine Finset.card_bij (i := fun σ _ => (σ * v') % (2 * W')) ?_ ?_ ?_
  · intro σ hσ
    rw [mem_Bset5] at hσ ⊢
    obtain ⟨h1, h2, h3⟩ := hσ
    refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
    · have hp1 : ((σ * v') % (2 * W')) % 2 = (σ * v') % 2 :=
        mod_two_mod_of_even ⟨W', by ring⟩
      have hp2 : (σ * v') % 2 = 1 := by
        obtain ⟨a, ha⟩ := h2
        obtain ⟨b, hb⟩ := hv'odd
        have hprod : σ * v' = 2 * (2 * a * b + a + b) + 1 := by rw [ha, hb]; ring
        omega
      exact Nat.odd_iff.mpr (by rw [← hp2]; exact hp1)
    · rwa [Nat.mul_one, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < 2 * W'))]
  · intro a ha b hb hab
    rw [mem_Bset5] at ha hb
    exact hinj (Finset.mem_range.mpr ha.1) (Finset.mem_range.mpr hb.1) hab
  · intro τ hτ
    rw [mem_Bset5] at hτ
    obtain ⟨h1, h2, h3⟩ := hτ
    have hτ' : τ ∈ (Finset.range (2 * W')).image (fun σ => (σ * v') % (2 * W')) := by
      rw [himage]
      exact Finset.mem_range.mpr h1
    obtain ⟨σ, hσr, hστ⟩ := Finset.mem_image.mp hτ'
    change (σ * v') % (2 * W') = τ at hστ
    refine ⟨σ, ?_, hστ⟩
    rw [mem_Bset5]
    refine ⟨Finset.mem_range.mp hσr, ?_, ?_⟩
    · have hp1 : ((σ * v') % (2 * W')) % 2 = (σ * v') % 2 :=
        mod_two_mod_of_even ⟨W', by ring⟩
      have hp2 : (σ * v') % 2 = 1 := by
        rw [hστ] at hp1
        have hτ2 := Nat.odd_iff.mp h2
        omega
      have hoddprod : Odd (σ * v') := Nat.odd_iff.mpr hp2
      exact (Nat.odd_mul.mp hoddprod).1
    · rw [Nat.mul_one, Nat.mod_eq_of_lt h1] at h3
      rwa [← hστ] at h3

/-- **图样基数闭式（`v'` 奇）**：`B5 = 2·(((2W'+4)/5)/2)`，只依赖 `W'`。 -/
theorem bpat5_card_of_odd {W' v' : ℕ} (hodd : Odd v') (hcop : Nat.Coprime v' W') :
    (Bpat5 W' v').card = 2 * (((2 * W' + 4) / 5) / 2) := by
  have hcop2 : Nat.Coprime v' (2 * W') := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨?_, hcop⟩
    rw [Nat.coprime_comm, (Nat.prime_two).coprime_iff_not_dvd]
    intro hdvd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  rw [bpat5_card_eq, bset5_card_eq_of_coprime hcop2, bset5_one_card]

/-- **零层图样计数**：`#{y < W' : badCond5 W' y} = 2·((W'+4)/5) − 1`
（下弧 `5y < W'` 与反射弧各 `(W'+4)/5` 个，后者丢掉 `y = 0` 的像）。 -/
theorem bpat0_card (W' : ℕ) :
    ((Finset.range W').filter (fun y => badCond5 W' y)).card
      = 2 * ((W' + 4) / 5) - 1 := by
  classical
  rcases Nat.eq_zero_or_pos W' with h0 | hpos
  · subst h0
    simp
  have hunion : (Finset.range W').filter (fun y => badCond5 W' y)
      = ((Finset.range W').filter (fun y => 5 * y < W'))
        ∪ ((Finset.range W').filter (fun y => 5 * (W' - y) < W')) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (badCond5_iff.mp h2) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, badCond5_iff.mpr (Or.inl h2)⟩
      · exact ⟨h1, badCond5_iff.mpr (Or.inr h2)⟩
  have hdisj : Disjoint ((Finset.range W').filter (fun y => 5 * y < W'))
      ((Finset.range W').filter (fun y => 5 * (W' - y) < W')) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2
    omega
  have hcardA : ((Finset.range W').filter (fun y => 5 * y < W')).card
      = (W' + 4) / 5 := by
    have hsetA : (Finset.range W').filter (fun y => 5 * y < W')
        = Finset.range ((W' + 4) / 5) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hsetA, Finset.card_range]
  have hcardB : ((Finset.range W').filter (fun y => 5 * (W' - y) < W')).card
      = (W' + 4) / 5 - 1 := by
    have hsetB : (Finset.range W').filter (fun y => 5 * (W' - y) < W')
        = (((Finset.range W').filter (fun y => 5 * y < W')).erase 0).image
            (fun y => W' - y) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image,
        Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨W' - y, ⟨by omega, by omega, by omega⟩, by omega⟩
      · rintro ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
        refine ⟨by omega, by omega⟩
    have h0mem : (0 : ℕ) ∈ (Finset.range W').filter (fun y => 5 * y < W') := by
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hinjB : Set.InjOn (fun y => W' - y)
        (((Finset.range W').filter (fun y => 5 * y < W')).erase 0) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_range] at ha hb
      change W' - a = W' - b at hab
      omega
    rw [hsetB, Finset.card_image_of_injOn hinjB,
      Finset.card_erase_of_mem h0mem, hcardA]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
  have : 1 ≤ (W' + 4) / 5 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 5)]
    omega
  omega

/-- **奇剩余差论证**：`W'` 奇时，`(2a+1) ≡ (2b+1) [MOD W']` 且
`a, b < W'` 蕴含 `a = b`（差为偶数且被 `W'` 整除，故被 `2W'` 整除，
但差 `< 2W'`）。 -/
theorem eq_of_modEq_two_mul_add_one {W' a b : ℕ} (hW' : Odd W')
    (ha : a < W') (hb : b < W') (h : (2 * a + 1) ≡ (2 * b + 1) [MOD W']) :
    a = b := by
  have hcop2 : Nat.Coprime W' 2 := by
    rw [Nat.coprime_comm, (Nat.prime_two).coprime_iff_not_dvd]
    intro hdvd
    obtain ⟨a2, ha2⟩ := hW'
    omega
  rcases le_total a b with hle | hle
  · have hdvd : W' ∣ (2 * b + 1) - (2 * a + 1) :=
      (Nat.modEq_iff_dvd' (by omega : 2 * a + 1 ≤ 2 * b + 1)).mp h
    have hd2 : 2 ∣ (2 * b + 1) - (2 * a + 1) := ⟨b - a, by omega⟩
    have hmul := hcop2.mul_dvd_of_dvd_of_dvd hdvd hd2
    have hzero : (2 * b + 1) - (2 * a + 1) = 0 :=
      Nat.eq_zero_of_dvd_of_lt hmul (by omega)
    omega
  · have hdvd : W' ∣ (2 * a + 1) - (2 * b + 1) :=
      (Nat.modEq_iff_dvd' (by omega : 2 * b + 1 ≤ 2 * a + 1)).mp h.symm
    have hd2 : 2 ∣ (2 * a + 1) - (2 * b + 1) := ⟨a - b, by omega⟩
    have hmul := hcop2.mul_dvd_of_dvd_of_dvd hdvd hd2
    have hzero : (2 * a + 1) - (2 * b + 1) = 0 :=
      Nat.eq_zero_of_dvd_of_lt hmul (by omega)
    omega

/-- 坏条件在偶剩余上的约化：`badCond5 (2W') (2y) ⟺ badCond5 W' y`。 -/
theorem badCond5_two_mul {W' y : ℕ} (hy : y ≤ W') :
    badCond5 (2 * W') (2 * y) ↔ badCond5 W' y := by
  unfold badCond5
  have h1 : 2 * W' - 2 * y = 2 * (W' - y) := by omega
  rw [h1, Nat.mul_min_mul_left]
  omega

/-- **图样基数闭式（`v'` 偶）**：`B5 = 2·((W'+4)/5) − 1`，只依赖 `W'`
（剩余 `(2r+1)v' % 2W' = 2·(((2r+1)·(v'/2)) % W')`，而
`r ↦ ((2r+1)·(v'/2)) % W'` 是 `[0, W')` 的双射：奇剩余模 `W'`
互不相同（`W'` 奇）且乘互素元置换）。 -/
theorem bpat5_card_of_even {W' v' : ℕ} (hev : Even v') (hcop : Nat.Coprime v' W') :
    (Bpat5 W' v').card = 2 * ((W' + 4) / 5) - 1 := by
  classical
  obtain ⟨w, hw⟩ := hev
  have hv' : v' = 2 * w := by omega
  have hW'odd : Odd W' := by
    rcases Nat.even_or_odd W' with he | ho
    · exfalso
      obtain ⟨a, ha⟩ := he
      have h2dvd : 2 ∣ Nat.gcd v' W' :=
        Nat.dvd_gcd ⟨w, by omega⟩ ⟨a, by omega⟩
      rw [hcop] at h2dvd
      omega
    · exact ho
  have hW'pos : 0 < W' := by
    rcases Nat.eq_zero_or_pos W' with h0 | hpos
    · subst h0
      simp at hcop
      omega
    · exact hpos
  have hwcop : Nat.Coprime w W' :=
    hcop.coprime_dvd_left ⟨2, by rw [hv']; ring⟩
  have hkey : ∀ r : ℕ, ((2 * r + 1) * v') % (2 * W') = 2 * (((2 * r + 1) * w) % W') := by
    intro r
    have e1 : (2 * r + 1) * v' = 2 * ((2 * r + 1) * w) := by rw [hv']; ring
    rw [e1, Nat.mul_mod_mul_left]
  have hinj : Set.InjOn (fun r => ((2 * r + 1) * w) % W') (Finset.range W') := by
    intro a ha b hb hab
    have ha' : a < W' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < W' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    have hEq' : w * (2 * a + 1) ≡ w * (2 * b + 1) [MOD W'] := by
      rw [Nat.mul_comm w (2 * a + 1), Nat.mul_comm w (2 * b + 1)]
      exact hab
    have hcan := modEq_cancel_of_coprime hW'pos hwcop hEq'
    exact eq_of_modEq_two_mul_add_one hW'odd ha' hb' hcan

  have himage1 : (Finset.range W').image (fun r => (2 * r + 1) % W')
      = Finset.range W' := by
    apply image_range_eq_of_injOn _ (fun x _ => Nat.mod_lt _ hW'pos)
    intro a ha b hb hab
    have ha' : a < W' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < W' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    have hcan : (2 * a + 1) ≡ (2 * b + 1) [MOD W'] := hab
    exact eq_of_modEq_two_mul_add_one hW'odd ha' hb' hcan

  have himage2 : (Finset.range W').image (fun x => (x * w) % W')
      = Finset.range W' := by
    apply image_range_eq_of_injOn _ (fun x _ => Nat.mod_lt _ hW'pos)
    intro a ha b hb hab
    have ha' : a < W' := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < W' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    have hEq : w * a ≡ w * b [MOD W'] := by
      show (w * a) % W' = (w * b) % W'
      rw [Nat.mul_comm w a, Nat.mul_comm w b]
      exact hab
    have hcan := modEq_cancel_of_coprime hW'pos hwcop hEq
    have : a % W' = b % W' := hcan
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
  have hsurj : Set.SurjOn (fun r => ((2 * r + 1) * w) % W')
      (Finset.range W') ((Finset.range W').filter (fun y => badCond5 W' y)) := by
    intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have hy' : y ∈ (Finset.range W').image (fun x => (x * w) % W') := by
      rw [himage2]
      exact Finset.mem_range.mpr hy1
    obtain ⟨x, hxr, hx⟩ := Finset.mem_image.mp hy'
    have hx' : x ∈ (Finset.range W').image (fun r => (2 * r + 1) % W') := by
      rw [himage1]
      exact hxr
    obtain ⟨r, hrr, hr⟩ := Finset.mem_image.mp hx'
    change (2 * r + 1) % W' = x at hr
    change (x * w) % W' = y at hx
    refine ⟨r, hrr, ?_⟩
    show ((2 * r + 1) * w) % W' = y
    have e1 : (((2 * r + 1) % W') * w) % W' = ((2 * r + 1) * w) % W' :=
      (Nat.mod_modEq (2 * r + 1) W').mul_right w
    rw [← e1, hr, hx]
  rw [← bpat0_card W']
  refine Finset.card_bij (i := fun r _ => ((2 * r + 1) * w) % W') ?_ ?_ ?_
  · intro r hr
    rw [mem_Bpat5] at hr
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hW'pos, ?_⟩
    have hbad := hr.2
    rw [hkey] at hbad
    exact (badCond5_two_mul (le_of_lt (Nat.mod_lt _ hW'pos))).mp hbad
  · intro a ha b hb hab
    rw [mem_Bpat5] at ha hb
    exact hinj (Finset.mem_range.mpr ha.1) (Finset.mem_range.mpr hb.1) hab
  · intro y hy
    obtain ⟨r, hrr, hr⟩ := hsurj hy
    change ((2 * r + 1) * w) % W' = y at hr
    have hrW : r < W' := Finset.mem_range.mp (Finset.mem_coe.mp hrr)
    refine ⟨r, ?_, hr⟩
    rw [mem_Bpat5]
    refine ⟨hrW, ?_⟩
    rw [hkey]
    apply (badCond5_two_mul (le_of_lt (Nat.mod_lt _ hW'pos))).mpr
    rw [hr]
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2

/-- **图样基数闭式（合并形）**：互素时 `B5` 只依赖 `(W', v' % 2)`，
由两支闭式给出——K4-1d-L′ 的 288 格型表由此退化为 20 格读出。 -/
theorem bpat5_card_closed {W' v' : ℕ} (hcop : Nat.Coprime v' W') :
    (Bpat5 W' v').card
      = if Even v' then 2 * ((W' + 4) / 5) - 1 else 2 * (((2 * W' + 4) / 5) / 2) := by
  rcases Nat.even_or_odd v' with hev | hodd
  · rw [if_pos hev]
    exact bpat5_card_of_even hev hcop
  · rw [if_neg (Nat.not_even_iff_odd.mpr hodd)]
    exact bpat5_card_of_odd hodd hcop

end LonelyRunner
