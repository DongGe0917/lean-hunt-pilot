/-
# Lonely Runner — k=4 深缺陷的 mod 5 类结构（里程碑 11，K4-1b′ 的可形式化部分）

对应进展-11.md §2。深缺陷杀手（`W' = 5, e = −5`，里程碑 7 的
`e5Of_eq_neg_five_imp` 给出 `v'` 偶且与 5 互素）的模式坏集恒为
单点类 `{2}`（`(2r+1)v' ≡ 0 (mod 10)` ⟺ `r = 2`），故其在 `W` 层
的坏集**恰是 mod 5 类 2 的全部点**，与任何同伴的重叠恰为同伴在
类 2 上的计数。另一边，`5 ∤ W'` 的杀手（均匀同伴）在长 `5W'`
的联合模式上经中国剩余定理纤维计数（`gcd(5, W') = 1`，每类恰
一个代表元）给出五类计数全相等。推论：深缺陷 + 双同伴均匀
⟹ `ΣgE5 ≥ 0`，即此类构型不在 v4 残差支 (ii)/(iii) 中。探针
`notes/probe_m11.py` B1/B2/B4 与 `probe_m11e.py` E2 全量核对。
两同伴皆非均匀时的同时精确类覆盖仍是卡点 K4-1b′-L（进展-11 §2.3）。
-/

import LonelyRunner.K4Deep

namespace LonelyRunner

open Finset

/-- **深模式刻画**：`v'` 偶且与 5 互素时，`W' = 5` 的模式坏集
恒为 `{2}`（`r ∈ range 5` 上 `(2r+1)·v' % 10 = 0` ⟺ `r = 2`，
其余剩余 `∈ {2,4,6,8}` 使 `5·min ≥ 10`）。 -/
theorem bpat5_five_even {v' : ℕ} (hv : Even v') (hcop : Nat.Coprime v' 5) :
    Bpat5 5 v' = {2} := by
  have h5ndvd : ¬ 5 ∣ v' := by
    intro h5
    have h1 : Nat.gcd v' 5 = 1 := hcop
    have h := Nat.dvd_gcd h5 (dvd_refl 5)
    rw [h1] at h
    norm_num at h
  have hs : v' % 10 = 2 ∨ v' % 10 = 4 ∨ v' % 10 = 6 ∨ v' % 10 = 8 := by
    have h2 : (v' % 10) % 2 = 0 := by
      have h1 : (v' % 10) % 2 = v' % 2 :=
        Nat.mod_mod_of_dvd v' (by norm_num : 2 ∣ 10)
      rw [h1]
      exact Nat.even_iff.mp hv
    have h5 : (v' % 10) % 5 ≠ 0 := by
      have h1 : (v' % 10) % 5 = v' % 5 :=
        Nat.mod_mod_of_dvd v' (by norm_num : 5 ∣ 10)
      rw [h1]
      exact fun h => h5ndvd (Nat.dvd_of_mod_eq_zero h)
    have hlt : v' % 10 < 10 := Nat.mod_lt _ (by norm_num)
    omega
  have key : ∀ r : ℕ, ((2 * r + 1) * v') % 10
      = ((2 * r + 1) * (v' % 10)) % 10 := by
    intro r
    exact ((Nat.mod_modEq v' 10).mul_left (2 * r + 1)).symm
  have arith : ∀ (s r : ℕ), (s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 8) →
      ((r < 5 ∧ badCond5 10 (((2 * r + 1) * s) % 10)) ↔ r = 2) := by
    intro s r hs'
    rcases hs' with rfl | rfl | rfl | rfl <;>
      (by_cases hr : r < 5
       · interval_cases r <;> norm_num [badCond5]
       · constructor
         · rintro ⟨h1, -⟩; omega
         · intro h1; omega)
  ext r
  simp only [Bpat5, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  rw [key]
  exact arith (v' % 10) r hs

/-- **深缺陷坏集 = 类 2**：`W' = 5, e = −5` 的杀手在 `W` 层的坏集
恰为 `{m < W : m % 5 = 2}`（模式 `{2}` 经 `mem_badF5_mod` 提升）。 -/
theorem deep_badF5_eq_class_two {W v : ℕ} (hW : 0 < W) (hWp : W / v.gcd W = 5)
    (he : e5Of W v = -5) :
    BadF5 W v = (Finset.range W).filter (fun m => m % 5 = 2) := by
  obtain ⟨-, hv'⟩ := e5Of_eq_neg_five_imp hW he
  have hcop : Nat.Coprime (v / v.gcd W) 5 := by
    have h : Nat.Coprime (v / v.gcd W) (W / v.gcd W) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v hW)
    rwa [hWp] at h
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  rw [mem_badF5_mod hW, hWp, bpat5_five_even hv' hcop]
  simp only [Finset.mem_singleton]

/-- **深重叠 = 同伴的类 2 计数**：深缺陷杀手与任何同伴 `u` 的重叠
基数恰为 `BadF5 W u` 中落在 mod 5 类 2 的点数。 -/
theorem deep_overlap_eq_class_count {W v u : ℕ} (hW : 0 < W)
    (hWp : W / v.gcd W = 5) (he : e5Of W v = -5) :
    (BadF5 W v ∩ BadF5 W u).card
      = ((BadF5 W u).filter (fun m => m % 5 = 2)).card := by
  rw [deep_badF5_eq_class_two hW hWp he]
  congr 1
  ext m
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨-, hm5⟩, hu⟩
    exact ⟨hu, hm5⟩
  · rintro ⟨hu, hm5⟩
    exact ⟨⟨(mem_badF5.mp hu).1, hm5⟩, hu⟩

/-- **CRT 类纤维**：`gcd(W', 5) = 1` 时，长 `5W'` 的联合模式上
「`% W' ∈ P` 且 `% 5 = c`」的点数恰为 `|P|`（每个模式类恰一个
代表元：`x₀ = p + W'·t₀`，`t₀` 由 `W'` 的模 5 逆元构造，
唯一性由同一逆元消去）。 -/
theorem card_filter_class_pattern {W' : ℕ} (hW' : 0 < W') (hcop : Nat.Coprime W' 5)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p < W') (c : ℕ) (hc : c < 5) :
    ((Finset.range (5 * W')).filter (fun x => x % W' ∈ P ∧ x % 5 = c)).card
      = P.card := by
  classical
  have hW'5 : W' % 5 ≠ 0 := by
    intro h
    have h5 : 5 ∣ W' := Nat.dvd_of_mod_eq_zero h
    have h1 : Nat.gcd W' 5 = 1 := hcop
    have h2 := Nat.dvd_gcd h5 (dvd_refl 5)
    rw [h1] at h2
    norm_num at h2
  obtain ⟨s, hs⟩ : ∃ s, (W' * s) % 5 = 1 := by
    have h5 : W' % 5 = 1 ∨ W' % 5 = 2 ∨ W' % 5 = 3 ∨ W' % 5 = 4 := by omega
    rcases h5 with h | h | h | h
    · exact ⟨1, by rw [Nat.mul_mod, h]⟩
    · exact ⟨3, by rw [Nat.mul_mod, h]⟩
    · exact ⟨2, by rw [Nat.mul_mod, h]⟩
    · exact ⟨4, by rw [Nat.mul_mod, h]⟩
  have hsEq : W' * s ≡ 1 [MOD 5] := by
    show (W' * s) % 5 = 1 % 5
    rw [hs, Nat.mod_eq_of_lt (by norm_num : 1 < 5)]
  set S := (Finset.range (5 * W')).filter (fun x => x % W' ∈ P ∧ x % 5 = c) with hS
  have hmaps : Set.MapsTo (fun x => x % W') ↑S ↑P := by
    intro x hx
    rw [Finset.mem_coe, hS, Finset.mem_filter] at hx
    exact Finset.mem_coe.mpr hx.2.1
  have hfiber : ∀ p ∈ P, (S.filter (fun x => x % W' = p)).card = 1 := by
    intro p hp
    have hpW : p < W' := hP p hp
    set t₀ := ((c + 5 - p % 5) * s) % 5 with ht₀def
    set x₀ := p + W' * t₀ with hx₀def
    have ht₀lt : t₀ < 5 := Nat.mod_lt _ (by norm_num)
    have hx₀W' : x₀ % W' = p := by
      rw [hx₀def, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpW]
    have hx₀5 : x₀ % 5 = c := by
      have hA : (W' * t₀) ≡ (c + 5 - p % 5) [MOD 5] := by
        have h1 : t₀ ≡ (c + 5 - p % 5) * s [MOD 5] := by
          rw [ht₀def]; exact Nat.mod_modEq _ _
        have h2 := h1.mul_left W'
        have h3 : W' * ((c + 5 - p % 5) * s) = (W' * s) * (c + 5 - p % 5) := by ring
        have h5 := hsEq.mul_right (c + 5 - p % 5)
        rw [Nat.one_mul] at h5
        have h5' : W' * ((c + 5 - p % 5) * s) ≡ (c + 5 - p % 5) [MOD 5] := by
          rw [h3]; exact h5
        exact h2.trans h5'
      have hB : (p + W' * t₀) ≡ (c + 5 * (1 + p / 5)) [MOD 5] := by
        have hC : p + (c + 5 - p % 5) = c + 5 * (1 + p / 5) := by
          have h := Nat.div_add_mod p 5
          omega
        rw [← hC]
        exact hA.add_left p
      have hB' : (p + W' * t₀) % 5 = (c + 5 * (1 + p / 5)) % 5 := hB
      rw [hx₀def, hB', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
    have hx₀lt : x₀ < 5 * W' := by
      have h1 : W' * t₀ ≤ W' * 4 := Nat.mul_le_mul (le_refl W') (by omega : t₀ ≤ 4)
      rw [hx₀def]
      omega
    rw [Finset.card_eq_one]
    refine ⟨x₀, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, hS, Finset.mem_range]
    constructor
    · rintro ⟨⟨hxlt, -, hx5⟩, hxmod⟩
      have hxd : x = p + W' * (x / W') := by
        have h := Nat.div_add_mod x W'
        rw [hxmod] at h
        omega
      have htlt : x / W' < 5 := by
        by_contra hcon
        push_neg at hcon
        have h1 : W' * 5 ≤ W' * (x / W') := Nat.mul_le_mul (le_refl W') hcon
        have h2 := Nat.div_add_mod x W'
        omega
      have hsum : (p + W' * (x / W')) ≡ (p + W' * t₀) [MOD 5] := by
        show (p + W' * (x / W')) % 5 = (p + W' * t₀) % 5
        rw [← hxd, hx5, ← hx₀def, hx₀5]
      have e1 : W' * (x / W') ≡ W' * t₀ [MOD 5] := Nat.ModEq.add_left_cancel' p hsum
      have e2 := e1.mul_right s
      have e3 : (x / W') * (W' * s) ≡ t₀ * (W' * s) [MOD 5] := by
        have r1 : (W' * (x / W')) * s = (x / W') * (W' * s) := by ring
        have r2 : (W' * t₀) * s = t₀ * (W' * s) := by ring
        rwa [r1, r2] at e2
      have e4 : (x / W') ≡ t₀ [MOD 5] := by
        have g1 := hsEq.mul_left (x / W')
        have g2 := hsEq.mul_left t₀
        rw [Nat.mul_one] at g1 g2
        exact g1.symm.trans (e3.trans g2)
      have hteq : x / W' = t₀ := by
        have h : (x / W') % 5 = t₀ % 5 := e4
        rwa [Nat.mod_eq_of_lt htlt, Nat.mod_eq_of_lt ht₀lt] at h
      rw [hxd, hteq, ← hx₀def]
    · intro hx
      rw [hx]
      exact ⟨⟨hx₀lt, by rwa [hx₀W'], hx₀5⟩, hx₀W'⟩
  calc S.card = ∑ p ∈ P, (S.filter (fun x => x % W' = p)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _p ∈ P, 1 := Finset.sum_congr rfl hfiber
    _ = P.card := (Finset.card_eq_sum_ones P).symm

/-- **均匀同伴的类计数**：`5 ∣ W` 且 `5 ∤ W'` 时，杀手坏集在每个
mod 5 类上的点数恰为总坏点数的五分之一（`5 · cnt = |Bad|`）：
联合模式 `5W'` 上 CRT 纤维（`card_filter_class_pattern`）经
`card_filter_mod_fiber_gen` 提升到 `W` 层。 -/
theorem class_count_mul_five_of_not_dvd_five {W v : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (h5 : ¬ 5 ∣ (W / v.gcd W)) (c : ℕ) (hc : c < 5) :
    5 * ((BadF5 W v).filter (fun m => m % 5 = c)).card = (BadF5 W v).card := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'def
  set v' := v / g with hv'def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v W)) hgpos
  have hprime : Nat.Prime 5 := Nat.prime_five
  have hcop5 : Nat.Coprime W' 5 :=
    Nat.coprime_comm.mpr ((Nat.Prime.coprime_iff_not_dvd hprime).mpr h5)
  have h5g : 5 ∣ g := by
    have h2 : g * W' = W := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
    have h1 : 5 ∣ g * W' := by rw [h2]; exact h5W
    exact (Nat.coprime_comm.mp hcop5).dvd_of_dvd_mul_right h1
  have hset : BadF5 W v = (Finset.range W).filter
      (fun m => m % W' ∈ Bpat5 W' v') := by
    ext m
    have e1 : (m ∈ BadF5 W v) ↔ (m < W ∧ m % W' ∈ Bpat5 W' v') :=
      mem_badF5_mod hW
    rw [e1]
    simp only [Finset.mem_filter, Finset.mem_range]
  have hW_eq : W = (g / 5) * (5 * W') := by
    have h1 : g * W' = W := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
    have h2 : 5 * (g / 5) = g := Nat.mul_div_cancel' h5g
    calc W = g * W' := h1.symm
      _ = (5 * (g / 5)) * W' := by rw [h2]
      _ = (g / 5) * (5 * W') := by ring
  have hcard1 : ((Finset.range W).filter
        (fun m => m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)).card
      = (g / 5) * (Bpat5 W' v').card := by
    have hQ : ∀ m : ℕ, (m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)
        ↔ ((m % (5 * W')) % W' ∈ Bpat5 W' v' ∧ (m % (5 * W')) % 5 = c) := by
      intro m
      rw [Nat.mod_mod_of_dvd m (show W' ∣ 5 * W' from ⟨5, by ring⟩),
        Nat.mod_mod_of_dvd m (show 5 ∣ 5 * W' from ⟨W', by ring⟩)]
    have hset3 : (Finset.range W).filter (fun m => m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)
        = (Finset.range W).filter (fun m => (fun x => x % W' ∈ Bpat5 W' v'
            ∧ x % 5 = c) (m % (5 * W'))) := by
      apply Finset.filter_congr
      intro m _
      exact hQ m
    have hstep : ((Finset.range ((g / 5) * (5 * W'))).filter
        (fun m => (fun x => x % W' ∈ Bpat5 W' v' ∧ x % 5 = c)
          (m % (5 * W')))).card
        = (g / 5) * ((Finset.range (5 * W')).filter
            (fun x => x % W' ∈ Bpat5 W' v' ∧ x % 5 = c)).card :=
      card_filter_mod_fiber_gen (P := fun x => x % W' ∈ Bpat5 W' v' ∧ x % 5 = c)
        (n := 5 * W') (Nat.mul_pos (by norm_num) hW'pos) (g / 5)
    rw [hset3, hW_eq, hstep]
    congr 1
    exact card_filter_class_pattern hW'pos hcop5 _
      (fun p hp => (mem_Bpat5.mp hp).1) c hc
  have hcardBad : (BadF5 W v).card = g * (Bpat5 W' v').card := by
    have e1 : (BadF5 W v).card = g * (Bset5 W' v').card := badF5_card_eq W v hW
    rw [e1, bpat5_card_eq]
  calc 5 * ((BadF5 W v).filter (fun m => m % 5 = c)).card
      = 5 * ((Finset.range W).filter
          (fun m => m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)).card := by
        rw [hset, Finset.filter_filter]
    _ = 5 * ((g / 5) * (Bpat5 W' v').card) := by rw [hcard1]
    _ = (5 * (g / 5)) * (Bpat5 W' v').card := by ring
    _ = g * (Bpat5 W' v').card := by rw [Nat.mul_div_cancel' h5g]
    _ = (BadF5 W v).card := hcardBad.symm

/-- **深缺陷 + 双均匀同伴 ⟹ 总缺陷非负**：`K4FailEq` 下深缺陷杀手
（`e₀ = −5`）的两同伴皆均匀（`5 ∤ W'`）时 `ΣgE5 ≥ 0`。机制：
`Ω(深, u) = cnt_u(2) = |Bad_u|/5`（深坏集 = 类 2 + CRT 均匀），
`R ≥ Ω(深,1) + Ω(深,2)`，与 `5|Bad_u| = 2W + g_u e_u`、
`g₁e₁ + g₂e₂ = 5R`（`fail_deep_accomp`）联立得 `5R ≥ W`。 -/
theorem fail_deep_sum_nonneg_of_uniform {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5) (hEq : K4FailEq W v₀ v₁ v₂)
    (h51 : ¬ 5 ∣ (W / v₁.gcd W)) (h52 : ¬ 5 ∣ (W / v₂.gcd W)) :
    0 ≤ (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
      + (v₂.gcd W : ℤ) * e5Of W v₂ := by
  have hO1 : ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ)
      = ((BadF5 W v₁).filter (fun m => m % 5 = 2)).card := by
    exact_mod_cast deep_overlap_eq_class_count hW hWp he (u := v₁)
  have hO2 : ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ)
      = ((BadF5 W v₂).filter (fun m => m % 5 = 2)).card := by
    exact_mod_cast deep_overlap_eq_class_count hW hWp he (u := v₂)
  have hU1 : (5 : ℤ) * ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ)
      = (BadF5 W v₁).card := by
    rw [hO1]
    exact_mod_cast class_count_mul_five_of_not_dvd_five hW h5W h51 2 (by norm_num)
  have hU2 : (5 : ℤ) * ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ)
      = (BadF5 W v₂).card := by
    rw [hO2]
    exact_mod_cast class_count_mul_five_of_not_dvd_five hW h5W h52 2 (by norm_num)
  have hB1 := five_mul_badF5_card hW (v := v₁)
  have hB2 := five_mul_badF5_card hW (v := v₂)
  have hg0 : (v₀.gcd W : ℤ) * 5 = (W : ℤ) := by
    have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)
    rw [hWp] at h
    exact_mod_cast h
  have hle : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
      ≤ ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) := by
    exact_mod_cast (triple_card_le_pair).2.2
  unfold K4FailEq at hEq
  rw [he] at hEq
  rw [he]
  omega

end LonelyRunner
