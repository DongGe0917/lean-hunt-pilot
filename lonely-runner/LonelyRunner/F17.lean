/-
# Lonely Runner — F17：K2-iii 恒等式的形式化（里程碑 6）

进展-05 §3 的 F17 路线三步全部落地：

- **第一步（双模 CRT 纤维计数）** `overlap_card_eq_sum`：交叠基数
  `Ω = (W/Λ) · Σ_{c<d'} |P_a^c| · |P_b^c|`，其中 `Λ = lcm(W_a', W_b')`、
  `d' = gcd(W_a', W_b')`，`P_v^c` 为 `Bpat` 在模 `d'` 类 `c` 上的纤维。
  CRT 侧只用单射 + 相容对计数（`|相容对| = Λ`）推出满射，不构造显式逆。
- **第二步（B 侧类计数恒常）** `bfiber_const`：`e_b = 0` 的杀手满足
  `|P_b^c| = W_b'/(2d')` 对一切 `c < d'`（输送双射 + 两条坏弧的类计数）。
- **第三步（组装）** `two_mul_overlap_eq_badF_card`：与 `e = 0` 杀手配对时
  `2Ω = |BadF W a|`（即进展-05 §2.2 的 `Ω = W(W_a'+1)/(4W_a')` 的交叉相乘形）；
  配合 `antipodal_fail_iff` 得 `not_antipodal_fail_of_k2iii`：
  `W_a' ≠ 1` 时 K2-iii 构型不对径失败。
- **主定理 v3**：`core_lonely_v3` 的排除假设收窄到残差 `¬K2iiiResidual`
  （K2-iii 且 `W_a' = 1`）；`h2_3_outside_gaps_v3` / `h2_3_of_gapfree_v3`
  在 H2_3 语境下用锚最大性 discharge 残差，**不再带任何排除假设**。
-/

import LonelyRunner.Upgrade

namespace LonelyRunner

open Finset

/-! ## 纤维定义与基础计数 -/

/-- 模 `d'` 类 `c` 上的坏图样纤维 `P_v^c`（进展-05 §2.1）。 -/
def Pfiber (W' v' d' c : ℕ) : Finset ℕ :=
  (Bpat W' v').filter (fun r => r % d' = c)

theorem mem_Pfiber {W' v' d' c r : ℕ} :
    r ∈ Pfiber W' v' d' c ↔ r ∈ Bpat W' v' ∧ r % d' = c := by
  simp [Pfiber, Finset.mem_filter]

/-- 类计数：`d ∣ n` 时 `[0, n)` 中 `j % d = c`（`c < d`）的元素恰 `n / d` 个。 -/
theorem card_filter_mod_eq {d n c : ℕ} (hd : 0 < d) (hc : c < d) (hdn : d ∣ n) :
    ((Finset.range n).filter (fun j => j % d = c)).card = n / d := by
  classical
  obtain ⟨q, rfl⟩ := hdn
  have hset : (Finset.range (d * q)).filter (fun j => j % d = c)
      = (Finset.range q).image (fun t => c + t * d) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hj, hjc⟩
      refine ⟨j / d, Nat.div_lt_of_lt_mul hj, ?_⟩
      have h := Nat.div_add_mod j d
      rw [hjc] at h
      rw [Nat.mul_comm (j / d) d]
      omega
    · rintro ⟨t, ht, rfl⟩
      constructor
      · have h1 : c + t * d < (t + 1) * d := by
          rw [show (t + 1) * d = d + t * d by ring]
          exact Nat.add_lt_add_right hc (t * d)
        have h2 : (t + 1) * d ≤ d * q := by
          rw [Nat.mul_comm (t + 1) d]
          exact Nat.mul_le_mul_left d (by omega : t + 1 ≤ q)
        omega
      · have e : c + t * d = c + d * t := by ring
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  rw [hset, Finset.card_image_of_injOn, Finset.card_range,
    Nat.mul_div_cancel_left q hd]
  intro a _ b _ hab
  simp only at hab
  have h2 : a * d = b * d := by omega
  exact Nat.mul_right_cancel hd h2

/-- 奇数取模：`(2j+1) % (2d) = 2(j % d) + 1`。 -/
theorem odd_mod_two_mul {j d : ℕ} (hd : 0 < d) :
    (2 * j + 1) % (2 * d) = 2 * (j % d) + 1 := by
  have hdecomp : 2 * j + 1 = (2 * (j % d) + 1) + (2 * d) * (j / d) := by
    have h := Nat.div_add_mod j d
    have h2 : (2 * d) * (j / d) = 2 * (d * (j / d)) := by ring
    rw [h2]
    omega
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have := Nat.mod_lt j hd
  omega

/-! ## CRT 单射与相容对计数 -/

/-- CRT 单射（差版）：同余于两个模且差小于 `lcm` 则差为零。 -/
private theorem sub_eq_of_congr {A B x y : ℕ} (hyx : y ≤ x)
    (h1 : x % A = y % A) (h2 : x % B = y % B)
    (hx : x - y < Nat.lcm A B) : x = y := by
  have hdA : A ∣ x - y := (Nat.modEq_iff_dvd' hyx).mp h1.symm
  have hdB : B ∣ x - y := (Nat.modEq_iff_dvd' hyx).mp h2.symm
  have hd : Nat.lcm A B ∣ x - y := Nat.lcm_dvd hdA hdB
  have h0 : x - y = 0 := by
    rcases Nat.eq_zero_or_pos (x - y) with h | h
    · exact h
    · have hle := Nat.le_of_dvd h hd
      omega
  omega

/-- CRT 单射：`m ↦ (m % A, m % B)` 在 `[0, lcm A B)` 上单射。 -/
theorem crt_inj {A B m₁ m₂ : ℕ} (hm₁ : m₁ < Nat.lcm A B) (hm₂ : m₂ < Nat.lcm A B)
    (h1 : m₁ % A = m₂ % A) (h2 : m₁ % B = m₂ % B) : m₁ = m₂ := by
  rcases le_total m₂ m₁ with hle | hle
  · exact sub_eq_of_congr hle h1 h2 (by omega)
  · exact (sub_eq_of_congr hle h1.symm h2.symm (by omega)).symm

/-- 相容对计数：`{(r, s) ∈ [0,A) × [0,B) : r % d' = s % d'}` 的基数 `= lcm A B`
（`d' = gcd A B`）。 -/
theorem card_compatible_pairs {A B : ℕ} (hA : 0 < A) (hB : 0 < B) :
    ((Finset.range A ×ˢ Finset.range B).filter
      (fun p => p.1 % Nat.gcd A B = p.2 % Nat.gcd A B)).card
      = Nat.lcm A B := by
  classical
  set d := Nat.gcd A B with hd
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left B hA
  set S := (Finset.range A ×ˢ Finset.range B).filter
    (fun p => p.1 % d = p.2 % d) with hS
  have hmaps : (S : Set (ℕ × ℕ)).MapsTo (fun p => p.1 % d) (Finset.range d) := by
    intro p hp
    rw [Finset.mem_coe, hS, Finset.mem_filter] at hp
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt _ hdpos
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ c ∈ Finset.range d,
      (S.filter (fun p => p.1 % d = c)).card = (A / d) * (B / d) := by
    intro c hc
    rw [Finset.mem_range] at hc
    have hset : S.filter (fun p => p.1 % d = c)
        = ((Finset.range A).filter (fun r => r % d = c))
          ×ˢ ((Finset.range B).filter (fun r => r % d = c)) := by
      ext p
      simp only [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨⟨hpA, hpB⟩, hpcd⟩, hpc⟩
        refine ⟨⟨hpA, hpc⟩, hpB, ?_⟩
        rw [← hpcd]
        exact hpc
      · rintro ⟨⟨hpA, hpc⟩, hpB, hpc2⟩
        exact ⟨⟨⟨hpA, hpB⟩, hpc.trans hpc2.symm⟩, hpc⟩
    rw [hset, Finset.card_product, card_filter_mod_eq hdpos hc (Nat.gcd_dvd_left A B),
      card_filter_mod_eq hdpos hc (Nat.gcd_dvd_right A B)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e1 : d * (A / d) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have e2 : d * (B / d) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have hgl : d * Nat.lcm A B = A * B := Nat.gcd_mul_lcm A B
  have hkey : d * (d * ((A / d) * (B / d))) = d * Nat.lcm A B := by
    have e : d * (d * ((A / d) * (B / d))) = (d * (A / d)) * (d * (B / d)) := by ring
    rw [e, e1, e2, hgl]
  exact Nat.mul_left_cancel hdpos hkey

/-- **F17 第一步（内层）**：一个 `lcm` 周期内的交叠计数
`= Σ_{c<d'} |P_a^c| · |P_b^c|`（CRT 双射由单射 + 相容对计数推出满射）。 -/
theorem card_filter_antipodal_period {W a b : ℕ} (hW : 0 < W) :
    ((Finset.range (Nat.lcm (W / a.gcd W) (W / b.gcd W))).filter
      (fun m => (m % (W / a.gcd W)) ∈ Bpat (W / a.gcd W) (a / a.gcd W)
        ∧ (m % (W / b.gcd W)) ∈ Bpat (W / b.gcd W) (b / b.gcd W))).card
      = ∑ c ∈ Finset.range (Nat.gcd (W / a.gcd W) (W / b.gcd W)),
          (Pfiber (W / a.gcd W) (a / a.gcd W)
            (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card
          * (Pfiber (W / b.gcd W) (b / b.gcd W)
            (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card := by
  classical
  set A' := W / a.gcd W with hA'd
  set B' := W / b.gcd W with hB'd
  set d := Nat.gcd A' B' with hdd
  set Λ := Nat.lcm A' B' with hΛd
  have hA'pos : 0 < A' := Nat.div_pos (Nat.gcd_le_right a hW) (Nat.gcd_pos_of_pos_right a hW)
  have hB'pos : 0 < B' := Nat.div_pos (Nat.gcd_le_right b hW) (Nat.gcd_pos_of_pos_right b hW)
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left B' hA'pos
  set S := (Finset.range Λ).filter
    (fun m => (m % A') ∈ Bpat A' (a / a.gcd W) ∧ (m % B') ∈ Bpat B' (b / b.gcd W)) with hSd
  have hmaps : (S : Set ℕ).MapsTo (fun m => m % d) (Finset.range d) := by
    intro m hm
    rw [Finset.mem_coe, hSd, Finset.mem_filter] at hm
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt _ hdpos
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_range] at hc
  -- 相容对全集与 φ 的像相等（单射 + 基数相等）
  set φ : ℕ → ℕ × ℕ := fun m => (m % A', m % B') with hφd
  set Compat := ((Finset.range A' ×ˢ Finset.range B').filter
    (fun p => p.1 % d = p.2 % d)) with hCd
  have hφinj : Set.InjOn φ (Finset.range Λ) := by
    intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
    have h12 : m₁ % A' = m₂ % A' ∧ m₁ % B' = m₂ % B' := Prod.ext_iff.mp h
    exact crt_inj hm₁ hm₂ h12.1 h12.2
  have hsub : (Finset.range Λ).image φ ⊆ Compat := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    rw [Finset.mem_range] at hm
    rw [hCd, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨Nat.mod_lt _ hA'pos, Nat.mod_lt _ hB'pos⟩, ?_⟩
    have e1 : (m % A') % d = m % d := Nat.mod_mod_of_dvd m (Nat.gcd_dvd_left A' B')
    have e2 : (m % B') % d = m % d := Nat.mod_mod_of_dvd m (Nat.gcd_dvd_right A' B')
    rw [e1, e2]
  have hcardim : ((Finset.range Λ).image φ).card = Λ := by
    rw [Finset.card_image_of_injOn hφinj, Finset.card_range]
  have hcompat : Compat.card = Λ := by
    rw [hCd]
    show ((Finset.range A' ×ˢ Finset.range B').filter
      (fun p => p.1 % Nat.gcd A' B' = p.2 % Nat.gcd A' B')).card = Λ
    rw [card_compatible_pairs hA'pos hB'pos]
  have hCeq : (Finset.range Λ).image φ = Compat :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq (hcompat.trans hcardim.symm))
  -- 纤维基数 = 两 Pfiber 基数之积
  have hbij : (S.filter (fun m => m % d = c)).card
      = ((Pfiber A' (a / a.gcd W) d c) ×ˢ (Pfiber B' (b / b.gcd W) d c)).card := by
    apply Finset.card_bij (i := fun m _ => (m % A', m % B'))
    · intro m hm
      rw [Finset.mem_filter, hSd, Finset.mem_filter] at hm
      obtain ⟨⟨hmΛ, hmA, hmB⟩, hmc⟩ := hm
      rw [Finset.mem_product, mem_Pfiber, mem_Pfiber]
      refine ⟨⟨hmA, ?_⟩, hmB, ?_⟩
      · have e : (m % A') % d = m % d := Nat.mod_mod_of_dvd m (Nat.gcd_dvd_left A' B')
        rw [e]
        exact hmc
      · have e : (m % B') % d = m % d := Nat.mod_mod_of_dvd m (Nat.gcd_dvd_right A' B')
        rw [e]
        exact hmc
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_filter, hSd, Finset.mem_filter] at hm₁ hm₂
      have h12 : m₁ % A' = m₂ % A' ∧ m₁ % B' = m₂ % B' := Prod.ext_iff.mp h
      exact crt_inj (Finset.mem_range.mp hm₁.1.1) (Finset.mem_range.mp hm₂.1.1) h12.1 h12.2
    · intro p hp
      rw [Finset.mem_product, mem_Pfiber, mem_Pfiber] at hp
      obtain ⟨⟨hpA, hpcA⟩, hpB, hpcB⟩ := hp
      have hpC : p ∈ Compat := by
        rw [hCd, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨⟨(mem_Bpat.mp hpA).1, (mem_Bpat.mp hpB).1⟩, hpcA.trans hpcB.symm⟩
      rw [← hCeq] at hpC
      rw [Finset.mem_image] at hpC
      obtain ⟨m, hm, hmφ⟩ := hpC
      rw [Finset.mem_range] at hm
      have hmA' : m % A' = p.1 := congrArg Prod.fst hmφ
      have hmB' : m % B' = p.2 := congrArg Prod.snd hmφ
      have hmS : m ∈ S.filter (fun m => m % d = c) := by
        rw [Finset.mem_filter, hSd, Finset.mem_filter]
        refine ⟨⟨Finset.mem_range.mpr hm, ?_, ?_⟩, ?_⟩
        · rw [hmA']; exact hpA
        · rw [hmB']; exact hpB
        · have e : (m % A') % d = m % d := Nat.mod_mod_of_dvd m (Nat.gcd_dvd_left A' B')
          rw [← e, hmA']
          exact hpcA
      exact ⟨m, hmS, hmφ⟩
  rw [hbij, Finset.card_product]

/-- **F17 第一步**：交叠基数的 CRT 纤维分解
`Ω = (W/Λ) · Σ_{c<d'} |P_a^c| · |P_b^c|`。 -/
theorem overlap_card_eq_sum {W a b : ℕ} (hW : 0 < W) :
    (BadF W a ∩ BadF W b).card
      = (W / Nat.lcm (W / a.gcd W) (W / b.gcd W))
        * ∑ c ∈ Finset.range (Nat.gcd (W / a.gcd W) (W / b.gcd W)),
            (Pfiber (W / a.gcd W) (a / a.gcd W)
              (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card
            * (Pfiber (W / b.gcd W) (b / b.gcd W)
              (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card := by
  classical
  set A' := W / a.gcd W with hA'd
  set B' := W / b.gcd W with hB'd
  set d := Nat.gcd A' B' with hdd
  set Λ := Nat.lcm A' B' with hΛd
  have hA'pos : 0 < A' := Nat.div_pos (Nat.gcd_le_right a hW) (Nat.gcd_pos_of_pos_right a hW)
  have hB'pos : 0 < B' := Nat.div_pos (Nat.gcd_le_right b hW) (Nat.gcd_pos_of_pos_right b hW)
  have hΛpos : 0 < Λ := by
    rw [hΛd]
    rcases Nat.eq_zero_or_pos (Nat.lcm A' B') with h | h
    · have hgl := Nat.gcd_mul_lcm A' B'
      rw [h, Nat.mul_zero] at hgl
      exact absurd hgl.symm (Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hA'pos)
        (Nat.pos_iff_ne_zero.mp hB'pos))
    · exact h
  have hA'dvd : A' ∣ W := by
    rw [hA'd]
    exact ⟨a.gcd W, (Nat.div_mul_cancel (Nat.gcd_dvd_right a W)).symm⟩
  have hB'dvd : B' ∣ W := by
    rw [hB'd]
    exact ⟨b.gcd W, (Nat.div_mul_cancel (Nat.gcd_dvd_right b W)).symm⟩
  have hΛdvd : Λ ∣ W := by
    rw [hΛd]
    exact Nat.lcm_dvd hA'dvd hB'dvd
  have hset : BadF W a ∩ BadF W b
      = (Finset.range W).filter (fun m => (m % A') ∈ Bpat A' (a / a.gcd W)
          ∧ (m % B') ∈ Bpat B' (b / b.gcd W)) := by
    ext m
    rw [hA'd, hB'd]
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range, mem_badF_mod hW]
    tauto
  have hper := card_filter_mod_fiber_gen
    (P := fun r => (r % A') ∈ Bpat A' (a / a.gcd W) ∧ (r % B') ∈ Bpat B' (b / b.gcd W))
    hΛpos (W / Λ)
  rw [Nat.div_mul_cancel hΛdvd] at hper
  have hfilter : (Finset.range W).filter (fun m => (m % A') ∈ Bpat A' (a / a.gcd W)
        ∧ (m % B') ∈ Bpat B' (b / b.gcd W))
      = (Finset.range W).filter (fun m => (fun r => (r % A') ∈ Bpat A' (a / a.gcd W)
          ∧ (r % B') ∈ Bpat B' (b / b.gcd W)) (m % Λ)) := by
    apply Finset.filter_congr
    intro m _
    show (m % A') ∈ Bpat A' (a / a.gcd W) ∧ (m % B') ∈ Bpat B' (b / b.gcd W)
      ↔ ((m % Λ) % A') ∈ Bpat A' (a / a.gcd W) ∧ ((m % Λ) % B') ∈ Bpat B' (b / b.gcd W)
    rw [hΛd, Nat.mod_mod_of_dvd m (Nat.dvd_lcm_left A' B'),
      Nat.mod_mod_of_dvd m (Nat.dvd_lcm_right A' B')]
  have hinner : ((Finset.range Λ).filter
        (fun m => (m % A') ∈ Bpat A' (a / a.gcd W)
          ∧ (m % B') ∈ Bpat B' (b / b.gcd W))).card
      = ∑ c ∈ Finset.range d, (Pfiber A' (a / a.gcd W) d c).card
          * (Pfiber B' (b / b.gcd W) d c).card := by
    rw [hΛd, hdd, hA'd, hB'd]
    exact card_filter_antipodal_period hW
  rw [hset, hfilter, hper, hinner]

/-! ## 第二步：B 侧类计数恒常 -/

/-- 坏区刻画：模 `2W'`（`W'` 偶）下 `badCond` 的两条弧。 -/
theorem badCond_two_mul_iff {W' τ : ℕ} (hW' : W' % 2 = 0) (hτ : τ < 2 * W') :
    badCond (2 * W') τ ↔ τ < W' / 2 ∨ 3 * W' / 2 < τ := by
  have h2 : 2 * (W' / 2) = W' := by omega
  unfold badCond
  by_cases hτ1 : τ ≤ W'
  · have hmin : min τ (2 * W' - τ) = τ := min_eq_left (by omega)
    rw [hmin]
    constructor <;> intro h <;> omega
  · have hmin : min τ (2 * W' - τ) = 2 * W' - τ := min_eq_right (by omega)
    rw [hmin]
    constructor <;> intro h <;> omega

/-- 弧内类计数：`[0, N)`（`N` 偶）中奇数且模 `2d` 类为 `c'`（奇）者恰 `(N/2)/d` 个
（`d ∣ N/2`）。 -/
theorem card_odd_class {d N c' : ℕ} (hd : 0 < d) (hc' : c' < 2 * d) (hodd : Odd c')
    (hN : N % 2 = 0) (hdN : d ∣ N / 2) :
    ((Finset.range N).filter (fun τ => Odd τ ∧ τ % (2 * d) = c')).card
      = (N / 2) / d := by
  classical
  obtain ⟨s, hs⟩ := hodd
  have hslt : s < d := by omega
  have hset : (Finset.range N).filter (fun τ => Odd τ ∧ τ % (2 * d) = c')
      = ((Finset.range (N / 2)).filter (fun j => j % d = s)).image
          (fun j => 2 * j + 1) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hτN, hτodd, hτc⟩
      obtain ⟨u, hu⟩ := hτodd
      have hτeq : τ = 2 * (τ / 2) + 1 := by omega
      refine ⟨τ / 2, ⟨by omega, ?_⟩, by omega⟩
      have e1 : τ % (2 * d) = 2 * ((τ / 2) % d) + 1 := by
        have h := odd_mod_two_mul (j := τ / 2) (d := d) hd
        rwa [← hτeq] at h
      rw [hs] at hτc
      omega
    · rintro ⟨j, ⟨hjN, hjc⟩, rfl⟩
      refine ⟨by omega, ⟨j, rfl⟩, ?_⟩
      rw [odd_mod_two_mul hd, hjc, hs]
  rw [hset, Finset.card_image_of_injOn, card_filter_mod_eq hd hslt hdN]
  intro a _ b _ hab
  simp only at hab
  omega

/-- **F17 第二步（B 侧类计数恒常）**：`e_b = 0` 型杀手的坏图样在每个模 `d` 类
（`d` 奇、`d ∣ W'`、`4 ∣ W'`）上的纤维基数恒为 `W' / (2d)`。 -/
theorem bfiber_const {W' v' d c : ℕ} (hd : 0 < d) (hdodd : d % 2 = 1)
    (hdvd : d ∣ W') (hW'4 : W' % 4 = 0) (hv' : Odd v') (hcop : Nat.Coprime v' W')
    (hc : c < d) :
    (Pfiber W' v' d c).card = W' / (2 * d) := by
  classical
  by_cases hW'0 : W' = 0
  · subst hW'0
    simp [Pfiber, Bpat]
  -- 因子分解 `W' = 4 * d * q`
  obtain ⟨s, hs⟩ := hdvd
  have h4W' : 4 ∣ W' := Nat.dvd_of_mod_eq_zero hW'4
  rw [hs] at h4W'
  have hcop2d : Nat.Coprime d 2 := by
    show Nat.gcd d 2 = 1
    rw [Nat.gcd_comm d 2, Nat.gcd_rec, hdodd, Nat.gcd_one_left]
  have hcop4' : Nat.Coprime d 4 := hcop2d.pow_right 2
  have hcop4 : Nat.Coprime 4 d := hcop4'.symm
  have h4s : 4 ∣ s := hcop4.dvd_of_dvd_mul_left h4W'
  obtain ⟨q, hq⟩ := h4s
  have hW'eq : W' = 4 * d * q := by
    have e : W' = d * (4 * q) := by rw [hs, hq]
    rw [e]; ring
  subst hW'eq
  have hW'pos : 0 < 4 * d * q := Nat.pos_of_ne_zero hW'0
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      simp at hW'pos
    · exact h
  have h1lt : 1 < 2 * (4 * d * q) := by omega
  have hW'pos2 : 0 < 2 * (4 * d * q) :=
    Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos (by norm_num) hd) hqpos)
  -- 输送数据：`v'` 在模 `2W'` 下的逆 `u`
  have hcop2 : Nat.Coprime v' 2 := by
    show Nat.gcd v' 2 = 1
    have hv2 : v' % 2 = 1 := Nat.odd_iff.mp hv'
    rw [Nat.gcd_comm v' 2, Nat.gcd_rec, hv2, Nat.gcd_one_left]
  have hcop2W : Nat.Coprime v' (2 * (4 * d * q)) := hcop2.mul_right hcop
  obtain ⟨u, hult, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop2W h1lt
  have hvuM : v' * u ≡ 1 [MOD 2 * (4 * d * q)] := by
    show v' * u % (2 * (4 * d * q)) = 1 % (2 * (4 * d * q))
    rw [Nat.mod_eq_of_lt h1lt]
    exact hu
  have huvM : u * v' ≡ 1 [MOD 2 * (4 * d * q)] := by
    rw [Nat.mul_comm u v']
    exact hvuM
  have huodd : Odd u := by
    rw [Nat.odd_iff]
    have hba' : v' * u % (2 * (4 * d * q)) = 1 := hu
    have e1 : (v' * u) % (2 * (4 * d * q)) % 2 = (v' * u) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨4 * d * q, by ring⟩
    rw [hba'] at e1
    have h3 : (v' * u) % 2 = u % 2 := by
      rw [Nat.mul_mod, Nat.odd_iff.mp hv', Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.mod_lt u (by norm_num : 0 < 2))]
    omega
  -- 目标类 `c' = ((2c+1) · v') % (2d)`（奇数）
  obtain ⟨c', hc'eq⟩ : ∃ c', c' = ((2 * c + 1) * v') % (2 * d) := ⟨_, rfl⟩
  have hc'odd : Odd c' := by
    rw [hc'eq]
    exact odd_mod_mul ⟨c, rfl⟩ hv'
  have hc'lt : c' < 2 * d := by
    rw [hc'eq]
    exact Nat.mod_lt _ (by omega)
  -- 两组集合（用等式引入以便展开）
  obtain ⟨T1, hT1⟩ : ∃ T : Finset ℕ, T = (Finset.range (2 * (4 * d * q))).filter
      (fun σ => Odd σ ∧ σ % (2 * d) = 2 * c + 1
        ∧ badCond (2 * (4 * d * q)) ((σ * v') % (2 * (4 * d * q)))) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T : Finset ℕ, T = (Finset.range (2 * (4 * d * q))).filter
      (fun τ => Odd τ ∧ τ % (2 * d) = c'
        ∧ badCond (2 * (4 * d * q)) τ) := ⟨_, rfl⟩
  -- 第 A 步：`r ↦ 2r+1`
  have hstepA : (Pfiber (4 * d * q) v' d c).card = T1.card := by
    rw [hT1]
    refine Finset.card_bij' (i := fun r _ => 2 * r + 1) (j := fun σ _ => σ / 2)
      ?_ ?_ ?_ ?_
    · intro r hr
      rw [mem_Pfiber, mem_Bpat] at hr
      obtain ⟨⟨hrlt, hrbad⟩, hrc⟩ := hr
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ⟨r, rfl⟩, ?_, hrbad⟩
      rw [odd_mod_two_mul hd, hrc]
    · intro σ hσ
      rw [Finset.mem_filter, Finset.mem_range] at hσ
      obtain ⟨hσlt, hσodd, hσc, hσbad⟩ := hσ
      obtain ⟨w, hw⟩ := hσodd
      have hσeq : 2 * (σ / 2) + 1 = σ := by omega
      rw [mem_Pfiber, mem_Bpat]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [hσeq]; exact hσbad
      · have e1 : σ % (2 * d) = 2 * ((σ / 2) % d) + 1 := by
          have h := odd_mod_two_mul (j := σ / 2) (d := d) hd
          rwa [hσeq] at h
        omega
    · intro r _
      show (2 * r + 1) / 2 = r
      omega
    · intro σ hσ
      rw [Finset.mem_filter, Finset.mem_range] at hσ
      obtain ⟨w, hw⟩ := hσ.2.1
      show 2 * (σ / 2) + 1 = σ
      omega
  -- 第 B 步：输送 `σ ↦ (σ · v') % (2W')`
  have hstepB : T1.card = T2.card := by
    rw [hT1, hT2]
    refine Finset.card_bij' (i := fun σ _ => (σ * v') % (2 * (4 * d * q)))
      (j := fun τ _ => (τ * u) % (2 * (4 * d * q))) ?_ ?_ ?_ ?_
    · intro σ hσ
      rw [Finset.mem_filter, Finset.mem_range] at hσ ⊢
      obtain ⟨hσlt, hσodd, hσc, hσbad⟩ := hσ
      refine ⟨Nat.mod_lt _ hW'pos2, odd_mod_mul hσodd hv', ?_, hσbad⟩
      have e1 : ((σ * v') % (2 * (4 * d * q))) % (2 * d)
          = (σ % (2 * d) * v') % (2 * d) := by
        rw [Nat.mod_mod_of_dvd _ (show 2 * d ∣ 2 * (4 * d * q) from ⟨4 * q, by ring⟩)]
        exact ((Nat.mod_modEq σ (2 * d)).mul_right v').symm
      rw [e1, hσc, hc'eq]
    · intro τ hτ
      rw [Finset.mem_filter, Finset.mem_range] at hτ ⊢
      obtain ⟨hτlt, hτodd, hτc, hτbad⟩ := hτ
      refine ⟨Nat.mod_lt _ hW'pos2, odd_mod_mul hτodd huodd, ?_, ?_⟩
      · have e1 : ((τ * u) % (2 * (4 * d * q))) % (2 * d)
            = (τ % (2 * d) * u) % (2 * d) := by
          rw [Nat.mod_mod_of_dvd _ (show 2 * d ∣ 2 * (4 * d * q) from ⟨4 * q, by ring⟩)]
          exact ((Nat.mod_modEq τ (2 * d)).mul_right u).symm
        rw [e1, hτc]
        have hvu : v' * u ≡ 1 [MOD 2 * d] :=
          Nat.ModEq.of_dvd (show 2 * d ∣ 2 * (4 * d * q) from ⟨4 * q, by ring⟩) hvuM
        have hmodeq : c' * u ≡ 2 * c + 1 [MOD 2 * d] := by
          calc c' * u ≡ ((2 * c + 1) * v') * u [MOD 2 * d] := by
                rw [hc'eq]
                exact (Nat.mod_modEq ((2 * c + 1) * v') (2 * d)).mul_right u
            _ = (2 * c + 1) * (v' * u) := by ring
            _ ≡ (2 * c + 1) * 1 [MOD 2 * d] := Nat.ModEq.mul_left _ hvu
            _ = 2 * c + 1 := by ring
        show (c' * u) % (2 * d) = 2 * c + 1
        have hme : (c' * u) % (2 * d) = (2 * c + 1) % (2 * d) := hmodeq
        rwa [Nat.mod_eq_of_lt (by omega : 2 * c + 1 < 2 * d)] at hme
      · have hmod : ((τ * u) % (2 * (4 * d * q)) * v') % (2 * (4 * d * q)) = τ :=
          mod_inv_mul huvM hτlt
        rw [hmod]; exact hτbad
    · intro σ hσ
      rw [Finset.mem_filter, Finset.mem_range] at hσ
      exact mod_inv_mul hvuM hσ.1
    · intro τ hτ
      rw [Finset.mem_filter, Finset.mem_range] at hτ
      exact mod_inv_mul huvM hτ.1
  -- 第 C 步：两条弧计数
  have hdiv2 : (4 * d * q) / 2 = 2 * d * q := by
    rw [show 4 * d * q = 2 * (2 * d * q) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have h3div : 3 * (4 * d * q) / 2 = 6 * d * q := by
    rw [show 3 * (4 * d * q) = 2 * (6 * d * q) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  obtain ⟨Low, hLow⟩ : ∃ T : Finset ℕ, T = (Finset.range (2 * (4 * d * q))).filter
      (fun τ => Odd τ ∧ τ % (2 * d) = c' ∧ τ < 2 * d * q) := ⟨_, rfl⟩
  obtain ⟨High, hHigh⟩ : ∃ T : Finset ℕ, T = (Finset.range (2 * (4 * d * q))).filter
      (fun τ => Odd τ ∧ τ % (2 * d) = c' ∧ 6 * d * q < τ) := ⟨_, rfl⟩
  have hsplit : T2 = Low ∪ High := by
    rw [hT2, hLow, hHigh]
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hτlt, hτodd, hτc, hτbad⟩
      have hiff := badCond_two_mul_iff (W' := 4 * d * q)
        (by rw [show 4 * d * q = 2 * (2 * d * q) by ring]; omega) hτlt
      rw [hdiv2, h3div] at hiff
      rcases (hiff.mp hτbad) with h | h
      · exact Or.inl ⟨hτlt, hτodd, hτc, h⟩
      · exact Or.inr ⟨hτlt, hτodd, hτc, h⟩
    · rintro (⟨hτlt, hτodd, hτc, h⟩ | ⟨hτlt, hτodd, hτc, h⟩)
      · refine ⟨hτlt, hτodd, hτc, ?_⟩
        have hiff := badCond_two_mul_iff (W' := 4 * d * q)
          (by rw [show 4 * d * q = 2 * (2 * d * q) by ring]; omega) hτlt
        rw [hdiv2, h3div] at hiff
        exact hiff.mpr (Or.inl h)
      · refine ⟨hτlt, hτodd, hτc, ?_⟩
        have hiff := badCond_two_mul_iff (W' := 4 * d * q)
          (by rw [show 4 * d * q = 2 * (2 * d * q) by ring]; omega) hτlt
        rw [hdiv2, h3div] at hiff
        exact hiff.mpr (Or.inr h)
  have hdisj : Disjoint Low High := by
    rw [Finset.disjoint_left]
    intro τ hτL hτH
    rw [hLow, Finset.mem_filter] at hτL
    rw [hHigh, Finset.mem_filter] at hτH
    have h1 : τ < 2 * d * q := hτL.2.2.2
    have h2 : 6 * d * q < τ := hτH.2.2.2
    have h3 : 0 < d * q := Nat.mul_pos hd hqpos
    rw [show 2 * d * q = 2 * (d * q) by ring] at h1
    rw [show 6 * d * q = 6 * (d * q) by ring] at h2
    omega
  have hLowcard : Low.card = q := by
    have hLset : Low = (Finset.range (2 * d * q)).filter
        (fun τ => Odd τ ∧ τ % (2 * d) = c') := by
      rw [hLow]
      ext τ
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, hτodd, hτc, hτlt⟩
        exact ⟨hτlt, hτodd, hτc⟩
      · rintro ⟨hτlt, hτodd, hτc⟩
        refine ⟨?_, hτodd, hτc, hτlt⟩
        have hle : 2 * d * q ≤ 2 * (4 * d * q) := by
          rw [show (2 : ℕ) * (4 * d * q) = 4 * (2 * d * q) by ring]
          have h := Nat.mul_le_mul_right (2 * d * q) (show (1 : ℕ) ≤ 4 by norm_num)
          rwa [Nat.one_mul] at h
        omega
    rw [hLset, card_odd_class hd hc'lt hc'odd
      (by rw [show 2 * d * q = 2 * (d * q) by ring]; omega)
      (show d ∣ (2 * d * q) / 2 from by
        rw [show (2 * d * q) / 2 = d * q from by
          rw [show 2 * d * q = 2 * (d * q) by ring]
          exact Nat.mul_div_cancel_left _ (by norm_num)]
        exact ⟨q, rfl⟩)]
    rw [show (2 * d * q) / 2 = d * q from by
      rw [show 2 * d * q = 2 * (d * q) by ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)]
    exact Nat.mul_div_cancel_left q hd
  have hHighcard : High.card = q := by
    have hHbij : Low.card = High.card := by
      rw [hLow, hHigh]
      refine Finset.card_bij' (i := fun τ _ => τ + 6 * d * q)
        (j := fun τ _ => τ - 6 * d * q) ?_ ?_ ?_ ?_
      · intro τ hτ
        rw [Finset.mem_filter, Finset.mem_range] at hτ ⊢
        obtain ⟨hτlt, hτodd, hτc, hτsmall⟩ := hτ
        obtain ⟨s, hs⟩ := hτodd
        have hτsmall' : τ < 2 * (d * q) := by
          rwa [show 2 * d * q = 2 * (d * q) by ring] at hτsmall
        refine ⟨?_, ?_, ?_, by omega⟩
        · rw [show 2 * (4 * d * q) = 8 * (d * q) by ring,
            show 6 * d * q = 6 * (d * q) by ring]
          omega
        · refine ⟨s + 3 * d * q, ?_⟩
          rw [show 6 * d * q = 2 * (3 * d * q) by ring]
          omega
        · have hdiv : 6 * d * q = (2 * d) * (3 * q) := by ring
          rw [hdiv, Nat.add_mul_mod_self_left]
          exact hτc
      · intro τ hτ
        rw [Finset.mem_filter, Finset.mem_range] at hτ ⊢
        obtain ⟨hτlt, hτodd, hτc, hτbig⟩ := hτ
        have hτbig0 : 6 * d * q < τ := hτbig
        rw [show 2 * (4 * d * q) = 8 * (d * q) by ring] at hτlt
        rw [show 6 * d * q = 6 * (d * q) by ring] at hτbig
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [show 2 * (4 * d * q) = 8 * (d * q) by ring,
            show 6 * d * q = 6 * (d * q) by ring]
          omega
        · obtain ⟨s, hs⟩ := hτodd
          refine ⟨s - 3 * d * q, ?_⟩
          rw [show 6 * d * q = 6 * (d * q) by ring,
            show 3 * d * q = 3 * (d * q) by ring]
          omega
        · have hdiv : 6 * d * q = (2 * d) * (3 * q) := by ring
          have e2 : (τ - 6 * d * q) % (2 * d) = τ % (2 * d) := by
            have hτeq : τ = (τ - 6 * d * q) + (2 * d) * (3 * q) := by omega
            conv_rhs => rw [hτeq]
            rw [Nat.add_mul_mod_self_left]
          rw [e2]; exact hτc
        · rw [show 6 * d * q = 6 * (d * q) by ring,
            show 2 * d * q = 2 * (d * q) by ring]
          omega
      · intro τ hτ
        show τ + 6 * d * q - 6 * d * q = τ
        omega
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        obtain ⟨-, -, -, hτbig⟩ := hτ
        show τ - 6 * d * q + 6 * d * q = τ
        omega
    rw [← hHbij]
    exact hLowcard
  have hstepC : T2.card = 2 * q := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hLowcard, hHighcard]
    omega
  have hRHS : (4 * d * q) / (2 * d) = 2 * q := by
    rw [show 4 * d * q = (2 * d) * (2 * q) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  rw [hRHS]
  exact hstepA.trans (hstepB.trans hstepC)

/-! ## 第三部分：组装与主定理 v3 -/

/-- 纤维划分：`Bpat` 在 `d` 个模类上的计数求和等于模式总数。 -/
theorem pfiber_sum_eq_bpat_card {W' v' d : ℕ} (hd : 0 < d) :
    ∑ c ∈ Finset.range d, (Pfiber W' v' d c).card = (Bpat W' v').card := by
  classical
  have hmaps : ((Bpat W' v') : Set ℕ).MapsTo (fun r => r % d) (Finset.range d) := by
    intro r hr
    rw [Finset.mem_coe, mem_Bpat] at hr
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.mod_lt _ hd
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro c _
  rfl

/-- **F17 核心恒等式**：`(e_a, e_b) = (1, 0)` 时坏集交叠恰为一半：
`2Ω = |BadF W a|`。不需要 `4 ∣ a'`（进展-05 §2.2 恒等式在核心层的 Lean 落实）。 -/
theorem two_mul_overlap_eq_badF_card {W a b : ℕ} (hW : 0 < W)
    (ha : eOf W a = 1) (hb : eOf W b = 0) :
    2 * (BadF W a ∩ BadF W b).card = (BadF W a).card := by
  classical
  have hgapos : 0 < a.gcd W := Nat.gcd_pos_of_pos_right a hW
  have hgbpos : 0 < b.gcd W := Nat.gcd_pos_of_pos_right b hW
  have hA'pos : 0 < W / a.gcd W := Nat.div_pos (Nat.gcd_le_right a hW) hgapos
  have hB'pos : 0 < W / b.gcd W := Nat.div_pos (Nat.gcd_le_right b hW) hgbpos
  have hdpos : 0 < Nat.gcd (W / a.gcd W) (W / b.gcd W) :=
    Nat.gcd_pos_of_pos_left _ hA'pos
  have hA'odd : (W / a.gcd W) % 2 = 1 := (eOf_classify hW).2.1 ha
  have hdodd : Nat.gcd (W / a.gcd W) (W / b.gcd W) % 2 = 1 := by
    rcases Nat.even_or_odd (Nat.gcd (W / a.gcd W) (W / b.gcd W)) with hev | hodd
    · exfalso
      obtain ⟨k, hk⟩ := hev
      obtain ⟨t, ht⟩ := Nat.gcd_dvd_left (W / a.gcd W) (W / b.gcd W)
      have h2 : (W / a.gcd W) % 2 = 0 := by
        have e : W / a.gcd W = 2 * (k * t) := by rw [ht, hk]; ring
        rw [e]; omega
      omega
    · exact Nat.odd_iff.mp hodd
  obtain ⟨hb'odd, hB'4⟩ := eOf_zero_imp hW hb
  have hcop_b' : Nat.Coprime (b / b.gcd W) (W / b.gcd W) :=
    Nat.coprime_div_gcd_div_gcd hgbpos
  have h2dY : 2 * Nat.gcd (W / a.gcd W) (W / b.gcd W)
        * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W)))
      = W / b.gcd W := by
    apply Nat.mul_div_cancel'
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_right (W / a.gcd W) (W / b.gcd W)
    have hcop2d : Nat.Coprime (Nat.gcd (W / a.gcd W) (W / b.gcd W)) 2 := by
      show Nat.gcd (Nat.gcd (W / a.gcd W) (W / b.gcd W)) 2 = 1
      rw [Nat.gcd_comm _ 2, Nat.gcd_rec, hdodd, Nat.gcd_one_left]
    have hcop4 : Nat.Coprime 4 (Nat.gcd (W / a.gcd W) (W / b.gcd W)) :=
      (hcop2d.symm.pow_left 2 : Nat.Coprime (2 ^ 2) _)
    have h4B' : 4 ∣ W / b.gcd W := Nat.dvd_of_mod_eq_zero hB'4
    have h4t : 4 ∣ t := hcop4.dvd_of_dvd_mul_left (ht ▸ h4B')
    obtain ⟨w, hw⟩ := h4t
    refine ⟨2 * w, ?_⟩
    calc W / b.gcd W = Nat.gcd (W / a.gcd W) (W / b.gcd W) * t := ht
      _ = (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W)) * (2 * w) := by
          rw [hw]; ring
  have hΛdvd : Nat.lcm (W / a.gcd W) (W / b.gcd W) ∣ W :=
    Nat.lcm_dvd ⟨a.gcd W, (Nat.div_mul_cancel (Nat.gcd_dvd_right a W)).symm⟩
      ⟨b.gcd W, (Nat.div_mul_cancel (Nat.gcd_dvd_right b W)).symm⟩
  have hΛpos : 0 < Nat.lcm (W / a.gcd W) (W / b.gcd W) := by
    have hgl : Nat.gcd (W / a.gcd W) (W / b.gcd W)
        * Nat.lcm (W / a.gcd W) (W / b.gcd W)
      = (W / a.gcd W) * (W / b.gcd W) := Nat.gcd_mul_lcm _ _
    rcases Nat.eq_zero_or_pos (Nat.lcm (W / a.gcd W) (W / b.gcd W)) with h0 | hpos
    · rw [h0, Nat.mul_zero] at hgl
      have hne := Nat.mul_pos hA'pos hB'pos
      omega
    · exact hpos
  have hsum : ∑ c ∈ Finset.range (Nat.gcd (W / a.gcd W) (W / b.gcd W)),
        (Pfiber (W / a.gcd W) (a / a.gcd W) (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card
        * (Pfiber (W / b.gcd W) (b / b.gcd W)
            (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card
      = (Bpat (W / a.gcd W) (a / a.gcd W)).card
        * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W))) := by
    calc ∑ c ∈ Finset.range (Nat.gcd (W / a.gcd W) (W / b.gcd W)),
          (Pfiber (W / a.gcd W) (a / a.gcd W)
            (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card
          * (Pfiber (W / b.gcd W) (b / b.gcd W)
              (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card
        = ∑ c ∈ Finset.range (Nat.gcd (W / a.gcd W) (W / b.gcd W)),
            (Pfiber (W / a.gcd W) (a / a.gcd W)
              (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card
            * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W))) := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.mem_range] at hc
          rw [bfiber_const hdpos hdodd (Nat.gcd_dvd_right _ _) hB'4 hb'odd hcop_b' hc]
      _ = (∑ c ∈ Finset.range (Nat.gcd (W / a.gcd W) (W / b.gcd W)),
            (Pfiber (W / a.gcd W) (a / a.gcd W)
              (Nat.gcd (W / a.gcd W) (W / b.gcd W)) c).card)
          * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W))) :=
          (Finset.sum_mul _ _ _).symm
      _ = (Bpat (W / a.gcd W) (a / a.gcd W)).card
            * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W))) := by
          rw [pfiber_sum_eq_bpat_card hdpos]
  have hcarda : (BadF W a).card
      = a.gcd W * (Bpat (W / a.gcd W) (a / a.gcd W)).card := by
    rw [badF_card_eq W a hW, ← bpat_card_eq]
  have hXY : 2 * (W / Nat.lcm (W / a.gcd W) (W / b.gcd W))
        * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W)))
      = a.gcd W := by
    refine Nat.mul_right_cancel (Nat.mul_pos hdpos hΛpos) ?_
    calc (2 * (W / Nat.lcm (W / a.gcd W) (W / b.gcd W))
          * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W))))
          * (Nat.gcd (W / a.gcd W) (W / b.gcd W)
            * Nat.lcm (W / a.gcd W) (W / b.gcd W))
        = (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W)
            * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W))))
          * ((W / Nat.lcm (W / a.gcd W) (W / b.gcd W))
            * Nat.lcm (W / a.gcd W) (W / b.gcd W)) := by ring
      _ = (W / b.gcd W) * W := by rw [Nat.div_mul_cancel hΛdvd, h2dY]
      _ = a.gcd W * (Nat.gcd (W / a.gcd W) (W / b.gcd W)
            * Nat.lcm (W / a.gcd W) (W / b.gcd W)) := by
          rw [Nat.gcd_mul_lcm]
          have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right a W)
          calc (W / b.gcd W) * W
              = (W / b.gcd W) * (a.gcd W * (W / a.gcd W)) := by rw [h]
            _ = a.gcd W * ((W / a.gcd W) * (W / b.gcd W)) := by ring
  rw [overlap_card_eq_sum hW, hsum, hcarda]
  calc 2 * ((W / Nat.lcm (W / a.gcd W) (W / b.gcd W))
        * ((Bpat (W / a.gcd W) (a / a.gcd W)).card
          * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W)))))
      = (2 * (W / Nat.lcm (W / a.gcd W) (W / b.gcd W))
          * ((W / b.gcd W) / (2 * Nat.gcd (W / a.gcd W) (W / b.gcd W))))
        * (Bpat (W / a.gcd W) (a / a.gcd W)).card := by ring
    _ = a.gcd W * (Bpat (W / a.gcd W) (a / a.gcd W)).card := by rw [hXY]

/-- K2-iii 的对径失败在 `W / a.gcd W ≠ 1` 时不可能：恒等式 `2Ω = |BadF W a|`
与计数恒等式联立给出 `W = a.gcd W`。 -/
theorem not_antipodal_fail_of_k2iii {W a b : ℕ} (hW : 0 < W)
    (ha : eOf W a = 1) (hb : eOf W b = 0) (hA' : W / a.gcd W ≠ 1) :
    ¬ (BadF W a ∪ BadF W b = Finset.range W) := by
  intro hfail
  have hΩ := (antipodal_fail_iff hW).mp hfail
  rw [ha, hb, mul_one, mul_zero, add_zero] at hΩ
  have hid := two_mul_overlap_eq_badF_card hW ha hb
  have hidZ : (2 : ℤ) * ((BadF W a ∩ BadF W b).card : ℤ)
      = ((BadF W a).card : ℤ) := by exact_mod_cast hid
  have hcard := two_mul_badF_card (v := a) hW
  rw [ha, mul_one] at hcard
  have hWZ : (W : ℤ) = (a.gcd W : ℤ) := by linarith
  have hWg : W = a.gcd W := by exact_mod_cast hWZ
  apply hA'
  rw [← hWg]
  exact Nat.div_self hW

/-- **K2-iii 残差构形**（F17）：在 K2iiiConfig 之外再叠加 `W / v.gcd W = 1`
（即 `+1` 杀手被锚整除）。F17 恒等式证明残差之外的 K2-iii 对径失败不可能
（`not_antipodal_fail_of_k2iii`）；残差本身在 `H2_3` 语境下由锚最大性排除
（`h2_3_outside_gaps_v3` 内的放电）。 -/
def K2iiiResidual (W v₀ v₁ : ℕ) : Prop :=
  (eOf W v₀ = 1 ∧ eOf W v₁ = 0 ∧ 4 ∣ v₀ / v₀.gcd W ∧ W / v₀.gcd W = 1)
  ∨ (eOf W v₁ = 1 ∧ eOf W v₀ = 0 ∧ 4 ∣ v₁ / v₁.gcd W ∧ W / v₁.gcd W = 1)

/-- 残差数值引理：`W / x.gcd W = 1` 且 `4 ∣ x / x.gcd W` 蕴含 `W < x` 且
`4 ∣ x`（因 `x.gcd W = W`，故 `W ∣ x` 且 `x / W ≥ 4`）。 -/
theorem k2iii_residual_key {W x : ℕ} (hW : 0 < W) (hx : 0 < x)
    (h1 : W / x.gcd W = 1) (h4 : 4 ∣ x / x.gcd W) : W < x ∧ 4 ∣ x := by
  have hgcdW : x.gcd W = W := by
    have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right x W)
    rw [h1, Nat.mul_one] at h
    exact h
  have hWdvd : W ∣ x := hgcdW ▸ Nat.gcd_dvd_left x W
  have hxeq : W * (x / W) = x := Nat.mul_div_cancel' hWdvd
  have h4' : 4 ∣ x / W := by rwa [hgcdW] at h4
  have hxWpos : 0 < x / W := Nat.div_pos (Nat.le_of_dvd hx hWdvd) hW
  have h4le : 4 ≤ x / W := Nat.le_of_dvd hxWpos h4'
  have hgt : W < x := by
    have h1' : 4 * W ≤ x := by
      calc 4 * W = W * 4 := by ring
        _ ≤ W * (x / W) := Nat.mul_le_mul_left W h4le
        _ = x := hxeq
    omega
  have h4x : 4 ∣ x := by
    obtain ⟨s, hs⟩ := h4'
    exact ⟨W * s, by rw [← hxeq, hs]; ring⟩
  exact ⟨hgt, h4x⟩

/-- **核心拼合 v3（F17 完成形）**：与 `core_lonely_v2` 同陈述，仅排除假设由
`¬K2iiiConfig` 收窄为 `¬K2iiiResidual`——K2-iii 的非残差部分已由 F17 恒等式
`2Ω = |BadF W a|`（`two_mul_overlap_eq_badF_card`）在核心层放电。 -/
theorem core_lonely_v3 {W v₀ v₁ : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁)
    (hgcd : Nat.gcd (Nat.gcd v₀ v₁) W = 1)
    (hres : ¬ K2iiiResidual W v₀ v₁) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) := by
  classical
  have hg₀pos : 0 < v₀.gcd W := Nat.gcd_pos_of_pos_right v₀ hW
  have hg₁pos : 0 < v₁.gcd W := Nat.gcd_pos_of_pos_right v₁ hW
  have hg₀z : (0 : ℤ) < v₀.gcd W := by exact_mod_cast hg₀pos
  have hg₁z : (0 : ℤ) < v₁.gcd W := by exact_mod_cast hg₁pos
  have hb₀ := (eOf_classify (W := W) (v := v₀) hW).1
  have hb₁ := (eOf_classify (W := W) (v := v₁) hW).1
  -- 整除矛盾的统一出口：`2 ∣ gcd(gcd v₀ v₁) W = 1`
  have key2 : ∀ {a b : ℕ}, 2 ∣ a → a ∣ v₀ → 2 ∣ b → b ∣ v₁ → False := by
    intro a b ha2 ha hb2 hb
    have h2gcd : 2 ∣ Nat.gcd (Nat.gcd v₀ v₁) W := by
      refine Nat.dvd_gcd ?_ ?_
      · exact Nat.dvd_gcd (dvd_trans ha2 ha) (dvd_trans hb2 hb)
      · exact dvd_trans (by norm_num : (2 : ℕ) ∣ 4) (Nat.dvd_of_mod_eq_zero hW4)
    rw [hgcd] at h2gcd
    exact (by decide : ¬ (2 : ℕ) ∣ 1) h2gcd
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
    · -- `D = 0`：K1 放电（F14 分案 + F16）
      have hD0' : (v₀.gcd W : ℤ) * eOf W v₀ + (v₁.gcd W : ℤ) * eOf W v₁ = 0 := by
        have h' := hDz
        unfold D2val at h'
        exact h'
      by_cases he₀0 : eOf W v₀ = 0
      · by_cases he₁0 : eOf W v₁ = 0
        · -- (0,0)：F16 给出 g₀ = g₁，再由整体 gcd 得 g₀ = g₁ = 1（紧角）
          have hg : v₀.gcd W = v₁.gcd W := gcd_eq_of_eOf_zero_pair hW hW4 he₀0 he₁0 hfail
          have hg₀1 : v₀.gcd W = 1 := by
            have hd : v₀.gcd W ∣ Nat.gcd (Nat.gcd v₀ v₁) W := by
              refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right v₀ W)
              refine Nat.dvd_gcd (Nat.gcd_dvd_left v₀ W) ?_
              have h1 : v₁.gcd W ∣ v₁ := Nat.gcd_dvd_left v₁ W
              rwa [← hg] at h1
            rw [hgcd] at hd
            exact Nat.dvd_one.mp hd
          have hg₁1 : v₁.gcd W = 1 := by rw [← hg]; exact hg₀1
          have hcard₀ : (BadF W v₀).card = W / 2 := by
            have h := two_mul_badF_card (W := W) (v := v₀) hW
            rw [he₀0, hg₀1] at h
            omega
          have hcard₁ : (BadF W v₁).card = W / 2 := by
            have h := two_mul_badF_card (W := W) (v := v₁) hW
            rw [he₁0, hg₁1] at h
            omega
          have hdisj : BadF W v₀ ∩ BadF W v₁ = ∅ := by
            have h0 : (BadF W v₀ ∩ BadF W v₁).card = 0 := by
              have hzi : ((BadF W v₀ ∩ BadF W v₁).card : ℤ) = 0 := by
                rw [hDz] at hΩ
                omega
              exact_mod_cast hzi
            exact Finset.card_eq_zero.mp h0
          have hodd₀ : Odd v₀ := by
            obtain ⟨h1, -⟩ := eOf_zero_imp hW he₀0
            rwa [hg₀1, Nat.div_one] at h1
          have hodd₁ : Odd v₁ := by
            obtain ⟨h1, -⟩ := eOf_zero_imp hW he₁0
            rwa [hg₁1, Nat.div_one] at h1
          exact lonely_of_tight hW hW4 hodd₀ hodd₁ hg₀1 hg₁1 hcard₀ hcard₁ hdisj
        · -- (0, ≠0)：`g₁·e₁ = 0` 迫使 `e₁ = 0`，矛盾
          rw [he₀0] at hD0'
          have hX : (v₁.gcd W : ℤ) * eOf W v₁ = 0 := by omega
          rcases mul_eq_zero.mp hX with h | h
          · omega
          · exact (he₁0 h).elim
      · by_cases he₁0 : eOf W v₁ = 0
        · -- (≠0, 0)：对称
          rw [he₁0] at hD0'
          have hX : (v₀.gcd W : ℤ) * eOf W v₀ = 0 := by omega
          rcases mul_eq_zero.mp hX with h | h
          · omega
          · exact (he₀0 h).elim
        · -- 双非零：符号案由计数矛盾，混合符号案由 F14 + key2
          by_cases he₀1 : eOf W v₀ = 1
          · by_cases he₁1 : eOf W v₁ = 1
            · rw [he₀1, he₁1] at hD0'
              omega
            · by_cases he₁n1 : eOf W v₁ = -1
              · exact False.elim (key2 (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                  (four_dvd_gcd_of_eOf_eq_one hW hW4 he₀1)) (Nat.gcd_dvd_left v₀ W)
                  (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                  (four_dvd_gcd_of_eOf_eq_neg_one hW hW4 he₁n1)) (Nat.gcd_dvd_left v₁ W))
              · have he₁2 : eOf W v₁ = -2 := by omega
                exact False.elim (key2 (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                  (four_dvd_gcd_of_eOf_eq_one hW hW4 he₀1)) (Nat.gcd_dvd_left v₀ W)
                  (two_dvd_gcd_of_eOf_eq_neg_two hW hW4 he₁2) (Nat.gcd_dvd_left v₁ W))
          · by_cases he₀n1 : eOf W v₀ = -1
            · by_cases he₁1 : eOf W v₁ = 1
              · exact False.elim (key2 (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                  (four_dvd_gcd_of_eOf_eq_neg_one hW hW4 he₀n1)) (Nat.gcd_dvd_left v₀ W)
                  (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                  (four_dvd_gcd_of_eOf_eq_one hW hW4 he₁1)) (Nat.gcd_dvd_left v₁ W))
              · have he₁le : eOf W v₁ ≤ -1 := by omega
                have hle : (v₁.gcd W : ℤ) * eOf W v₁ ≤ - (v₁.gcd W : ℤ) := by
                  have h := mul_le_mul_of_nonneg_left he₁le (le_of_lt hg₁z)
                  rwa [mul_neg, mul_one] at h
                rw [he₀n1] at hD0'
                omega
            · have he₀2 : eOf W v₀ = -2 := by omega
              by_cases he₁1 : eOf W v₁ = 1
              · exact False.elim (key2 (two_dvd_gcd_of_eOf_eq_neg_two hW hW4 he₀2)
                  (Nat.gcd_dvd_left v₀ W)
                  (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                  (four_dvd_gcd_of_eOf_eq_one hW hW4 he₁1)) (Nat.gcd_dvd_left v₁ W))
              · have he₁le : eOf W v₁ ≤ -1 := by omega
                have hle : (v₁.gcd W : ℤ) * eOf W v₁ ≤ - (v₁.gcd W : ℤ) := by
                  have h := mul_le_mul_of_nonneg_left he₁le (le_of_lt hg₁z)
                  rwa [mul_neg, mul_one] at h
                rw [he₀2] at hD0'
                omega
    · -- `D ≥ 4`：K2 放电（F14 整除案 + F15 的 (b) 支）
      have hD4' : 4 ≤ D2val W v₀ v₁ := by
        obtain ⟨k, hk⟩ := hD4
        omega
      have hsome : eOf W v₀ = 1 ∨ eOf W v₁ = 1 := by
        by_contra hcon
        have hne₀ : eOf W v₀ ≠ 1 := fun h => hcon (Or.inl h)
        have hne₁ : eOf W v₁ ≠ 1 := fun h => hcon (Or.inr h)
        have hle₀ : (v₀.gcd W : ℤ) * eOf W v₀ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg₀z) (by omega)
        have hle₁ : (v₁.gcd W : ℤ) * eOf W v₁ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hg₁z) (by omega)
        have hD0'' : (v₀.gcd W : ℤ) * eOf W v₀ + (v₁.gcd W : ℤ) * eOf W v₁
            = D2val W v₀ v₁ := rfl
        omega
      rcases hsome with heA | heA
      · by_cases heB0 : eOf W v₁ = 0
        · by_cases h4 : 4 ∣ v₀ / v₀.gcd W
          · by_cases hA'1 : W / v₀.gcd W = 1
            · exact (hres (Or.inl ⟨heA, heB0, h4, hA'1⟩)).elim
            · exact ((not_antipodal_fail_of_k2iii hW heA heB0 hA'1) hfail).elim
          · exact lonely_of_F15 hW hW4 heA heB0 h4
        · by_cases heB1 : eOf W v₁ = 1
          · exact False.elim (key2 (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
              (four_dvd_gcd_of_eOf_eq_one hW hW4 heA)) (Nat.gcd_dvd_left v₀ W)
              (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
              (four_dvd_gcd_of_eOf_eq_one hW hW4 heB1)) (Nat.gcd_dvd_left v₁ W))
          · by_cases heBn1 : eOf W v₁ = -1
            · exact False.elim (key2 (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                (four_dvd_gcd_of_eOf_eq_one hW hW4 heA)) (Nat.gcd_dvd_left v₀ W)
                (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                (four_dvd_gcd_of_eOf_eq_neg_one hW hW4 heBn1)) (Nat.gcd_dvd_left v₁ W))
            · have heB2 : eOf W v₁ = -2 := by omega
              exact False.elim (key2 (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                (four_dvd_gcd_of_eOf_eq_one hW hW4 heA)) (Nat.gcd_dvd_left v₀ W)
                (two_dvd_gcd_of_eOf_eq_neg_two hW hW4 heB2) (Nat.gcd_dvd_left v₁ W))
      · by_cases heB0 : eOf W v₀ = 0
        · by_cases h4 : 4 ∣ v₁ / v₁.gcd W
          · by_cases hA'1 : W / v₁.gcd W = 1
            · exact (hres (Or.inr ⟨heA, heB0, h4, hA'1⟩)).elim
            · have hfail' : BadF W v₁ ∪ BadF W v₀ = Finset.range W := by
                rw [Finset.union_comm]; exact hfail
              exact ((not_antipodal_fail_of_k2iii hW heA heB0 hA'1) hfail').elim
          · obtain ⟨t, ht0, hWd, hb1d, hb0d⟩ :=
              lonely_of_F15 (a := v₁) (b := v₀) hW hW4 heA heB0 h4
            exact ⟨t, ht0, hWd, hb0d, hb1d⟩
        · by_cases heB1 : eOf W v₀ = 1
          · exact False.elim (key2 (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
              (four_dvd_gcd_of_eOf_eq_one hW hW4 heB1)) (Nat.gcd_dvd_left v₀ W)
              (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
              (four_dvd_gcd_of_eOf_eq_one hW hW4 heA)) (Nat.gcd_dvd_left v₁ W))
          · by_cases heBn1 : eOf W v₀ = -1
            · exact False.elim (key2 (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                (four_dvd_gcd_of_eOf_eq_neg_one hW hW4 heBn1)) (Nat.gcd_dvd_left v₀ W)
                (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                (four_dvd_gcd_of_eOf_eq_one hW hW4 heA)) (Nat.gcd_dvd_left v₁ W))
            · have heB2 : eOf W v₀ = -2 := by omega
              exact False.elim (key2 (two_dvd_gcd_of_eOf_eq_neg_two hW hW4 heB2)
                (Nat.gcd_dvd_left v₀ W)
                (dvd_trans (by norm_num : (2 : ℕ) ∣ 4)
                (four_dvd_gcd_of_eOf_eq_one hW hW4 heA)) (Nat.gcd_dvd_left v₁ W))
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

/-- **H2_3 拼合 v3（无附加排除假设）**：残差假设在内部由锚最大性放电——
残差杀手满足 `w (anchorIdx w) < x` 且 `4 ∣ x`（`k2iii_residual_key`），与锚的
定义（最大 `4 ∣ w i` 指标）及严格单调性矛盾。 -/
theorem h2_3_outside_gaps_v3 (w : Fin 3 → ℕ)
    (hpos : ∀ i : Fin 3, 0 < w i)
    (hmono : StrictMono w)
    (hgcd : Finset.univ.gcd w = 1)
    (hi : ∃ i : Fin 3, (3 + 1) ∣ w i)
    (hii : ∃ i j : Fin 3, i.val + 1 = j.val ∧ j.val + 1 < 3 ∧ (3 - 1) * w j < 2 * 3 * w i) :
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
  have hguniv : Nat.gcd (Nat.gcd (w 0) (w 1)) (w 2) = 1 := by
    have h1 : Nat.gcd (Nat.gcd (w 0) (w 1)) (w 2) ∣ Finset.univ.gcd w := by
      refine Finset.dvd_gcd (fun i _ => ?_)
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact Nat.gcd_dvd_right _ _
    rw [hgcd] at h1
    exact Nat.dvd_one.mp h1
  have hgcd' : Nat.gcd (Nat.gcd (w (killerA w)) (w (killerB w))) (w (anchorIdx w)) = 1 := by
    by_cases h2 : (3 + 1) ∣ w 2
    · have ha : anchorIdx w = 2 := by unfold anchorIdx; rw [if_pos h2]
      have hA : killerA w = 0 := by unfold killerA; rw [if_pos h2]
      have hB : killerB w = 1 := by unfold killerB; rw [if_pos h2]
      rw [ha, hA, hB]
      exact hguniv
    · by_cases h1 : (3 + 1) ∣ w 1
      · have ha : anchorIdx w = 1 := by unfold anchorIdx; rw [if_neg h2, if_pos h1]
        have hA : killerA w = 0 := by unfold killerA; rw [if_neg h2, if_pos h1]
        have hB : killerB w = 2 := by unfold killerB; rw [if_neg h2, if_pos h1]
        rw [ha, hA, hB]
        have e : Nat.gcd (Nat.gcd (w 0) (w 2)) (w 1)
            = Nat.gcd (Nat.gcd (w 0) (w 1)) (w 2) := by
          rw [Nat.gcd_assoc, Nat.gcd_comm (w 2) (w 1), ← Nat.gcd_assoc]
        rw [e]
        exact hguniv
      · have ha : anchorIdx w = 0 := by unfold anchorIdx; rw [if_neg h2, if_neg h1]
        have hA : killerA w = 1 := by unfold killerA; rw [if_neg h2, if_neg h1]
        have hB : killerB w = 2 := by unfold killerB; rw [if_neg h2, if_neg h1]
        rw [ha, hA, hB]
        have e : Nat.gcd (Nat.gcd (w 1) (w 2)) (w 0)
            = Nat.gcd (Nat.gcd (w 0) (w 1)) (w 2) := by
          rw [Nat.gcd_comm (Nat.gcd (w 1) (w 2)) (w 0), Nat.gcd_assoc]
        rw [e]
        exact hguniv
  have hres : ¬ K2iiiResidual (w (anchorIdx w)) (w (killerA w)) (w (killerB w)) := by
    rintro (⟨-, -, h4, h1⟩ | ⟨-, -, h4, h1⟩)
    · obtain ⟨hxgt, hx4⟩ := k2iii_residual_key (hpos _) (hpos _) h1 h4
      by_cases h2 : (3 + 1) ∣ w 2
      · have ha : anchorIdx w = 2 := by unfold anchorIdx; rw [if_pos h2]
        have hA : killerA w = 0 := by unfold killerA; rw [if_pos h2]
        rw [ha, hA] at hxgt
        have hlt : w 0 < w 2 := hmono (by decide)
        omega
      · by_cases h1' : (3 + 1) ∣ w 1
        · have ha : anchorIdx w = 1 := by unfold anchorIdx; rw [if_neg h2, if_pos h1']
          have hA : killerA w = 0 := by unfold killerA; rw [if_neg h2, if_pos h1']
          rw [ha, hA] at hxgt
          have hlt : w 0 < w 1 := hmono (by decide)
          omega
        · have ha : anchorIdx w = 0 := by unfold anchorIdx; rw [if_neg h2, if_neg h1']
          have hA : killerA w = 1 := by unfold killerA; rw [if_neg h2, if_neg h1']
          rw [hA] at hx4
          exact h1' hx4
    · obtain ⟨hxgt, hx4⟩ := k2iii_residual_key (hpos _) (hpos _) h1 h4
      by_cases h2 : (3 + 1) ∣ w 2
      · have ha : anchorIdx w = 2 := by unfold anchorIdx; rw [if_pos h2]
        have hB : killerB w = 1 := by unfold killerB; rw [if_pos h2]
        rw [ha, hB] at hxgt
        have hlt : w 1 < w 2 := hmono (by decide)
        omega
      · by_cases h1' : (3 + 1) ∣ w 1
        · have ha : anchorIdx w = 1 := by unfold anchorIdx; rw [if_neg h2, if_pos h1']
          have hB : killerB w = 2 := by unfold killerB; rw [if_neg h2, if_pos h1']
          rw [hB] at hx4
          exact h2 hx4
        · have ha : anchorIdx w = 0 := by unfold anchorIdx; rw [if_neg h2, if_neg h1']
          have hB : killerB w = 2 := by unfold killerB; rw [if_neg h2, if_neg h1']
          rw [hB] at hx4
          exact h2 hx4
  obtain ⟨t, ht0, hWd, hv₀d, hv₁d⟩ := core_lonely_v3 (W := w (anchorIdx w))
    (v₀ := w (killerA w)) (v₁ := w (killerB w)) (hpos _) hW4 (hpos _) (hpos _) hgcd' hres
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

/-- **拼合形 v3：`H2_3` 无条件成立**（除 H2_3 自身前提外无任何附加排除
假设）。F17 路线至此全线落地：k = 3 的 H2 归约步在 Lean 内闭合。 -/
theorem h2_3_of_gapfree_v3 : H2_3 := by
  intro w hpos hmono hgcd hi hii
  exact h2_3_outside_gaps_v3 w hpos hmono hgcd hi hii
