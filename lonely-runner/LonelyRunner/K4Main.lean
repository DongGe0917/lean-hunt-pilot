/-
# Lonely Runner — k=4 主定理骨架（里程碑 7，轨道 A）

对应进展-07.md：把进展-04 §4 的形式化续作清单 F13–F16 按 N=5 口径落地
（k=3 侧的原版已分别由 Upgrade.lean（F13/F14/F15）与 H23/F17（F16）承接）：

- **F13（N=5）**：`gcd_dvd_overlap5_card` / `gcd_dvd_overlap5_triple_card`——
  两两/三重重叠基数被 `gcd(gᵢ, gⱼ)` / `gcd(g₀, g₁, g₂)` 整除
  （纤维计数 + `gcd_mul_lcm_div`，与 Upgrade 的 N=4 版同机制）；
- **F14（N=5）**：`e5Of_classify`——缺陷 `e5Of` 的闭式分类表
  （只依赖 `W' mod 10` 与 `v'` 奇偶，取值 ⊆ [−5, 4]），及模态类两条推论
  `e5Of = −5 → W' % 10 = 5 ∧ v'` 偶、`e5Of = −1 → W' % 10 = 3 ∧ v'` 偶；
- **F15（N=5）/ K4-5**：`antipodal5_fail_iff`——对径失败 ⟺ 容斥方程
  `K4FailEq`（`5·(ΣΩᵢⱼ − Ω₀₁₂) = W + Σ gᵢ·e5Ofᵢ`）；
- **F16（N=5）**：主定理骨架 `core_lonely5`（以 `¬K4FailEq` 为唯一显式
  残差假设）与 H2_4 拼合形 `h2_4_outside_gap` / `h2_4_of_gapfree`，
  边界声明规格仿 k=3 里程碑 3b：未闭合处（K4-1 的 Θ(W) 重叠下界）
  全部收进 `K4FailEq` 一个显式假设，不用 sorry 顶替。
-/

import LonelyRunner.F17

namespace LonelyRunner

open Finset

/-! ## 基础设施：约化坏图样（N=5） -/

/-- 约化坏图样：`Bset5` 的 `m`-坐标版（`badF5_card_eq` 证明中的过滤集）。 -/
def Bpat5 (W' v' : ℕ) : Finset ℕ :=
  (Finset.range W').filter (fun r => badCond5 (2 * W') (((2 * r + 1) * v') % (2 * W')))

theorem mem_Bpat5 {W' v' r : ℕ} : r ∈ Bpat5 W' v' ↔
    r < W' ∧ badCond5 (2 * W') (((2 * r + 1) * v') % (2 * W')) := by
  simp [Bpat5, Finset.mem_filter, Finset.mem_range]

/-- `Bpat5` 与 `Bset5` 基数相等（`r ↦ 2r+1` 双射）。 -/
theorem bpat5_card_eq (W' v' : ℕ) : (Bpat5 W' v').card = (Bset5 W' v').card := by
  classical
  refine Finset.card_bij' (i := fun r _ => 2 * r + 1) (j := fun σ _ => σ / 2)
    (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
  · intro r hr
    rw [mem_Bpat5] at hr
    rw [mem_Bset5]
    refine ⟨?_, ?_, hr.2⟩
    · show 2 * r + 1 < 2 * W'
      omega
    · exact ⟨r, rfl⟩
  · intro σ hσ
    rw [mem_Bset5] at hσ
    obtain ⟨hσlt, hσodd, hσbad⟩ := hσ
    rw [mem_Bpat5]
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
    rw [mem_Bset5] at hσ
    obtain ⟨s, hs⟩ := hσ.2.1
    show 2 * (σ / 2) + 1 = σ
    omega

/-- 成员约化：`m ∈ BadF5 W v` 只依赖 `m % W'`（`W' = W / gcd v W`）。 -/
theorem mem_badF5_mod {W v m : ℕ} (hW : 0 < W) :
    m ∈ BadF5 W v ↔ m < W ∧ (m % (W / v.gcd W)) ∈ Bpat5 (W / v.gcd W) (v / v.gcd W) := by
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
  have hbad : badCond5 (2 * W) (((2 * m + 1) * v) % (2 * W))
      ↔ badCond5 (2 * W') (((2 * (m % W') + 1) * v') % (2 * W')) := by
    have h2W : 2 * W = g * (2 * W') := by rw [hWeq]; ring
    have hsub : 2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W'))
        = g * (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W')) := by
      rw [h2W, Nat.mul_sub_left_distrib]
    have hkey : 5 * min (g * (((2 * (m % W') + 1) * v') % (2 * W')))
          (2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W')))
        = g * (5 * min (((2 * (m % W') + 1) * v') % (2 * W'))
            (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W'))) := by
      rw [hsub, ← mul_min g _ _]; ring
    rw [hmod]
    unfold badCond5
    rw [hkey, h2W]
    exact Nat.mul_lt_mul_left hgpos
  rw [mem_badF5, mem_Bpat5]
  constructor
  · rintro ⟨hm, hb⟩
    exact ⟨hm, Nat.mod_lt m hW'pos, hbad.mp hb⟩
  · rintro ⟨hm, -, hb⟩
    exact ⟨hm, hbad.mpr hb⟩

/-! ## F13（N=5）：重叠基数的 gcd 整除 -/

/-- **F13（N=5，两两版）**：两坏集交集的基数被 `gcd(g₀, g₁)` 整除。
机制与 Upgrade 的 N=4 版逐字同构：交集成员资格只依赖
`m % lcm(W₀', W₁')`，纤维计数给出 `W / lcm(W₀', W₁') = gcd(g₀, g₁)`。 -/
theorem gcd_dvd_overlap5_card {W v₀ v₁ : ℕ} (hW : 0 < W) :
    (v₀.gcd W).gcd (v₁.gcd W) ∣ (BadF5 W v₀ ∩ BadF5 W v₁).card := by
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
  have hset : BadF5 W v₀ ∩ BadF5 W v₁
      = (Finset.range W).filter
        (fun m => (m % L) % W₀' ∈ Bpat5 W₀' (v₀ / g₀) ∧ (m % L) % W₁' ∈ Bpat5 W₁' (v₁ / g₁)) := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    rw [mem_badF5_mod hW, mem_badF5_mod hW]
    constructor
    · rintro ⟨⟨hm, h0⟩, ⟨-, h1⟩⟩
      refine ⟨hm, ?_, ?_⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L]
      · rwa [Nat.mod_mod_of_dvd m hW₁'L]
    · rintro ⟨hm, h0, h1⟩
      refine ⟨⟨hm, ?_⟩, ⟨hm, ?_⟩⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L] at h0
      · rwa [Nat.mod_mod_of_dvd m hW₁'L] at h1
  have hcard : (BadF5 W v₀ ∩ BadF5 W v₁).card
      = (W / L) * ((Finset.range L).filter
        (fun x => x % W₀' ∈ Bpat5 W₀' (v₀ / g₀) ∧ x % W₁' ∈ Bpat5 W₁' (v₁ / g₁))).card := by
    rw [hset]
    conv_lhs => rw [hWeq]
    exact card_filter_mod_fiber_gen
      (P := fun x => x % W₀' ∈ Bpat5 W₀' (v₀ / g₀) ∧ x % W₁' ∈ Bpat5 W₁' (v₁ / g₁))
      hLpos (W / L)
  have hWL : W / L = (v₀.gcd W).gcd (v₁.gcd W) := by
    have h := gcd_mul_lcm_div hW (Nat.gcd_dvd_right v₀ W) (Nat.gcd_dvd_right v₁ W)
    have h' : (v₀.gcd W).gcd (v₁.gcd W) * L = W := h
    conv_lhs => rw [← h']
    rw [Nat.mul_comm ((v₀.gcd W).gcd (v₁.gcd W)) L]
    exact Nat.mul_div_cancel_left _ hLpos
  rw [hcard, hWL]
  exact Dvd.intro _ rfl

/-- **F13（N=5，三重版）**：三坏集交集的基数被 `gcd(g₀, g₁, g₂)` 整除。
`lcm` 恒等式由 `gcd_mul_lcm_div` 两次复合
（先 `lcm(W₀', W₁') = W / gcd(g₀, g₁)`，再与 `W₂'` 复合）。 -/
theorem gcd_dvd_overlap5_triple_card {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) :
    ((v₀.gcd W).gcd (v₁.gcd W)).gcd (v₂.gcd W)
      ∣ (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card := by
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
  have hset : BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂
      = (Finset.range W).filter
        (fun m => (m % L) % W₀' ∈ Bpat5 W₀' (v₀ / g₀)
          ∧ (m % L) % W₁' ∈ Bpat5 W₁' (v₁ / g₁)
          ∧ (m % L) % W₂' ∈ Bpat5 W₂' (v₂ / g₂)) := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    rw [mem_badF5_mod hW, mem_badF5_mod hW, mem_badF5_mod hW]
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
  have hcard : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card
      = (W / L) * ((Finset.range L).filter
        (fun x => x % W₀' ∈ Bpat5 W₀' (v₀ / g₀)
          ∧ x % W₁' ∈ Bpat5 W₁' (v₁ / g₁)
          ∧ x % W₂' ∈ Bpat5 W₂' (v₂ / g₂))).card := by
    rw [hset]
    conv_lhs => rw [hWeq]
    exact card_filter_mod_fiber_gen
      (P := fun x => x % W₀' ∈ Bpat5 W₀' (v₀ / g₀)
          ∧ x % W₁' ∈ Bpat5 W₁' (v₁ / g₁)
          ∧ x % W₂' ∈ Bpat5 W₂' (v₂ / g₂))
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

/-! ## F14（N=5）：`e5Of` 分类表与模态类推论 -/

/-- **F14（N=5，`v'` 奇表）**：`e5Of` 只依赖 `W' = W / gcd v W` 模 10
（探针 `W' ≤ 300` 全量核对，闭式 `bset5_card_odd` 逐案读出）。 -/
theorem e5Of_odd_table {W v : ℕ} (hW : 0 < W) (hv : Odd (v / v.gcd W)) :
    ((W / v.gcd W) % 10 = 0 ∧ e5Of W v = 0)
    ∨ ((W / v.gcd W) % 10 = 1 ∧ e5Of W v = -2)
    ∨ ((W / v.gcd W) % 10 = 2 ∧ e5Of W v = -4)
    ∨ ((W / v.gcd W) % 10 = 3 ∧ e5Of W v = 4)
    ∨ ((W / v.gcd W) % 10 = 4 ∧ e5Of W v = 2)
    ∨ ((W / v.gcd W) % 10 = 5 ∧ e5Of W v = 0)
    ∨ ((W / v.gcd W) % 10 = 6 ∧ e5Of W v = -2)
    ∨ ((W / v.gcd W) % 10 = 7 ∧ e5Of W v = -4)
    ∨ ((W / v.gcd W) % 10 = 8 ∧ e5Of W v = 4)
    ∨ ((W / v.gcd W) % 10 = 9 ∧ e5Of W v = 2) := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'
  set v' := v / g with hv'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hcop : Nat.Coprime v' W' := Nat.coprime_div_gcd_div_gcd hgpos
  have he5 : e5Of W v = 5 * ((Bset5 W' v').card : ℤ) - 2 * (W' : ℤ) := rfl
  rw [bset5_card_odd hW'pos hv hcop] at he5
  have h10 : W' % 10 = 0 ∨ W' % 10 = 1 ∨ W' % 10 = 2 ∨ W' % 10 = 3 ∨ W' % 10 = 4
      ∨ W' % 10 = 5 ∨ W' % 10 = 6 ∨ W' % 10 = 7 ∨ W' % 10 = 8 ∨ W' % 10 = 9 := by omega
  rcases h10 with h | h | h | h | h | h | h | h | h | h
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr (Or.inl ⟨h, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by omega⟩))))))))

/-- **F14（N=5，`v'` 偶表）**：`v'` 偶迫使 `W'` 奇，`e5Of` 只依赖 `W' mod 10`
（闭式 `bset5_card_even` 逐案读出）。模态类关键值：`W' % 10 = 5 → e5Of = −5`、
`W' % 10 = 3 → e5Of = −1`。 -/
theorem e5Of_even_table {W v : ℕ} (hW : 0 < W) (hv : Even (v / v.gcd W)) :
    ((W / v.gcd W) % 10 = 1 ∧ e5Of W v = 3)
    ∨ ((W / v.gcd W) % 10 = 3 ∧ e5Of W v = -1)
    ∨ ((W / v.gcd W) % 10 = 5 ∧ e5Of W v = -5)
    ∨ ((W / v.gcd W) % 10 = 7 ∧ e5Of W v = 1)
    ∨ ((W / v.gcd W) % 10 = 9 ∧ e5Of W v = -3) := by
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
  have he5 : e5Of W v = 5 * ((Bset5 W' v').card : ℤ) - 2 * (W' : ℤ) := rfl
  rw [bset5_card_even hW'pos hv hcop] at he5
  have h10 : W' % 10 = 0 ∨ W' % 10 = 1 ∨ W' % 10 = 2 ∨ W' % 10 = 3 ∨ W' % 10 = 4
      ∨ W' % 10 = 5 ∨ W' % 10 = 6 ∨ W' % 10 = 7 ∨ W' % 10 = 8 ∨ W' % 10 = 9 := by omega
  rcases h10 with h | h | h | h | h | h | h | h | h | h
  · exfalso; omega
  · exact Or.inl ⟨h, by omega⟩
  · exfalso; omega
  · exact Or.inr (Or.inl ⟨h, by omega⟩)
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, by omega⟩)))
  · exfalso; omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, by omega⟩)))

/-- **F14（N=5，界）**：`−5 ≤ e5Of W v ≤ 4`（进展-04 §5.1 探针取值集的
形式化版；由两张分类表直接读出）。 -/
theorem e5Of_bounds {W v : ℕ} (hW : 0 < W) : -5 ≤ e5Of W v ∧ e5Of W v ≤ 4 := by
  rcases Nat.even_or_odd (v / v.gcd W) with hv | hv
  · have h := e5Of_even_table hW hv
    rcases h with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
  · have h := e5Of_odd_table hW hv
    rcases h with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
      | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega

/-- **F14 推论（模态类 −5）**：`e5Of = −5` 迫使 `W' % 10 = 5`（即 `5 ∣ W'`）
且 `v'` 偶——进展-07 轨道 B 刚性分层的第一块基石。 -/
theorem e5Of_eq_neg_five_imp {W v : ℕ} (hW : 0 < W) (h : e5Of W v = -5) :
    (W / v.gcd W) % 10 = 5 ∧ Even (v / v.gcd W) := by
  rcases Nat.even_or_odd (v / v.gcd W) with hv | hv
  · have ht := e5Of_even_table hW hv
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; omega
    · exfalso; omega
    · exact ⟨h1, hv⟩
    · exfalso; omega
    · exfalso; omega
  · have ht := e5Of_odd_table hW hv
    rcases ht with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
      | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> exfalso <;> omega

/-- **F14 推论（模态类 −1）**：`e5Of = −1` 迫使 `W' % 10 = 3` 且 `v'` 偶。 -/
theorem e5Of_eq_neg_one_imp {W v : ℕ} (hW : 0 < W) (h : e5Of W v = -1) :
    (W / v.gcd W) % 10 = 3 ∧ Even (v / v.gcd W) := by
  rcases Nat.even_or_odd (v / v.gcd W) with hv | hv
  · have ht := e5Of_even_table hW hv
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso; omega
    · exact ⟨h1, hv⟩
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
  · have ht := e5Of_odd_table hW hv
    rcases ht with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
      | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;> exfalso <;> omega

/-! ## F15（N=5）/ K4-5：对径失败 ⟺ 容斥方程 -/

/-- **k=4 失败方程（残差谓词）**：对径族全覆盖当且仅当
`5·(Ω₀₁ + Ω₀₂ + Ω₁₂ − Ω₀₁₂) = W + Σᵢ gᵢ·e5Ofᵢ`（进展-04 §5.1）。
这是 `core_lonely5` 唯一显式承接的未闭合点：K4-1 所缺的 Θ(W) 量级
重叠下界一旦给出，本方程即被排除。 -/
def K4FailEq (W v₀ v₁ v₂ : ℕ) : Prop :=
  5 * (((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ)
      + ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ)
      + ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
      - ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ))
    = (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
      + (v₂.gcd W : ℤ) * e5Of W v₂

/-- **F15（N=5）**：三杀手对径失败 ⟺ `K4FailEq`（三元容斥 +
`five_mul_badF5_card` 联立，与 N=4 的 `antipodal_fail_iff` 同机制）。 -/
theorem antipodal5_fail_iff {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) :
    BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W
      ↔ K4FailEq W v₀ v₁ v₂ := by
  have hA := five_mul_badF5_card (v := v₀) hW
  have hB := five_mul_badF5_card (v := v₁) hW
  have hC := five_mul_badF5_card (v := v₂) hW
  have hU : ((BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂).card : ℤ)
      = ((BadF5 W v₀).card + (BadF5 W v₁).card + (BadF5 W v₂).card : ℤ)
        - (((BadF5 W v₀ ∩ BadF5 W v₁).card + (BadF5 W v₀ ∩ BadF5 W v₂).card
            + (BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ))
        + ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) := by
    have c1 := Finset.card_union_add_card_inter (BadF5 W v₀ ∪ BadF5 W v₁) (BadF5 W v₂)
    have c2 := Finset.card_union_add_card_inter (BadF5 W v₀) (BadF5 W v₁)
    have c3 := Finset.card_union_add_card_inter
      (BadF5 W v₀ ∩ BadF5 W v₂) (BadF5 W v₁ ∩ BadF5 W v₂)
    have e1 : (BadF5 W v₀ ∪ BadF5 W v₁) ∩ BadF5 W v₂
        = (BadF5 W v₀ ∩ BadF5 W v₂) ∪ (BadF5 W v₁ ∩ BadF5 W v₂) :=
      Finset.union_inter_distrib_right _ _ _
    have e2 : (BadF5 W v₀ ∩ BadF5 W v₂) ∩ (BadF5 W v₁ ∩ BadF5 W v₂)
        = BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂ := by
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
        exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩
    rw [e1] at c1
    rw [e2] at c3
    omega
  have hsub : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ ⊆ Finset.range W :=
    Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hrc : (Finset.range W).card = W := Finset.card_range W
  constructor
  · intro hfail
    have hcard : ((BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂).card : ℤ) = (W : ℤ) := by
      have h' : (BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂).card = W := by
        rw [hfail, Finset.card_range]
      exact_mod_cast h'
    unfold K4FailEq
    omega
  · intro hEq
    have hcard : (BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂).card = W := by
      have h5 : ((BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂).card : ℤ) = (W : ℤ) := by
        unfold K4FailEq at hEq
        omega
      exact_mod_cast h5
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-! ## K4-4 刚性（第一步）：不交失败迫使 `Σ gᵢe5Ofᵢ = −W` -/

/-- **模态类刚性恒等式**：对径失败且三坏集两两不交时，
`Σᵢ gᵢ·e5Ofᵢ = −W`（由 `antipodal5_fail_iff` 直接读出：
失败方程左端 `5·(0 + 0 + 0 − Ω₀₁₂)` 中 `Ω₀₁₂ ≤ Ω₀₁ = 0`）。
探针核对：`w₃ ≤ 45` 的全部 1,722 个不交失败例无一违例
（`notes/probe_m7b_results.txt` N1）。 -/
theorem sum_e5Of_eq_neg_of_disjoint_fail {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0) :
    (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
      + (v₂.gcd W : ℤ) * e5Of W v₂ = -(W : ℤ) := by
  have hEq := (antipodal5_fail_iff hW).mp hfail
  have h012 : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card = 0 := by
    have hle : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card
        ≤ (BadF5 W v₀ ∩ BadF5 W v₁).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  unfold K4FailEq at hEq
  rw [h01, h02, h12, h012] at hEq
  omega

/-- **模态类刚性推论（K4-4）**：`(ΣgE5, Ωmax) = (−5, 0)` 的失败构型
迫使锚 `W = 5`——进展-04 §5.2 模态类（占失败例 60%）的锚被完全钉死；
其余刚性（`gᵢ = 1`、`e5Of` 型 `(−5, 0, 0)`、Z₅ 图样）由锚最大性与
F14 分类表在纸面接续（进展-07 §3）。 -/
theorem eq_five_of_modal {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hS : (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
      + (v₂.gcd W : ℤ) * e5Of W v₂ = -5) :
    W = 5 := by
  have h := sum_e5Of_eq_neg_of_disjoint_fail hW hfail h01 h02 h12
  rw [hS] at h
  omega

/-! ## F16（N=5）：主定理骨架与 H2_4 拼合 -/

/-- 对径族的杀手桥（N=5）：`m ∉ BadF5 W v` 时候选时刻 `(2m+1)/(2W)` 处
速度 `v` 的圆距离 `≥ 1/5`。 -/
theorem antipodal5_kill {W v m : ℕ} (hW : 0 < W) (hmW : m < W) (hm : m ∉ BadF5 W v) :
    dist (((((2 * m + 1 : ℕ) : ℝ) / ((2 * W : ℕ) : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0
      ≥ 1 / ((5 : ℕ) : ℝ) := by
  rw [mem_badF5] at hm
  have hnb : ¬ badCond5 (2 * W) (((2 * m + 1) * v) % (2 * W)) := fun h => hm ⟨hmW, h⟩
  have hnb' : ¬ (5 * min (((2 * m + 1) * v) % (2 * W))
      (2 * W - ((2 * m + 1) * v) % (2 * W)) < 2 * W) := hnb
  have hge : 2 * W ≤ 5 * min (((2 * m + 1) * v) % (2 * W))
      (2 * W - ((2 * m + 1) * v) % (2 * W)) := by omega
  exact (dist_candidate_ge_iff (2 * m + 1) v W 5 hW (by norm_num)).mpr hge

/-- **k=4 核心骨架（带 `K4FailEq` 显式边界）**：锚 `W` 与三杀手 `v₀, v₁, v₂`
只要不满足失败方程，对径族即给出孤独时刻（距离 `≥ 1/5`，锚一并计入）。
与 k=3 里程碑 3b 的 `core_lonely` 同规格：未闭合处收成显式假设
`¬ K4FailEq`，不以 sorry 顶替。 -/
theorem core_lonely5 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (hgap : ¬ K4FailEq W v₀ v₁ v₂) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  by_cases hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W
  · exact absurd ((antipodal5_fail_iff hW).mp hfail) hgap
  · obtain ⟨m, hmW, hm⟩ : ∃ m ∈ Finset.range W,
        m ∉ BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ := by
      by_contra hcon
      refine hfail (Finset.eq_of_subset_of_card_le ?_ ?_)
      · exact Finset.union_subset
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      · exact Finset.card_le_card
          (fun x hx => by_contra (fun hxnot => hcon ⟨x, hx, hxnot⟩))
    rw [Finset.mem_range] at hmW
    have hm0 : m ∉ BadF5 W v₀ := fun h => hm (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hm1 : m ∉ BadF5 W v₁ := fun h => hm (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hm2 : m ∉ BadF5 W v₂ := fun h => hm (Finset.mem_union_right _ h)
    refine ⟨((2 * m + 1 : ℕ) : ℝ) / ((2 * W : ℕ) : ℝ), by positivity, ?_, ?_, ?_, ?_⟩
    · have h := dist_antipode_anchor (2 * m + 1) W hW ⟨m, rfl⟩
      rw [h]
      norm_num
    · exact antipodal5_kill hW hmW hm0
    · exact antipodal5_kill hW hmW hm1
    · exact antipodal5_kill hW hmW hm2

/-- 锚下标：`Fin 4` 中最大的被 `4 + 1` 整除的速度下标（与 H2 陈述的
`(i)` 条件对齐）。 -/
def anchorIdx4 (w : Fin 4 → ℕ) : Fin 4 :=
  if (4 + 1) ∣ w 3 then 3 else if (4 + 1) ∣ w 2 then 2 else if (4 + 1) ∣ w 1 then 1 else 0

/-- 第一个杀手下标（锚之外的最小下标）。 -/
def killerA4 (w : Fin 4 → ℕ) : Fin 4 :=
  if (4 + 1) ∣ w 3 then 0 else if (4 + 1) ∣ w 2 then 0 else if (4 + 1) ∣ w 1 then 0 else 1

/-- 第二个杀手下标（锚之外居中的下标）。 -/
def killerB4 (w : Fin 4 → ℕ) : Fin 4 :=
  if (4 + 1) ∣ w 3 then 1 else if (4 + 1) ∣ w 2 then 1 else if (4 + 1) ∣ w 1 then 2 else 2

/-- 第三个杀手下标（锚之外的最大下标）。 -/
def killerC4 (w : Fin 4 → ℕ) : Fin 4 :=
  if (4 + 1) ∣ w 3 then 2 else if (4 + 1) ∣ w 2 then 3 else if (4 + 1) ∣ w 1 then 3 else 3

/-- **k=4 主定理（带 `K4FailEq` 显式边界）**：在 `H2k 4` 的全部前提下，
若锚四元组 `(W, v₀, v₁, v₂)` 不满足失败方程，则孤独时刻存在。
假设 (ii) 在计数骨架层未被使用——它正是纸面分析中预期进入
K4-1/K4-4 缺口的入口（进展-04 §5.2 D3），此处以 `K4FailEq`
排除假设显式承接，与 k=3 里程碑 3b 的边界声明同规格。 -/
theorem h2_4_outside_gap (w : Fin 4 → ℕ)
    (hpos : ∀ i : Fin 4, 0 < w i)
    (hmono : StrictMono w)
    (hgcd : Finset.univ.gcd w = 1)
    (hi : ∃ i : Fin 4, (4 + 1) ∣ w i)
    (hii : ∃ i j : Fin 4, i.val + 1 = j.val ∧ j.val + 1 < 4 ∧ (4 - 1) * w j < 2 * 4 * w i)
    (hgap : ¬ K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w)) (w (killerC4 w))) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 4,
      dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 + 1 : ℕ) : ℝ) := by
  have hdvd : (4 + 1) ∣ w (anchorIdx4 w) := by
    by_cases h3 : (4 + 1) ∣ w 3
    · rw [show anchorIdx4 w = 3 from by unfold anchorIdx4; rw [if_pos h3]]
      exact h3
    · by_cases h2 : (4 + 1) ∣ w 2
      · rw [show anchorIdx4 w = 2 from by unfold anchorIdx4; rw [if_neg h3, if_pos h2]]
        exact h2
      · by_cases h1 : (4 + 1) ∣ w 1
        · rw [show anchorIdx4 w = 1 from by unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_pos h1]]
          exact h1
        · rw [show anchorIdx4 w = 0 from by unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_neg h1]]
          obtain ⟨i, hi'⟩ := hi
          fin_cases i
          · exact hi'
          · exact absurd hi' h1
          · exact absurd hi' h2
          · exact absurd hi' h3
  obtain ⟨t, ht0, hWd, hv₀d, hv₁d, hv₂d⟩ := core_lonely5 (W := w (anchorIdx4 w))
    (v₀ := w (killerA4 w)) (v₁ := w (killerB4 w)) (v₂ := w (killerC4 w)) (hpos _) hgap
  have h15 : (1 : ℝ) / ((4 + 1 : ℕ) : ℝ) = 1 / ((5 : ℕ) : ℝ) := by norm_num
  refine ⟨t, ht0, fun i => ?_⟩
  rw [h15]
  by_cases h3 : (4 + 1) ∣ w 3
  · have ha : anchorIdx4 w = 3 := by unfold anchorIdx4; rw [if_pos h3]
    have hA : killerA4 w = 0 := by unfold killerA4; rw [if_pos h3]
    have hB : killerB4 w = 1 := by unfold killerB4; rw [if_pos h3]
    have hC : killerC4 w = 2 := by unfold killerC4; rw [if_pos h3]
    fin_cases i
    · rwa [hA] at hv₀d
    · rwa [hB] at hv₁d
    · rwa [hC] at hv₂d
    · rwa [ha] at hWd
  · by_cases h2 : (4 + 1) ∣ w 2
    · have ha : anchorIdx4 w = 2 := by unfold anchorIdx4; rw [if_neg h3, if_pos h2]
      have hA : killerA4 w = 0 := by unfold killerA4; rw [if_neg h3, if_pos h2]
      have hB : killerB4 w = 1 := by unfold killerB4; rw [if_neg h3, if_pos h2]
      have hC : killerC4 w = 3 := by unfold killerC4; rw [if_neg h3, if_pos h2]
      fin_cases i
      · rwa [hA] at hv₀d
      · rwa [hB] at hv₁d
      · rwa [ha] at hWd
      · rwa [hC] at hv₂d
    · by_cases h1 : (4 + 1) ∣ w 1
      · have ha : anchorIdx4 w = 1 := by unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_pos h1]
        have hA : killerA4 w = 0 := by unfold killerA4; rw [if_neg h3, if_neg h2, if_pos h1]
        have hB : killerB4 w = 2 := by unfold killerB4; rw [if_neg h3, if_neg h2, if_pos h1]
        have hC : killerC4 w = 3 := by unfold killerC4; rw [if_neg h3, if_neg h2, if_pos h1]
        fin_cases i
        · rwa [hA] at hv₀d
        · rwa [ha] at hWd
        · rwa [hB] at hv₁d
        · rwa [hC] at hv₂d
      · have ha : anchorIdx4 w = 0 := by unfold anchorIdx4; rw [if_neg h3, if_neg h2, if_neg h1]
        have hA : killerA4 w = 1 := by unfold killerA4; rw [if_neg h3, if_neg h2, if_neg h1]
        have hB : killerB4 w = 2 := by unfold killerB4; rw [if_neg h3, if_neg h2, if_neg h1]
        have hC : killerC4 w = 3 := by unfold killerC4; rw [if_neg h3, if_neg h2, if_neg h1]
        fin_cases i
        · rwa [ha] at hWd
        · rwa [hA] at hv₀d
        · rwa [hB] at hv₁d
        · rwa [hC] at hv₂d

/-- 拼合形：若一切 `Fin 4` 速度四元组的锚四元组都避开失败方程，
则 `H2_4` 成立。 -/
theorem h2_4_of_gapfree
    (hgap : ∀ w : Fin 4 → ℕ, (∀ i, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
      ¬ K4FailEq (w (anchorIdx4 w)) (w (killerA4 w)) (w (killerB4 w)) (w (killerC4 w))) :
    H2_4 := by
  intro w hpos hmono hgcd hi hii
  exact h2_4_outside_gap w hpos hmono hgcd hi hii (hgap w hpos hmono hgcd)

end LonelyRunner
