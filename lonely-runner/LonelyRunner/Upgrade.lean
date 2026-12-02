/-
# Lonely Runner — k=3 主定理升级（里程碑 5：进展-04 轨道 A 的形式化）

- F13 `gcd_dvd_overlap_card`：`gcd(g₀, g₁) ∣ Ω`（纤维计数 + lcm 恒等式）；
- F14 `eOf_classify` 与三个 2-adic 推论：缺陷 `eOf` 的闭式分类表
  （由 F2/F3 读出），`eOf = ±1 → 4 ∣ gcd`、`eOf = −2 → 2 ∣ gcd`；
- F15 `badQ_card_eq` + `Qset` 计数表：`F+` 坏集基数的一般 `g` 版本；
- F16 `zone_rigidity`（引理 Z）+ `gcd_eq_of_eOf_zero_pair`：
  `(0,0)` 失败构型迫使 `g₀ = g₁`；
- 主定理升级 `core_lonely_v2` / `h2_3_outside_gaps_v2`：
  `¬K1Config` 假设整体消去，`¬K2Config` 收窄为仅排除 K2-iii 子情形
  （`K2iiiConfig`：`(e_A, e_B) = (+1, 0)` 且 `4 ∣ v_A'`）的显式假设。
  进展-04 §2 的纸面闭合在此落地；K2-iii 本身仍是纸面卡点（轨道 B）。
-/

import LonelyRunner.H23
import LonelyRunner.K4

namespace LonelyRunner

open Finset

/-! ## 基础设施：通用纤维计数与 BadF 成员约化 -/

/-- 通用纤维计数：谓词只依赖 `m % n` 时，`[0, g·n)` 上的过滤基数
是 `[0, n)` 上的 `g` 倍（`card_filter_mod_fiber` 的一般谓词版）。 -/
theorem card_filter_mod_fiber_gen {P : ℕ → Prop} [DecidablePred P] {n : ℕ} (hn : 0 < n)
    (g : ℕ) :
    ((Finset.range (g * n)).filter (fun m => P (m % n))).card
      = g * (Finset.filter P (Finset.range n)).card := by
  classical
  have hmaps : (Finset.filter (fun m => P (m % n)) (Finset.range (g * n)) : Set ℕ).MapsTo
      (fun m => m % n) (Finset.filter P (Finset.range n)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt x hn, hx.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ r ∈ Finset.filter P (Finset.range n),
      Finset.card (Finset.filter (fun m => m % n = r)
        (Finset.filter (fun m => P (m % n)) (Finset.range (g * n)))) = g := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrn, hrP⟩ := hr
    have hset : Finset.filter (fun m => m % n = r)
          (Finset.filter (fun m => P (m % n)) (Finset.range (g * n)))
        = (Finset.range g).image (fun j => r + j * n) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm, -⟩, hmr⟩
        refine ⟨m / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hm), ?_⟩
        have h := Nat.div_add_mod m n
        rw [hmr] at h
        calc r + (m / n) * n = n * (m / n) + r := by ring
          _ = m := h
      · rintro ⟨j, hj, rfl⟩
        have hmod : (r + j * n) % n = r := by
          have e : r + j * n = r + n * j := by ring
          rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrn]
        refine ⟨⟨?_, ?_⟩, hmod⟩
        · calc r + j * n < n + j * n := Nat.add_lt_add_right hrn _
            _ = (j + 1) * n := by ring
            _ ≤ g * n := Nat.mul_le_mul (by omega : j + 1 ≤ g) (le_refl n)
        · rwa [hmod]
    rw [hset, Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ hab
    simp only at hab
    have h2 : a * n = b * n := by omega
    exact Nat.mul_right_cancel hn h2
  calc (∑ r ∈ Finset.filter P (Finset.range n),
        Finset.card (Finset.filter (fun m => m % n = r)
          (Finset.filter (fun m => P (m % n)) (Finset.range (g * n)))))
      = ∑ _r ∈ Finset.filter P (Finset.range n), g :=
        Finset.sum_congr rfl hfib
    _ = g * (Finset.filter P (Finset.range n)).card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- 约化坏图样：`Bset` 的 `m`-坐标版（`badF_card_eq` 证明中的过滤集）。 -/
def Bpat (W' v' : ℕ) : Finset ℕ :=
  (Finset.range W').filter (fun r => badCond (2 * W') (((2 * r + 1) * v') % (2 * W')))

theorem mem_Bpat {W' v' r : ℕ} : r ∈ Bpat W' v' ↔
    r < W' ∧ badCond (2 * W') (((2 * r + 1) * v') % (2 * W')) := by
  simp [Bpat, Finset.mem_filter, Finset.mem_range]

/-- `Bpat` 与 `Bset` 基数相等（`r ↦ 2r+1` 双射）。 -/
theorem bpat_card_eq (W' v' : ℕ) : (Bpat W' v').card = (Bset W' v').card := by
  classical
  refine Finset.card_bij' (i := fun r _ => 2 * r + 1) (j := fun σ _ => σ / 2)
    (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
  · intro r hr
    rw [mem_Bpat] at hr
    rw [mem_Bset]
    refine ⟨?_, ?_, hr.2⟩
    · show 2 * r + 1 < 2 * W'
      omega
    · exact ⟨r, rfl⟩
  · intro σ hσ
    rw [mem_Bset] at hσ
    obtain ⟨hσlt, hσodd, hσbad⟩ := hσ
    rw [mem_Bpat]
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
    rw [mem_Bset] at hσ
    obtain ⟨s, hs⟩ := hσ.2.1
    show 2 * (σ / 2) + 1 = σ
    omega

/-- 成员约化：`m ∈ BadF W v` 只依赖 `m % W'`（`W' = W / gcd v W`）。 -/
theorem mem_badF_mod {W v m : ℕ} (hW : 0 < W) :
    m ∈ BadF W v ↔ m < W ∧ (m % (W / v.gcd W)) ∈ Bpat (W / v.gcd W) (v / v.gcd W) := by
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
  have hbad : badCond (2 * W) (((2 * m + 1) * v) % (2 * W))
      ↔ badCond (2 * W') (((2 * (m % W') + 1) * v') % (2 * W')) := by
    have h2W : 2 * W = g * (2 * W') := by rw [hWeq]; ring
    have hsub : 2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W'))
        = g * (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W')) := by
      rw [h2W, Nat.mul_sub_left_distrib]
    have hkey : 4 * min (g * (((2 * (m % W') + 1) * v') % (2 * W')))
          (2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W')))
        = g * (4 * min (((2 * (m % W') + 1) * v') % (2 * W'))
            (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W'))) := by
      rw [hsub, ← mul_min g _ _]; ring
    rw [hmod]
    unfold badCond
    rw [hkey, h2W]
    exact Nat.mul_lt_mul_left hgpos
  rw [mem_badF, mem_Bpat]
  constructor
  · rintro ⟨hm, hb⟩
    exact ⟨hm, Nat.mod_lt m hW'pos, hbad.mp hb⟩
  · rintro ⟨hm, -, hb⟩
    exact ⟨hm, hbad.mpr hb⟩

/-! ## F14：`eOf` 分类表与 2-adic 推论 -/

/-- **F14（分类表）**：缺陷 `eOf W v ∈ {−2, −1, 0, 1}`，且
`eOf = 1` 或 `−1` 时 `W' = W / gcd v W` 为奇数、`eOf = −2` 时 `W' % 4 = 2`
（进展-04 §2 引理 2adic；由 F2/F3 闭式逐案读出）。 -/
theorem eOf_classify {W v : ℕ} (hW : 0 < W) :
    (-2 ≤ eOf W v ∧ eOf W v ≤ 1)
    ∧ (eOf W v = 1 → (W / v.gcd W) % 2 = 1)
    ∧ (eOf W v = -1 → (W / v.gcd W) % 2 = 1)
    ∧ (eOf W v = -2 → (W / v.gcd W) % 4 = 2) := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'
  set v' := v / g with hv'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hcop : Nat.Coprime v' W' := Nat.coprime_div_gcd_div_gcd hgpos
  have hW'4 : W' % 4 = 0 ∨ W' % 4 = 1 ∨ W' % 4 = 2 ∨ W' % 4 = 3 := by omega
  have heOf : eOf W v = 2 * ((Bset W' v').card : ℤ) - (W' : ℤ) := rfl
  rcases Nat.even_or_odd v' with heven | hodd
  · -- v' 偶：W' 必奇，闭式两行
    have hW'odd : W' % 2 = 1 := by
      rcases Nat.even_or_odd W' with hev | hodd
      · exfalso
        obtain ⟨a, ha⟩ := hev
        obtain ⟨b, hb⟩ := heven
        have hdvd : 2 ∣ Nat.gcd v' W' := Nat.dvd_gcd ⟨b, by omega⟩ ⟨a, by omega⟩
        have hcop1 : Nat.gcd v' W' = 1 := hcop
        rw [hcop1] at hdvd
        obtain ⟨c, hc⟩ := hdvd
        omega
      · exact Nat.odd_iff.mp hodd
    rw [bset_card_even hW'pos heven hcop] at heOf
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs at heOf <;> omega
    · intro h; split_ifs at heOf <;> omega
    · intro h; split_ifs at heOf <;> omega
    · intro h; split_ifs at heOf <;> omega
  · rw [bset_card_odd hW'pos hodd hcop] at heOf
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs at heOf <;> omega
    · intro h; split_ifs at heOf <;> omega
    · intro h; split_ifs at heOf <;> omega
    · intro h; split_ifs at heOf <;> omega

/-- **F14a**：`eOf = 1 → 4 ∣ gcd v W`（`4 ∣ W` 时；进展-04 §2.1(a)(c) 的输入）。 -/
theorem four_dvd_gcd_of_eOf_eq_one {W v : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (h : eOf W v = 1) : 4 ∣ v.gcd W := by
  have hodd : (W / v.gcd W) % 2 = 1 := (eOf_classify hW).2.1 h
  have hWeq : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hmod : (v.gcd W * (W / v.gcd W)) % 4
      = ((v.gcd W % 4) * ((W / v.gcd W) % 4)) % 4 := Nat.mul_mod _ _ _
  have hW'4 : (W / v.gcd W) % 4 = 1 ∨ (W / v.gcd W) % 4 = 3 := by omega
  rcases hW'4 with h4 | h4 <;> rw [hWeq] at hW4 <;> rw [h4] at hmod <;> omega

/-- **F14b**：`eOf = −1 → 4 ∣ gcd v W`。 -/
theorem four_dvd_gcd_of_eOf_eq_neg_one {W v : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (h : eOf W v = -1) : 4 ∣ v.gcd W := by
  have hodd : (W / v.gcd W) % 2 = 1 := (eOf_classify hW).2.2.1 h
  have hWeq : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hmod : (v.gcd W * (W / v.gcd W)) % 4
      = ((v.gcd W % 4) * ((W / v.gcd W) % 4)) % 4 := Nat.mul_mod _ _ _
  have hW'4 : (W / v.gcd W) % 4 = 1 ∨ (W / v.gcd W) % 4 = 3 := by omega
  rcases hW'4 with h4 | h4 <;> rw [hWeq] at hW4 <;> rw [h4] at hmod <;> omega

/-- **F14c**：`eOf = −2 → 2 ∣ gcd v W`（进展-04 §2.1(d) 的输入）。 -/
theorem two_dvd_gcd_of_eOf_eq_neg_two {W v : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (h : eOf W v = -2) : 2 ∣ v.gcd W := by
  have h2 : (W / v.gcd W) % 4 = 2 := (eOf_classify hW).2.2.2 h
  have hWeq : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hmod : (v.gcd W * (W / v.gcd W)) % 4
      = ((v.gcd W % 4) * ((W / v.gcd W) % 4)) % 4 := Nat.mul_mod _ _ _
  rw [hWeq] at hW4
  rw [h2] at hmod
  omega

/-! ## F13：`gcd(g₀, g₁) ∣ Ω` -/

/-- 算术恒等式：`g₀, g₁ ∣ W` 时 `gcd(g₀, g₁) · lcm(W/g₀, W/g₁) = W`。 -/
theorem gcd_mul_lcm_div {W g₀ g₁ : ℕ} (hW : 0 < W) (hg₀ : g₀ ∣ W) (hg₁ : g₁ ∣ W) :
    Nat.gcd g₀ g₁ * Nat.lcm (W / g₀) (W / g₁) = W := by
  have hg₀pos : 0 < g₀ := Nat.pos_of_dvd_of_pos hg₀ hW
  have hg₁pos : 0 < g₁ := Nat.pos_of_dvd_of_pos hg₁ hW
  set d := Nat.gcd g₀ g₁ with hd
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left g₁ hg₀pos
  set a := g₀ / d with ha
  set b := g₁ / d with hb
  have hg₀eq : g₀ = d * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left g₀ g₁)).symm
  have hg₁eq : g₁ = d * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right g₀ g₁)).symm
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hdpos
  -- lcm(g₀, g₁) = d·a·b，且整除 W
  have hlcm01 : Nat.lcm g₀ g₁ = d * (a * b) := by
    have h := Nat.gcd_mul_lcm g₀ g₁
    rw [hg₀eq, hg₁eq, Nat.gcd_mul_left, hcop] at h
    -- h : d * 1 * Nat.lcm (d * a) (d * b) = d * a * (d * b)
    have h' : d * Nat.lcm (d * a) (d * b) = d * (d * (a * b)) := by
      have h'' : d * Nat.lcm (d * a) (d * b) = d * a * (d * b) := by simpa using h
      rw [h'']; ring
    rw [hg₀eq, hg₁eq]
    exact Nat.mul_left_cancel hdpos h'
  have hlcmW : d * (a * b) ∣ W := by
    rw [← hlcm01]
    exact Nat.lcm_dvd hg₀ hg₁
  obtain ⟨t, ht⟩ := hlcmW
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · rw [h0, mul_zero] at ht; omega
    · exact hpos
  -- W / g₀ = b * t，W / g₁ = a * t
  have hWg₀ : W / g₀ = b * t := by
    have e : W = g₀ * (b * t) := by rw [ht, hg₀eq]; ring
    rw [e, Nat.mul_div_cancel_left _ hg₀pos]
  have hWg₁ : W / g₁ = a * t := by
    have e : W = g₁ * (a * t) := by rw [ht, hg₁eq]; ring
    rw [e, Nat.mul_div_cancel_left _ hg₁pos]
  -- lcm(b*t, a*t) = t * (a * b)
  have hlcmlast : Nat.lcm (b * t) (a * t) = t * (a * b) := by
    have h := Nat.gcd_mul_lcm (b * t) (a * t)
    rw [Nat.gcd_mul_right, Nat.gcd_comm b a, hcop] at h
    -- h : 1 * t * Nat.lcm (b * t) (a * t) = b * t * (a * t)
    have h' : t * Nat.lcm (b * t) (a * t) = t * (t * (a * b)) := by
      have h'' : t * Nat.lcm (b * t) (a * t) = b * t * (a * t) := by simpa using h
      rw [h'']; ring
    exact Nat.mul_left_cancel htpos h'
  rw [hWg₀, hWg₁, hlcmlast, ht]
  ring

/-- **F13**：两坏集交集的基数被 `gcd(g₀, g₁)` 整除（进展-04 §2 引理 T 推论）。
机制：交集成员资格只依赖 `m % lcm(W₀', W₁')`，纤维计数给出
`W / lcm(W₀', W₁') = gcd(g₀, g₁)` 整除基数。 -/
theorem gcd_dvd_overlap_card {W v₀ v₁ : ℕ} (hW : 0 < W) :
    (v₀.gcd W).gcd (v₁.gcd W) ∣ (BadF W v₀ ∩ BadF W v₁).card := by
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
  -- 交集 = 以 L 为周期的过滤集
  have hset : BadF W v₀ ∩ BadF W v₁
      = (Finset.range W).filter
        (fun m => (m % L) % W₀' ∈ Bpat W₀' (v₀ / g₀) ∧ (m % L) % W₁' ∈ Bpat W₁' (v₁ / g₁)) := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    rw [mem_badF_mod hW, mem_badF_mod hW]
    constructor
    · rintro ⟨⟨hm, h0⟩, ⟨-, h1⟩⟩
      refine ⟨hm, ?_, ?_⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L]
      · rwa [Nat.mod_mod_of_dvd m hW₁'L]
    · rintro ⟨hm, h0, h1⟩
      refine ⟨⟨hm, ?_⟩, ⟨hm, ?_⟩⟩
      · rwa [Nat.mod_mod_of_dvd m hW₀'L] at h0
      · rwa [Nat.mod_mod_of_dvd m hW₁'L] at h1
  have hcard : (BadF W v₀ ∩ BadF W v₁).card
      = (W / L) * ((Finset.range L).filter
        (fun x => x % W₀' ∈ Bpat W₀' (v₀ / g₀) ∧ x % W₁' ∈ Bpat W₁' (v₁ / g₁))).card := by
    rw [hset]
    conv_lhs => rw [hWeq]
    exact card_filter_mod_fiber_gen
      (P := fun x => x % W₀' ∈ Bpat W₀' (v₀ / g₀) ∧ x % W₁' ∈ Bpat W₁' (v₁ / g₁))
      hLpos (W / L)
  have hWL : W / L = (v₀.gcd W).gcd (v₁.gcd W) := by
    have h := gcd_mul_lcm_div hW (Nat.gcd_dvd_right v₀ W) (Nat.gcd_dvd_right v₁ W)
    -- h : gcd(g₀,g₁) * lcm(W/g₀, W/g₁) = W（以 set 折叠口径即 gcd(g₀,g₁) * L = W）
    have h' : (v₀.gcd W).gcd (v₁.gcd W) * L = W := h
    conv_lhs => rw [← h']
    rw [Nat.mul_comm ((v₀.gcd W).gcd (v₁.gcd W)) L]
    exact Nat.mul_div_cancel_left _ hLpos
  rw [hcard, hWL]
  exact Dvd.intro _ rfl

/-! ## F15：`F+` 坏集基数的一般 `g` 版本 -/

/-- 约化 `F+` 图样：`Qset W' v'` 的基数乘以 `g` 即 `|BadQ W v|`。 -/
def Qset (W' v' : ℕ) : Finset ℕ :=
  (Finset.range W').filter
    (fun r => min (((4 * r + 1) * v') % (4 * W')) (4 * W' - ((4 * r + 1) * v') % (4 * W'))
      < W')

theorem mem_Qset {W' v' r : ℕ} : r ∈ Qset W' v' ↔
    r < W' ∧ min (((4 * r + 1) * v') % (4 * W')) (4 * W' - ((4 * r + 1) * v') % (4 * W'))
      < W' := by
  simp [Qset, Finset.mem_filter, Finset.mem_range]

/-- `F+` 纤维约化：`|BadQ W v| = g · |Qset W' v'|`（`badF_card_eq` 的 `F+` 版）。 -/
theorem badQ_card_eq (W v : ℕ) (hW : 0 < W) :
    (BadQ W v).card
      = v.gcd W * (Qset (W / v.gcd W) (v / v.gcd W)).card := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'
  set v' := v / g with hv'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hWeq : W = g * W' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)).symm
  have hmod : ∀ j : ℕ, ((4 * j + 1) * v) % (4 * W)
      = g * (((4 * (j % W') + 1) * v') % (4 * W')) := by
    intro j
    have e1 : 4 * j + 1 = (4 * (j % W') + 1) + (4 * W') * (j / W') := by
      have h := Nat.div_add_mod j W'
      have e : (4 * W') * (j / W') = 4 * (W' * (j / W')) := by ring
      omega
    have step1 : ((4 * j + 1) * v') % (4 * W') = ((4 * (j % W') + 1) * v') % (4 * W') := by
      have e2 : (4 * j + 1) * v' = ((4 * (j % W') + 1) * v') + (4 * W') * ((j / W') * v') := by
        rw [e1]; ring
      rw [e2, Nat.add_mul_mod_self_left]
    have h4W : 4 * W = g * (4 * W') := by rw [hWeq]; ring
    calc ((4 * j + 1) * v) % (4 * W)
        = (g * ((4 * j + 1) * v')) % (g * (4 * W')) := by rw [h4W]; congr 1; rw [hveq]; ring
      _ = g * (((4 * j + 1) * v') % (4 * W')) := Nat.mul_mod_mul_left _ _ _
      _ = g * (((4 * (j % W') + 1) * v') % (4 * W')) := by rw [step1]
  have hbad : ∀ j : ℕ,
      min (((4 * j + 1) * v) % (4 * W)) (4 * W - ((4 * j + 1) * v) % (4 * W)) < W
      ↔ min (((4 * (j % W') + 1) * v') % (4 * W')) (4 * W' - ((4 * (j % W') + 1) * v') % (4 * W'))
          < W' := by
    intro j
    have h4W : 4 * W = g * (4 * W') := by rw [hWeq]; ring
    have hsub : 4 * W - g * (((4 * (j % W') + 1) * v') % (4 * W'))
        = g * (4 * W' - ((4 * (j % W') + 1) * v') % (4 * W')) := by
      rw [h4W, Nat.mul_sub_left_distrib]
    have hkey : min (g * (((4 * (j % W') + 1) * v') % (4 * W')))
          (4 * W - g * (((4 * (j % W') + 1) * v') % (4 * W')))
        = g * min (((4 * (j % W') + 1) * v') % (4 * W'))
            (4 * W' - ((4 * (j % W') + 1) * v') % (4 * W')) := by
      rw [hsub, ← mul_min g _ _]
    rw [hmod j, hkey, hWeq]
    exact Nat.mul_lt_mul_left hgpos
  have hset : BadQ W v
      = Finset.filter
          (fun j => min (((4 * (j % W') + 1) * v') % (4 * W'))
            (4 * W' - ((4 * (j % W') + 1) * v') % (4 * W')) < W')
          (Finset.range (g * W')) := by
    ext j
    simp only [mem_badQ, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hb⟩
      exact ⟨by omega, (hbad j).mp hb⟩
    · rintro ⟨hj, hb⟩
      exact ⟨by omega, (hbad j).mpr hb⟩
  rw [hset]
  exact card_filter_mod_fiber_gen
    (P := fun r => min (((4 * r + 1) * v') % (4 * W')) (4 * W' - ((4 * r + 1) * v') % (4 * W'))
      < W') hW'pos g

/-- `[0, n)` 中奇数个数 `= n / 2`。 -/
theorem odd_card_range (n : ℕ) :
    ((Finset.range n).filter (fun u => Odd u)).card = n / 2 := by
  classical
  have hset : (Finset.range n).filter (fun u => Odd u)
      = (Finset.range (n / 2)).image (fun k => 2 * k + 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, hodd⟩
      obtain ⟨s, hs⟩ := hodd
      exact ⟨u / 2, Nat.div_lt_of_lt_mul (by omega), by omega⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨by omega, ⟨k, rfl⟩⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro a _ b _ hab
  simp only at hab
  omega

/-- 奇坏区（模 `4W'`、阈值 `W'` 的坏区中奇剩余全体）。 -/
def OddZone (W' : ℕ) : Finset ℕ :=
  (Finset.range (4 * W')).filter (fun u => Odd u ∧ min u (4 * W' - u) < W')

/-- 奇坏区基数 `= 2 · (W' / 2)`：低端 `u < W'` 与高端 `u > 3W'` 各贡献
`W'/2`（反射 `u ↦ 4W' − u` 对合）。 -/
theorem oddZone_card (W' : ℕ) : (OddZone W').card = 2 * (W' / 2) := by
  classical
  set A := (Finset.range (4 * W')).filter (fun u => Odd u ∧ u < W') with hA
  set B := (Finset.range (4 * W')).filter (fun u => Odd u ∧ 3 * W' < u) with hB
  have hsplit : OddZone W' = A ∪ B := by
    ext u
    simp only [OddZone, A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hu, hodd, hmin⟩
      by_cases h1 : u < W'
      · exact Or.inl ⟨hu, hodd, h1⟩
      · have h2 : 3 * W' < u := by
          have h3 : 4 * W' - u < W' := by
            rcases le_total u (4 * W' - u) with hle | hle
            · rw [min_eq_left hle] at hmin
              omega
            · rw [min_eq_right hle] at hmin
              exact hmin
          omega
        exact Or.inr ⟨hu, hodd, h2⟩
    · rintro (⟨hu, hodd, h1⟩ | ⟨hu, hodd, h2⟩)
      · exact ⟨hu, hodd, lt_of_le_of_lt (min_le_left u (4 * W' - u)) h1⟩
      · exact ⟨hu, hodd, by
          have hle : min u (4 * W' - u) ≤ 4 * W' - u := min_le_right _ _
          omega⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [A, B, Finset.mem_filter] at ha hb
    omega
  have hAcard : A.card = W' / 2 := by
    have hset : A = (Finset.range W').filter (fun u => Odd u) := by
      ext u
      simp only [A, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, hodd, hu⟩
        exact ⟨hu, hodd⟩
      · rintro ⟨hu, hodd⟩
        exact ⟨by omega, hodd, hu⟩
    rw [hset, odd_card_range]
  have hBcard : B.card = W' / 2 := by
    have hbij : B.card = A.card := by
      refine Finset.card_bij' (i := fun u _ => 4 * W' - u) (j := fun u _ => 4 * W' - u)
        (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
      · intro u hu
        simp only [B, Finset.mem_filter, Finset.mem_range] at hu
        obtain ⟨hu4, hodd, hu3⟩ := hu
        simp only [A, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_, by omega⟩
        obtain ⟨s, hs⟩ := hodd
        exact ⟨2 * W' - s - 1, by omega⟩
      · intro u hu
        simp only [A, Finset.mem_filter, Finset.mem_range] at hu
        obtain ⟨hu4, hodd, hu1⟩ := hu
        obtain ⟨s, hs⟩ := hodd
        simp only [B, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, ⟨2 * W' - s - 1, by omega⟩, by omega⟩
      · intro u hu
        simp only [B, Finset.mem_filter, Finset.mem_range] at hu
        omega
      · intro u hu
        simp only [A, Finset.mem_filter, Finset.mem_range] at hu
        omega
    rw [hbij, hAcard]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
  omega

/-- 反射取模：`((M − x)·v) % M = M − (x·v) % M`（当 `(x·v) % M ≠ 0`）。 -/
theorem mod_sub_mul {M x v : ℕ} (hxv : x * v ≤ M * v) (hM : 0 < M)
    (hσ : (x * v) % M ≠ 0) :
    ((M - x) * v) % M = M - (x * v) % M := by
  classical
  set q := (x * v) / M with hq
  set σ := (x * v) % M with hσdef
  have hdiv : M * q + σ = x * v := Nat.div_add_mod (x * v) M
  have hσpos : 0 < σ := Nat.pos_of_ne_zero hσ
  have hσlt : σ < M := Nat.mod_lt _ hM
  have hq2 : q < v := by
    by_contra hcon
    have hle : M * v ≤ M * q := Nat.mul_le_mul_left M (Nat.le_of_not_lt hcon)
    omega
  have e : (M - x) * v = (M - σ) + M * (v - q - 1) := by
    have e1 : (M - x) * v = M * v - x * v := Nat.sub_mul M x v
    have e2 : M * (v - q - 1) = M * v - M * q - M := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hle1 : M * q + σ ≤ M * v := by rw [hdiv]; exact hxv
    have hle2 : M * q + M ≤ M * v := by
      have hle : M * (q + 1) ≤ M * v := Nat.mul_le_mul_left M (by omega : q + 1 ≤ v)
      rwa [Nat.mul_add, Nat.mul_one] at hle
    rw [e1, ← hdiv, e2]
    omega
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : M - σ < M)]

/-- **F15（奇支）**：`v'` 奇时 `|Qset W' v'| = W' / 2`。
机制（进展-04 §2.1(b) 梗概的形式化）：`×v'` 把 `Qset` 的计数输送到奇坏区，
否定 `x ↦ 4W' − x` 交换 `≡1`/`≡3 (mod 4)` 两半且保持坏性，
奇坏区基数由 `oddZone_card` 给出。 -/
theorem qset_card_odd {W' v' : ℕ} (hW' : 0 < W') (hv' : Odd v')
    (hcop : Nat.Coprime v' W') : (Qset W' v').card = W' / 2 := by
  classical
  have hcop2 : Nat.Coprime v' 2 := by
    show Nat.gcd v' 2 = 1
    have hv2 : v' % 2 = 1 := Nat.odd_iff.mp hv'
    rw [Nat.gcd_comm v' 2, Nat.gcd_rec, hv2, Nat.gcd_one_left]
  have hcop4 : Nat.Coprime v' (4 * W') := by
    have h4 : Nat.Coprime v' 4 := by
      have h := hcop2.mul_right hcop2
      have h22 : (2 : ℕ) * 2 = 4 := rfl
      rwa [h22] at h
    exact h4.mul_right hcop
  obtain ⟨u, hult, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop4 (by omega : 1 < 4 * W')
  have hba : v' * u ≡ 1 [MOD 4 * W'] := by
    show v' * u % (4 * W') = 1 % (4 * W')
    rw [Nat.mod_eq_of_lt (by omega : 1 < 4 * W')]
    exact hu
  have hba2 : u * v' ≡ 1 [MOD 4 * W'] := by
    show u * v' % (4 * W') = 1 % (4 * W')
    rw [mul_comm u v']
    exact hba
  have huodd : Odd u := by
    rw [Nat.odd_iff]
    have hba' : v' * u % (4 * W') = 1 := hu
    have e1 : (v' * u) % (4 * W') % 2 = (v' * u) % 2 := Nat.mod_mod_of_dvd _ ⟨2 * W', by ring⟩
    rw [hba'] at e1
    have h3 : (v' * u) % 2 = u % 2 := by
      rw [Nat.mul_mod, Nat.odd_iff.mp hv', Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.mod_lt u (by norm_num : 0 < 2))]
    omega
  -- 输送集 T：坏条件挂在 (x·v') % 4W' 上
  set T := (Finset.range (4 * W')).filter
    (fun x => Odd x ∧ min ((x * v') % (4 * W')) (4 * W' - (x * v') % (4 * W')) < W') with hT
  have hTcard : T.card = (OddZone W').card := by
    refine Finset.card_bij' (i := fun x _ => (x * v') % (4 * W'))
      (j := fun σ _ => (σ * u) % (4 * W')) (hi := ?_) (hj := ?_) (left_inv := ?_)
      (right_inv := ?_)
    · intro x hx
      simp only [hT, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨hx4, hxodd, hxbad⟩ := hx
      simp only [OddZone, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_, hxbad⟩
      have h := odd_mod_mul (W' := 2 * W') hxodd hv'
      have h22 : 2 * (2 * W') = 4 * W' := by ring
      rwa [h22] at h
    · intro σ hσ
      simp only [OddZone, Finset.mem_filter, Finset.mem_range] at hσ
      obtain ⟨hσ4, hσodd, hσbad⟩ := hσ
      simp only [hT, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
      · have h := odd_mod_mul (W' := 2 * W') hσodd huodd
        have h22 : 2 * (2 * W') = 4 * W' := by ring
        rwa [h22] at h
      · have hmod : ((σ * u) % (4 * W') * v') % (4 * W') = σ := mod_inv_mul hba2 hσ4
        rw [hmod]
        exact hσbad
    · intro x hx
      simp only [hT, Finset.mem_filter, Finset.mem_range] at hx
      show ((x * v') % (4 * W') * u) % (4 * W') = x
      exact mod_inv_mul hba hx.1
    · intro σ hσ
      simp only [OddZone, Finset.mem_filter, Finset.mem_range] at hσ
      show ((σ * u) % (4 * W') * v') % (4 * W') = σ
      exact mod_inv_mul hba2 hσ.1
  -- T 按 %4 = 1 / 3 分裂
  set T1 := (Finset.range (4 * W')).filter
    (fun x => x % 4 = 1 ∧ min ((x * v') % (4 * W')) (4 * W' - (x * v') % (4 * W')) < W')
    with hT1
  set T3 := (Finset.range (4 * W')).filter
    (fun x => x % 4 = 3 ∧ min ((x * v') % (4 * W')) (4 * W' - (x * v') % (4 * W')) < W')
    with hT3
  have hodd_of_mod4 : ∀ x : ℕ, x % 4 = 1 ∨ x % 4 = 3 → Odd x := by
    intro x hx
    have h24 : x % 2 = (x % 4) % 2 := (Nat.mod_mod_of_dvd x ⟨2, rfl⟩).symm
    have h2 : x % 2 = 1 := by omega
    exact Nat.odd_iff.mpr h2
  have hsplit : T = T1 ∪ T3 := by
    ext x
    simp only [hT, hT1, hT3, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hx4, hxodd, hxbad⟩
      have hx4' : x % 4 = 1 ∨ x % 4 = 3 := by
        have h2 : x % 2 = 1 := Nat.odd_iff.mp hxodd
        have h4 : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
        have h24 : x % 2 = (x % 4) % 2 := (Nat.mod_mod_of_dvd x ⟨2, rfl⟩).symm
        omega
      rcases hx4' with h | h
      · exact Or.inl ⟨hx4, h, hxbad⟩
      · exact Or.inr ⟨hx4, h, hxbad⟩
    · rintro (⟨hx4, h, hxbad⟩ | ⟨hx4, h, hxbad⟩)
      · exact ⟨hx4, hodd_of_mod4 x (Or.inl h), hxbad⟩
      · exact ⟨hx4, hodd_of_mod4 x (Or.inr h), hxbad⟩
  have hdisj : Disjoint T1 T3 := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [hT1, hT3, Finset.mem_filter] at ha hb
    omega
  have hT1card : T1.card = (Qset W' v').card := by
    refine Finset.card_bij' (i := fun x _ => x / 4) (j := fun r _ => 4 * r + 1)
      (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
    · intro x hx
      simp only [hT1, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨hx4, hx41, hxbad⟩ := hx
      rw [mem_Qset]
      refine ⟨by omega, ?_⟩
      have hxe : 4 * (x / 4) + 1 = x := by omega
      rw [hxe]
      exact hxbad
    · intro r hr
      rw [mem_Qset] at hr
      obtain ⟨hrW, hrbad⟩ := hr
      simp only [hT1, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, by omega, hrbad⟩
    · intro x hx
      simp only [hT1, Finset.mem_filter] at hx
      show 4 * (x / 4) + 1 = x
      omega
    · intro r hr
      show (4 * r + 1) / 4 = r
      omega
  have hT3card : T3.card = T1.card := by
    refine Finset.card_bij' (i := fun x _ => 4 * W' - x) (j := fun x _ => 4 * W' - x)
      (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
    · intro x hx
      simp only [hT3, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨hx4, hx43, hxbad⟩ := hx
      have hxodd : Odd x := hodd_of_mod4 x (Or.inr hx43)
      simp only [hT1, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, ?_⟩
      · obtain ⟨q, hq⟩ : ∃ q, x = 4 * q + 3 := ⟨x / 4, by omega⟩
        have e : 4 * W' - x = 4 * (W' - q - 1) + 1 := by omega
        rw [e]
        omega
      · have hσodd : Odd ((x * v') % (4 * W')) := by
          have h := odd_mod_mul (W' := 2 * W') hxodd hv'
          have h22 : 2 * (2 * W') = 4 * W' := by ring
          rwa [h22] at h
        have hσ0 : (x * v') % (4 * W') ≠ 0 := by
          obtain ⟨s, hs⟩ := hσodd
          intro h0
          omega
        have hneg : ((4 * W' - x) * v') % (4 * W') = 4 * W' - (x * v') % (4 * W') :=
          mod_sub_mul (Nat.mul_le_mul_right v' (by omega : x ≤ 4 * W')) (by omega) hσ0
        rw [hneg]
        have hσlt : (x * v') % (4 * W') < 4 * W' := Nat.mod_lt _ (by omega)
        omega
    · intro x hx
      simp only [hT1, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨hx4, hx41, hxbad⟩ := hx
      have hxodd : Odd x := hodd_of_mod4 x (Or.inl hx41)
      simp only [hT3, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, ?_⟩
      · obtain ⟨q, hq⟩ : ∃ q, x = 4 * q + 1 := ⟨x / 4, by omega⟩
        have e : 4 * W' - x = 4 * (W' - q - 1) + 3 := by omega
        rw [e]
        omega
      · have hσodd : Odd ((x * v') % (4 * W')) := by
          have h := odd_mod_mul (W' := 2 * W') hxodd hv'
          have h22 : 2 * (2 * W') = 4 * W' := by ring
          rwa [h22] at h
        have hσ0 : (x * v') % (4 * W') ≠ 0 := by
          obtain ⟨s, hs⟩ := hσodd
          intro h0
          omega
        have hneg : ((4 * W' - x) * v') % (4 * W') = 4 * W' - (x * v') % (4 * W') :=
          mod_sub_mul (Nat.mul_le_mul_right v' (by omega : x ≤ 4 * W')) (by omega) hσ0
        rw [hneg]
        have hσlt : (x * v') % (4 * W') < 4 * W' := Nat.mod_lt _ (by omega)
        omega
    · intro x hx
      simp only [hT3, Finset.mem_filter, Finset.mem_range] at hx
      omega
    · intro x hx
      simp only [hT1, Finset.mem_filter, Finset.mem_range] at hx
      omega
  have h2 : 2 * (Qset W' v').card = (OddZone W').card := by
    rw [← hTcard, hsplit, Finset.card_union_of_disjoint hdisj, hT3card, hT1card]
    ring
  rw [oddZone_card] at h2
  exact Nat.mul_left_cancel (by norm_num : 0 < 2) h2

/-- `eOf = 1` 且 `v'` 奇时 `W' % 4 = 3`（由 F2 闭式逐案读出）。 -/
theorem eOf_eq_one_odd_imp {W v : ℕ} (hW : 0 < W) (h : eOf W v = 1)
    (hv' : Odd (v / v.gcd W)) : (W / v.gcd W) % 4 = 3 := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'
  set v' := v / g with hv''
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hcop : Nat.Coprime v' W' := Nat.coprime_div_gcd_div_gcd hgpos
  have heOf : eOf W v = 2 * ((Bset W' v').card : ℤ) - (W' : ℤ) := rfl
  rw [bset_card_odd hW'pos hv' hcop] at heOf
  rw [h] at heOf
  split_ifs at heOf <;> omega

/-- **F15 组装（e = 0）**：`eOf W v = 0 → |BadQ W v| = W / 2`。 -/
theorem quarter_bad_card_of_eOf_zero {W v : ℕ} (hW : 0 < W) (h : eOf W v = 0) :
    (BadQ W v).card = W / 2 := by
  classical
  obtain ⟨hv'odd, hW'4⟩ := eOf_zero_imp hW h
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W / v.gcd W := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hq := qset_card_odd hW'pos hv'odd (Nat.coprime_div_gcd_div_gcd hgpos)
  rw [badQ_card_eq W v hW, hq]
  have hWeq : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have h2 : (W / v.gcd W) = 2 * ((W / v.gcd W) / 2) := by omega
  have e : W = 2 * (v.gcd W * ((W / v.gcd W) / 2)) := by
    conv_lhs => rw [hWeq, h2]
    ring
  conv_rhs => rw [e]
  exact (Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)).symm

/-- **F15 组装（e = +1，`v'` 奇）**：`2·|BadQ W v| = W − g`。 -/
theorem quarter_bad_card_of_eOf_one_odd {W v : ℕ} (hW : 0 < W) (h : eOf W v = 1)
    (hv' : Odd (v / v.gcd W)) :
    ((2 * (BadQ W v).card : ℕ) : ℤ) = (W : ℤ) - v.gcd W := by
  classical
  have hW'4 : (W / v.gcd W) % 4 = 3 := eOf_eq_one_odd_imp hW h hv'
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W / v.gcd W := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hq := qset_card_odd hW'pos hv' (Nat.coprime_div_gcd_div_gcd hgpos)
  have hcard : (BadQ W v).card = v.gcd W * ((W / v.gcd W) / 2) := by
    rw [badQ_card_eq W v hW, hq]
  have hWeq : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have h2 : 2 * (v.gcd W * ((W / v.gcd W) / 2)) = W - v.gcd W := by
    have hW'2 : 2 * ((W / v.gcd W) / 2) = (W / v.gcd W) - 1 := by omega
    calc 2 * (v.gcd W * ((W / v.gcd W) / 2))
        = v.gcd W * (2 * ((W / v.gcd W) / 2)) := by ring
      _ = v.gcd W * ((W / v.gcd W) - 1) := by rw [hW'2]
      _ = v.gcd W * (W / v.gcd W) - v.gcd W := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      _ = W - v.gcd W := by rw [← hWeq]
  have hgW : v.gcd W ≤ W := Nat.gcd_le_right v hW
  calc ((2 * (BadQ W v).card : ℕ) : ℤ) = ((W - v.gcd W : ℕ) : ℤ) := by
        rw [hcard, h2]
    _ = (W : ℤ) - v.gcd W := Nat.cast_sub hgW

/-- `eOf = 1` 且 `v'` 偶时 `W' % 4 = 1`（由 F3 闭式读出）。 -/
theorem eOf_eq_one_even_imp {W v : ℕ} (hW : 0 < W) (h : eOf W v = 1)
    (hv' : Even (v / v.gcd W)) : (W / v.gcd W) % 4 = 1 := by
  classical
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W / v.gcd W := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hW'odd : (W / v.gcd W) % 2 = 1 := (eOf_classify hW).2.1 h
  have heOf : eOf W v
      = 2 * ((Bset (W / v.gcd W) (v / v.gcd W)).card : ℤ) - (W / v.gcd W : ℤ) := rfl
  rw [bset_card_even hW'pos hv' (Nat.coprime_div_gcd_div_gcd hgpos)] at heOf
  rw [h] at heOf
  split_ifs at heOf with h1
  · exact h1
  · omega

/-- 模逆置换（一般 `x` 版）：`u * w ≡ 1 (mod M)` 时
`((x * u) % M * w) % M = x % M`。 -/
theorem mod_inv_mul_gen {M u w x : ℕ} (h : u * w ≡ 1 [MOD M]) :
    ((x * u) % M * w) % M = x % M := by
  have h1 : ((x * u) % M * w) % M = (x * (u * w)) % M := by
    calc ((x * u) % M * w) % M = (w * ((x * u) % M)) % M := by
          rw [Nat.mul_comm ((x * u) % M) w]
      _ = (w * (x * u)) % M := mul_mod_mod
      _ = (x * (u * w)) % M := by congr 1; ring
  rw [h1]
  have h2 := Nat.ModEq.mul_left x h
  rwa [Nat.mul_one] at h2

/-- **F15（`v₂(v') = 1` 支）**：`W' % 4 = 1`、`v'` 偶且 `4 ∤ v'` 时
`|Qset W' v'| = (W' − 1) / 2`。机制：`σ ↦ ((4r+1)·(v'/2)) % (2W')` 把
`Qset` 双射到 `Bset W' 1`（进展-04 §2.1(b) 的 `ρ = σ·(v'/2)` 化约）。 -/
theorem qset_card_even_one {W' v' : ℕ} (hW' : 0 < W') (hW'4 : W' % 4 = 1)
    (hv'even : Even v') (h4 : ¬ 4 ∣ v') (hcop : Nat.Coprime v' W') :
    (Qset W' v').card = (W' - 1) / 2 := by
  classical
  have hW'odd : W' % 2 = 1 := by omega
  -- u := v' / 2 为奇数
  set u := v' / 2 with hu
  have hv'eq : v' = 2 * u := by
    obtain ⟨b, hb⟩ := hv'even
    have : v' / 2 = b := by omega
    rw [hu, this]
    omega
  have huodd : Odd u := by
    have hv'4 : v' % 4 = 2 := by
      have h2 : v' % 2 = 0 := by obtain ⟨b, hb⟩ := hv'even; omega
      have hlt : v' % 4 < 4 := Nat.mod_lt _ (by norm_num)
      by_contra hne
      have : v' % 4 = 0 := by omega
      exact h4 (Nat.dvd_of_mod_eq_zero this)
    have h24 : (v' / 2) % 2 = 1 := by omega
    exact Nat.odd_iff.mpr (by rw [hu]; exact h24)
  have hcopu : Nat.Coprime u W' := by
    have hdvd : Nat.gcd u W' ∣ Nat.gcd v' W' :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left u W').trans (by rw [hv'eq]; exact dvd_mul_left u 2))
        (Nat.gcd_dvd_right u W')
    rw [hcop] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hcopu2 : Nat.Coprime u (2 * W') := by
    have h2 : Nat.Coprime u 2 := by
      show Nat.gcd u 2 = 1
      have hu2 : u % 2 = 1 := Nat.odd_iff.mp huodd
      rw [Nat.gcd_comm u 2, Nat.gcd_rec, hu2, Nat.gcd_one_left]
    exact h2.mul_right hcopu
  obtain ⟨w, hwlt, hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcopu2 (by omega : 1 < 2 * W')
  have hba : u * w ≡ 1 [MOD 2 * W'] := by
    show u * w % (2 * W') = 1 % (2 * W')
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * W')]
    exact hw
  have hba2 : w * u ≡ 1 [MOD 2 * W'] := by
    show w * u % (2 * W') = 1 % (2 * W')
    rw [mul_comm w u]
    exact hba
  have hwodd : Odd w := by
    rw [Nat.odd_iff]
    have hba' : u * w % (2 * W') = 1 := hw
    have e1 : (u * w) % (2 * W') % 2 = (u * w) % 2 := Nat.mod_mod_of_dvd _ ⟨W', by ring⟩
    rw [hba'] at e1
    have h3 : (u * w) % 2 = w % 2 := by
      rw [Nat.mul_mod, Nat.odd_iff.mp huodd, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.mod_lt w (by norm_num : 0 < 2))]
    omega
  -- 坏条件等价：Qset 条件 ⟺ badCond (2W') τ，τ = ((4r+1)*u) % (2W')
  have hbad_eq : ∀ r : ℕ,
      (min (((4 * r + 1) * v') % (4 * W')) (4 * W' - ((4 * r + 1) * v') % (4 * W')) < W')
      ↔ badCond (2 * W') (((4 * r + 1) * u) % (2 * W')) := by
    intro r
    have hmod : ((4 * r + 1) * v') % (4 * W') = 2 * (((4 * r + 1) * u) % (2 * W')) := by
      have e1 : (4 * r + 1) * v' = 2 * ((4 * r + 1) * u) := by rw [hv'eq]; ring
      have e2 : 4 * W' = 2 * (2 * W') := by ring
      rw [e1, e2, Nat.mul_mod_mul_left]
    have hsub : 4 * W' - 2 * (((4 * r + 1) * u) % (2 * W'))
        = 2 * (2 * W' - ((4 * r + 1) * u) % (2 * W')) := by
      have hlt : ((4 * r + 1) * u) % (2 * W') ≤ 2 * W' :=
        le_of_lt (Nat.mod_lt _ (by omega))
      omega
    rw [hmod, hsub, ← mul_min]
    unfold badCond
    constructor <;> intro h <;> omega
  -- 目标集基数
  have hB1 : (Bset W' 1).card = (W' - 1) / 2 := by
    rw [bset_card_odd hW' (by exact ⟨0, rfl⟩) (Nat.coprime_one_left W')]
    split_ifs <;> omega
  rw [← hB1]
  refine Finset.card_bij' (i := fun r _ => ((4 * r + 1) * u) % (2 * W'))
    (j := fun σ _ => ((if ((σ * w) % (2 * W')) % 4 = 1 then (σ * w) % (2 * W')
      else (σ * w) % (2 * W') + 2 * W') - 1) / 4)
    (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
  · intro r hr
    rw [mem_Qset] at hr
    obtain ⟨hrW, hrbad⟩ := hr
    rw [mem_Bset]
    refine ⟨Nat.mod_lt _ (by omega), ?_, ?_⟩
    · have hodd41 : Odd (4 * r + 1) := ⟨2 * r, by ring⟩
      have h := odd_mod_mul (W' := W') hodd41 huodd
      exact h
    · have hτ : (((4 * r + 1) * u) % (2 * W') * 1) % (2 * W')
          = ((4 * r + 1) * u) % (2 * W') := by
        rw [Nat.mul_one, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
      rw [hτ]
      exact (hbad_eq r).mp hrbad
  · intro σ hσ
    rw [mem_Bset] at hσ
    obtain ⟨hσlt, hσodd, hσbad⟩ := hσ
    have hσbad' : badCond (2 * W') σ := by
      have h1 : ((σ * 1) % (2 * W')) = σ := by
        rw [Nat.mul_one, Nat.mod_eq_of_lt hσlt]
      rwa [h1] at hσbad
    set x := (σ * w) % (2 * W') with hx
    have hxodd : Odd x := odd_mod_mul (W' := W') hσodd hwodd
    have hxlt : x < 2 * W' := Nat.mod_lt _ (by omega)
    -- y 的两案统一事实
    have hy : ∀ y : ℕ, (y = x ∨ y = x + 2 * W') → y % 4 = 1 →
        ((y - 1) / 4) < W' ∧ 4 * ((y - 1) / 4) + 1 = y ∧
        ((4 * ((y - 1) / 4) + 1) * u) % (2 * W') = σ := by
      intro y hyx hy4
      have hy1 : 4 * ((y - 1) / 4) + 1 = y := by omega
      refine ⟨by omega, hy1, ?_⟩
      have hymod : (y * u) % (2 * W') = σ := by
        have e1 : (y * u) % (2 * W') = (x * u) % (2 * W') := by
          rcases hyx with rfl | rfl
          · rfl
          · have e : (x + 2 * W') * u = x * u + (2 * W') * u := by ring
            rw [e, Nat.add_mul_mod_self_left]
        rw [e1]
        have e2 : (x * u) % (2 * W') = ((σ * w) % (2 * W') * u) % (2 * W') := rfl
        rw [e2, mod_inv_mul_gen hba2, Nat.mod_eq_of_lt hσlt]
      rw [hy1]
      exact hymod
    rw [mem_Qset]
    by_cases hcase : x % 4 = 1
    · have hjeq : ((if x % 4 = 1 then x else x + 2 * W') - 1) / 4 = (x - 1) / 4 := by
        rw [if_pos hcase]
      rw [hjeq]
      obtain ⟨h1, -, h3⟩ := hy x (Or.inl rfl) hcase
      exact ⟨h1, (hbad_eq _).mpr (by rwa [h3])⟩
    · have hx4 : x % 4 = 3 := by
        have h2 : x % 2 = 1 := Nat.odd_iff.mp hxodd
        have h4 : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
        have h24 : x % 2 = (x % 4) % 2 := (Nat.mod_mod_of_dvd x ⟨2, rfl⟩).symm
        omega
      have hy4 : (x + 2 * W') % 4 = 1 := by omega
      have hjeq : ((if x % 4 = 1 then x else x + 2 * W') - 1) / 4
          = (x + 2 * W' - 1) / 4 := by
        rw [if_neg hcase]
      rw [hjeq]
      obtain ⟨h1, -, h3⟩ := hy (x + 2 * W') (Or.inr rfl) hy4
      exact ⟨h1, (hbad_eq _).mpr (by rwa [h3])⟩
  · intro r hr
    rw [mem_Qset] at hr
    obtain ⟨hrW, -⟩ := hr
    set τ := ((4 * r + 1) * u) % (2 * W') with hτ
    have hx : (τ * w) % (2 * W') = (4 * r + 1) % (2 * W') :=
      mod_inv_mul_gen hba
    obtain ⟨d, hd_def⟩ : ∃ d, (4 * r + 1) / (2 * W') = d := ⟨_, rfl⟩
    have hdiv : (2 * W') * d + (4 * r + 1) % (2 * W') = 4 * r + 1 := by
      rw [← hd_def]
      exact Nat.div_add_mod (4 * r + 1) (2 * W')
    have hd : d = 0 ∨ d = 1 := by
      have hlt : d < 2 := by
        rw [← hd_def]
        exact Nat.div_lt_of_lt_mul (by omega : 4 * r + 1 < (2 * W') * 2)
      omega
    by_cases hcase : ((τ * w) % (2 * W')) % 4 = 1
    · rw [if_pos hcase]
      have hz : (τ * w) % (2 * W') = 4 * r + 1 := by
        rw [hx] at hcase ⊢
        rcases hd with hd0 | hd1
        · rw [hd0] at hdiv
          have hzz : (4 * r + 1) % (2 * W') = 4 * r + 1 := by omega
          exact hzz
        · rw [hd1] at hdiv
          have hzz : (4 * r + 1) % (2 * W') = 4 * r + 1 - 2 * W' := by omega
          rw [hzz] at hcase
          have h3 : (4 * r + 1 - 2 * W') % 4 = 3 := by omega
          omega
      rw [hz]
      omega
    · rw [if_neg hcase]
      have hz : (τ * w) % (2 * W') + 2 * W' = 4 * r + 1 := by
        rw [hx] at hcase ⊢
        rcases hd with hd0 | hd1
        · rw [hd0] at hdiv
          have hzz : (4 * r + 1) % (2 * W') = 4 * r + 1 := by omega
          rw [hzz] at hcase
          have h3 : (4 * r + 1) % 4 = 1 := by omega
          omega
        · rw [hd1] at hdiv
          have hzz : (4 * r + 1) % (2 * W') = 4 * r + 1 - 2 * W' := by omega
          rw [hzz]
          omega
      rw [hz]
      omega
  · intro σ hσ
    rw [mem_Bset] at hσ
    obtain ⟨hσlt, hσodd, hσbad⟩ := hσ
    have hσbad' : badCond (2 * W') σ := by
      have h1 : ((σ * 1) % (2 * W')) = σ := by
        rw [Nat.mul_one, Nat.mod_eq_of_lt hσlt]
      rwa [h1] at hσbad
    set x := (σ * w) % (2 * W') with hx
    have hxodd : Odd x := odd_mod_mul (W' := W') hσodd hwodd
    have hxlt : x < 2 * W' := Nat.mod_lt _ (by omega)
    have hymod : ∀ y : ℕ, (y = x ∨ y = x + 2 * W') → y % 4 = 1 →
        ((4 * ((y - 1) / 4) + 1) * u) % (2 * W') = σ := by
      intro y hyx hy4
      have hy1 : 4 * ((y - 1) / 4) + 1 = y := by omega
      have e1 : (y * u) % (2 * W') = (x * u) % (2 * W') := by
        rcases hyx with rfl | rfl
        · rfl
        · have e : (x + 2 * W') * u = x * u + (2 * W') * u := by ring
          rw [e, Nat.add_mul_mod_self_left]
      have e2 : (x * u) % (2 * W') = σ := by
        have e3 : (x * u) % (2 * W') = ((σ * w) % (2 * W') * u) % (2 * W') := rfl
        rw [e3, mod_inv_mul_gen hba2, Nat.mod_eq_of_lt hσlt]
      rw [hy1, e1]
      exact e2
    by_cases hcase : x % 4 = 1
    · rw [if_pos hcase]
      exact hymod x (Or.inl rfl) hcase
    · have hx4 : x % 4 = 3 := by
        have h2 : x % 2 = 1 := Nat.odd_iff.mp hxodd
        have h4 : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
        have h24 : x % 2 = (x % 4) % 2 := (Nat.mod_mod_of_dvd x ⟨2, rfl⟩).symm
        omega
      have hy4 : (x + 2 * W') % 4 = 1 := by omega
      rw [if_neg hcase]
      exact hymod (x + 2 * W') (Or.inr rfl) hy4

/-- **F15 组装（e = +1，`v₂(v') = 1`）**：`2·|BadQ W v| = W − g`。 -/
theorem quarter_bad_card_of_eOf_one_even {W v : ℕ} (hW : 0 < W) (h : eOf W v = 1)
    (hv' : Even (v / v.gcd W)) (h4 : ¬ 4 ∣ (v / v.gcd W)) :
    ((2 * (BadQ W v).card : ℕ) : ℤ) = (W : ℤ) - v.gcd W := by
  classical
  have hW'4 : (W / v.gcd W) % 4 = 1 := eOf_eq_one_even_imp hW h hv'
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W / v.gcd W := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hq := qset_card_even_one hW'pos hW'4 hv' h4 (Nat.coprime_div_gcd_div_gcd hgpos)
  have hcard : (BadQ W v).card = v.gcd W * ((W / v.gcd W - 1) / 2) := by
    rw [badQ_card_eq W v hW, hq]
  have hWeq : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have h2 : 2 * (v.gcd W * ((W / v.gcd W - 1) / 2)) = W - v.gcd W := by
    have hW'2 : 2 * ((W / v.gcd W - 1) / 2) = (W / v.gcd W) - 1 := by omega
    calc 2 * (v.gcd W * ((W / v.gcd W - 1) / 2))
        = v.gcd W * (2 * ((W / v.gcd W - 1) / 2)) := by ring
      _ = v.gcd W * ((W / v.gcd W) - 1) := by rw [hW'2]
      _ = v.gcd W * (W / v.gcd W) - v.gcd W := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      _ = W - v.gcd W := by rw [← hWeq]
  have hgW : v.gcd W ≤ W := Nat.gcd_le_right v hW
  calc ((2 * (BadQ W v).card : ℕ) : ℤ) = ((W - v.gcd W : ℕ) : ℤ) := by
        rw [hcard, h2]
    _ = (W : ℤ) - v.gcd W := Nat.cast_sub hgW

/-- **引理 Z（区刚性，进展-04 §2.3）**：`W' % 4 = 0` 时，坏区在 `s` 坐标
（`σ = 2s + 1`）下是弧 `[0, W'/4) ∪ [3W'/4, W')`；若该弧在 `Z/W'` 的平移
`+h` 下不变，则 `W' ∣ h`。证：否则 `d = gcd(h, W') ≤ W'/2`，`0` 的轨道是
`d` 的倍数集，必穿过中间区间 `[W'/4, 3W'/4)`，矛盾。 -/
theorem zone_rigidity {W' h : ℕ} (hW'4 : W' % 4 = 0) (hW' : 0 < W')
    (hinv : ∀ s : ℕ, s < W' →
      (badCond (2 * W') (2 * s + 1) ↔ badCond (2 * W') (2 * ((s + h) % W') + 1))) :
    W' ∣ h := by
  classical
  have harc : ∀ s : ℕ, s < W' →
      (badCond (2 * W') (2 * s + 1) ↔ s < W' / 4 ∨ W' - W' / 4 ≤ s) := by
    intro s _
    unfold badCond
    constructor <;> intro hh <;> omega
  by_contra hcon
  set d := Nat.gcd h W' with hd
  have hdW : d ∣ W' := Nat.gcd_dvd_right h W'
  have hdh : d ∣ h := Nat.gcd_dvd_left h W'
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right h hW'
  have hdleW : d ≤ W' := Nat.le_of_dvd hW' hdW
  have hdlt : d < W' := by
    by_contra hge
    have hdeq : d = W' := le_antisymm hdleW (by omega)
    exact hcon (hdeq ▸ hdh)
  have hdle : d ≤ W' / 2 := by
    obtain ⟨s, hs⟩ := hdW
    have hs2 : 2 ≤ s := by
      rcases s with _ | _ | s'
      · simp at hs; omega
      · simp at hs; omega
      · omega
    have hle : d * 2 ≤ W' := by
      calc d * 2 ≤ d * s := Nat.mul_le_mul_left d hs2
        _ = W' := hs.symm
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr hle
  -- 中间区间内的一个 `d` 的倍数 `t`
  obtain ⟨t, htdvd, htlo, hthi⟩ :
      ∃ t : ℕ, d ∣ t ∧ W' / 4 ≤ t ∧ t < W' - W' / 4 := by
    by_cases hr0 : (W' / 4) % d = 0
    · exact ⟨W' / 4, Nat.dvd_of_mod_eq_zero hr0, le_refl _, by omega⟩
    · have hrlt : (W' / 4) % d < d := Nat.mod_lt _ hdpos
      have hrpos : 0 < (W' / 4) % d := Nat.pos_of_ne_zero hr0
      refine ⟨W' / 4 - (W' / 4) % d + d, ?_, by omega, by omega⟩
      refine ⟨(W' / 4) / d + 1, ?_⟩
      have hdm := Nat.div_add_mod (W' / 4) d
      have e : d * ((W' / 4) / d + 1) = d * ((W' / 4) / d) + d := by ring
      omega
  -- `t` 在 `0` 的轨道上：`∃ k, (k * h) % W' = t`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k * h) % W' = t := by
    obtain ⟨h', hh'⟩ := hdh
    obtain ⟨W'', hW''⟩ := hdW
    obtain ⟨t', ht'⟩ := htdvd
    have hW''2 : 2 ≤ W'' := by
      rcases W'' with _ | _ | W'''
      · simp at hW''; omega
      · simp at hW''; omega
      · omega
    have hcop : Nat.Coprime h' W'' := by
      have hg : Nat.gcd (d * h') (d * W'') = d * Nat.gcd h' W'' :=
        Nat.gcd_mul_left d h' W''
      rw [← hh', ← hW''] at hg
      rw [← hd] at hg
      have h2 : d * Nat.gcd h' W'' = d * 1 := by rw [mul_one]; exact hg.symm
      exact Nat.mul_left_cancel hdpos h2
    obtain ⟨u, -, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega : 1 < W'')
    set q := (u * h') / W'' with hq
    have huq : u * h' = W'' * q + 1 := by
      have h1 : (h' * u) % W'' = 1 := hu
      have h2 := Nat.div_add_mod (h' * u) W''
      have h3 : (h' * u) / W'' = q := by
        rw [hq]
        congr 1
        exact mul_comm h' u
      have h4 : W'' * ((h' * u) / W'') = W'' * q := by rw [h3]
      rw [mul_comm u h']
      omega
    refine ⟨t' * u, ?_⟩
    have e1 : t' * u * h = t + W' * (t' * q) := by
      calc t' * u * h = d * (t' * (u * h')) := by rw [hh']; ring
        _ = d * (t' * (W'' * q + 1)) := by rw [huq]
        _ = t + W' * (t' * q) := by rw [ht', hW'']; ring
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : t < W')]
  -- 轨道不变性迭代
  have horbit : ∀ k : ℕ, badCond (2 * W') (2 * ((k * h) % W') + 1) := by
    intro k
    induction k with
    | zero =>
      have hz : (0 * h) % W' = 0 := by
        rw [Nat.zero_mul]
        exact Nat.mod_eq_of_lt hW'
      rw [hz]
      unfold badCond
      omega
    | succ k ih =>
      have e : ((k + 1) * h) % W' = (((k * h) % W') + h) % W' := by
        have hm : (k * h) % W' ≡ k * h [MOD W'] := Nat.mod_modEq (k * h) W'
        have hm2 := hm.symm.add_right h
        have e2 : (k + 1) * h = k * h + h := by ring
        rw [e2]
        exact hm2
      rw [e]
      exact (hinv ((k * h) % W') (Nat.mod_lt _ hW')).mp ih
  have htA : badCond (2 * W') (2 * t + 1) := by
    have hh := horbit k
    rwa [hk] at hh
  have htA' : t < W' / 4 ∨ W' - W' / 4 ≤ t := (harc t (by omega)).mp htA
  omega

/-- **F16 组装（单向）**：`(0,0)` 失败构型中，`b` 的约化模数整除 `a` 的约化
模数。证（进展-04 §2.3）：失败 + `D = 0` 给出补集关系，于是 `P_b` 在
`+W_a'` 下不变；经双射 `m ↦ (2m+1)·v_b' mod 2W_b'` 输送，坏区弧在
`+W_a'·v_b'` 下不变；引理 Z 给出 `W_b' ∣ W_a'·v_b'`，互素消去 `v_b'`。 -/
theorem dvd_prime_of_zero_pair {W a b : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (ha : eOf W a = 0) (hb : eOf W b = 0)
    (hfail : BadF W a ∪ BadF W b = Finset.range W) :
    (W / b.gcd W) ∣ (W / a.gcd W) := by
  classical
  have hga : 0 < a.gcd W := Nat.gcd_pos_of_pos_right a hW
  have hgb : 0 < b.gcd W := Nat.gcd_pos_of_pos_right b hW
  have hWa'pos : 0 < W / a.gcd W := Nat.div_pos (Nat.gcd_le_right a hW) hga
  have hWb'pos : 0 < W / b.gcd W := Nat.div_pos (Nat.gcd_le_right b hW) hgb
  have hWb'4 : (W / b.gcd W) % 4 = 0 := (eOf_zero_imp hW hb).2
  have hvb'odd : Odd (b / b.gcd W) := (eOf_zero_imp hW hb).1
  have hcopb : Nat.Coprime (b / b.gcd W) (W / b.gcd W) :=
    Nat.coprime_div_gcd_div_gcd hgb
  -- Ω = 0 → 交为空
  have hΩ : 2 * ((BadF W a ∩ BadF W b).card : ℤ) = 0 := by
    have h := (antipodal_fail_iff hW).mp hfail
    have h2 : (a.gcd W : ℤ) * eOf W a + (b.gcd W : ℤ) * eOf W b = 0 := by
      rw [ha, hb]; simp
    rw [h2] at h
    exact h
  have hinter : BadF W a ∩ BadF W b = ∅ := by
    have hc : (BadF W a ∩ BadF W b).card = 0 := by
      have hzi : ((BadF W a ∩ BadF W b).card : ℤ) = 0 := by omega
      exact_mod_cast hzi
    exact Finset.card_eq_zero.mp hc
  -- 点态补集关系
  have hcomp : ∀ m : ℕ, m < W → (m ∈ BadF W a ↔ m ∉ BadF W b) := by
    intro m hm
    constructor
    · intro hm0 hm1
      have hmem : m ∈ BadF W a ∩ BadF W b := Finset.mem_inter.mpr ⟨hm0, hm1⟩
      rw [hinter] at hmem
      exact absurd hmem (Finset.notMem_empty m)
    · intro hm1
      have hmem : m ∈ Finset.range W := Finset.mem_range.mpr hm
      rw [← hfail] at hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · exact absurd h hm1
  -- 图样版补集关系
  have hcompP : ∀ m : ℕ, m < W →
      ((m % (W / a.gcd W)) ∈ Bpat (W / a.gcd W) (a / a.gcd W)
        ↔ ¬ ((m % (W / b.gcd W)) ∈ Bpat (W / b.gcd W) (b / b.gcd W))) := by
    intro m hm
    have ea := mem_badF_mod (W := W) (v := a) (m := m) hW
    have eb := mem_badF_mod (W := W) (v := b) (m := m) hW
    have ea' : (m ∈ BadF W a ↔ (m % (W / a.gcd W)) ∈ Bpat (W / a.gcd W) (a / a.gcd W)) :=
      ⟨fun h => (ea.mp h).2, fun h => ea.mpr ⟨hm, h⟩⟩
    have eb' : (m ∈ BadF W b ↔ (m % (W / b.gcd W)) ∈ Bpat (W / b.gcd W) (b / b.gcd W)) :=
      ⟨fun h => (eb.mp h).2, fun h => eb.mpr ⟨hm, h⟩⟩
    rw [← ea', ← eb']
    exact hcomp m hm
  -- 同余降模辅助
  have modeq_of_dvd : ∀ {x y n : ℕ}, n ∣ W → x ≡ y [MOD W] → x ≡ y [MOD n] := by
    intro x y n hn hxy
    have e1 : x % n = (x % W) % n := (Nat.mod_mod_of_dvd x hn).symm
    have e2 : y % n = (y % W) % n := (Nat.mod_mod_of_dvd y hn).symm
    show x % n = y % n
    rw [e1, e2, hxy]
  have hWa'dvdW : (W / a.gcd W) ∣ W :=
    ⟨a.gcd W, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right a W)).symm⟩
  have hWb'dvdW : (W / b.gcd W) ∣ W :=
    ⟨b.gcd W, by rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.gcd_dvd_right b W)).symm⟩
  -- (T1) `P_b` 在 `+(W / a.gcd W)` 下不变
  have hinvP : ∀ r : ℕ, r < W / b.gcd W →
      (r ∈ Bpat (W / b.gcd W) (b / b.gcd W)
        ↔ (r + W / a.gcd W) % (W / b.gcd W) ∈ Bpat (W / b.gcd W) (b / b.gcd W)) := by
    intro r hr
    have hrW : r < W := lt_of_lt_of_le hr (Nat.div_le_self W _)
    set m₂ := (r + W / a.gcd W) % W with hm₂
    have hm₂W : m₂ < W := Nat.mod_lt _ hW
    have hme : m₂ ≡ r + W / a.gcd W [MOD W] := Nat.mod_modEq (r + W / a.gcd W) W
    have hm₂b : m₂ % (W / b.gcd W) = (r + W / a.gcd W) % (W / b.gcd W) :=
      modeq_of_dvd hWb'dvdW hme
    have hm₂a : m₂ % (W / a.gcd W) = r % (W / a.gcd W) := by
      have h1 : m₂ ≡ r + W / a.gcd W [MOD W / a.gcd W] := modeq_of_dvd hWa'dvdW hme
      have h2 : r + W / a.gcd W ≡ r [MOD W / a.gcd W] := by
        show (r + W / a.gcd W) % (W / a.gcd W) = r % (W / a.gcd W)
        exact Nat.add_mod_right r (W / a.gcd W)
      exact h1.trans h2
    -- 链：r ∈ P_b ↔ ¬((r % W_a') ∈ P_a) ↔ ¬((m₂ % W_a') ∈ P_a) ↔ (m₂ % W_b') ∈ P_b ↔ 目标
    have step0 : (r ∈ Bpat (W / b.gcd W) (b / b.gcd W)
        ↔ ¬ ((r % (W / a.gcd W)) ∈ Bpat (W / a.gcd W) (a / a.gcd W))) := by
      have h1 := hcompP r hrW
      rw [Nat.mod_eq_of_lt hr] at h1
      constructor
      · intro hbmem haP
        exact (h1.mp haP) hbmem
      · intro hna
        by_contra hnb
        exact hna (h1.mpr hnb)
    have step1 : (¬ ((r % (W / a.gcd W)) ∈ Bpat (W / a.gcd W) (a / a.gcd W))
        ↔ ¬ ((m₂ % (W / a.gcd W)) ∈ Bpat (W / a.gcd W) (a / a.gcd W))) := by
      rw [hm₂a]
    have step2 : (¬ ((m₂ % (W / a.gcd W)) ∈ Bpat (W / a.gcd W) (a / a.gcd W))
        ↔ (m₂ % (W / b.gcd W)) ∈ Bpat (W / b.gcd W) (b / b.gcd W)) := by
      have h2 := hcompP m₂ hm₂W
      constructor
      · intro hh
        by_contra hc
        exact hh (h2.mpr hc)
      · intro hh hh2
        exact (h2.mp hh2) hh
    have step3 : ((m₂ % (W / b.gcd W)) ∈ Bpat (W / b.gcd W) (b / b.gcd W)
        ↔ (r + W / a.gcd W) % (W / b.gcd W) ∈ Bpat (W / b.gcd W) (b / b.gcd W)) := by
      rw [hm₂b]
    exact step0.trans (step1.trans (step2.trans step3))
  -- (T2) 输送到坏区弧：弧在 `+(W_a' · v_b')` 下不变
  have hadd : ∀ a b n : ℕ, ((a % n) + b) % n = (a + b) % n := by
    intro a b n
    exact (Nat.mod_modEq a n).add_right b
  have hcopb2 : Nat.Coprime (b / b.gcd W) (2 * (W / b.gcd W)) :=
    (coprime_two_of_odd hvb'odd).mul_right hcopb
  obtain ⟨w, -, hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcopb2
    (by omega : 1 < 2 * (W / b.gcd W))
  have hba : (b / b.gcd W) * w ≡ 1 [MOD 2 * (W / b.gcd W)] := by
    show (b / b.gcd W) * w % (2 * (W / b.gcd W)) = 1 % (2 * (W / b.gcd W))
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * (W / b.gcd W))]
    exact hw
  have hba' : w * (b / b.gcd W) ≡ 1 [MOD 2 * (W / b.gcd W)] := by
    show w * (b / b.gcd W) % (2 * (W / b.gcd W)) = 1 % (2 * (W / b.gcd W))
    rw [mul_comm w]
    exact hba
  have hwodd : Odd w := by
    rw [Nat.odd_iff]
    have hba'' : (b / b.gcd W) * w % (2 * (W / b.gcd W)) = 1 := hw
    have e1 : ((b / b.gcd W) * w) % (2 * (W / b.gcd W)) % 2 = ((b / b.gcd W) * w) % 2 :=
      Nat.mod_mod_of_dvd _ ⟨W / b.gcd W, by ring⟩
    rw [hba''] at e1
    have h3 : ((b / b.gcd W) * w) % 2 = w % 2 := by
      rw [Nat.mul_mod, Nat.odd_iff.mp hvb'odd, Nat.one_mul,
        Nat.mod_eq_of_lt (Nat.mod_lt w (by norm_num : 0 < 2))]
    omega
  have hinvA : ∀ s : ℕ, s < W / b.gcd W →
      (badCond (2 * (W / b.gcd W)) (2 * s + 1)
        ↔ badCond (2 * (W / b.gcd W))
            (2 * ((s + (W / a.gcd W) * (b / b.gcd W)) % (W / b.gcd W)) + 1)) := by
    intro s hs
    set ρ := ((2 * s + 1) * w) % (2 * (W / b.gcd W)) with hρ
    have hρodd : Odd ρ := odd_mod_mul (W' := W / b.gcd W) ⟨s, rfl⟩ hwodd
    obtain ⟨m, hmρ⟩ : ∃ m : ℕ, ρ = 2 * m + 1 := hρodd
    have hmWb : m < W / b.gcd W := by
      have hρlt : ρ < 2 * (W / b.gcd W) := Nat.mod_lt _ (by omega)
      omega
    have hφm : ((2 * m + 1) * (b / b.gcd W)) % (2 * (W / b.gcd W)) = 2 * s + 1 := by
      have e1 : ((2 * m + 1) * (b / b.gcd W)) % (2 * (W / b.gcd W))
          = (ρ * (b / b.gcd W)) % (2 * (W / b.gcd W)) := by rw [hmρ]
      have e2 : (ρ * (b / b.gcd W)) % (2 * (W / b.gcd W))
          = (((2 * s + 1) * w) % (2 * (W / b.gcd W)) * (b / b.gcd W))
            % (2 * (W / b.gcd W)) := rfl
      rw [e1, e2, mod_inv_mul_gen hba',
        Nat.mod_eq_of_lt (by omega : 2 * s + 1 < 2 * (W / b.gcd W))]
    set m₂ := (m + W / a.gcd W) % (W / b.gcd W) with hm₂def
    have hm₂lt : m₂ < W / b.gcd W := Nat.mod_lt _ hWb'pos
    have hfin : (2 * s + 1 + 2 * (W / a.gcd W) * (b / b.gcd W)) % (2 * (W / b.gcd W))
        = 2 * ((s + (W / a.gcd W) * (b / b.gcd W)) % (W / b.gcd W)) + 1 := by
      have hdiv₂ := Nat.div_add_mod (s + (W / a.gcd W) * (b / b.gcd W)) (W / b.gcd W)
      have hr₂lt : (s + (W / a.gcd W) * (b / b.gcd W)) % (W / b.gcd W) < W / b.gcd W :=
        Nat.mod_lt _ hWb'pos
      have e2 : (2 * (W / b.gcd W)) * ((s + (W / a.gcd W) * (b / b.gcd W)) / (W / b.gcd W))
          = 2 * ((W / b.gcd W) * ((s + (W / a.gcd W) * (b / b.gcd W)) / (W / b.gcd W))) := by
        ring
      have e0 : 2 * (W / a.gcd W) * (b / b.gcd W)
          = 2 * ((W / a.gcd W) * (b / b.gcd W)) := by ring
      have e : 2 * s + 1 + 2 * (W / a.gcd W) * (b / b.gcd W)
          = (2 * ((s + (W / a.gcd W) * (b / b.gcd W)) % (W / b.gcd W)) + 1)
            + (2 * (W / b.gcd W)) * ((s + (W / a.gcd W) * (b / b.gcd W)) / (W / b.gcd W)) := by
        omega
      rw [e, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : 2 * ((s + (W / a.gcd W) * (b / b.gcd W))
          % (W / b.gcd W)) + 1 < 2 * (W / b.gcd W))]
    have hφm₂ : ((2 * m₂ + 1) * (b / b.gcd W)) % (2 * (W / b.gcd W))
        = 2 * ((s + (W / a.gcd W) * (b / b.gcd W)) % (W / b.gcd W)) + 1 := by
      obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ℕ, m + W / a.gcd W = (W / b.gcd W) * q₁ + m₂ :=
        ⟨(m + W / a.gcd W) / (W / b.gcd W), (Nat.div_add_mod _ _).symm⟩
      have h1 : (2 * (m + W / a.gcd W) + 1)
          = (2 * m₂ + 1) + 2 * ((W / b.gcd W) * q₁) := by omega
      have hA : ((2 * (m + W / a.gcd W) + 1) * (b / b.gcd W)) % (2 * (W / b.gcd W))
          = ((2 * m₂ + 1) * (b / b.gcd W)) % (2 * (W / b.gcd W)) := by
        have e : (2 * (m + W / a.gcd W) + 1) * (b / b.gcd W)
            = (2 * m₂ + 1) * (b / b.gcd W)
              + (2 * (W / b.gcd W)) * (q₁ * (b / b.gcd W)) := by
          rw [h1]; ring
        rw [e, Nat.add_mul_mod_self_left]
      have hB : ((2 * (m + W / a.gcd W) + 1) * (b / b.gcd W)) % (2 * (W / b.gcd W))
          = ((2 * m + 1) * (b / b.gcd W) + 2 * (W / a.gcd W) * (b / b.gcd W))
            % (2 * (W / b.gcd W)) := by
        rw [show (2 * (m + W / a.gcd W) + 1) * (b / b.gcd W)
          = (2 * m + 1) * (b / b.gcd W) + 2 * (W / a.gcd W) * (b / b.gcd W) by ring]
      have hC : ((2 * m + 1) * (b / b.gcd W) + 2 * (W / a.gcd W) * (b / b.gcd W))
            % (2 * (W / b.gcd W))
          = (((2 * m + 1) * (b / b.gcd W)) % (2 * (W / b.gcd W))
            + 2 * (W / a.gcd W) * (b / b.gcd W)) % (2 * (W / b.gcd W)) :=
        (hadd _ _ _).symm
      rw [← hA, hB, hC, hφm, hfin]
    calc badCond (2 * (W / b.gcd W)) (2 * s + 1)
        ↔ badCond (2 * (W / b.gcd W))
            (((2 * m + 1) * (b / b.gcd W)) % (2 * (W / b.gcd W))) := by rw [hφm]
      _ ↔ m ∈ Bpat (W / b.gcd W) (b / b.gcd W) := by
          rw [mem_Bpat]
          exact ⟨fun h => ⟨hmWb, h⟩, fun h => h.2⟩
      _ ↔ m₂ ∈ Bpat (W / b.gcd W) (b / b.gcd W) := hinvP m hmWb
      _ ↔ badCond (2 * (W / b.gcd W))
            (((2 * m₂ + 1) * (b / b.gcd W)) % (2 * (W / b.gcd W))) := by
          rw [mem_Bpat]
          exact ⟨fun h => h.2, fun h => ⟨hm₂lt, h⟩⟩
      _ ↔ badCond (2 * (W / b.gcd W))
            (2 * ((s + (W / a.gcd W) * (b / b.gcd W)) % (W / b.gcd W)) + 1) := by
          rw [hφm₂]
  have hZdvd : (W / b.gcd W) ∣ (W / a.gcd W) * (b / b.gcd W) :=
    zone_rigidity hWb'4 hWb'pos hinvA
  exact Nat.Coprime.dvd_of_dvd_mul_right hcopb.symm hZdvd

/-- **F16**：`(0,0)` 失败构型迫使两约化模数相等，从而 `g₀ = g₁`
（进展-04 §2.3；双向整除 + 反对称）。 -/
theorem gcd_eq_of_eOf_zero_pair {W v₀ v₁ : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (h₀ : eOf W v₀ = 0) (h₁ : eOf W v₁ = 0)
    (hfail : BadF W v₀ ∪ BadF W v₁ = Finset.range W) :
    v₀.gcd W = v₁.gcd W := by
  have hW₀'pos : 0 < W / v₀.gcd W :=
    Nat.div_pos (Nat.gcd_le_right v₀ hW) (Nat.gcd_pos_of_pos_right v₀ hW)
  have hW₁'pos : 0 < W / v₁.gcd W :=
    Nat.div_pos (Nat.gcd_le_right v₁ hW) (Nat.gcd_pos_of_pos_right v₁ hW)
  have hdvd1 : (W / v₁.gcd W) ∣ (W / v₀.gcd W) :=
    dvd_prime_of_zero_pair hW hW4 h₀ h₁ hfail
  have hdvd2 : (W / v₀.gcd W) ∣ (W / v₁.gcd W) :=
    dvd_prime_of_zero_pair hW hW4 h₁ h₀ (by rw [Finset.union_comm]; exact hfail)
  have hW'eq : W / v₀.gcd W = W / v₁.gcd W :=
    le_antisymm (Nat.le_of_dvd hW₁'pos hdvd2) (Nat.le_of_dvd hW₀'pos hdvd1)
  have hWeq₀ : W = v₀.gcd W * (W / v₀.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
  have hWeq₁ : W = v₁.gcd W * (W / v₁.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm
  have hcan : v₀.gcd W * (W / v₀.gcd W) = v₁.gcd W * (W / v₀.gcd W) := by
    calc v₀.gcd W * (W / v₀.gcd W) = W := hWeq₀.symm
      _ = v₁.gcd W * (W / v₁.gcd W) := hWeq₁
      _ = v₁.gcd W * (W / v₀.gcd W) := by rw [hW'eq]
  exact Nat.mul_right_cancel hW₀'pos hcan

/-- **F+ 桥**：`j ∉ BadQ W v` 时四分之一候选时刻 `(4j+1)/(4W)` 处速度 `v`
的圆距离 `≥ 1/4`（A3 桥在 `W ↦ 2W` 的实例）。 -/
theorem quarter_kill {W v j : ℕ} (hW : 0 < W) (hjW : j < W) (hj : j ∉ BadQ W v) :
    dist (((((4 * j + 1 : ℕ) : ℝ) / ((4 * W : ℕ) : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0
      ≥ 1 / ((4 : ℕ) : ℝ) := by
  rw [mem_badQ] at hj
  have h22 : 2 * (2 * W) = 4 * W := by ring
  have hge : 4 * min (((4 * j + 1) * v) % (2 * (2 * W)))
      (2 * (2 * W) - ((4 * j + 1) * v) % (2 * (2 * W))) ≥ 2 * (2 * W) := by
    rw [h22]
    have h1 : W ≤ min (((4 * j + 1) * v) % (4 * W))
        (4 * W - ((4 * j + 1) * v) % (4 * W)) := by
      by_contra hcon
      exact hj ⟨hjW, not_le.mp hcon⟩
    omega
  have h := (dist_candidate_ge_iff (4 * j + 1) v (2 * W) 4 (by omega) (by norm_num)).mpr hge
  have hcast : ((2 * (2 * W) : ℕ) : ℝ) = ((4 * W : ℕ) : ℝ) := by push_cast; ring
  rwa [hcast] at h

/-- **F+ 好点拼合**：存在 `j < W` 同时避开两杀手的 `BadQ` 时，
`t = (4j+1)/(4W)` 是孤独时刻（锚距离恰 `1/4`）。 -/
theorem lonely_of_quarter_good {W v₀ v₁ : ℕ} (hW : 0 < W)
    (j : ℕ) (hjW : j < W) (hj₀ : j ∉ BadQ W v₀) (hj₁ : j ∉ BadQ W v₁) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) := by
  have hanch : dist (((((4 * j + 1 : ℕ) : ℝ) / ((4 * W : ℕ) : ℝ)) * (W : ℝ) : ℝ)
      : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) := by
    have hmod : (2 : ℕ) * (2 * W) = 4 * W := by ring
    have heq := dist_candidate_eq (4 * j + 1) W (2 * W) (by omega)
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
    quarter_kill hW hjW hj₀, quarter_kill hW hjW hj₁⟩

/-- **F15 拼合（K2 的 (b) 支）**：`e_a = +1`、`e_b = 0` 且 `4 ∤ v_a'` 时，
F+ 坏集基数和 `< W`（`2|BadQ_a| = W − g_a`、`|BadQ_b| = W / 2`），
余下的 `j` 给出孤独时刻。 -/
theorem lonely_of_F15 {W a b : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (ha : eOf W a = 1) (hb : eOf W b = 0) (h4 : ¬ 4 ∣ a / a.gcd W) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) ∧
      dist ((t * (b : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((4 : ℕ) : ℝ) := by
  classical
  have hgb : (BadQ W b).card = W / 2 := quarter_bad_card_of_eOf_zero hW hb
  have hga : ((2 * (BadQ W a).card : ℕ) : ℤ) = (W : ℤ) - a.gcd W := by
    rcases Nat.even_or_odd (a / a.gcd W) with hev | hod
    · exact quarter_bad_card_of_eOf_one_even hW ha hev h4
    · exact quarter_bad_card_of_eOf_one_odd hW ha hod
  have hgapos : 0 < a.gcd W := Nat.gcd_pos_of_pos_right a hW
  obtain ⟨j, hjW, hj⟩ : ∃ j ∈ Finset.range W, j ∉ BadQ W a ∪ BadQ W b := by
    by_contra hcon
    have hunion : BadQ W a ∪ BadQ W b = Finset.range W := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · exact Finset.union_subset
          (fun x hx => Finset.mem_range.mpr (mem_badQ.mp hx).1)
          (fun x hx => Finset.mem_range.mpr (mem_badQ.mp hx).1)
      · exact Finset.card_le_card
          (fun x hx => by_contra (fun hxnot => hcon ⟨x, hx, hxnot⟩))
    have hcardU : (BadQ W a ∪ BadQ W b).card = W := by
      rw [hunion]; exact Finset.card_range W
    have hle : (BadQ W a ∪ BadQ W b).card ≤ (BadQ W a).card + (BadQ W b).card :=
      Finset.card_union_le _ _
    have h2b : ((2 * (BadQ W b).card : ℕ) : ℤ) = (W : ℤ) := by
      have h2 : 2 * (BadQ W b).card = W := by rw [hgb]; omega
      rw [h2]
    have hle2 : ((2 * ((BadQ W a ∪ BadQ W b).card) : ℕ) : ℤ)
        ≤ ((2 * ((BadQ W a).card + (BadQ W b).card) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 hle
    have hU2 : ((2 * ((BadQ W a ∪ BadQ W b).card) : ℕ) : ℤ) = 2 * (W : ℤ) := by
      rw [hcardU]
      norm_cast
    have hsum : ((2 * ((BadQ W a).card + (BadQ W b).card) : ℕ) : ℤ)
        = ((2 * (BadQ W a).card : ℕ) : ℤ) + ((2 * (BadQ W b).card : ℕ) : ℤ) := by
      push_cast
      ring
    have hgaposZ : (0 : ℤ) < a.gcd W := by exact_mod_cast hgapos
    omega
  exact lonely_of_quarter_good hW j (Finset.mem_range.mp hjW)
    (fun h => hj (Finset.mem_union_left _ h)) (fun h => hj (Finset.mem_union_right _ h))

/-- **收窄后的唯一缺口（K2-iii，进展-04 §3）**：一杀手 `(e, v₂(v')) =
(+1, ≥2)` 与另一杀手 `e = 0` 的配对。主定理升级版仅排除此子情形。 -/
def K2iiiConfig (W v₀ v₁ : ℕ) : Prop :=
  (eOf W v₀ = 1 ∧ eOf W v₁ = 0 ∧ 4 ∣ v₀ / v₀.gcd W)
  ∨ (eOf W v₁ = 1 ∧ eOf W v₀ = 0 ∧ 4 ∣ v₁ / v₁.gcd W)

/-- **核心拼合（升级版）**：锚 `W`（`4 ∣ W`）与两杀手在整体 `gcd = 1` 下，
除 K2-iii 子情形外必有孤独时刻。`¬K1Config` 整体消去（F14 2-adic 分案 +
F16 刚性），`¬K2Config` 收窄为 `¬K2iiiConfig`（F15 的 F+ 计数）。 -/
theorem core_lonely_v2 {W v₀ v₁ : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁)
    (hgcd : Nat.gcd (Nat.gcd v₀ v₁) W = 1)
    (hK2iii : ¬ K2iiiConfig W v₀ v₁) :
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
          · exact (hK2iii (Or.inl ⟨heA, heB0, h4⟩)).elim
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
          · exact (hK2iii (Or.inr ⟨heA, heB0, h4⟩)).elim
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

/-- **k=3 主定理（升级版）**：`¬K1Config` 整体消去，`¬K2Config` 收窄为
仅排除 K2-iii 子情形。 -/
theorem h2_3_outside_gaps_v2 (w : Fin 3 → ℕ)
    (hpos : ∀ i : Fin 3, 0 < w i)
    (hmono : StrictMono w)
    (hgcd : Finset.univ.gcd w = 1)
    (hi : ∃ i : Fin 3, (3 + 1) ∣ w i)
    (hii : ∃ i j : Fin 3, i.val + 1 = j.val ∧ j.val + 1 < 3 ∧ (3 - 1) * w j < 2 * 3 * w i)
    (hK2iii : ¬ K2iiiConfig (w (anchorIdx w)) (w (killerA w)) (w (killerB w))) :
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
  obtain ⟨t, ht0, hWd, hv₀d, hv₁d⟩ := core_lonely_v2 (W := w (anchorIdx w))
    (v₀ := w (killerA w)) (v₁ := w (killerB w)) (hpos _) hW4 (hpos _) (hpos _) hgcd' hK2iii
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

/-- 拼合形（升级版）：若一切 `Fin 3` 速度三元组的锚三元组都避开 K2-iii
子情形，则 `H2_3` 成立（K1 缺口已整体消去）。 -/
theorem h2_3_of_gapfree_v2
    (hgap : ∀ w : Fin 3 → ℕ, (∀ i, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
      ¬ K2iiiConfig (w (anchorIdx w)) (w (killerA w)) (w (killerB w))) : H2_3 := by
  intro w hpos hmono hgcd hi hii
  exact h2_3_outside_gaps_v2 w hpos hmono hgcd hi hii (hgap w hpos hmono hgcd)

end LonelyRunner
