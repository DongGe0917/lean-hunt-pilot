/-
# 支 (i) K4-1g 的类计数层（里程碑 34）

背景与定位（进展-34 §0 先行）：v14 残差的 8 个析取支对间隙相容
重叠失败构型（如 `w = (1,7,8,15)`，支 (i) A 班首例）**全假**——
hres(v14) 本身不可证，k=4 的终局关闭除分类外还须给间隙相容类
补真实析取支 + G5 救援（K4-2）。本文件不升主定理版本，只落
三层攻击中可形式化的类计数层：

1. `badF5_class_card_eq`：`5 ∣ W'` 时的类计数缩放
   `cnt_v(c) = g · pcnt W' v' c`（补 K4Class 只有 `5 ∤ W'` 的
   均匀类计数；层二/层三的计数地基）。
2. `range_mod_class_card` + `classCnt_cover_le`：每类点数 `W/5`，
   覆盖 ⟹ 每类三杀手类计数之和 ≥ `W/5`（类超额非负）。
3. `class_tiling_of_excess_zero`：类超额为 0 ⟹ 该类被三杀手
   **精确平铺**（两两交集在该类内为空）——进展-33 §5.3 层一
   锁定步骤的一般形式。
4. `not_all_e5Of_even`：层一算术筛唯一可证排除的形式化——
   奇 `W` 失败构型的三个 `e5Of` 不全为偶数（等价于二阶恒等式
   的奇偶推论 `Σ killPar ≥ 1` 在 e 型上的投影；探针显示算术
   筛恰排除 220 个 e 多重集中的 35 个全偶组合，其余 185 个
   算术可行，三分法本质上是图样层命题）。
5. `a_class_low_class_tiled_75`：A 班首候选 `(W, g₀) = (75, 3)`
   的低类精确平铺——类计数恰相容时被迫的平铺结构，即
   K4-1g-A 的精确入口构型（该类内 B、C 图样须不交且并满，
   而全局 `Ω_BC > 0` 迫使 B、C 在别处重叠）。

全部为新增定理，不改动任何既有陈述。
-/

import LonelyRunner.K4ClassA
import LonelyRunner.K4Odd2
import LonelyRunner.K4Band
import LonelyRunner.Upgrade

namespace LonelyRunner

open Finset

/-- **类计数缩放（`5 ∣ W'`）**：坏集在 mod 5 类 `c` 内的点数
= `g · pcnt W' v' c`。机制：`5 ∣ W'` 时 `m % 5 = (m % W') % 5`，
类条件只依赖约化残差，纤维计数（`card_filter_mod_fiber_gen`）
给出每图样点恰 `g` 个原像。 -/
theorem badF5_class_card_eq {W v c : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ (W / v.gcd W)) :
    ((BadF5 W v).filter (fun m => m % 5 = c)).card
      = v.gcd W * pcnt (W / v.gcd W) (v / v.gcd W) c := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'
  set v' := v / g with hv'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hWg : g * W' = W := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
  have hset : BadF5 W v
      = (Finset.range W).filter (fun m => m % W' ∈ Bpat5 W' v') := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    exact mem_badF5_mod hW
  have hQ : ∀ m : ℕ, (m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)
      ↔ (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c) (m % W') := by
    intro m
    have h2 : (m % W') % 5 = m % 5 := Nat.mod_mod_of_dvd m h5
    show (m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)
      ↔ ((m % W') ∈ Bpat5 W' v' ∧ (m % W') % 5 = c)
    rw [h2]
  have hset3 : (Finset.range W).filter
        (fun m => m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)
      = (Finset.range W).filter
          (fun m => (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c) (m % W')) := by
    apply Finset.filter_congr
    intro m _
    exact hQ m
  have hstep := card_filter_mod_fiber_gen
    (P := fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c) (n := W') hW'pos g
  have hfin : (Finset.range W').filter
        (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c)
      = (Bpat5 W' v').filter (fun x => x % 5 = c) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨h.2.1, h.2.2⟩,
      fun h => ⟨(mem_Bpat5.mp h.1).1, h⟩⟩
  calc ((BadF5 W v).filter (fun m => m % 5 = c)).card
      = ((Finset.range W).filter
          (fun m => m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)).card := by
        rw [hset, Finset.filter_filter]
    _ = ((Finset.range (g * W')).filter
          (fun m => (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c)
            (m % W'))).card := by rw [hset3, ← hWg]
    _ = g * ((Finset.range W').filter
          (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c)).card := hstep
    _ = g * pcnt W' v' c := by rw [hfin]; rfl

/-- **mod 5 类的点数**：`5 ∣ W` 时每类恰 `W / 5` 个点。 -/
theorem range_mod_class_card {W c : ℕ} (h5 : 5 ∣ W) (hc : c < 5) :
    ((Finset.range W).filter (fun m => m % 5 = c)).card = W / 5 := by
  classical
  have hstep := card_filter_mod_fiber_gen
    (P := fun x => x = c) (n := 5) (by norm_num) (W / 5)
  have hW5 : W / 5 * 5 = W := Nat.div_mul_cancel h5
  have hone : ((Finset.range 5).filter (fun x => x = c)).card = 1 := by
    have hset : (Finset.range 5).filter (fun x => x = c) = {c} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [hset, Finset.card_singleton]
  rw [hW5] at hstep
  rw [hone, Nat.mul_one] at hstep
  exact hstep

/-- **类超额非负**：覆盖（`K4FailEq`）下每类的三杀手类计数
之和 ≥ `W / 5`。 -/
theorem classCnt_cover_le {W v₀ v₁ v₂ c : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hc : c < 5) (hfail : K4FailEq W v₀ v₁ v₂) :
    W / 5 ≤ ((BadF5 W v₀).filter (fun m => m % 5 = c)).card
      + ((BadF5 W v₁).filter (fun m => m % 5 = c)).card
      + ((BadF5 W v₂).filter (fun m => m % 5 = c)).card := by
  classical
  have hcov := (antipodal5_fail_iff hW).mpr hfail
  have hle : ((BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂).filter
        (fun m => m % 5 = c)).card
      ≤ ((BadF5 W v₀).filter (fun m => m % 5 = c)).card
      + ((BadF5 W v₁).filter (fun m => m % 5 = c)).card
      + ((BadF5 W v₂).filter (fun m => m % 5 = c)).card := by
    rw [Finset.filter_union, Finset.filter_union]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  rw [hcov, range_mod_class_card h5 hc] at hle
  exact hle

/-- 过滤与交集的交换（类内交集的两种写法）。 -/
theorem filter_inter_filter (s t : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    (s.filter p) ∩ (t.filter p) = (s ∩ t).filter p := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter]
  tauto

/-- **三集精确平铺判据（抽象版）**：三集基数之和 = 并集基数
⟹ 两两交集全空。 -/
theorem inter_cards_eq_zero_of_card_sum_eq {A₀ A₁ A₂ : Finset ℕ}
    (hsum : A₀.card + A₁.card + A₂.card = (A₀ ∪ A₁ ∪ A₂).card) :
    (A₀ ∩ A₁).card = 0 ∧ (A₀ ∩ A₂).card = 0 ∧ (A₁ ∩ A₂).card = 0 := by
  classical
  have h1 := Finset.card_union_add_card_inter (A₀ ∪ A₁) A₂
  have h2 := Finset.card_union_add_card_inter A₀ A₁
  have h3 : (A₀ ∪ A₁) ∩ A₂ = (A₀ ∩ A₂) ∪ (A₁ ∩ A₂) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  rw [h3] at h1
  have h6 : (A₀ ∩ A₂).card ≤ ((A₀ ∩ A₂) ∪ (A₁ ∩ A₂)).card :=
    Finset.card_le_card Finset.subset_union_left
  have h7 : (A₁ ∩ A₂).card ≤ ((A₀ ∩ A₂) ∪ (A₁ ∩ A₂)).card :=
    Finset.card_le_card Finset.subset_union_right
  omega

/-- **类精确平铺判据**：某类超额为 0（类计数之和恰 `W / 5`）
⟹ 三对杀手交集在该类内全空——该类被精确平铺。 -/
theorem class_tiling_of_excess_zero {W v₀ v₁ v₂ c : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W) (hc : c < 5) (hfail : K4FailEq W v₀ v₁ v₂)
    (hsum : ((BadF5 W v₀).filter (fun m => m % 5 = c)).card
      + ((BadF5 W v₁).filter (fun m => m % 5 = c)).card
      + ((BadF5 W v₂).filter (fun m => m % 5 = c)).card = W / 5) :
    ((BadF5 W v₀ ∩ BadF5 W v₁).filter (fun m => m % 5 = c)).card = 0 ∧
    ((BadF5 W v₀ ∩ BadF5 W v₂).filter (fun m => m % 5 = c)).card = 0 ∧
    ((BadF5 W v₁ ∩ BadF5 W v₂).filter (fun m => m % 5 = c)).card = 0 := by
  classical
  have hcov := (antipodal5_fail_iff hW).mpr hfail
  have hunion : ((BadF5 W v₀).filter (fun m => m % 5 = c))
        ∪ ((BadF5 W v₁).filter (fun m => m % 5 = c))
        ∪ ((BadF5 W v₂).filter (fun m => m % 5 = c))
      = (Finset.range W).filter (fun m => m % 5 = c) := by
    rw [← Finset.filter_union, ← Finset.filter_union, hcov]
  have hsum' : ((BadF5 W v₀).filter (fun m => m % 5 = c)).card
      + ((BadF5 W v₁).filter (fun m => m % 5 = c)).card
      + ((BadF5 W v₂).filter (fun m => m % 5 = c)).card
      = (((BadF5 W v₀).filter (fun m => m % 5 = c))
        ∪ ((BadF5 W v₁).filter (fun m => m % 5 = c))
        ∪ ((BadF5 W v₂).filter (fun m => m % 5 = c))).card := by
    rw [hunion, range_mod_class_card h5 hc]
    exact hsum
  have h := inter_cards_eq_zero_of_card_sum_eq hsum'
  rw [filter_inter_filter, filter_inter_filter, filter_inter_filter] at h
  exact h

/-- **层一算术筛的形式化核心**：奇 `W` 失败构型的三个
`e5Of` 不全为偶数。证明：`e` 偶 ⟹ 图样基数偶 ⟹ `v'` 奇
（`bpat5_card_of_even` 的逆否）；`W` 奇 ⟹ `g` 奇 ⟹ 杀手
本身奇 ⟹ `killPar = 0`、缺陷 `f = 0`；但二阶恒等式
`fail_odd_second_order` 模 2 迫使 `f` 为奇，矛盾。
探针（`notes/probe_m34.py` B 部分）显示这是失败方程算术
能给出的唯一 e 型排除（220 个多重集恰排除 35 个全偶者）。 -/
theorem not_all_e5Of_even {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (hOdd : Odd W)
    (hfail : K4FailEq W v₀ v₁ v₂)
    (h0 : Even (e5Of W v₀)) (h1 : Even (e5Of W v₁))
    (h2 : Even (e5Of W v₂)) : False := by
  classical
  have key : ∀ v : ℕ, Even (e5Of W v) → Odd v := by
    intro v hev
    obtain ⟨t, ht⟩ := hev
    unfold e5Of at ht
    have hB : Even ((Bset5 (W / v.gcd W) (v / v.gcd W)).card : ℤ) := by
      rw [Int.even_iff]
      omega
    have hBN : Even (Bset5 (W / v.gcd W) (v / v.gcd W)).card := by
      obtain ⟨t, ht⟩ := hB
      exact ⟨t.toNat, by omega⟩
    rw [← bpat5_card_eq] at hBN
    have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
    have hW'pos : 0 < W / v.gcd W :=
      Nat.div_pos (Nat.gcd_le_right v hW) hgpos
    have hcop : Nat.Coprime (v / v.gcd W) (W / v.gcd W) :=
      Nat.coprime_div_gcd_div_gcd hgpos
    have hv' : Odd (v / v.gcd W) := by
      by_contra hno
      have hve : Even (v / v.gcd W) := Nat.not_odd_iff_even.mp hno
      have hcard := bpat5_card_of_even hve hcop
      obtain ⟨s, hs⟩ := hBN
      omega
    have hg : Odd (v.gcd W) := by
      by_contra hno
      have hge : Even (v.gcd W) := Nat.not_odd_iff_even.mp hno
      obtain ⟨q, hq⟩ := hge
      have h2dvd : 2 ∣ W :=
        dvd_trans ⟨q, by rw [hq]; ring⟩ (Nat.gcd_dvd_right v W)
      obtain ⟨r, hr⟩ := h2dvd
      obtain ⟨k, hk⟩ := hOdd
      omega
    have hvg : v.gcd W * (v / v.gcd W) = v :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)
    rw [← hvg]
    exact hg.mul hv'
  have ho0 := key v₀ h0
  have ho1 := key v₁ h1
  have ho2 := key v₂ h2
  have hk0 : killPar v₀ = 0 := by
    have h : v₀ % 2 = 1 := Nat.odd_iff.mp ho0
    simp [killPar, h]
  have hk1 : killPar v₁ = 0 := by
    have h : v₁ % 2 = 1 := Nat.odd_iff.mp ho1
    simp [killPar, h]
  have hk2 : killPar v₂ = 0 := by
    have h : v₂ % 2 = 1 := Nat.odd_iff.mp ho2
    simp [killPar, h]
  have hf : pairParity5 v₀ v₁ v₂ = 0 := by
    unfold pairParity5
    rw [hk0, hk1, hk2]
    simp
  have hId := fail_odd_second_order hW hOdd hfail
  rw [hf] at hId
  have hE0 : Even ((v₀.gcd W : ℤ) * e5Of W v₀) := h0.mul_left _
  have hE1 : Even ((v₁.gcd W : ℤ) * e5Of W v₁) := h1.mul_left _
  have hE2 : Even ((v₂.gcd W : ℤ) * e5Of W v₂) := h2.mul_left _
  obtain ⟨a, ha⟩ := hE0
  obtain ⟨b, hb⟩ := hE1
  obtain ⟨c, hc⟩ := hE2
  obtain ⟨k, hk⟩ := hOdd
  have hWz : (W : ℤ) = 2 * (k : ℤ) + 1 := by
    rw [hk]
    push_cast
    ring
  omega

/-- **A 班首候选 `(75, 3)` 的低类精确平铺**（K4-1g-A 入口
构型）：`W = 75`、A 型 e 签名 `(−5, 0, 0)`、`g = (3, 1, 1)`
的失败构型必有一个低类 `c₀`（杀手 A 的 `pcnt = 1`，类计数
`3`；同伴类计数各 `6`），且该类被三杀手精确平铺。
计数梗阻的精确形态：其余四类类计数 `(6, 6, 6)`、超额各 3，
与总缺陷 `R = 12` 恰相容——矛盾只能来自该低类的图样层
（B、C 图样在低类内须不交，而全局重叠迫使别处相交）。 -/
theorem a_class_low_class_tiled_75 {v₀ v₁ v₂ : ℕ}
    (hg0 : v₀.gcd 75 = 3) (hg1 : v₁.gcd 75 = 1) (hg2 : v₂.gcd 75 = 1)
    (hA0 : e5Of 75 v₀ = -5) (hA1 : e5Of 75 v₁ = 0)
    (hA2 : e5Of 75 v₂ = 0) (hfail : K4FailEq 75 v₀ v₁ v₂) :
    ∃ c < 5, pcnt (75 / v₀.gcd 75) (v₀ / v₀.gcd 75) c = 1 ∧
      ((BadF5 75 v₀ ∩ BadF5 75 v₁).filter (fun m => m % 5 = c)).card
        = 0 ∧
      ((BadF5 75 v₀ ∩ BadF5 75 v₂).filter (fun m => m % 5 = c)).card
        = 0 ∧
      ((BadF5 75 v₁ ∩ BadF5 75 v₂).filter (fun m => m % 5 = c)).card
        = 0 := by
  classical
  have h25 : (75 : ℕ) / 3 = 25 := by norm_num
  have h751 : (75 : ℕ) / 1 = 75 := by norm_num
  have hB0 : (Bpat5 25 (v₀ / 3)).card = 9 := by
    have h := hA0
    unfold e5Of at h
    rw [hg0, h25] at h
    rw [bpat5_card_eq]
    omega
  have hB1 : (Bpat5 75 (v₁ / 1)).card = 30 := by
    have h := hA1
    unfold e5Of at h
    rw [hg1, h751] at h
    rw [bpat5_card_eq]
    omega
  have hB2 : (Bpat5 75 (v₂ / 1)).card = 30 := by
    have h := hA2
    unfold e5Of at h
    rw [hg2, h751] at h
    rw [bpat5_card_eq]
    omega
  have hcop0 : Nat.Coprime (v₀ / 3) 25 := by
    have h : Nat.Coprime (v₀ / v₀.gcd 75) (75 / v₀.gcd 75) :=
      Nat.coprime_div_gcd_div_gcd (by rw [hg0]; norm_num)
    rw [hg0, h25] at h
    exact h
  have hcop1 : Nat.Coprime (v₁ / 1) 75 := by
    have h : Nat.Coprime (v₁ / v₁.gcd 75) (75 / v₁.gcd 75) :=
      Nat.coprime_div_gcd_div_gcd (by rw [hg1]; norm_num)
    rw [hg1, h751] at h
    exact h
  have hcop2 : Nat.Coprime (v₂ / 1) 75 := by
    have h : Nat.Coprime (v₂ / v₂.gcd 75) (75 / v₂.gcd 75) :=
      Nat.coprime_div_gcd_div_gcd (by rw [hg2]; norm_num)
    rw [hg2, h751] at h
    exact h
  have hband0 : ∀ c < 5, 1 ≤ pcnt 25 (v₀ / 3) c ∧ pcnt 25 (v₀ / 3) c ≤ 2 := by
    intro c hc
    have hb := pattern_class_band (W' := 25) (v' := v₀ / 3)
      (by norm_num) (by norm_num) hcop0 hc
    rw [hB0] at hb
    omega
  have hband1 : ∀ c < 5, pcnt 75 (v₁ / 1) c = 6 := by
    intro c hc
    have hb := pattern_class_band (W' := 75) (v' := v₁ / 1)
      (by norm_num) (by norm_num) hcop1 hc
    rw [hB1] at hb
    omega
  have hband2 : ∀ c < 5, pcnt 75 (v₂ / 1) c = 6 := by
    intro c hc
    have hb := pattern_class_band (W' := 75) (v' := v₂ / 1)
      (by norm_num) (by norm_num) hcop2 hc
    rw [hB2] at hb
    omega
  have hsum0 : ∑ c ∈ Finset.range 5, pcnt 25 (v₀ / 3) c = 9 := by
    rw [← hB0]
    exact (bpat5_card_eq_sum_pcnt 25 (v₀ / 3)).symm
  obtain ⟨c₀, hc₀mem, hc₀⟩ :
      ∃ c ∈ Finset.range 5, pcnt 25 (v₀ / 3) c = 1 := by
    by_contra hcon
    push_neg at hcon
    have h2 : ∀ c ∈ Finset.range 5, pcnt 25 (v₀ / 3) c = 2 := by
      intro c hc
      have hb := hband0 c (Finset.mem_range.mp hc)
      have hn := hcon c hc
      omega
    have h10 : ∑ c ∈ Finset.range 5, pcnt 25 (v₀ / 3) c = 10 := by
      rw [Finset.sum_congr rfl h2]
      simp
    omega
  have hc₀5 : c₀ < 5 := Finset.mem_range.mp hc₀mem
  have hcnt0 : ((BadF5 75 v₀).filter (fun m => m % 5 = c₀)).card = 3 := by
    have h := badF5_class_card_eq (W := 75) (v := v₀) (c := c₀)
      (by norm_num) (by rw [hg0, h25]; norm_num)
    rw [hg0, h25, hc₀] at h
    omega
  have hcnt1 : ((BadF5 75 v₁).filter (fun m => m % 5 = c₀)).card = 6 := by
    have h := badF5_class_card_eq (W := 75) (v := v₁) (c := c₀)
      (by norm_num) (by rw [hg1, h751]; norm_num)
    rw [hg1, h751, hband1 c₀ hc₀5] at h
    omega
  have hcnt2 : ((BadF5 75 v₂).filter (fun m => m % 5 = c₀)).card = 6 := by
    have h := badF5_class_card_eq (W := 75) (v := v₂) (c := c₀)
      (by norm_num) (by rw [hg2, h751]; norm_num)
    rw [hg2, h751, hband2 c₀ hc₀5] at h
    omega
  have ht := class_tiling_of_excess_zero (W := 75) (v₀ := v₀)
    (v₁ := v₁) (v₂ := v₂) (c := c₀) (by norm_num) (by norm_num)
    hc₀5 hfail (by omega)
  exact ⟨c₀, hc₀5, by rw [hg0, h25]; exact hc₀, ht.1, ht.2.1, ht.2.2⟩
