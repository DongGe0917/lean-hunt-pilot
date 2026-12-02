/-
# Lonely Runner — k=4 无限开放族 K4-1b′-L3∞ 的关闭（里程碑 15）

对应进展-15.md：放电 v5 残余支 (iv)(a) 的开放族——深缺陷杀手
（`W' = 5`、`e5Of = −5`）+ 均匀同伴 `U ∈ {(3,1), (3,5)}` + 任意
非均匀同伴（`5 ∣ Wn`、`Wn ≥ 55`）。密度层上该族对一切大 `Wn`
存活，但点级恒失败，机制是均匀同伴坏集的 mod 3 纤维结构
（`Bpat5 3 vu = {0, 2}`）：

* `3 ∤ Wn`：在联合周期 `J = 3·Wn` 上，每个图样点 `r` 的三个
  提升 `r + j·Wn` 恰有两个落入 `U` 的坏纤维，故
  `Ω_un(c) = 2·pcnt(c)`（`omegaJ_three`）；逐类平铺迫使
  `5·pcnt(c) = Wn`，与类计数带界 `25·pcnt ≤ 2Wn + 24`
  （`pcnt_density_bound`）矛盾（`Wn ≥ 55`）。
* `3 ∣ Wn`：平铺迫使 `q1(c) := #{r ∈ Bpat_n : r % 5 = c ∧
  r % 3 = 1}` 对每个 `c ≠ 2` 等于 `Wn / 15`，四类求和得
  `15·Σq1 = 4·Wn`；但 `Σ_c q1(c)` 有闭式上界
  `15·Σq1 ≤ 2Wn + 24`（`q1_total_bound`，经 `r = 3s + 1` 代换
  化为 `Bset5`/`bpat0` 的闭式计数），矛盾。

组装为 `family_discharge`：深缺陷 + `(3, vu)` 均匀同伴 +
`Wn ≥ 55` 非均匀同伴 ⟹ 全覆盖不可能（不依赖密度存活假设，
`Wn ≥ 13` 即够；陈述取族口径 `55`）。
-/

import LonelyRunner.K4V5

namespace LonelyRunner

open Finset

/-- `badCond5` 的同倍缩放：`y ≤ N` 时
`badCond5 (kN) (ky) ↔ badCond5 N y`（弧与剩余同乘 `k`）。 -/
theorem badCond5_mul_iff {k N y : ℕ} (hk : 0 < k) :
    badCond5 (k * N) (k * y) ↔ badCond5 N y := by
  unfold badCond5
  have hsub : k * N - k * y = k * (N - y) := (Nat.mul_sub k N y).symm
  have hmin : min (k * y) (k * N - k * y) = k * min y (N - y) := by
    rw [hsub]
    rcases Nat.le_total y (N - y) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left k h)]
    · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left k h)]
  rw [hmin]
  have hfac : 5 * (k * min y (N - y)) = k * (5 * min y (N - y)) := by ring
  rw [hfac]
  exact Nat.mul_lt_mul_left hk

/-- 块分解：`range (k·n)` 上滤波计数 = 逐块计数之和。 -/
theorem card_filter_blocks {P : ℕ → Prop} [DecidablePred P] (k n : ℕ) :
    ((Finset.range (k * n)).filter P).card
      = ∑ j ∈ Finset.range k,
          ((Finset.range n).filter (fun r => P (j * n + r))).card := by
  classical
  simp only [Finset.card_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- **Ω 的周期提升**：两杀手在尺度 `W = k·J` 的速度是尺度 `J`
速度的 `k` 倍、且 `5 ∣ J`（类 `c` 为 `J`-周期）时，交集的逐类
计数恰为尺度 `J` 的 `k` 倍。 -/
theorem omega_lift {W J uJ nJ u n c k : ℕ} (hJ : 0 < J) (h5J : 5 ∣ J)
    (hW : W = k * J) (hu : u = k * uJ) (hn : n = k * nJ) :
    ((BadF5 W u ∩ BadF5 W n).filter (fun m => m % 5 = c)).card
      = k * ((BadF5 J uJ ∩ BadF5 J nJ).filter (fun m => m % 5 = c)).card := by
  classical
  subst hW; subst hu; subst hn
  have hset : (BadF5 (k * J) (k * uJ) ∩ BadF5 (k * J) (k * nJ)).filter
        (fun m => m % 5 = c)
      = (Finset.range (k * J)).filter
          (fun m => m % J ∈ BadF5 J uJ ∧ m % J ∈ BadF5 J nJ
            ∧ (m % J) % 5 = c) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_range,
      mem_badF5_scale]
    have h5m : m % 5 = (m % J) % 5 := (Nat.mod_mod_of_dvd m h5J).symm
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨-, h3⟩⟩, h4⟩
      exact ⟨h1, h2, h3, by rwa [h5m] at h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩, by rwa [h5m]⟩
  have hfib : ((Finset.range J).filter
        (fun x => x ∈ BadF5 J uJ ∧ x ∈ BadF5 J nJ ∧ x % 5 = c))
      = (BadF5 J uJ ∩ BadF5 J nJ).filter (fun m => m % 5 = c) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_inter,
      mem_badF5]
    tauto
  have hcf := card_filter_mod_fiber_gen
    (P := fun x => x ∈ BadF5 J uJ ∧ x ∈ BadF5 J nJ ∧ x % 5 = c) hJ k
  rw [hset, hcf, hfib]

/-- 内层纤维计数：固定 `r`，三个提升 `j·Wn + r`（`j < 3`）中
落入 `U` 坏纤维 `Bpat5 3 vu = {0, 2}` 的恰为 2 个
（`j ↦ (j·Wn + r) % 3` 在 `range 3` 上单射，因 `Wn % 3 ≠ 0`）。 -/
theorem inner_fiber_two {Wn vu r : ℕ} (h3 : ¬ 3 ∣ Wn)
    (hvu : vu = 1 ∨ vu = 5) :
    ((Finset.range 3).filter
      (fun j => (j * Wn + r) % 3 ∈ Bpat5 3 vu)).card = 2 := by
  classical
  have hε : Wn % 3 = 1 ∨ Wn % 3 = 2 := by
    have h1 : Wn % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have h0 : Wn % 3 ≠ 0 := fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hpat : Bpat5 3 vu = {0, 2} := by
    rcases hvu with h | h <;> rw [h] <;> decide
  have hdist : ∀ j₁ < 3, ∀ j₂ < 3, j₁ ≠ j₂ →
      (j₁ * Wn + r) % 3 ≠ (j₂ * Wn + r) % 3 := by
    intro j₁ hj₁ j₂ hj₂ hne hEq
    have e : ∀ j : ℕ, (j * Wn + r) % 3 = (r + j * (Wn % 3)) % 3 := by
      intro j
      have h1 : j * Wn ≡ j * (Wn % 3) [MOD 3] :=
        Nat.ModEq.mul_left j (Nat.mod_modEq Wn 3).symm
      have h2 : (j * Wn + r) ≡ (j * (Wn % 3) + r) [MOD 3] :=
        h1.add (Nat.ModEq.refl r)
      rwa [add_comm (j * (Wn % 3)) r] at h2
    rw [e j₁, e j₂] at hEq
    rcases hε with hε | hε <;> rw [hε] at hEq <;>
      interval_cases j₁ <;> interval_cases j₂ <;> omega
  have hinj : Set.InjOn (fun j => (j * Wn + r) % 3) (Finset.range 3) := by
    intro a ha b hb hab
    simp only [Finset.coe_range] at ha hb
    by_contra hne
    exact hdist a ha b hb hne hab
  have himg : ((Finset.range 3).image
      (fun j => (j * Wn + r) % 3)).card = 3 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have h1mem : 1 ∈ (Finset.range 3).image
      (fun j => (j * Wn + r) % 3) := by
    by_contra hcon
    have hsub : (Finset.range 3).image (fun j => (j * Wn + r) % 3)
        ⊆ {0, 2} := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hx3 : (j * Wn + r) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have hx1 : (j * Wn + r) % 3 ≠ 1 :=
        fun hh => hcon (Finset.mem_image.mpr ⟨j, hj, hh⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hle := Finset.card_le_card hsub
    have hcard02 : ({0, 2} : Finset ℕ).card = 2 := by decide
    rw [hcard02] at hle
    omega
  obtain ⟨j, hj, hj1⟩ := Finset.mem_image.mp h1mem
  have hcard1 : ((Finset.range 3).filter
      (fun j => (j * Wn + r) % 3 = 1)).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨j, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hx3, hx1⟩
      by_contra hne
      exact hdist x hx3 j (Finset.mem_range.mp hj) hne (by rw [hx1, hj1])
    · intro hx
      rw [hx]
      exact ⟨Finset.mem_range.mp hj, hj1⟩
  have hflt : (Finset.range 3).filter
        (fun j => (j * Wn + r) % 3 ∈ Bpat5 3 vu)
      = (Finset.range 3).filter
        (fun j => ¬ ((j * Wn + r) % 3 = 1)) := by
    rw [hpat]
    apply Finset.filter_congr
    intro x _
    have hx3 : (x * Wn + r) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hflt]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.range 3) (p := fun j => (j * Wn + r) % 3 = 1)
  simp only [Finset.card_range] at hsum
  omega

/-- **`3 ∤ Wn` 时 `J = 3·Wn` 层的交集计数**：`U`（型 `(3, vu)`）
与 `N`（型 `(Wn, vn)`）在类 `c` 的重叠恰为 `2·pcnt(c)`——
每个图样点的三个提升中恰两个落入 `U` 的坏纤维。 -/
theorem omegaJ_three {Wn vn vu c : ℕ} (hWn : 0 < Wn) (h5 : 5 ∣ Wn)
    (h3 : ¬ 3 ∣ Wn) (hcop : Nat.Coprime vn Wn) (hvu : vu = 1 ∨ vu = 5) :
    ((BadF5 (3 * Wn) (Wn * vu) ∩ BadF5 (3 * Wn) (3 * vn)).filter
        (fun m => m % 5 = c)).card = 2 * pcnt Wn vn c := by
  classical
  have hmod5 : ∀ j r : ℕ, (j * Wn + r) % 5 = r % 5 := by
    intro j r
    obtain ⟨t, ht⟩ := h5
    rw [ht, show j * (5 * t) + r = r + 5 * (j * t) from by ring,
      Nat.add_mul_mod_self_left]
  have hset : (BadF5 (3 * Wn) (Wn * vu) ∩ BadF5 (3 * Wn) (3 * vn)).filter
        (fun m => m % 5 = c)
      = (Finset.range (3 * Wn)).filter
          (fun m => m % 5 = c ∧ m % 3 ∈ Bpat5 3 vu
            ∧ m % Wn ∈ Bpat5 Wn vn) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_range]
    have h1 : m ∈ BadF5 (3 * Wn) (Wn * vu)
        ↔ m < 3 * Wn ∧ m % 3 ∈ Bpat5 3 vu := by
      have h := mem_badF5_mod (W := 3 * Wn) (v := Wn * vu) (m := m)
        (by positivity)
      have hgcd : (Wn * vu).gcd (3 * Wn) = Wn := by
        have e : (Wn * vu).gcd (3 * Wn) = Wn * (vu.gcd 3) := by
          rw [show 3 * Wn = Wn * 3 from by ring, Nat.gcd_mul_left]
        rw [e]
        rcases hvu with h | h <;> rw [h] <;> norm_num
      rw [hgcd] at h
      have e1 : 3 * Wn / Wn = 3 := Nat.mul_div_cancel 3 hWn
      have e2 : Wn * vu / Wn = vu := Nat.mul_div_cancel_left vu hWn
      rw [e1, e2] at h
      exact h
    have h2 : m ∈ BadF5 (3 * Wn) (3 * vn)
        ↔ m < 3 * Wn ∧ m % Wn ∈ Bpat5 Wn vn := by
      have h := mem_badF5_mod (W := 3 * Wn) (v := 3 * vn) (m := m)
        (by positivity)
      have hgcd : (3 * vn).gcd (3 * Wn) = 3 := by
        have hg1 : Nat.gcd vn Wn = 1 := hcop
        rw [Nat.gcd_mul_left, hg1, mul_one]
      rw [hgcd] at h
      have e1 : 3 * Wn / 3 = Wn := Nat.mul_div_cancel_left Wn (by norm_num)
      have e2 : 3 * vn / 3 = vn := Nat.mul_div_cancel_left vn (by norm_num)
      rw [e1, e2] at h
      exact h
    constructor
    · rintro ⟨⟨h1m, h2m⟩, hc5⟩
      exact ⟨(h1.mp h1m).1, hc5, (h1.mp h1m).2, (h2.mp h2m).2⟩
    · rintro ⟨hm, hc5, h3m, hWm⟩
      exact ⟨⟨(h1).mpr ⟨hm, h3m⟩, (h2).mpr ⟨hm, hWm⟩⟩, hc5⟩
  rw [hset, card_filter_blocks]
  have hblock : ∀ j : ℕ, ((Finset.range Wn).filter
        (fun r => (j * Wn + r) % 5 = c ∧ (j * Wn + r) % 3 ∈ Bpat5 3 vu
          ∧ (j * Wn + r) % Wn ∈ Bpat5 Wn vn)).card
      = ((Bpat5 Wn vn).filter
          (fun r => r % 5 = c ∧ (j * Wn + r) % 3 ∈ Bpat5 3 vu)).card := by
    intro j
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, mem_Bpat5]
    by_cases hr : r < Wn
    · have hmodWn : (j * Wn + r) % Wn = r := by
        rw [add_comm (j * Wn) r, show j * Wn = Wn * j from mul_comm j Wn,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      rw [hmod5 j r, hmodWn]
      tauto
    · simp [hr]
  simp only [hblock, Finset.card_filter]
  rw [Finset.sum_comm]
  have hPc : ∀ r : ℕ, (∑ j ∈ Finset.range 3,
        (if r % 5 = c ∧ (j * Wn + r) % 3 ∈ Bpat5 3 vu then (1 : ℕ)
          else 0))
      = if r % 5 = c then 2 else 0 := by
    intro r
    by_cases hc5 : r % 5 = c
    · rw [if_pos hc5]
      have e : (∑ j ∈ Finset.range 3,
            (if r % 5 = c ∧ (j * Wn + r) % 3 ∈ Bpat5 3 vu then (1 : ℕ)
              else 0))
          = ((Finset.range 3).filter
              (fun j => (j * Wn + r) % 3 ∈ Bpat5 3 vu)).card := by
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hP : (j * Wn + r) % 3 ∈ Bpat5 3 vu <;> simp [hc5, hP]
      rw [e, inner_fiber_two h3 hvu]
    · rw [if_neg hc5]
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun h => hc5 h.1)
  refine (Finset.sum_congr rfl (fun r _ => hPc r)).trans ?_
  refine ((Finset.sum_filter _ _).symm).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- 类 `c` 中 `r % 3 = 1` 的图样点数（`3 ∣ Wn` 支的关键量）。 -/
def q1c (W' v' c : ℕ) : ℕ :=
  ((Bpat5 W' v').filter (fun r => r % 5 = c ∧ r % 3 = 1)).card

/-- 类 `c` 中 `r % 3 ≠ 1` 的图样点数。 -/
def q02c (W' v' c : ℕ) : ℕ :=
  ((Bpat5 W' v').filter (fun r => r % 5 = c ∧ r % 3 ≠ 1)).card

/-- 类计数按 `r % 3 = 1` 与否二分。 -/
theorem pcnt_eq_q1c_add_q02c (W' v' c : ℕ) :
    pcnt W' v' c = q1c W' v' c + q02c W' v' c := by
  classical
  unfold pcnt q1c q02c
  have h := Finset.card_filter_add_card_filter_not
    (s := (Bpat5 W' v').filter (fun r => r % 5 = c))
    (p := fun r => r % 3 = 1)
  rw [← h]
  congr 1
  · simp only [Finset.filter_filter]
  · simp only [Finset.filter_filter, ne_eq]

/-- `q1c` 五类求和 = 全部 `r % 3 = 1` 的图样点数。 -/
theorem q1c_sum5 (W' v' : ℕ) :
    ∑ c ∈ Finset.range 5, q1c W' v' c
      = ((Bpat5 W' v').filter (fun r => r % 3 = 1)).card := by
  classical
  unfold q1c
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x => x % 5)
    (s := (Bpat5 W' v').filter (fun r => r % 3 = 1))
    (t := Finset.range 5)
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  ext r
  simp only [Finset.mem_filter]
  tauto

/-- **`3 ∣ Wn` 时图样层的交集计数**：`U`（尺度 `Wn` 速度
`(Wn/3)·vu`，坏集由 `m % 3 ∈ {0, 2}` 决定）与 `N` 在类 `c`
的重叠恰为 `q02c(c) = pcnt(c) − q1c(c)`。 -/
theorem omegaWn_three_dvd {Wn vn vu c : ℕ} (hWn : 0 < Wn) (h3 : 3 ∣ Wn)
    (hcop : Nat.Coprime vn Wn) (hvu : vu = 1 ∨ vu = 5) :
    ((BadF5 Wn ((Wn / 3) * vu) ∩ BadF5 Wn vn).filter
        (fun m => m % 5 = c)).card = q02c Wn vn c := by
  classical
  have hset : (BadF5 Wn ((Wn / 3) * vu) ∩ BadF5 Wn vn).filter
        (fun m => m % 5 = c)
      = (Bpat5 Wn vn).filter (fun r => r % 5 = c ∧ r % 3 ≠ 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_inter]
    have h1 : m ∈ BadF5 Wn ((Wn / 3) * vu)
        ↔ m < Wn ∧ m % 3 ∈ Bpat5 3 vu := by
      have h := mem_badF5_mod (W := Wn) (v := (Wn / 3) * vu) (m := m) hWn
      obtain ⟨t, ht⟩ := h3
      have htpos : 0 < t := by omega
      have ht3 : Wn / 3 = t := by
        rw [ht]; exact Nat.mul_div_cancel_left t (by norm_num)
      have hgcd : ((Wn / 3) * vu).gcd Wn = Wn / 3 := by
        rw [ht3, ht, show 3 * t = t * 3 from by ring, Nat.gcd_mul_left]
        rcases hvu with h | h <;> rw [h] <;> simp
      rw [hgcd] at h
      have e1 : Wn / (Wn / 3) = 3 := by
        rw [ht3, ht]; exact Nat.mul_div_cancel 3 htpos
      have e2 : (Wn / 3) * vu / (Wn / 3) = vu :=
        Nat.mul_div_cancel_left vu (by rw [ht3]; exact htpos)
      rw [e1, e2] at h
      exact h
    have h2 : m ∈ BadF5 Wn vn ↔ m ∈ Bpat5 Wn vn :=
      mem_badF5.trans mem_Bpat5.symm
    have hpat : Bpat5 3 vu = {0, 2} := by
      rcases hvu with h | h <;> rw [h] <;> decide
    constructor
    · rintro ⟨⟨h1m, h2m⟩, hc5⟩
      have hm := (h1.mp h1m).2
      refine ⟨h2.mp h2m, hc5, ?_⟩
      have hlt : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      rw [hpat] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · rintro ⟨h2m, hc5, hne⟩
      have hmWn : m < Wn := (mem_Bpat5.mp h2m).1
      refine ⟨⟨(h1).mpr ⟨hmWn, ?_⟩, h2.mpr h2m⟩, hc5⟩
      have hlt : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      rw [hpat]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  rw [hset]
  rfl

/-- `r % 3 = 1` 的图样点经 `r = 3s + 1` 代换化为小尺度坏条件。 -/
theorem q1_filter_eq {Wn vn : ℕ} (hWn : 0 < Wn) (h3 : 3 ∣ Wn) :
    ((Bpat5 Wn vn).filter (fun r => r % 3 = 1)).card
      = ((Finset.range (Wn / 3)).filter
          (fun s => badCond5 (2 * (Wn / 3))
            (((2 * s + 1) * vn) % (2 * (Wn / 3))))).card := by
  classical
  obtain ⟨t, ht⟩ := h3
  have htpos : 0 < t := by omega
  have ht3 : Wn / 3 = t := by
    rw [ht]; exact Nat.mul_div_cancel_left t (by norm_num)
  rw [ht3]
  apply Finset.card_bij (fun r _ => r / 3)
  · intro r hr
    simp only [Finset.mem_filter, mem_Bpat5, Finset.mem_range] at hr ⊢
    obtain ⟨⟨hrWn, hbad⟩, hr3⟩ := hr
    refine ⟨by omega, ?_⟩
    have e0 : 2 * r + 1 = 3 * (2 * (r / 3) + 1) := by omega
    have e1 : (2 * r + 1) * vn = 3 * ((2 * (r / 3) + 1) * vn) := by
      rw [e0]; ring
    have e2 : ((2 * r + 1) * vn) % (2 * (3 * t))
        = 3 * (((2 * (r / 3) + 1) * vn) % (2 * t)) := by
      rw [e1, show 2 * (3 * t) = 3 * (2 * t) from by ring,
        Nat.mul_mod_mul_left]
    rw [ht] at hbad
    rw [e2, show 2 * (3 * t) = 3 * (2 * t) from by ring] at hbad
    exact (badCond5_mul_iff (k := 3) (N := 2 * t) (by norm_num)).mp hbad
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    obtain ⟨-, ha3⟩ := ha
    obtain ⟨-, hb3⟩ := hb
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hst, hbad⟩ := hs
    refine ⟨3 * s + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, mem_Bpat5]
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    have e1 : (2 * (3 * s + 1) + 1) * vn = 3 * ((2 * s + 1) * vn) := by
      ring
    have e2 : ((2 * (3 * s + 1) + 1) * vn) % (2 * (3 * t))
        = 3 * (((2 * s + 1) * vn) % (2 * t)) := by
      rw [e1, show 2 * (3 * t) = 3 * (2 * t) from by ring,
        Nat.mul_mod_mul_left]
    have hbad' : badCond5 (2 * (3 * t))
        (((2 * (3 * s + 1) + 1) * vn) % (2 * (3 * t))) := by
      rw [e2, show 2 * (3 * t) = 3 * (2 * t) from by ring]
      exact (badCond5_mul_iff (k := 3) (N := 2 * t) (by norm_num)).mpr hbad
    have hWn' : Wn = 3 * t := ht
    rw [hWn'] 
    exact hbad'

/-- **`q1` 总量的闭式上界**：`15 · #{r ∈ Bpat_n : r % 3 = 1}
≤ 2·Wn + 24`（`3 ∣ Wn`）。经 `q1_filter_eq` 化为尺度 `t = Wn/3`
的坏计数：`vn` 奇时是 `Bset5 t vn` 的基数（置换不变 + 闭式），
`vn` 偶时由单射压进 `bpat0 t` 的基数（闭式）。 -/
theorem q1_total_bound {Wn vn : ℕ} (hWn : 0 < Wn) (h3 : 3 ∣ Wn)
    (hcop : Nat.Coprime vn Wn) :
    15 * ((Bpat5 Wn vn).filter (fun r => r % 3 = 1)).card
      ≤ 2 * Wn + 24 := by
  classical
  have h3dvd : 3 ∣ Wn := h3
  obtain ⟨t, ht⟩ := h3
  have htpos : 0 < t := by omega
  have ht3 : Wn / 3 = t := by
    rw [ht]; exact Nat.mul_div_cancel_left t (by norm_num)
  rw [q1_filter_eq hWn h3dvd, ht3]
  rcases Nat.even_or_odd vn with hev | hodd
  · -- vn 偶：单射压进 bpat0
    have hMt : ¬ 2 ∣ t := by
      intro h2t
      have h2Wn : 2 ∣ Wn := dvd_trans h2t ⟨3, by rw [ht, mul_comm]⟩
      obtain ⟨w, hw⟩ := hev
      have h2vn : 2 ∣ vn := ⟨w, by rw [hw]; ring⟩
      have hdvd : 2 ∣ Nat.gcd vn Wn := Nat.dvd_gcd h2vn h2Wn
      have hg1 : Nat.gcd vn Wn = 1 := hcop
      rw [hg1] at hdvd
      norm_num at hdvd
    have hcopw : Nat.Coprime (vn / 2) t := by
      have h1 : vn / 2 ∣ vn :=
        ⟨2, by rw [mul_comm]; exact (Nat.two_mul_div_two_of_even hev).symm⟩
      have h2 : t ∣ Wn := ⟨3, by rw [ht, mul_comm]⟩
      exact (hcop.coprime_dvd_left h1).coprime_dvd_right h2
    have hRle : ((Finset.range t).filter
          (fun s => badCond5 (2 * t) (((2 * s + 1) * vn) % (2 * t)))).card
        ≤ ((Finset.range t).filter (fun y => badCond5 t y)).card := by
      apply Finset.card_le_card_of_injOn
        (fun s => ((2 * s + 1) * (vn / 2)) % t)
      · intro s hs
        obtain ⟨-, hbad⟩ := Finset.mem_filter.mp hs
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.mod_lt _ htpos), ?_⟩
        have e1 : (2 * s + 1) * vn = 2 * ((2 * s + 1) * (vn / 2)) := by
          conv_lhs =>
            rw [show vn = 2 * (vn / 2) from
              (Nat.two_mul_div_two_of_even hev).symm]
          ring
        have e2 : ((2 * s + 1) * vn) % (2 * t)
            = 2 * (((2 * s + 1) * (vn / 2)) % t) := by
          rw [e1, Nat.mul_mod_mul_left]
        rw [e2] at hbad
        exact (badCond5_mul_iff (k := 2) (N := t) (by norm_num)).mp hbad
      · intro a ha b hb hab
        obtain ⟨ha1, -⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb1, -⟩ := Finset.mem_filter.mp hb
        have ha1 : a < t := Finset.mem_range.mp ha1
        have hb1 : b < t := Finset.mem_range.mp hb1
        have hmod : (2 * a + 1) * (vn / 2)
            ≡ (2 * b + 1) * (vn / 2) [MOD t] := hab
        have hg : t.gcd (vn / 2) = 1 := by
          rw [Nat.gcd_comm]; exact hcopw
        have h2 : (2 * a + 1) ≡ (2 * b + 1) [MOD t] :=
          Nat.ModEq.cancel_right_of_coprime hg hmod
        have hcop2 : Nat.Coprime 2 t :=
          (Nat.prime_two).coprime_iff_not_dvd.mpr hMt
        have h2' : 2 * a ≡ 2 * b [MOD t] :=
          Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h2
        have hg2 : t.gcd 2 = 1 := by
          rw [Nat.gcd_comm]; exact hcop2
        have h3 : a * 2 ≡ b * 2 [MOD t] := by
          rw [mul_comm a 2, mul_comm b 2]; exact h2'
        have hmod2 : a ≡ b [MOD t] :=
          Nat.ModEq.cancel_right_of_coprime hg2 h3
        unfold Nat.ModEq at hmod2
        rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod2
        exact hmod2
    rw [bpat0_card] at hRle
    have hdiv : ((t + 4) / 5) * 5 ≤ t + 4 := Nat.div_mul_le_self _ _
    omega
  · -- vn 奇：Bset5 置换不变 + 闭式
    have hReq : ((Finset.range t).filter
          (fun s => badCond5 (2 * t) (((2 * s + 1) * vn) % (2 * t)))).card
        = (Bset5 t vn).card := by
      apply Finset.card_bij (fun s _ => 2 * s + 1)
      · intro s hs
        obtain ⟨hst, hbad⟩ := Finset.mem_filter.mp hs
        have hst : s < t := Finset.mem_range.mp hst
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr ?_, ⟨s, rfl⟩, hbad⟩
        omega
      · intro a _ b _ hab
        omega
      · intro σ hσ
        simp only [Bset5, Finset.mem_filter, Finset.mem_range] at hσ
        obtain ⟨hσlt, hσodd, hσbad⟩ := hσ
        have hσeq : 2 * (σ / 2) + 1 = σ := by
          have h2 : σ % 2 = 1 := Nat.odd_iff.mp hσodd
          omega
        refine ⟨σ / 2, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by rwa [hσeq]⟩
    have hcop2t : Nat.Coprime vn (2 * t) := by
      apply Nat.Coprime.mul_right
      · rw [Nat.coprime_comm, (Nat.prime_two).coprime_iff_not_dvd]
        rintro ⟨k, hk⟩
        obtain ⟨m, hm⟩ := hodd
        omega
      · exact hcop.coprime_dvd_right ⟨3, by rw [ht, mul_comm]⟩
    rw [hReq, bset5_card_eq_of_coprime hcop2t, bset5_one_card]
    have h1 : 2 * (((2 * t + 4) / 5) / 2) ≤ (2 * t + 4) / 5 := by
      have h := Nat.div_mul_le_self ((2 * t + 4) / 5) 2
      omega
    have h2 : ((2 * t + 4) / 5) * 5 ≤ 2 * t + 4 := Nat.div_mul_le_self _ _
    omega

/-- **开放族放电（K4-1b′-L3∞ 关闭）**：深缺陷杀手 `v₀`
（`W' = 5`、`e5Of = −5`）+ 均匀同伴 `u`（型 `(3, vu)`，
`vu ∈ {1, 5}`）+ 非均匀同伴 `n`（型 `(Wn, vn)`，`5 ∣ Wn`，
`55 ≤ Wn`）⟹ 三杀手坏集不可能全覆盖。逐类平铺
（`deep_class_tiling`）+ 两支计数恒等式给出与 `Wn` 无关的
矛盾，见文件头。 -/
theorem family_discharge {W v₀ u n Wn : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (hdeep : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hu3 : W / u.gcd W = 3) (huv : u / u.gcd W = 1 ∨ u / u.gcd W = 5)
    (hWn : W / n.gcd W = Wn) (h5n : 5 ∣ Wn) (hWn55 : 55 ≤ Wn)
    (hfail : BadF5 W v₀ ∪ BadF5 W u ∪ BadF5 W n = Finset.range W) :
    False := by
  classical
  have hWnpos : 0 < Wn := by omega
  have hgnpos : 0 < n.gcd W := Nat.gcd_pos_of_pos_right n hW
  have hWu : W = u.gcd W * 3 := by
    have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right u W)
    rw [hu3] at h
    exact h.symm
  have hWnn : W = n.gcd W * Wn := by
    have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right n W)
    rw [hWn] at h
    exact h.symm
  have hcopn : Nat.Coprime (n / n.gcd W) Wn := by
    have h := Nat.coprime_div_gcd_div_gcd
      (Nat.gcd_pos_of_pos_right n hW)
    rwa [hWn] at h
  have hcntU : ∀ c : ℕ, c < 5 →
      5 * ((BadF5 W u).filter (fun m => m % 5 = c)).card
        = u.gcd W * 2 := by
    intro c hc
    have h1 := class_count_mul_five_of_not_dvd_five hW h5W
      (v := u) (c := c) (by rw [hu3]; norm_num) hc
    have h2 : (Bset5 3 (u / u.gcd W)).card = 2 := by
      rw [← bpat5_card_eq]
      rcases huv with h | h <;> rw [h] <;> decide
    rw [h1, badF5_card_eq W u hW, hu3, h2]
  have hcntN : ∀ c : ℕ,
      ((BadF5 W n).filter (fun m => m % 5 = c)).card
        = n.gcd W * pcnt Wn (n / n.gcd W) c := by
    intro c
    have h := class_count_eq_mul_pattern_of_dvd_five hW
      (v := n) (c := c) (by rw [hWn]; exact h5n)
    rwa [hWn] at h
  have htil : ∀ c : ℕ, c < 5 → c ≠ 2 →
      ((BadF5 W u).filter (fun m => m % 5 = c)).card
        + ((BadF5 W n).filter (fun m => m % 5 = c)).card
      = W / 5 + ((BadF5 W u ∩ BadF5 W n).filter
          (fun m => m % 5 = c)).card :=
    fun c hc hc2 => deep_class_tiling hW h5W hdeep he hfail c hc hc2
  by_cases h3n : 3 ∣ Wn
  · -- 支 B：3 ∣ Wn，q1 类层恒等式 + 总量上界
    have hu_eq : u = n.gcd W * ((Wn / 3) * (u / u.gcd W)) := by
      have h2 : u = u.gcd W * (u / u.gcd W) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left u W)).symm
      have hgu_eq : u.gcd W = n.gcd W * (Wn / 3) := by
        have e1 : Wn = 3 * (Wn / 3) := by
          have h := Nat.div_mul_cancel h3n
          omega
        have e2 : u.gcd W * 3 = (n.gcd W * (Wn / 3)) * 3 := by
          have hdiv : (Wn / 3) * 3 = Wn := Nat.div_mul_cancel h3n
          calc u.gcd W * 3 = W := hWu.symm
            _ = n.gcd W * Wn := hWnn
            _ = n.gcd W * ((Wn / 3) * 3) := by rw [hdiv]
            _ = (n.gcd W * (Wn / 3)) * 3 := by ring
        omega
      calc u = u.gcd W * (u / u.gcd W) := h2
        _ = n.gcd W * ((Wn / 3) * (u / u.gcd W)) := by
            nth_rewrite 1 [hgu_eq]; ring
    have hn_eq : n = n.gcd W * (n / n.gcd W) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left n W)).symm
    have hΩ : ∀ c : ℕ,
        ((BadF5 W u ∩ BadF5 W n).filter (fun m => m % 5 = c)).card
          = n.gcd W * q02c Wn (n / n.gcd W) c := by
      intro c
      have h := omega_lift (W := W) (J := Wn)
        (uJ := (Wn / 3) * (u / u.gcd W)) (nJ := n / n.gcd W)
        (u := u) (n := n) (c := c) (k := n.gcd W)
        hWnpos h5n hWnn hu_eq hn_eq
      rw [h, omegaWn_three_dvd hWnpos h3n hcopn huv]
    have hkey : ∀ c : ℕ, c < 5 → c ≠ 2 →
        5 * (n.gcd W * q1c Wn (n / n.gcd W) c) = u.gcd W := by
      intro c hc hc2
      have ht := htil c hc hc2
      rw [hcntN c, hΩ c] at ht
      have hU := hcntU c hc
      have hsplit := pcnt_eq_q1c_add_q02c Wn (n / n.gcd W) c
      have e1 : n.gcd W * pcnt Wn (n / n.gcd W) c
          = n.gcd W * q1c Wn (n / n.gcd W) c
            + n.gcd W * q02c Wn (n / n.gcd W) c := by
        rw [hsplit]; ring
      rw [e1] at ht
      omega
    have hsum4 : 5 * (n.gcd W * (q1c Wn (n / n.gcd W) 0
        + q1c Wn (n / n.gcd W) 1 + q1c Wn (n / n.gcd W) 3
        + q1c Wn (n / n.gcd W) 4)) = 4 * u.gcd W := by
      have h0 := hkey 0 (by norm_num) (by norm_num)
      have h1 := hkey 1 (by norm_num) (by norm_num)
      have h3 := hkey 3 (by norm_num) (by norm_num)
      have h4 := hkey 4 (by norm_num) (by norm_num)
      have e : n.gcd W * (q1c Wn (n / n.gcd W) 0
          + q1c Wn (n / n.gcd W) 1 + q1c Wn (n / n.gcd W) 3
          + q1c Wn (n / n.gcd W) 4)
          = n.gcd W * q1c Wn (n / n.gcd W) 0
            + n.gcd W * q1c Wn (n / n.gcd W) 1
            + n.gcd W * q1c Wn (n / n.gcd W) 3
            + n.gcd W * q1c Wn (n / n.gcd W) 4 := by ring
      omega
    have hQ := q1_total_bound hWnpos h3n hcopn
    have hsum5 := q1c_sum5 Wn (n / n.gcd W)
    have hexp : ∀ f : ℕ → ℕ, ∑ c ∈ Finset.range 5, f c
        = f 0 + f 1 + f 2 + f 3 + f 4 := by
      intro f
      rw [show ∑ c ∈ Finset.range 5, f c
          = ∑ c ∈ Finset.range 4, f c + f 4 from
            Finset.sum_range_succ f 4,
        show ∑ c ∈ Finset.range 4, f c
          = ∑ c ∈ Finset.range 3, f c + f 3 from
            Finset.sum_range_succ f 3,
        show ∑ c ∈ Finset.range 3, f c
          = ∑ c ∈ Finset.range 2, f c + f 2 from
            Finset.sum_range_succ f 2,
        show ∑ c ∈ Finset.range 2, f c
          = ∑ c ∈ Finset.range 1, f c + f 1 from
            Finset.sum_range_succ f 1,
        show ∑ c ∈ Finset.range 1, f c
          = ∑ c ∈ Finset.range 0, f c + f 0 from
            Finset.sum_range_succ f 0,
        Finset.sum_range_zero, zero_add]
    have hsum5' : q1c Wn (n / n.gcd W) 0 + q1c Wn (n / n.gcd W) 1
        + q1c Wn (n / n.gcd W) 3 + q1c Wn (n / n.gcd W) 4
        ≤ ((Bpat5 Wn (n / n.gcd W)).filter
            (fun r => r % 3 = 1)).card := by
      rw [← hsum5, hexp]
      omega
    have h3gu : 3 * u.gcd W = n.gcd W * Wn := by
      calc 3 * u.gcd W = u.gcd W * 3 := by ring
        _ = W := hWu.symm
        _ = n.gcd W * Wn := hWnn
    have h15 : 15 * (q1c Wn (n / n.gcd W) 0 + q1c Wn (n / n.gcd W) 1
        + q1c Wn (n / n.gcd W) 3 + q1c Wn (n / n.gcd W) 4)
        = 4 * Wn := by
      have e1 : n.gcd W * (15 * (q1c Wn (n / n.gcd W) 0
            + q1c Wn (n / n.gcd W) 1 + q1c Wn (n / n.gcd W) 3
            + q1c Wn (n / n.gcd W) 4)) = n.gcd W * (4 * Wn) := by
        calc n.gcd W * (15 * (q1c Wn (n / n.gcd W) 0
              + q1c Wn (n / n.gcd W) 1 + q1c Wn (n / n.gcd W) 3
              + q1c Wn (n / n.gcd W) 4))
            = 3 * (5 * (n.gcd W * (q1c Wn (n / n.gcd W) 0
                + q1c Wn (n / n.gcd W) 1 + q1c Wn (n / n.gcd W) 3
                + q1c Wn (n / n.gcd W) 4))) := by ring
          _ = 3 * (4 * u.gcd W) := by rw [hsum4]
          _ = 4 * (3 * u.gcd W) := by ring
          _ = 4 * (n.gcd W * Wn) := by rw [h3gu]
          _ = n.gcd W * (4 * Wn) := by ring
      exact Nat.mul_left_cancel hgnpos e1
    omega
  · -- 支 A：3 ∤ Wn，J = 3·Wn 层计数 + 带界
    have h3W : 3 ∣ W := ⟨u.gcd W, by omega⟩
    have h3gn : 3 ∣ n.gcd W := by
      have hcop3 : Nat.Coprime 3 Wn :=
        (Nat.prime_three.coprime_iff_not_dvd).mpr h3n
      have h3dvd : 3 ∣ n.gcd W * Wn := hWnn ▸ h3W
      exact hcop3.dvd_of_dvd_mul_right h3dvd
    obtain ⟨k, hk⟩ := h3gn
    have hkpos : 0 < k := by omega
    have hWk : W = k * (3 * Wn) := by rw [hWnn, hk]; ring
    have hgu_eq : u.gcd W = k * Wn := by
      have h1 : u.gcd W * 3 = k * Wn * 3 := by
        rw [← hWu, hWk]; ring
      omega
    have hu_eq : u = k * (Wn * (u / u.gcd W)) := by
      have h2 : u = u.gcd W * (u / u.gcd W) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left u W)).symm
      calc u = u.gcd W * (u / u.gcd W) := h2
        _ = k * (Wn * (u / u.gcd W)) := by
            nth_rewrite 1 [hgu_eq]; ring
    have hn_eq : n = k * (3 * (n / n.gcd W)) := by
      have h2 : n = n.gcd W * (n / n.gcd W) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left n W)).symm
      calc n = n.gcd W * (n / n.gcd W) := h2
        _ = k * (3 * (n / n.gcd W)) := by
            nth_rewrite 1 [hk]; ring
    have hΩ : ∀ c : ℕ,
        ((BadF5 W u ∩ BadF5 W n).filter (fun m => m % 5 = c)).card
          = k * (2 * pcnt Wn (n / n.gcd W) c) := by
      intro c
      have h := omega_lift (W := W) (J := 3 * Wn)
        (uJ := Wn * (u / u.gcd W)) (nJ := 3 * (n / n.gcd W))
        (u := u) (n := n) (c := c) (k := k)
        (by omega) (dvd_mul_of_dvd_right h5n 3) hWk hu_eq hn_eq
      rw [h, omegaJ_three hWnpos h5n h3n hcopn huv]
    have ht0 := htil 0 (by norm_num) (by norm_num)
    rw [hcntN 0, hΩ 0] at ht0
    have hU0 := hcntU 0 (by norm_num)
    have e1 : n.gcd W * pcnt Wn (n / n.gcd W) 0
        = 3 * (k * pcnt Wn (n / n.gcd W) 0) := by
      rw [hk]; ring
    have e2 : k * (2 * pcnt Wn (n / n.gcd W) 0)
        = 2 * (k * pcnt Wn (n / n.gcd W) 0) := by ring
    rw [e1, e2] at ht0
    have hkey : 5 * (k * pcnt Wn (n / n.gcd W) 0) = u.gcd W := by
      omega
    have h5p : 5 * pcnt Wn (n / n.gcd W) 0 = Wn := by
      have h2 : k * (5 * pcnt Wn (n / n.gcd W) 0) = k * Wn := by
        rw [← hgu_eq, ← hkey]; ring
      exact Nat.mul_left_cancel hkpos h2
    have hband := pcnt_density_bound h5n hWnpos hcopn
      (c := 0) (by norm_num)
    omega

end LonelyRunner
