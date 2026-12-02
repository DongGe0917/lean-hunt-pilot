/-
# Lonely Runner k=4：K4-2b-R 的对角子族与 β 条件（里程碑 38）

对应 `进展-38.md`。对残差 `K4_2b_R`（见 `K4G5Fib`）做两件关闭：

1. **对角子族** `exists_good_of_diag_range`：数据面下，若每名杀手的
   既约剩余 `v % (5W)` 或其反射 `5W − v % (5W)` 小于 `W/4`，则 G5
   好点存在。机制（新）：16 个对角点 `u(s,c) = s + (sc mod 5)·W`
   （`s, c ∈ {1,2,3,4}`）；杀手 `ρ`（代表元）在对角点上坏
   ⟺ `(scρ) % 5 = 4`（`sρ < W` 使纤维公式可用），而 `(scρ) % 5`
   只依赖 `j₀ = sc mod 5`：每名杀手恰禁 4 个对角点（`j₀` 取唯一使
   `(j₀ρ) % 5 = 4` 的那一列），三杀手共禁 `≤ 12 < 16`。
2. **β 条件** `exists_good_of_beta_condition`：公共坏点机制
   （`exists_good_of_common_bad_point`）的算术显式形——某 active
   纤维 `s₀` 与 `j*` 使三杀手的 `βᵢ(s₀, j*) ∈ {0, 4}`，则好点存在。

残差收窄为 `K4_2b_R2`（逐字 def）：数据面 ∧ 无任何 `(s₀, j*)`
满足 β 条件 ∧ 不在对角范围 ⟹ 好点存在；`K4_2b_R_of_R2` 证明
`K4_2b_R2 ⟹ K4_2b_R`。探针（M38）定位：A 班总体上 β 条件覆盖
708/1,049、对角范围仅 1/1,049；剩余 341 例全部由三角形纤维
（三对两两交、无公共点、超额恰 3）见证好点——其存在性不在
本期关闭之列。
-/

import LonelyRunner.K4G5Fib

namespace LonelyRunner

open Finset

/-- 坏集对杀手平移 `5W` 不变。 -/
theorem badAll5_add_mul (W v t : ℕ) :
    badAll5 W (v + 5 * W * t) = badAll5 W v := by
  ext u
  simp only [mem_badAll5]
  have e : u * (v + 5 * W * t) = u * v + (u * t) * (5 * W) := by ring
  rw [e, Nat.add_mul_mod_self_right]

/-- 坏集只依赖杀手模 `5W` 的剩余。 -/
theorem badAll5_mod_five_mul (W v : ℕ) :
    badAll5 W (v % (5 * W)) = badAll5 W v := by
  have e := badAll5_add_mul W (v % (5 * W)) (v / (5 * W))
  rw [Nat.mod_add_div] at e
  exact e.symm

/-- 坏集对杀手反射 `v ↦ 5W − v` 不变（`min` 的对径对称性）。 -/
theorem badAll5_neg_five_mul (W v : ℕ) (hv : v ≤ 5 * W) :
    badAll5 W (5 * W - v) = badAll5 W v := by
  by_cases hW0 : W = 0
  · subst hW0
    simp [badAll5]
  have hW : 0 < W := Nat.pos_of_ne_zero hW0
  ext u
  simp only [mem_badAll5]
  set x := (u * v) % (5 * W) with hxdef
  have hxlt : x < 5 * W := Nat.mod_lt _ (by omega)
  obtain ⟨t, ht⟩ : ∃ t, u * v = (5 * W) * t + x :=
    ⟨u * v / (5 * W), by
      rw [hxdef]
      exact (Nat.div_add_mod (u * v) (5 * W)).symm⟩
  have huv : u * v ≤ (5 * W) * u := by
    calc u * v ≤ u * (5 * W) := Nat.mul_le_mul_left u hv
      _ = (5 * W) * u := Nat.mul_comm _ _
  have hD : u * (5 * W - v) = u * (5 * W) - u * v := by rw [mul_tsub]
  by_cases hx0 : x = 0
  · have ht_le : t ≤ u := by
      rw [hx0] at ht
      have h1 : (5 * W) * t ≤ (5 * W) * u := by omega
      exact le_of_mul_le_mul_left h1 (by omega)
    have hmod : (u * (5 * W - v)) % (5 * W) = 0 := by
      rw [hD]
      have e : u * (5 * W) - u * v = (5 * W) * (u - t) := by
        rw [hx0] at ht
        have e2 : (5 * W) * (u - t) = (5 * W) * u - (5 * W) * t := by
          rw [mul_tsub]
        rw [e2, Nat.mul_comm u (5 * W)]
        omega
      rw [e, Nat.mul_mod_right]
    rw [hmod, hx0]
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    have ht_lt : t < u := by
      have h1 : (5 * W) * t < (5 * W) * u := by omega
      exact lt_of_mul_lt_mul_left h1 (by norm_num)
    have hmod : (u * (5 * W - v)) % (5 * W) = 5 * W - x := by
      rw [hD]
      have e : u * (5 * W) - u * v
          = (5 * W - x) + (5 * W) * (u - t - 1) := by
        have e2a : (5 * W) * (u - t) = (5 * W) * u - (5 * W) * t := by
          rw [mul_tsub]
        have e2b : (5 * W) * (u - t - 1) = (5 * W) * (u - t) - 5 * W := by
          rw [show u - t - 1 = (u - t) - 1 by omega, mul_tsub, Nat.mul_one]
        have h3 : (5 * W) * (t + 1) ≤ (5 * W) * u :=
          Nat.mul_le_mul (le_refl _) ht_lt
        have h4 : (5 * W) * (t + 1) = (5 * W) * t + 5 * W := by
          rw [Nat.mul_add, Nat.mul_one]
        rw [e2b, e2a, Nat.mul_comm u (5 * W)]
        omega
      rw [e, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : 5 * W - x < 5 * W)]
    rw [hmod]
    have hsub : 5 * W - (5 * W - x) = x := by omega
    rw [hsub, Nat.min_comm]

/-- `gcd` 只依赖杀手模 `5W` 的剩余（`W ∣ 5W`）。 -/
theorem gcd_mod_five_mul (W v : ℕ) :
    Nat.gcd (v % (5 * W)) W = Nat.gcd v W := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd (v % (5 * W)) W
          ∣ v % (5 * W) + (5 * W) * (v / (5 * W)) :=
        Nat.dvd_add (Nat.gcd_dvd_left _ _)
          (dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left W 5))
            (dvd_mul_right _ _))
      rwa [Nat.mod_add_div] at h1
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · exact (Nat.dvd_mod_iff
        (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left W 5))).mpr
        (Nat.gcd_dvd_left _ _)
    · exact Nat.gcd_dvd_right _ _

/-- `gcd` 对杀手反射 `r ↦ 5W − r` 不变（`W ∣ 5W`）。 -/
theorem gcd_neg_five_mul (W r : ℕ) (hr : r ≤ 5 * W) :
    Nat.gcd (5 * W - r) W = Nat.gcd r W := by
  have h5W : ∀ d : ℕ, d ∣ W → d ∣ 5 * W :=
    fun d hd => dvd_trans hd (dvd_mul_left W 5)
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : Nat.gcd (5 * W - r) W ∣ 5 * W :=
        h5W _ (Nat.gcd_dvd_right _ _)
      have h2 : Nat.gcd (5 * W - r) W ∣ 5 * W - r :=
        Nat.gcd_dvd_left _ _
      have h3 := Nat.dvd_sub h1 h2
      rwa [Nat.sub_sub_self hr] at h3
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · exact Nat.dvd_sub (h5W _ (Nat.gcd_dvd_right _ _))
        (Nat.gcd_dvd_left _ _)
    · exact Nat.gcd_dvd_right _ _

/-- **代表元选取**：对角范围内每名杀手有代表元 `ρ`（既约剩余或其
反射）使坏集不变、`gcd(ρ, W) = 1`、`0 < ρ`、`4ρ < W`。 -/
theorem exists_rep {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hg : Nat.gcd v W = 1)
    (hr : 4 * (v % (5 * W)) < W ∨ 4 * (5 * W - v % (5 * W)) < W) :
    ∃ ρ : ℕ, badAll5 W ρ = badAll5 W v ∧ Nat.gcd ρ W = 1 ∧ 0 < ρ
      ∧ 4 * ρ < W := by
  have hrlt : v % (5 * W) < 5 * W := Nat.mod_lt _ (by omega)
  have hgcd : Nat.gcd (v % (5 * W)) W = 1 := by
    rw [gcd_mod_five_mul]; exact hg
  have hr0 : v % (5 * W) ≠ 0 := by
    intro h0
    have hWdvd : W ∣ v := by
      have h1 : (5 * W) ∣ v := Nat.dvd_of_mod_eq_zero h0
      exact dvd_trans (dvd_mul_left W 5) h1
    have h2 : Nat.gcd v W = W := by
      apply Nat.dvd_antisymm
      · exact Nat.gcd_dvd_right _ _
      · exact Nat.dvd_gcd hWdvd (dvd_refl W)
    rw [hg] at h2
    have h3 : 5 ≤ W := Nat.le_of_dvd hW h5
    omega
  rcases hr with h | h
  · exact ⟨v % (5 * W), badAll5_mod_five_mul W v, hgcd,
      Nat.pos_of_ne_zero hr0, h⟩
  · refine ⟨5 * W - v % (5 * W), ?_, ?_, by omega, h⟩
    · rw [badAll5_neg_five_mul W (v % (5 * W)) (le_of_lt hrlt),
        badAll5_mod_five_mul]
    · rw [gcd_neg_five_mul W (v % (5 * W)) (le_of_lt hrlt)]; exact hgcd

/-- 对角点：纤维 `s`、列 `j = (s * c) % 5` 处的网格点。 -/
def diagPt (W s c : ℕ) : ℕ := s + (s * c % 5) * W

theorem diagPt_mod (W s c : ℕ) (hs : s < W) :
    (diagPt W s c) % W = s := by
  unfold diagPt
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

theorem diagPt_div (W s c : ℕ) (hW : 0 < W) (hs : s < W) :
    (diagPt W s c) / W = s * c % 5 := by
  unfold diagPt
  rw [show (s * c % 5) * W = W * (s * c % 5) from Nat.mul_comm _ _,
    Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hs, Nat.zero_add]

/-- 16 个对角点组成的集合。 -/
def diagSet (W : ℕ) : Finset ℕ :=
  (Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).image (fun p => diagPt W p.1 p.2)

theorem diagSet_card (W : ℕ) (hW : 4 < W) : (diagSet W).card = 16 := by
  rw [diagSet, Finset.card_image_of_injOn]
  · simp [Finset.card_product, Nat.card_Icc]
  · intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rw [Finset.mem_coe, Finset.mem_product] at hq
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨hq1, hq2⟩ := hq
    rw [Finset.mem_Icc] at hp1 hp2 hq1 hq2
    obtain ⟨hp1a, hp1b⟩ := hp1
    obtain ⟨hq1a, hq1b⟩ := hq1
    have heq' : diagPt W p.1 p.2 = diagPt W q.1 q.2 := heq
    have hmod : p.1 = q.1 := by
      have e1 : (diagPt W p.1 p.2) % W = p.1 :=
        diagPt_mod W p.1 p.2 (by omega)
      have e2 : (diagPt W q.1 q.2) % W = q.1 :=
        diagPt_mod W q.1 q.2 (by omega)
      rw [heq'] at e1
      rw [e2] at e1
      exact e1.symm
    have hdiv : p.1 * p.2 % 5 = q.1 * q.2 % 5 := by
      have e1 : (diagPt W p.1 p.2) / W = p.1 * p.2 % 5 :=
        diagPt_div W p.1 p.2 (by omega) (by omega)
      have e2 : (diagPt W q.1 q.2) / W = q.1 * q.2 % 5 :=
        diagPt_div W q.1 q.2 (by omega) (by omega)
      rw [heq'] at e1
      rw [e2] at e1
      exact e1.symm
    rw [← hmod] at hdiv
    have hp2eq : p.2 = q.2 := by
      interval_cases p.1 <;> omega
    exact Prod.ext hmod hp2eq

/-- **对角点坏性判据**：代表元 `ρ`（`4ρ < W`）在对角点 `u(s, c)` 上坏
⟺ `(s * c * ρ) % 5 = 4`。机制：`sρ < W` 使纤维值公式给出
`(uρ) % (5W) = sρ + W·((scρ) % 5)`，坏性经 `min_fiber_bad_iff` 化为
`β = 0 ∨ β = 4`，而 `β ≠ 0`（`5 ∤ s c ρ`）。 -/
theorem diagPt_mem_badAll5_iff {W ρ s c : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hρW : Nat.gcd ρ W = 1) (hρ0 : 0 < ρ) (hρ : 4 * ρ < W)
    (hs : s ∈ Finset.Icc 1 4) (hc : c ∈ Finset.Icc 1 4) :
    diagPt W s c ∈ badAll5 W ρ ↔ (s * c * ρ) % 5 = 4 := by
  rw [Finset.mem_Icc] at hs hc
  obtain ⟨hs1, hs4⟩ := hs
  obtain ⟨hc1, hc4⟩ := hc
  have hsW : s < W := by omega
  have hσ : s * ρ < W :=
    calc s * ρ ≤ 4 * ρ := Nat.mul_le_mul (by omega) (Nat.le_refl ρ)
      _ < W := hρ
  have h5ρ : ¬ 5 ∣ ρ := by
    intro hd
    have hcop : Nat.Coprime ρ 5 := coprime_five_of_gcd_eq_one h5 hρW
    have h1 : Nat.gcd ρ 5 = 1 := hcop
    have h2 : (5 : ℕ) ∣ Nat.gcd ρ 5 := Nat.dvd_gcd hd (dvd_refl 5)
    rw [h1] at h2
    norm_num at h2
  have hβ0 : (s * c * ρ) % 5 ≠ 0 := by
    intro hzero
    have hdvd : 5 ∣ s * c * ρ := Nat.dvd_of_mod_eq_zero hzero
    have hprime : Nat.Prime 5 := by decide
    rcases (hprime.dvd_mul.mp hdvd) with h | h
    · rcases (hprime.dvd_mul.mp h) with h1 | h1
      · have hle := Nat.le_of_dvd (by omega : 0 < s) h1; omega
      · have hle := Nat.le_of_dvd (by omega : 0 < c) h1; omega
    · exact h5ρ h
  have hval : (diagPt W s c * ρ) % (5 * W)
      = s * ρ + W * ((s * c * ρ) % 5) := by
    have hmodeq : ((s * c % 5) * ρ) % 5 = (s * c * ρ) % 5 :=
      (Nat.mod_modEq (s * c) 5).mul_right ρ
    have e1 : diagPt W s c * ρ = s * ρ + ((s * c % 5) * ρ) * W := by
      unfold diagPt; ring
    have e2 : ((s * c % 5) * ρ) * W
        = W * ((s * c * ρ) % 5) + (5 * W) * (((s * c % 5) * ρ) / 5) := by
      have h := Nat.div_add_mod ((s * c % 5) * ρ) 5
      rw [← hmodeq]
      conv_lhs => rw [← h]
      ring
    rw [e1, e2, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have hβle : (s * c * ρ) % 5 ≤ 4 := by
      have hlt := Nat.mod_lt (s * c * ρ) (show 0 < 5 by norm_num)
      omega
    calc s * ρ + W * ((s * c * ρ) % 5) ≤ (W - 1) + W * 4 :=
          Nat.add_le_add (by omega)
            (Nat.mul_le_mul (Nat.le_refl W) hβle)
      _ < 5 * W := by omega
  rw [mem_badAll5]
  constructor
  · intro h
    rw [hval] at h
    rcases (min_fiber_bad_iff hW hσ
      (Nat.mod_lt _ (show 0 < 5 by norm_num))).mp h.2 with h0 | ⟨h4, -⟩
    · exact absurd h0 hβ0
    · exact h4
  · intro h4
    refine ⟨?_, ?_⟩
    · have hle : (s * c % 5) * W ≤ 4 * W :=
        Nat.mul_le_mul
          (by have hlt := Nat.mod_lt (s * c) (show 0 < 5 by norm_num)
              omega)
          (Nat.le_refl W)
      unfold diagPt
      omega
    · rw [hval]
      exact (min_fiber_bad_iff hW hσ
        (Nat.mod_lt _ (show 0 < 5 by norm_num))).mpr
          (Or.inr ⟨h4, Nat.mul_pos (by omega) hρ0⟩)

/-- **对角点上单杀手恰禁 4 点**：坏对角点全落在唯一一列
`j₀`（`(j₀ * ρ) % 5 = 4` 的唯一 `j₀ < 5`）内，该列在对角集内恰 4 点。 -/
theorem diag_bad_card_le {W ρ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hρW : Nat.gcd ρ W = 1) (hρ0 : 0 < ρ) (hρ : 4 * ρ < W) :
    ((diagSet W).filter (fun u => u ∈ badAll5 W ρ)).card ≤ 4 := by
  classical
  have hcard1 : ((Finset.range 5).filter (fun j => (j * ρ) % 5 = 4)).card
      = 1 := by
    have h := card_filter_comp_mul_mod 5 ρ (by norm_num)
      (coprime_five_of_gcd_eq_one h5 hρW) (fun r => r = 4)
    have hset : (Finset.range 5).filter (fun r => r = 4) = {4} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨-, rfl⟩; rfl
      · intro hx; rw [hx]; exact ⟨by norm_num, rfl⟩
    rw [hset, Finset.card_singleton] at h
    exact h
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
  have hj₀mem : j₀ ∈ (Finset.range 5).filter (fun j => (j * ρ) % 5 = 4) := by
    rw [hj₀]; exact Finset.mem_singleton_self j₀
  rw [Finset.mem_filter, Finset.mem_range] at hj₀mem
  obtain ⟨hj₀5, hj₀eq⟩ := hj₀mem
  have hsub : (diagSet W).filter (fun u => u ∈ badAll5 W ρ)
      ⊆ (Finset.Icc 1 4).image (fun s => s + j₀ * W) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨huD, huB⟩ := hu
    rw [diagSet, Finset.mem_image] at huD
    obtain ⟨⟨s, c⟩, hsc, hscu⟩ := huD
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hsc
    obtain ⟨⟨hs1, hs4⟩, ⟨hc1, hc4⟩⟩ := hsc
    have hscu' : diagPt W s c = u := hscu
    have hbad : (s * c * ρ) % 5 = 4 := by
      have hmem : diagPt W s c ∈ badAll5 W ρ := hscu'.symm ▸ huB
      exact (diagPt_mem_badAll5_iff hW h5 hρW hρ0 hρ
        (Finset.mem_Icc.mpr ⟨hs1, hs4⟩)
        (Finset.mem_Icc.mpr ⟨hc1, hc4⟩)).mp hmem
    have hjj : s * c % 5 = j₀ := by
      have hmem2 : s * c % 5
          ∈ (Finset.range 5).filter (fun j => (j * ρ) % 5 = 4) := by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
        have hmodeq : ((s * c % 5) * ρ) % 5 = (s * c * ρ) % 5 :=
          (Nat.mod_modEq (s * c) 5).mul_right ρ
        rw [hmodeq]; exact hbad
      rw [hj₀] at hmem2
      exact Finset.mem_singleton.mp hmem2
    rw [Finset.mem_image]
    refine ⟨s, Finset.mem_Icc.mpr ⟨hs1, hs4⟩, ?_⟩
    show s + j₀ * W = u
    rw [← hscu']
    unfold diagPt
    rw [hjj]
  calc ((diagSet W).filter (fun u => u ∈ badAll5 W ρ)).card
      ≤ ((Finset.Icc 1 4).image (fun s => s + j₀ * W)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 4).card := Finset.card_image_le
    _ = 4 := by simp [Nat.card_Icc]

/-- **对角子族关闭**：数据面下每名杀手都在对角范围
（既约剩余或其反射 `< W/4`）时，G5 好点存在——16 个对角点中
三杀手共禁 `≤ 12` 点，必有幸存者。 -/
theorem exists_good_of_diag_range (W v₀ v₁ v₂ : ℕ) (hW : 0 < W)
    (h5 : 5 ∣ W) (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1)
    (hrange : ∀ v ∈ ({v₀, v₁, v₂} : Finset ℕ),
      4 * (v % (5 * W)) < W ∨ 4 * (5 * W - v % (5 * W)) < W) :
    ∃ u : ℕ, u < 5 * W ∧ ¬ 5 ∣ u ∧ u ∉ badG5 W v₀ ∧ u ∉ badG5 W v₁
      ∧ u ∉ badG5 W v₂ := by
  classical
  obtain ⟨ρ₀, hρ₀eq, hρ₀g, hρ₀0, hρ₀4⟩ :=
    exists_rep hW h5 hg0 (hrange v₀ (by simp))
  obtain ⟨ρ₁, hρ₁eq, hρ₁g, hρ₁0, hρ₁4⟩ :=
    exists_rep hW h5 hg1 (hrange v₁ (by simp))
  obtain ⟨ρ₂, hρ₂eq, hρ₂g, hρ₂0, hρ₂4⟩ :=
    exists_rep hW h5 hg2 (hrange v₂ (by simp))
  have h4W : 4 < W := by omega
  have hcardD : (diagSet W).card = 16 := diagSet_card W h4W
  have hbad : ((diagSet W).filter
      (fun u => u ∈ badAll5 W ρ₀ ∨ u ∈ badAll5 W ρ₁
        ∨ u ∈ badAll5 W ρ₂)).card ≤ 12 := by
    have hsub : (diagSet W).filter
        (fun u => u ∈ badAll5 W ρ₀ ∨ u ∈ badAll5 W ρ₁
          ∨ u ∈ badAll5 W ρ₂)
        ⊆ (diagSet W).filter (fun u => u ∈ badAll5 W ρ₀)
          ∪ (diagSet W).filter (fun u => u ∈ badAll5 W ρ₁)
          ∪ (diagSet W).filter (fun u => u ∈ badAll5 W ρ₂) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rcases hu.2 with h | h | h
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu.1, h⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu.1, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu.1, h⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((diagSet W).filter (fun u => u ∈ badAll5 W ρ₀)
        ∪ (diagSet W).filter (fun u => u ∈ badAll5 W ρ₁))
      ((diagSet W).filter (fun u => u ∈ badAll5 W ρ₂))
    have h3 := Finset.card_union_le
      ((diagSet W).filter (fun u => u ∈ badAll5 W ρ₀))
      ((diagSet W).filter (fun u => u ∈ badAll5 W ρ₁))
    have h4 := diag_bad_card_le hW h5 hρ₀g hρ₀0 hρ₀4
    have h5' := diag_bad_card_le hW h5 hρ₁g hρ₁0 hρ₁4
    have h6 := diag_bad_card_le hW h5 hρ₂g hρ₂0 hρ₂4
    omega
  obtain ⟨u, huD, huP⟩ : ∃ u ∈ diagSet W,
      u ∉ (diagSet W).filter
        (fun u => u ∈ badAll5 W ρ₀ ∨ u ∈ badAll5 W ρ₁
          ∨ u ∈ badAll5 W ρ₂) := by
    by_contra hcon
    push_neg at hcon
    have hsub2 : diagSet W ⊆ (diagSet W).filter
        (fun u => u ∈ badAll5 W ρ₀ ∨ u ∈ badAll5 W ρ₁
          ∨ u ∈ badAll5 W ρ₂) := fun u hu => hcon u hu
    have hle := Finset.card_le_card hsub2
    omega
  have hnot : ¬ (u ∈ badAll5 W ρ₀ ∨ u ∈ badAll5 W ρ₁
      ∨ u ∈ badAll5 W ρ₂) := by
    intro h
    exact huP (Finset.mem_filter.mpr ⟨huD, h⟩)
  push_neg at hnot
  obtain ⟨hnot0, hnot1, hnot2⟩ := hnot
  rw [diagSet, Finset.mem_image] at huD
  obtain ⟨⟨s, c⟩, hsc, hscu⟩ := huD
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hsc
  obtain ⟨⟨hs1, hs4⟩, ⟨hc1, hc4⟩⟩ := hsc
  have hscu' : diagPt W s c = u := hscu
  have hu5W : u < 5 * W := by
    rw [← hscu']
    have hle : (s * c % 5) * W ≤ 4 * W :=
      Nat.mul_le_mul
        (by have hlt := Nat.mod_lt (s * c) (show 0 < 5 by norm_num)
            omega)
        (Nat.le_refl W)
    unfold diagPt
    omega
  have hu5 : ¬ 5 ∣ u := by
    rw [← hscu']
    intro hd
    obtain ⟨m, hm⟩ := hd
    have hmod0 : (diagPt W s c) % 5 = 0 := by
      rw [hm, Nat.mul_mod_right]
    have hmods : (diagPt W s c) % 5 = s := by
      obtain ⟨m', hm'⟩ : 5 ∣ (s * c % 5) * W := dvd_mul_of_dvd_right h5 _
      unfold diagPt
      rw [hm', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmods] at hmod0
    omega
  refine ⟨u, hu5W, hu5, ?_, ?_, ?_⟩
  · intro h
    apply hnot0
    have hA : u ∈ badAll5 W v₀ :=
      mem_badAll5.mpr ⟨(mem_badG5.mp h).1, (mem_badG5.mp h).2.2⟩
    rwa [← hρ₀eq] at hA
  · intro h
    apply hnot1
    have hA : u ∈ badAll5 W v₁ :=
      mem_badAll5.mpr ⟨(mem_badG5.mp h).1, (mem_badG5.mp h).2.2⟩
    rwa [← hρ₁eq] at hA
  · intro h
    apply hnot2
    have hA : u ∈ badAll5 W v₂ :=
      mem_badAll5.mpr ⟨(mem_badG5.mp h).1, (mem_badG5.mp h).2.2⟩
    rwa [← hρ₂eq] at hA

/-- **β 条件（公共坏点的算术显式形）**：数据面下，若某 active 纤维
`s₀` 与 `j* < 5` 使三名杀手的
`βᵢ = ((s₀ * vᵢ) / W + j* * vᵢ) % 5 ∈ {0, 4}`，则该纤维的点
`s₀ + j* * W` 是三杀手的公共坏点，`exists_good_of_common_bad_point`
给出 G5 好点。 -/
theorem exists_good_of_beta_condition (W v₀ v₁ v₂ s₀ jstar : ℕ)
    (hW : 0 < W) (h5 : 5 ∣ W) (hg0 : Nat.gcd v₀ W = 1)
    (hg1 : Nat.gcd v₁ W = 1) (hg2 : Nat.gcd v₂ W = 1)
    (hs₀ : s₀ < W) (hs₀5 : ¬ 5 ∣ s₀) (hs₀0 : s₀ ≠ 0) (hj : jstar < 5)
    (hβ0 : ((s₀ * v₀) / W + jstar * v₀) % 5 = 0
      ∨ ((s₀ * v₀) / W + jstar * v₀) % 5 = 4)
    (hβ1 : ((s₀ * v₁) / W + jstar * v₁) % 5 = 0
      ∨ ((s₀ * v₁) / W + jstar * v₁) % 5 = 4)
    (hβ2 : ((s₀ * v₂) / W + jstar * v₂) % 5 = 0
      ∨ ((s₀ * v₂) / W + jstar * v₂) % 5 = 4) :
    ∃ u : ℕ, u < 5 * W ∧ ¬ 5 ∣ u ∧ u ∉ badG5 W v₀ ∧ u ∉ badG5 W v₁
      ∧ u ∉ badG5 W v₂ := by
  have hbad : ∀ v : ℕ, Nat.gcd v W = 1 →
      (((s₀ * v) / W + jstar * v) % 5 = 0
        ∨ ((s₀ * v) / W + jstar * v) % 5 = 4) →
      s₀ + jstar * W ∈ badAll5 W v := by
    intro v hv hβ
    have hmem : jstar ∈ fiberBad W v s₀ := by
      rw [mem_fiberBad hW hs₀]
      refine ⟨hj, ?_⟩
      rcases hβ with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, Nat.pos_of_ne_zero
          (sigma_ne_zero_of_gcd hW hv hs₀ hs₀0)⟩
    exact (Finset.mem_filter.mp hmem).2
  exact exists_good_of_common_bad_point W v₀ v₁ v₂ hW h5 hg0 hg1 hg2
    s₀ jstar hs₀ hs₀5 hj (hbad v₀ hg0 hβ0) (hbad v₁ hg1 hβ1)
    (hbad v₂ hg2 hβ2)

/-- **残差 K4-2b-R2（逐字，M38 收窄后）**：数据面下，若无任何
`(s₀, j*)` 满足 β 条件、且三名杀手不全在对角范围内，则 G5 好点
存在。与 `K4_2b_R` 的关系由 `K4_2b_R_of_R2` 给出：两条已关闭的
子族（β 条件、对角范围）卸下后，剩余内容恰为本命题。 -/
def K4_2b_R2 : Prop :=
  ∀ W v₀ v₁ v₂ : ℕ, 0 < W → 5 ∣ W →
    Nat.gcd v₀ W = 1 → Nat.gcd v₁ W = 1 → Nat.gcd v₂ W = 1 →
    (¬ ∃ s₀ jstar : ℕ, s₀ < W ∧ ¬ 5 ∣ s₀ ∧ s₀ ≠ 0 ∧ jstar < 5 ∧
      (((s₀ * v₀) / W + jstar * v₀) % 5 = 0
        ∨ ((s₀ * v₀) / W + jstar * v₀) % 5 = 4) ∧
      (((s₀ * v₁) / W + jstar * v₁) % 5 = 0
        ∨ ((s₀ * v₁) / W + jstar * v₁) % 5 = 4) ∧
      (((s₀ * v₂) / W + jstar * v₂) % 5 = 0
        ∨ ((s₀ * v₂) / W + jstar * v₂) % 5 = 4)) →
    (¬ ∀ v ∈ ({v₀, v₁, v₂} : Finset ℕ),
      4 * (v % (5 * W)) < W ∨ 4 * (5 * W - v % (5 * W)) < W) →
    ∃ u : ℕ, u < 5 * W ∧ ¬ 5 ∣ u ∧ u ∉ badG5 W v₀ ∧ u ∉ badG5 W v₁
      ∧ u ∉ badG5 W v₂

/-- 收窄装配：`K4_2b_R2 ⟹ K4_2b_R`（β 条件与对角范围两条子族
先行卸下，其余情形恰为 `K4_2b_R2` 的假设面）。 -/
theorem K4_2b_R_of_R2 (hR2 : K4_2b_R2) : K4_2b_R := by
  intro W v₀ v₁ v₂ hW h5 hg0 hg1 hg2
  by_cases hβ : ∃ s₀ jstar : ℕ, s₀ < W ∧ ¬ 5 ∣ s₀ ∧ s₀ ≠ 0
      ∧ jstar < 5 ∧
      (((s₀ * v₀) / W + jstar * v₀) % 5 = 0
        ∨ ((s₀ * v₀) / W + jstar * v₀) % 5 = 4) ∧
      (((s₀ * v₁) / W + jstar * v₁) % 5 = 0
        ∨ ((s₀ * v₁) / W + jstar * v₁) % 5 = 4) ∧
      (((s₀ * v₂) / W + jstar * v₂) % 5 = 0
        ∨ ((s₀ * v₂) / W + jstar * v₂) % 5 = 4)
  · obtain ⟨s₀, jstar, hs₀, hs₀5, hs₀0, hj, hβ0, hβ1, hβ2⟩ := hβ
    exact exists_good_of_beta_condition W v₀ v₁ v₂ s₀ jstar hW h5 hg0
      hg1 hg2 hs₀ hs₀5 hs₀0 hj hβ0 hβ1 hβ2
  · by_cases hdiag : ∀ v ∈ ({v₀, v₁, v₂} : Finset ℕ),
        4 * (v % (5 * W)) < W ∨ 4 * (5 * W - v % (5 * W)) < W
    · exact exists_good_of_diag_range W v₀ v₁ v₂ hW h5 hg0 hg1 hg2 hdiag
    · exact hR2 W v₀ v₁ v₂ hW h5 hg0 hg1 hg2 hβ hdiag

/-- `K4_2b_R2` ⟹ A 班救援全面落地（经 `K4_2b_R_of_R2` 与 M37 的
`a_class_g5_rescue_of_K4_2b_R`）。 -/
theorem a_class_g5_rescue_of_K4_2b_R2 (hR2 : K4_2b_R2)
    (W v₀ v₁ v₂ : ℕ) (hW : 0 < W) (h5 : 5 ∣ W)
    (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 :=
  a_class_g5_rescue_of_K4_2b_R (K4_2b_R_of_R2 hR2) W v₀ v₁ v₂ hW h5
    hg0 hg1 hg2
