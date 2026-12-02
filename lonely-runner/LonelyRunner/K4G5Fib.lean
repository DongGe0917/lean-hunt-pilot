/-
# Lonely Runner k=4：K4-2b 纤维机器（里程碑 37，角度二实现 + 公共坏点机制）

对应 `进展-37.md`。把 5W 网格按 `u = s₀ + j·W`（`s₀ = u % W`、`j = u / W`）
纤维化：坏性只依赖 `(σ, β)`，其中 `σ = (s₀·v) % W`、
`β = ((s₀·v)/W + j·v) % 5`，且
`u ∈ badAll5 W v ⟺ β = 0 ∨ (β = 4 ∧ 0 < σ)`（`mem_fiberBad`）。
每条纤维内单个杀手的坏 `j` 恰 `1 + [σ > 0]` 个（`fiberBad_card_eq`）。

主要结果：
1. **计数界（差 1）** `union_badG5_le_four_mul`：A 班数据面
   （`5 ∣ W`、三杀手与 `W` 的 gcd 皆 1）下 `|∪ badG5| ≤ 4W`。
   机制：每个 active 纤维（`5 ∤ s₀`）超额 `E(s₀) ≥ 1`；active 纤维
   恰 `4W/5` 条、单集和 `24W/5`，故并集 `≤ 4W`——与 M36 的
   成对+三重计数墙是同一个常数 1。等价地，好点存在 ⟺ 界改进到
   `4W − 1`；残差逐字命题为 `K4_2b_R`。
2. **全网格对照** `union_badAll5_le`：同一机器在全指标集上给出
   `|∪ badAll5| ≤ 5W − 4`（`s₀ = 0` 纤维超额为 2）——计数在全网格
   有余量，但余量落在 `5 ∣ s₀` 的纤维上（其点全被锚杀死），
   这正是 G5 侧差 1 的位置。
3. **公共坏点机制** `exists_good_of_common_bad_point`：某 active
   纤维内三杀手的坏集有公共点 `j*` 时，该纤维必有 G5 好点
   （坏对过公共点 ⟹ 并集 `≤ 1 + 3 = 4 < 5`）。
4. **子人口全关闭** `a_class_g5_rescue_anchor_max`：三杀手皆 `< W`
   时纤维 1 以 `j* = 0` 为公共坏点，孤独时刻存在——条件只剩
   A 班数据面本身（+ 杀手小于锚的大小条件）。
5. **残差归约** `a_class_g5_rescue_of_K4_2b_R`：`K4_2b_R`
   （数据面下 G5 好点存在）⟹ A 班救援链完整放电。
-/

import LonelyRunner.K4G5Gen

namespace LonelyRunner

open Finset

/-- 纤维坏集（全指标版）：纤维 `s₀` 内使 `s₀ + j·W ∈ badAll5 W v`
的 `j < 5`。 -/
def fiberBad (W v s₀ : ℕ) : Finset ℕ :=
  (Finset.range 5).filter (fun j => s₀ + j * W ∈ badAll5 W v)

/-- 纤维坏集（G5 版）：纤维 `s₀` 内使 `s₀ + j·W ∈ badG5 W v` 的 `j < 5`。 -/
def fiberBadG (W v s₀ : ℕ) : Finset ℕ :=
  (Finset.range 5).filter (fun j => s₀ + j * W ∈ badG5 W v)

/-- 纤维值的坏性判据（纯算术）：`σ < W`、`β < 5` 时
`min (σ + Wβ) (5W − (σ + Wβ)) < W ⟺ β = 0 ∨ (β = 4 ∧ 0 < σ)`。 -/
theorem min_fiber_bad_iff {W σ β : ℕ} (hW : 0 < W) (hσ : σ < W) (hβ : β < 5) :
    min (σ + W * β) (5 * W - (σ + W * β)) < W ↔ β = 0 ∨ (β = 4 ∧ 0 < σ) := by
  interval_cases β <;> omega

/-- **纤维值公式**：`(s₀ + jW)·v` 在模 `5W` 下的值由纤维数据
`(σ, q) = ((s₀v) % W, (s₀v) / W)` 决定：
`((s₀ + jW)·v) % (5W) = σ + W·((q + j·v) % 5)`。 -/
theorem fiber_value (W v s₀ j : ℕ) (hW : 0 < W) :
    ((s₀ + j * W) * v) % (5 * W)
      = (s₀ * v) % W + W * (((s₀ * v) / W + j * v) % 5) := by
  have hdecomp : (s₀ * v) % W + W * ((s₀ * v) / W) = s₀ * v :=
    Nat.mod_add_div (s₀ * v) W
  have e1 : (s₀ + j * W) * v
      = (s₀ * v) % W + W * ((s₀ * v) / W + j * v) := by
    calc (s₀ + j * W) * v = s₀ * v + W * (j * v) := by ring
      _ = (s₀ * v) % W + W * ((s₀ * v) / W) + W * (j * v) := by rw [hdecomp]
      _ = (s₀ * v) % W + W * ((s₀ * v) / W + j * v) := by ring
  rw [e1]
  have e2 : W * ((s₀ * v) / W + j * v)
      = W * (((s₀ * v) / W + j * v) % 5)
        + (5 * W) * (((s₀ * v) / W + j * v) / 5) := by
    have h := Nat.div_add_mod ((s₀ * v) / W + j * v) 5
    calc W * ((s₀ * v) / W + j * v)
        = W * (5 * (((s₀ * v) / W + j * v) / 5)
            + ((s₀ * v) / W + j * v) % 5) := by rw [h]
      _ = W * (((s₀ * v) / W + j * v) % 5)
            + (5 * W) * (((s₀ * v) / W + j * v) / 5) := by ring
  rw [e2, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have hσ : (s₀ * v) % W < W := Nat.mod_lt _ hW
  have hm : ((s₀ * v) / W + j * v) % 5 ≤ 4 := by
    have h5 := Nat.mod_lt ((s₀ * v) / W + j * v) (show 0 < 5 by norm_num)
    omega
  have hle : W * (((s₀ * v) / W + j * v) % 5) ≤ 4 * W := by
    calc W * (((s₀ * v) / W + j * v) % 5) ≤ W * 4 :=
          Nat.mul_le_mul_left _ hm
      _ = 4 * W := by ring
  omega

/-- **纤维坏性刻画**：`j ∈ fiberBad W v s₀` ⟺ `j < 5` 且
`β = 0 ∨ (β = 4 ∧ 0 < σ)`，其中 `σ = (s₀v) % W`、`β = ((s₀v)/W + j·v) % 5`。 -/
theorem mem_fiberBad {W v s₀ j : ℕ} (hW : 0 < W) (hs₀ : s₀ < W) :
    j ∈ fiberBad W v s₀ ↔ j < 5 ∧
      (((s₀ * v) / W + j * v) % 5 = 0 ∨
        (((s₀ * v) / W + j * v) % 5 = 4 ∧ 0 < (s₀ * v) % W)) := by
  simp only [fiberBad, Finset.mem_filter, Finset.mem_range, mem_badAll5]
  constructor
  · rintro ⟨hj, -, hbad⟩
    refine ⟨hj, ?_⟩
    rw [fiber_value W v s₀ j hW] at hbad
    exact (min_fiber_bad_iff hW (Nat.mod_lt _ hW)
      (Nat.mod_lt _ (show 0 < 5 by norm_num))).mp hbad
  · rintro ⟨hj, hβ⟩
    have hu : s₀ + j * W < 5 * W := by
      have hle : j * W ≤ 4 * W := Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨hj, hu, ?_⟩
    rw [fiber_value W v s₀ j hW]
    exact (min_fiber_bad_iff hW (Nat.mod_lt _ hW)
      (Nat.mod_lt _ (show 0 < 5 by norm_num))).mpr hβ

/-- **通用纤维计数恒等式**：`A ⊆ [0, 5W)` 时 `A` 的基数等于其
`W` 条纤维的纤维计数之和（纤维经 `u ↦ (u % W, u / W)` 分解）。 -/
theorem card_eq_sum_fiber (W : ℕ) (hW : 0 < W) (A : Finset ℕ)
    (hA : ∀ u ∈ A, u < 5 * W) :
    A.card = ∑ s₀ ∈ Finset.range W,
      ((Finset.range 5).filter (fun j => s₀ + j * W ∈ A)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun u => u % W)
    (by intro u _; exact Finset.mem_range.mpr (Nat.mod_lt u hW))]
  apply Finset.sum_congr rfl
  intro s₀ hs₀
  rw [Finset.mem_range] at hs₀
  apply Finset.card_bij (fun u _ => u / W)
  · intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨huA, huW⟩ := hu
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have hu5 : u < W * 5 := by
        have h := hA u huA
        omega
      exact Nat.div_lt_of_lt_mul hu5
    · show s₀ + (u / W) * W ∈ A
      have hde : s₀ + (u / W) * W = u := by
        have h := Nat.mod_add_div u W
        rw [huW] at h
        calc s₀ + (u / W) * W = s₀ + W * (u / W) := by ring
          _ = u := h
      rw [hde]
      exact huA
  · intro u₁ hu₁ u₂ hu₂ hdiv
    simp only [Finset.mem_filter] at hu₁ hu₂
    have hdiv' : u₁ / W = u₂ / W := hdiv
    have h1 := Nat.mod_add_div u₁ W
    have h2 := Nat.mod_add_div u₂ W
    rw [hu₁.2] at h1
    rw [hu₂.2, ← hdiv'] at h2
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hj5, hjA⟩ := hj
    refine ⟨s₀ + j * W, Finset.mem_coe.mpr ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨hjA, ?_⟩
      have e : (s₀ + j * W) % W = s₀ := by
        rw [Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt hs₀
      exact e
    · have e1 : s₀ + j * W = s₀ + W * j := by ring
      rw [e1, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hs₀]
      simp

/-- 仿射值计数：`j ↦ (q + j·v) % 5`（`v` 与 5 互素）取每个值 `c < 5`
恰一次（置换不变性 `card_filter_comp_mul_mod` + 值集为单点）。 -/
theorem filter_add_mul_mod_card (q v c : ℕ) (hv5 : Nat.Coprime v 5)
    (hc : c < 5) :
    ((Finset.range 5).filter (fun j => (q + j * v) % 5 = c)).card = 1 := by
  classical
  have hmod : ∀ j : ℕ, (q + j * v) % 5 = ((j * v) % 5 + q) % 5 := by
    intro j
    omega
  have hset : (Finset.range 5).filter (fun j => (q + j * v) % 5 = c)
      = (Finset.range 5).filter (fun j => ((j * v) % 5 + q) % 5 = c) := by
    apply Finset.filter_congr
    intro j _
    rw [hmod j]
  rw [hset]
  have h3 : ((Finset.range 5).filter (fun j => ((j * v) % 5 + q) % 5 = c)).card
      = ((Finset.range 5).filter (fun r => (r + q) % 5 = c)).card :=
    card_filter_comp_mul_mod 5 v (by norm_num) hv5 (fun r => (r + q) % 5 = c)
  rw [h3]
  have hq5 : q % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have h4 : (Finset.range 5).filter (fun r => (r + q) % 5 = c)
      = {(c + 5 - q % 5) % 5} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    have e1 : (r + q) % 5 = (r + q % 5) % 5 := by omega
    rw [e1]
    constructor
    · rintro ⟨hr, hrc⟩
      omega
    · intro hr
      rw [hr]
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      omega
  rw [h4, Finset.card_singleton]

/-- **纤维坏集基数**：`v` 与 5 互素时，纤维 `s₀` 内杀手 `v` 的坏 `j`
恰 `1 + [σ > 0]` 个（`σ = (s₀v) % W`）：`β = 0` 恒贡献 1 个，
`β = 4` 在 `σ > 0` 时再贡献 1 个。 -/
theorem fiberBad_card_eq {W v s₀ : ℕ} (hW : 0 < W) (hv5 : Nat.Coprime v 5)
    (hs₀ : s₀ < W) :
    (fiberBad W v s₀).card = if (s₀ * v) % W = 0 then 1 else 2 := by
  classical
  set σ := (s₀ * v) % W with hσdef
  set q := (s₀ * v) / W with hqdef
  have hset : fiberBad W v s₀
      = (Finset.range 5).filter
          (fun j => (q + j * v) % 5 = 0 ∨ ((q + j * v) % 5 = 4 ∧ 0 < σ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [mem_fiberBad hW hs₀, ← hqdef, ← hσdef]
  rw [hset]
  by_cases hσ : σ = 0
  · rw [if_pos hσ]
    have hcongr : (Finset.range 5).filter
          (fun j => (q + j * v) % 5 = 0 ∨ ((q + j * v) % 5 = 4 ∧ 0 < σ))
        = (Finset.range 5).filter (fun j => (q + j * v) % 5 = 0) := by
      apply Finset.filter_congr
      intro j _
      rw [hσ]
      simp
    rw [hcongr]
    exact filter_add_mul_mod_card q v 0 hv5 (by norm_num)
  · rw [if_neg hσ]
    have hσpos : 0 < σ := Nat.pos_of_ne_zero hσ
    have hunion : (Finset.range 5).filter
          (fun j => (q + j * v) % 5 = 0 ∨ ((q + j * v) % 5 = 4 ∧ 0 < σ))
        = (Finset.range 5).filter (fun j => (q + j * v) % 5 = 0)
          ∪ (Finset.range 5).filter (fun j => (q + j * v) % 5 = 4) := by
      rw [← Finset.filter_or]
      apply Finset.filter_congr
      intro j _
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨h, hσpos⟩
    rw [hunion, Finset.card_union_of_disjoint,
      filter_add_mul_mod_card q v 0 hv5 (by norm_num),
      filter_add_mul_mod_card q v 4 hv5 (by norm_num)]
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_filter] at hj1 hj2
      omega

/-- `s₀ = 0` 纤维的坏集恰为 `{0}`（`σ = 0`、坏性 ⟺ `(j·v) % 5 = 0`）。 -/
theorem fiberBad_zero {W v : ℕ} (hW : 0 < W) (hv5 : Nat.Coprime v 5) :
    fiberBad W v 0 = {0} := by
  classical
  have hcard := fiberBad_card_eq (v := v) (s₀ := 0) hW hv5 hW
  have hσ0 : (0 * v) % W = 0 := by simp
  rw [hσ0, if_pos rfl] at hcard
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have h0mem : 0 ∈ fiberBad W v 0 := by
    rw [mem_fiberBad hW hW]
    refine ⟨by norm_num, Or.inl ?_⟩
    simp
  rw [ha] at h0mem
  rw [Finset.mem_singleton] at h0mem
  rw [ha, h0mem]

/-- `5 ∤ s₀` 时 G5 纤维坏集与全指标版相同（纤维点 `s₀ + jW` 的
`5 ∤ ·` 由 `5 ∤ s₀` 与 `5 ∣ W` 给出）。 -/
theorem fiberBadG_eq_fiberBad {W v s₀ : ℕ} (h5 : 5 ∣ W) (hs₀ : ¬ 5 ∣ s₀) :
    fiberBadG W v s₀ = fiberBad W v s₀ := by
  classical
  ext j
  simp only [fiberBadG, fiberBad, Finset.mem_filter, Finset.mem_range,
    mem_badG5, mem_badAll5]
  constructor
  · rintro ⟨hj, hu, -, hbad⟩
    exact ⟨hj, hu, hbad⟩
  · rintro ⟨hj, hu, hbad⟩
    refine ⟨hj, hu, ?_, hbad⟩
    intro hd
    apply hs₀
    obtain ⟨a, ha⟩ := hd
    have h3 : (5 : ℕ) ∣ j * W := dvd_mul_of_dvd_right h5 j
    obtain ⟨b, hb⟩ := h3
    exact ⟨a - b, by omega⟩

/-- `5 ∣ s₀` 时 G5 纤维坏集为空（纤维点全被 5 整除）。 -/
theorem fiberBadG_eq_empty {W v s₀ : ℕ} (h5 : 5 ∣ W) (hs₀ : 5 ∣ s₀) :
    fiberBadG W v s₀ = ∅ := by
  classical
  ext j
  simp only [fiberBadG, Finset.mem_filter, Finset.mem_range, mem_badG5,
    Finset.notMem_empty, iff_false]
  rintro ⟨-, -, h5u, -⟩
  apply h5u
  exact dvd_add hs₀ (dvd_mul_of_dvd_right h5 j)

/-- 纤维分解与并集相容（G5 版）：并集的纤维 = 纤维的并集。 -/
theorem fiber_union_badG5 (W v₀ v₁ v₂ s₀ : ℕ) :
    (Finset.range 5).filter
        (fun j => s₀ + j * W ∈ badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂)
      = fiberBadG W v₀ s₀ ∪ fiberBadG W v₁ s₀ ∪ fiberBadG W v₂ s₀ := by
  ext j
  simp only [fiberBadG, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
  tauto

/-- 纤维分解与并集相容（全指标版）。 -/
theorem fiber_union_badAll5 (W v₀ v₁ v₂ s₀ : ℕ) :
    (Finset.range 5).filter
        (fun j => s₀ + j * W ∈ badAll5 W v₀ ∪ badAll5 W v₁ ∪ badAll5 W v₂)
      = fiberBad W v₀ s₀ ∪ fiberBad W v₁ s₀ ∪ fiberBad W v₂ s₀ := by
  ext j
  simp only [fiberBad, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
  tauto

/-- 数据面下杀手与 5 互素（`coprime_five_mul_of_gcd_eq_one` 的推论）。 -/
theorem coprime_five_of_gcd_eq_one {W v : ℕ} (h5 : 5 ∣ W)
    (hg : Nat.gcd v W = 1) : Nat.Coprime v 5 :=
  (Nat.coprime_mul_iff_right.mp
    (coprime_five_mul_of_gcd_eq_one h5 hg)).1

/-- 数据面下纤维参数 `σ = (s₀·v) % W ≠ 0`（`s₀ ≠ 0` 时）：
`W ∣ s₀·v` 与 `gcd(v, W) = 1` 蕴含 `W ∣ s₀`，故 `s₀ = 0`。 -/
theorem sigma_ne_zero_of_gcd {W v s₀ : ℕ} (hW : 0 < W)
    (hg : Nat.gcd v W = 1) (hs₀ : s₀ < W) (hs₀0 : s₀ ≠ 0) :
    (s₀ * v) % W ≠ 0 := by
  intro h0
  have hdvd : W ∣ s₀ * v := Nat.dvd_of_mod_eq_zero h0
  have hcopW : Nat.Coprime W v := Nat.coprime_comm.mp hg
  have hWs₀ : W ∣ s₀ := hcopW.dvd_of_dvd_mul_right hdvd
  rcases hWs₀ with ⟨t, ht⟩
  rcases t with _ | t
  · simp at ht
    exact hs₀0 ht
  · have hge : W ≤ s₀ := by
      rw [ht]
      calc W = W * 1 := by rw [Nat.mul_one]
        _ ≤ W * (t + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos t)
    omega

/-- **计数界（差 1）**：A 班数据面（`5 ∣ W`、三杀手与 `W` 的 gcd 皆 1）
下 `|∪ badG5| ≤ 4W`。每个 active 纤维超额 `≥ 1`、active 纤维恰
`4W/5` 条、单集和 `24W/5`；界改进到 `4W − 1` ⟺ 某 active 纤维
超额 `≥ 2` ⟺ G5 好点存在（`K4_2b_R`）。 -/
theorem union_badG5_le_four_mul (W v₀ v₁ v₂ : ℕ) (hW : 0 < W) (h5 : 5 ∣ W)
    (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1) :
    (badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂).card ≤ 4 * W := by
  classical
  obtain ⟨k, rfl⟩ := h5
  have hk : 0 < k := by omega
  have h5W : (5 : ℕ) ∣ 5 * k := dvd_mul_right 5 k
  -- active 纤维计数
  have hcnt : ((Finset.range (5 * k)).filter (fun s₀ => ¬ 5 ∣ s₀)).card
      = 4 * k := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.range (5 * k)) (fun s₀ => 5 ∣ s₀)
    have h2 : ((Finset.range (5 * k)).filter (fun s₀ => 5 ∣ s₀)).card
        = k := by
      have himg : (Finset.range (5 * k)).filter (fun s₀ => 5 ∣ s₀)
          = (Finset.range k).image (fun j => 5 * j) := by
        ext s₀
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hs, ⟨j, hj⟩⟩
          exact ⟨j, by omega, hj.symm⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨by omega, ⟨j, rfl⟩⟩
      rw [himg, Finset.card_image_of_injOn, Finset.card_range]
      intro a _ b _ hab
      have hab' : 5 * a = 5 * b := hab
      omega
    rw [Finset.card_range] at h1
    omega
  have hif : (∑ s₀ ∈ Finset.range (5 * k), (if 5 ∣ s₀ then (0 : ℕ) else 1))
      = 4 * k := by
    have h1 : (∑ s₀ ∈ Finset.range (5 * k), (if 5 ∣ s₀ then (0 : ℕ) else 1))
        = ((Finset.range (5 * k)).filter (fun s₀ => ¬ 5 ∣ s₀)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro s₀ _
      by_cases h : 5 ∣ s₀ <;> simp [h]
    rw [h1, hcnt]
  -- 单集基数
  have hval : ∀ v : ℕ, Nat.gcd v (5 * k) = 1 → (badG5 (5 * k) v).card
      = 8 * k := by
    intro v hv
    have hd1 : Nat.gcd v (5 * (5 * k)) = 1 :=
      coprime_five_mul_of_gcd_eq_one h5W hv
    rw [badG5_card_general (5 * k) v (by omega), hd1, hv]
    omega
  -- 纤维恒等式
  have hU : (badG5 (5 * k) v₀ ∪ badG5 (5 * k) v₁ ∪ badG5 (5 * k) v₂).card
      = ∑ s₀ ∈ Finset.range (5 * k),
        (fiberBadG (5 * k) v₀ s₀ ∪ fiberBadG (5 * k) v₁ s₀
          ∪ fiberBadG (5 * k) v₂ s₀).card := by
    rw [card_eq_sum_fiber (5 * k) (by omega) _ (by
      intro u hu
      simp only [Finset.mem_union, mem_badG5] at hu
      rcases hu with (⟨h, -, -⟩ | ⟨h, -, -⟩) | ⟨h, -, -⟩ <;> exact h)]
    apply Finset.sum_congr rfl
    intro s₀ _
    rw [fiber_union_badG5]
  have hS : ∀ v : ℕ, (badG5 (5 * k) v).card
      = ∑ s₀ ∈ Finset.range (5 * k), (fiberBadG (5 * k) v s₀).card := by
    intro v
    rw [card_eq_sum_fiber (5 * k) (by omega) _ (by
      intro u hu
      rw [mem_badG5] at hu
      exact hu.1)]
    apply Finset.sum_congr rfl
    intro s₀ _
    rfl
  -- 逐纤维界
  have hpoint : ∀ s₀ ∈ Finset.range (5 * k),
      (fiberBadG (5 * k) v₀ s₀ ∪ fiberBadG (5 * k) v₁ s₀
        ∪ fiberBadG (5 * k) v₂ s₀).card + (if 5 ∣ s₀ then 0 else 1)
      ≤ (fiberBadG (5 * k) v₀ s₀).card + (fiberBadG (5 * k) v₁ s₀).card
        + (fiberBadG (5 * k) v₂ s₀).card := by
    intro s₀ hs₀
    rw [Finset.mem_range] at hs₀
    by_cases h5s : 5 ∣ s₀
    · rw [if_pos h5s, fiberBadG_eq_empty h5W h5s,
        fiberBadG_eq_empty h5W h5s, fiberBadG_eq_empty h5W h5s]
      simp
    · rw [if_neg h5s, fiberBadG_eq_fiberBad h5W h5s,
        fiberBadG_eq_fiberBad h5W h5s, fiberBadG_eq_fiberBad h5W h5s]
      have hs₀0 : s₀ ≠ 0 := fun h => h5s (h ▸ dvd_zero 5)
      have hc0 := fiberBad_card_eq (W := 5 * k) (v := v₀) (s₀ := s₀)
        (by omega) (coprime_five_of_gcd_eq_one h5W hg0) hs₀
      rw [if_neg (sigma_ne_zero_of_gcd (by omega) hg0 hs₀ hs₀0)] at hc0
      have hc1 := fiberBad_card_eq (W := 5 * k) (v := v₁) (s₀ := s₀)
        (by omega) (coprime_five_of_gcd_eq_one h5W hg1) hs₀
      rw [if_neg (sigma_ne_zero_of_gcd (by omega) hg1 hs₀ hs₀0)] at hc1
      have hc2 := fiberBad_card_eq (W := 5 * k) (v := v₂) (s₀ := s₀)
        (by omega) (coprime_five_of_gcd_eq_one h5W hg2) hs₀
      rw [if_neg (sigma_ne_zero_of_gcd (by omega) hg2 hs₀ hs₀0)] at hc2
      have hsub : fiberBad (5 * k) v₀ s₀ ∪ fiberBad (5 * k) v₁ s₀
          ∪ fiberBad (5 * k) v₂ s₀ ⊆ Finset.range 5 := by
        intro j hj
        simp only [Finset.mem_union, fiberBad, Finset.mem_filter,
          Finset.mem_range] at hj ⊢
        tauto
      have hle5 := Finset.card_le_card hsub
      rw [Finset.card_range] at hle5
      omega
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hsum
  have hS0 := hS v₀
  have hS1 := hS v₁
  have hS2 := hS v₂
  have hV0 := hval v₀ hg0
  have hV1 := hval v₁ hg1
  have hV2 := hval v₂ hg2
  omega

/-- **全网格对照**：同一纤维机器在全指标集上给出
`|∪ badAll5| ≤ 5W − 4`（`s₀ = 0` 纤维超额 2、其余纤维超额 1，
单集和 `3(2W − 1)`）。余量 `≥ 4` 的好点全落在 `5 ∣ s₀` 的纤维上
（点被锚杀死），故不直接给出 G5 好点——差 1 的位置在此。 -/
theorem union_badAll5_le (W v₀ v₁ v₂ : ℕ) (hW : 0 < W) (h5 : 5 ∣ W)
    (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1) :
    (badAll5 W v₀ ∪ badAll5 W v₁ ∪ badAll5 W v₂).card ≤ 5 * W - 4 := by
  classical
  have hval : ∀ v : ℕ, Nat.gcd v W = 1 → (badAll5 W v).card
      = 2 * W - 1 := by
    intro v hv
    exact card_badAll5_of_coprime W v hW
      (coprime_five_mul_of_gcd_eq_one h5 hv)
  have hU : (badAll5 W v₀ ∪ badAll5 W v₁ ∪ badAll5 W v₂).card
      = ∑ s₀ ∈ Finset.range W,
        (fiberBad W v₀ s₀ ∪ fiberBad W v₁ s₀ ∪ fiberBad W v₂ s₀).card := by
    rw [card_eq_sum_fiber W hW _ (by
      intro u hu
      simp only [Finset.mem_union, mem_badAll5] at hu
      rcases hu with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ <;> exact h)]
    apply Finset.sum_congr rfl
    intro s₀ _
    rw [fiber_union_badAll5]
  have hS : ∀ v : ℕ, (badAll5 W v).card
      = ∑ s₀ ∈ Finset.range W, (fiberBad W v s₀).card := by
    intro v
    rw [card_eq_sum_fiber W hW _ (by
      intro u hu
      rw [mem_badAll5] at hu
      exact hu.1)]
    apply Finset.sum_congr rfl
    intro s₀ _
    rfl
  have hpoint : ∀ s₀ ∈ Finset.range W,
      (fiberBad W v₀ s₀ ∪ fiberBad W v₁ s₀ ∪ fiberBad W v₂ s₀).card
        + (1 + if s₀ = 0 then 1 else 0)
      ≤ (fiberBad W v₀ s₀).card + (fiberBad W v₁ s₀).card
        + (fiberBad W v₂ s₀).card := by
    intro s₀ hs₀
    rw [Finset.mem_range] at hs₀
    by_cases hs0 : s₀ = 0
    · subst hs0
      rw [fiberBad_zero hW (coprime_five_of_gcd_eq_one h5 hg0),
        fiberBad_zero hW (coprime_five_of_gcd_eq_one h5 hg1),
        fiberBad_zero hW (coprime_five_of_gcd_eq_one h5 hg2)]
      simp
    · rw [if_neg hs0]
      have hc0 := fiberBad_card_eq (W := W) (v := v₀) (s₀ := s₀)
        hW (coprime_five_of_gcd_eq_one h5 hg0) hs₀
      rw [if_neg (sigma_ne_zero_of_gcd hW hg0 hs₀ hs0)] at hc0
      have hc1 := fiberBad_card_eq (W := W) (v := v₁) (s₀ := s₀)
        hW (coprime_five_of_gcd_eq_one h5 hg1) hs₀
      rw [if_neg (sigma_ne_zero_of_gcd hW hg1 hs₀ hs0)] at hc1
      have hc2 := fiberBad_card_eq (W := W) (v := v₂) (s₀ := s₀)
        hW (coprime_five_of_gcd_eq_one h5 hg2) hs₀
      rw [if_neg (sigma_ne_zero_of_gcd hW hg2 hs₀ hs0)] at hc2
      have hsub : fiberBad W v₀ s₀ ∪ fiberBad W v₁ s₀
          ∪ fiberBad W v₂ s₀ ⊆ Finset.range 5 := by
        intro j hj
        simp only [Finset.mem_union, fiberBad, Finset.mem_filter,
          Finset.mem_range] at hj ⊢
        tauto
      have hle5 := Finset.card_le_card hsub
      rw [Finset.card_range] at hle5
      omega
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib] at hsum
  have hS0 := hS v₀
  have hS1 := hS v₁
  have hS2 := hS v₂
  have hV0 := hval v₀ hg0
  have hV1 := hval v₁ hg1
  have hV2 := hval v₂ hg2
  have hif1 : (∑ _s₀ ∈ Finset.range W, (1 : ℕ)) = W := by simp
  have hif2 : (∑ s₀ ∈ Finset.range W, (if s₀ = 0 then (1 : ℕ) else 0))
      = 1 := by
    rw [← Finset.card_filter]
    have hf : (Finset.range W).filter (fun s₀ => s₀ = 0) = {0} := by
      ext x
      simp [Finset.mem_range, hW]
    rw [hf, Finset.card_singleton]
  omega

/-- G5 好点 ⟹ 并集基数 `< 4W`（好点在 G5 指标集内、并集外，
`card_g5_index` 给指标集基数 `4W`）。 -/
theorem union_badG5_card_lt_of_good (W v₀ v₁ v₂ : ℕ) (hW : 0 < W)
    (u : ℕ) (hu5W : u < 5 * W) (hu5 : ¬ 5 ∣ u)
    (hu0 : u ∉ badG5 W v₀) (hu1 : u ∉ badG5 W v₁)
    (hu2 : u ∉ badG5 W v₂) :
    (badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂).card < 4 * W := by
  classical
  have hsub : badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂
      ⊆ (Finset.range (5 * W)).filter (fun u => ¬ 5 ∣ u) := by
    intro x hx
    simp only [Finset.mem_union, mem_badG5] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hx with (⟨h, h5x, -⟩ | ⟨h, h5x, -⟩) | ⟨h, h5x, -⟩
      <;> exact ⟨h, h5x⟩
  have hlt : (badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂).card
      < ((Finset.range (5 * W)).filter (fun u => ¬ 5 ∣ u)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, ?_⟩
    intro heq
    have hmem : u ∈ (Finset.range (5 * W)).filter (fun u => ¬ 5 ∣ u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu5W, hu5⟩
    rw [← heq] at hmem
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h | h) | h
    · exact hu0 h
    · exact hu1 h
    · exact hu2 h
  rwa [card_g5_index W hW] at hlt

/-- G5 好点 ⟹ A 班救援（`exists_lonely_of_badG5_union_lt` 桥）。 -/
theorem a_class_g5_rescue_of_good (W v₀ v₁ v₂ : ℕ) (hW : 0 < W)
    (u : ℕ) (hu5W : u < 5 * W) (hu5 : ¬ 5 ∣ u)
    (hu0 : u ∉ badG5 W v₀) (hu1 : u ∉ badG5 W v₁)
    (hu2 : u ∉ badG5 W v₂) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 := by
  have hlt := union_badG5_card_lt_of_good W v₀ v₁ v₂ hW u hu5W hu5
    hu0 hu1 hu2
  exact exists_lonely_of_badG5_union_lt W v₀ v₁ v₂ hW (by omega)

/-- G5 好点 ⟹ `hinter`（经 M36 的 `a_class_hinter_iff_union_le`：
并集 `< 4W` 即 `≤ 4W − 1`）。即 K4-2b-R 一旦成立，M35 救援链的
`hinter` 假设即被卸下，A 班条件只剩刚性。 -/
theorem hinter_of_good (W v₀ v₁ v₂ : ℕ) (hW : 0 < W) (h5 : 5 ∣ W)
    (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1)
    (u : ℕ) (hu5W : u < 5 * W) (hu5 : ¬ 5 ∣ u)
    (hu0 : u ∉ badG5 W v₀) (hu1 : u ∉ badG5 W v₁)
    (hu2 : u ∉ badG5 W v₂) :
    (badG5 W v₀ ∩ badG5 W v₁ ∩ badG5 W v₂).card + (4 * W / 5 + 1)
      ≤ (badG5 W v₀ ∩ badG5 W v₁).card + (badG5 W v₀ ∩ badG5 W v₂).card
        + (badG5 W v₁ ∩ badG5 W v₂).card := by
  have hlt := union_badG5_card_lt_of_good W v₀ v₁ v₂ hW u hu5W hu5
    hu0 hu1 hu2
  exact (a_class_hinter_iff_union_le W v₀ v₁ v₂ hW h5 hg0 hg1 hg2).mpr
    (by omega)

/-- **公共坏点机制**：数据面下，若某条 active 纤维（`5 ∤ s₀`）内
三名杀手共有一坏点 `j*`，则该纤维的坏并集 `≤ 1 + 3 = 4 < 5`，
纤维内必有 G5 好点。机制核心是纤维基数恰 2（`fiberBad_card_eq`）
加删点计数；`j*` 的存在性本身即残差 `K4_2b_R` 的纤维级内容。 -/
theorem exists_good_of_common_bad_point (W v₀ v₁ v₂ : ℕ) (hW : 0 < W)
    (h5 : 5 ∣ W) (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1) (s₀ jstar : ℕ) (hs₀ : s₀ < W)
    (hs₀5 : ¬ 5 ∣ s₀) (hj : jstar < 5)
    (hbad0 : s₀ + jstar * W ∈ badAll5 W v₀)
    (hbad1 : s₀ + jstar * W ∈ badAll5 W v₁)
    (hbad2 : s₀ + jstar * W ∈ badAll5 W v₂) :
    ∃ u : ℕ, u < 5 * W ∧ ¬ 5 ∣ u ∧ u ∉ badG5 W v₀ ∧ u ∉ badG5 W v₁
      ∧ u ∉ badG5 W v₂ := by
  classical
  have hs₀0 : s₀ ≠ 0 := fun h => hs₀5 (h ▸ dvd_zero 5)
  have hcardF : ∀ v : ℕ, Nat.gcd v W = 1 → (fiberBad W v s₀).card
      = 2 := by
    intro v hv
    rw [fiberBad_card_eq hW (coprime_five_of_gcd_eq_one h5 hv) hs₀,
      if_neg (sigma_ne_zero_of_gcd hW hv hs₀ hs₀0)]
  have herase : ∀ (v : ℕ) (hv : Nat.gcd v W = 1)
      (hb : s₀ + jstar * W ∈ badAll5 W v),
      ((fiberBad W v s₀).erase jstar).card = 1 := by
    intro v hv hb
    have hmem : jstar ∈ fiberBad W v s₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hb⟩
    rw [Finset.card_erase_of_mem hmem, hcardF v hv]
  have hsub : fiberBad W v₀ s₀ ∪ fiberBad W v₁ s₀ ∪ fiberBad W v₂ s₀
      ⊆ insert jstar ((fiberBad W v₀ s₀).erase jstar
        ∪ (fiberBad W v₁ s₀).erase jstar
        ∪ (fiberBad W v₂ s₀).erase jstar) := by
    intro j hjU
    simp only [Finset.mem_union] at hjU
    by_cases hje : j = jstar
    · exact Finset.mem_insert.mpr (Or.inl hje)
    · apply Finset.mem_insert.mpr (Or.inr _)
      rcases hjU with (h | h) | h
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hje, h⟩))
      · exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hje, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hje, h⟩)
  have hcardU : (fiberBad W v₀ s₀ ∪ fiberBad W v₁ s₀
      ∪ fiberBad W v₂ s₀).card ≤ 4 := by
    calc (fiberBad W v₀ s₀ ∪ fiberBad W v₁ s₀ ∪ fiberBad W v₂ s₀).card
        ≤ (insert jstar ((fiberBad W v₀ s₀).erase jstar
            ∪ (fiberBad W v₁ s₀).erase jstar
            ∪ (fiberBad W v₂ s₀).erase jstar)).card :=
          Finset.card_le_card hsub
      _ ≤ ((fiberBad W v₀ s₀).erase jstar
            ∪ (fiberBad W v₁ s₀).erase jstar
            ∪ (fiberBad W v₂ s₀).erase jstar).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ((fiberBad W v₀ s₀).erase jstar).card
            + ((fiberBad W v₁ s₀).erase jstar).card
            + ((fiberBad W v₂ s₀).erase jstar).card + 1 := by
          have a := Finset.card_union_le
            ((fiberBad W v₀ s₀).erase jstar
              ∪ (fiberBad W v₁ s₀).erase jstar)
            ((fiberBad W v₂ s₀).erase jstar)
          have b := Finset.card_union_le
            ((fiberBad W v₀ s₀).erase jstar)
            ((fiberBad W v₁ s₀).erase jstar)
          omega
      _ = 4 := by
          rw [herase v₀ hg0 hbad0, herase v₁ hg1 hbad1,
            herase v₂ hg2 hbad2]
  obtain ⟨j', hj'5, hj'out⟩ : ∃ j' ∈ Finset.range 5,
      j' ∉ fiberBad W v₀ s₀ ∪ fiberBad W v₁ s₀ ∪ fiberBad W v₂ s₀ := by
    by_contra hcon
    push_neg at hcon
    have hle := Finset.card_le_card (fun j hj => hcon j hj)
    rw [Finset.card_range] at hle
    omega
  have hj'lt : j' < 5 := Finset.mem_range.mp hj'5
  have hgood : ∀ v : ℕ, j' ∉ fiberBad W v s₀
      → s₀ + j' * W ∉ badG5 W v := by
    intro v hv hmemG
    apply hv
    show j' ∈ (Finset.range 5).filter
      (fun j => s₀ + j * W ∈ badAll5 W v)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr hj'lt, ?_⟩
    rw [mem_badAll5]
    have hG := mem_badG5.mp hmemG
    exact ⟨hG.1, hG.2.2⟩
  refine ⟨s₀ + j' * W, ?_, ?_, ?_, ?_, ?_⟩
  · have hle : j' * W ≤ 4 * W :=
      Nat.mul_le_mul_right W (by omega : j' ≤ 4)
    omega
  · intro hd
    have h3 : (5 : ℕ) ∣ j' * W := dvd_mul_of_dvd_right h5 j'
    obtain ⟨a, ha⟩ := hd
    obtain ⟨b, hb⟩ := h3
    exact hs₀5 ⟨a - b, by omega⟩
  · exact hgood v₀ (fun h => hj'out
      (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  · exact hgood v₁ (fun h => hj'out
      (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
  · exact hgood v₂ (fun h => hj'out (Finset.mem_union_right _ h))

/-- **锚最大子族无条件关闭**：三杀手皆 `< W` 时公共坏点机制在
`s₀ = 1`、`j* = 0` 处直接触发（`qᵢ = 0`，坏性由 `σᵢ = vᵢ > 0`
给出 `β ∈ {0, 4}`、公共点 `j = 0` 是平凡坏点：`u = 1` 处
`(1·vᵢ) % (5W) = vᵢ < W`）。于是该子族的救援无条件成立——
注意失败构型本身满足失败方程，与本定理不矛盾：本定理给出的是
G5 侧救援（好点 ⟹ 孤独时刻），正是救援链的职责。 -/
theorem a_class_g5_rescue_anchor_max (W v₀ v₁ v₂ : ℕ) (hW : 0 < W)
    (h5 : 5 ∣ W) (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1) (hlt0 : v₀ < W) (hlt1 : v₁ < W)
    (hlt2 : v₂ < W) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 := by
  have h1W : (1 : ℕ) < W := by
    rcases h5 with ⟨k, hk⟩
    omega
  have hbad : ∀ v : ℕ, v < W → (1 : ℕ) + 0 * W ∈ badAll5 W v := by
    intro v hv
    rw [mem_badAll5]
    refine ⟨by omega, ?_⟩
    have e1 : ((1 + 0 * W) * v) % (5 * W) = v := by
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e1]
    rw [Nat.min_eq_left (by omega : v ≤ 5 * W - v)]
    exact hv
  obtain ⟨u, hu5W, hu5, hu0, hu1, hu2⟩ :=
    exists_good_of_common_bad_point W v₀ v₁ v₂ hW h5 hg0 hg1 hg2
      1 0 h1W (by decide) (by norm_num) (hbad v₀ hlt0)
      (hbad v₁ hlt1) (hbad v₂ hlt2)
  exact a_class_g5_rescue_of_good W v₀ v₁ v₂ hW u hu5W hu5 hu0 hu1 hu2

/-- **残差 K4-2b-R（逐字命题）**：A 班数据面（`5 ∣ W`、三杀手与 `W`
的 gcd 皆 1）下 G5 好点存在。与并集界的关系：⟹ 方向由
`union_badG5_card_lt_of_good` 形式化（好点 ⟹ 并集 `< 4W`）；
⟸ 方向是计数论证（指标集基数 `4W`、并集 `≤ 4W − 1` ⟹ 指标集内
必有并集外点），未单独形式化。探针（M37）：A 班总体
1,049 例中 708 例有 active 纤维带公共坏点（该纤维直接给好点）；
随机 gcd 面三元组约 11,000 组未见 margin 0 反例——皆探针级，
非证明。 -/
def K4_2b_R : Prop :=
  ∀ W v₀ v₁ v₂ : ℕ, 0 < W → 5 ∣ W →
    Nat.gcd v₀ W = 1 → Nat.gcd v₁ W = 1 → Nat.gcd v₂ W = 1 →
    ∃ u : ℕ, u < 5 * W ∧ ¬ 5 ∣ u ∧ u ∉ badG5 W v₀ ∧ u ∉ badG5 W v₁
      ∧ u ∉ badG5 W v₂

/-- K4-2b-R ⟹ A 班救援全面落地（好点经桥给出孤独时刻；
`hinter` 亦由 `hinter_of_good` 卸下）。 -/
theorem a_class_g5_rescue_of_K4_2b_R (hR : K4_2b_R)
    (W v₀ v₁ v₂ : ℕ) (hW : 0 < W) (h5 : 5 ∣ W)
    (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 := by
  obtain ⟨u, hu5W, hu5, hu0, hu1, hu2⟩ := hR W v₀ v₁ v₂ hW h5 hg0 hg1 hg2
  exact a_class_g5_rescue_of_good W v₀ v₁ v₂ hW u hu5W hu5 hu0 hu1 hu2
