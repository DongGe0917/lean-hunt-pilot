/-
# Lonely Runner — k=5：G6 纤维机器（里程碑 45）

对应进展-45.md §3。`K4G5Fib` 的 5→6 移植：网格 `{u < 6W}` 按
`u = s₀ + j·W`（`s₀ < W`、`j < 6`）纤维化。

- **纤维值公式** `fiber_value6`：`((s₀ + jW)·v) % (6W)`
  `= σ + W·((q + j·v) % 6)`，其中 `σ = (s₀v) % W`、`q = (s₀v) / W`；
- **纤维坏性刻画** `mem_fiberBadAll6`：坏 ⟺ `β = 0 ∨ (β = 5 ∧ σ > 0)`，
  `β = (q + j·v) % 6`；
- **纤维分解** `card_eq_sum_fiber6`：`A ⊆ [0, 6W)` 的基数 = 纤维计数和；
- **G6 纤维关系**（`6 ∣ W`）：`6 ∣ s₀` 的纤维 G6 坏集为空，
  `6 ∤ s₀` 时 G6 纤维坏集 = 全指标纤维坏集；
- **计数界** `union_badG6_le_five_mul`：`6 ∣ W` 时四杀手
  `|∪ badG6| ≤ 5W`（active 纤维 `5W/6` 条、各至多 6 点）——
  这是平凡界；`K5RescueS'` 需要严格界 `< 5W`，缺口逐字登记为
  纤维缺口残差（`K5RescueAudit.lean` 的 `K5FiberGapS`），
  与 K4 的 `K4_2b_R` 之于 `≤ 4W` 界完全平行。
- **纤维基数分解** `fiberBadAll6_card_decomp`：纤维坏集基数
  = `β = 0` 计数 +（`σ > 0` 时）`β = 5` 计数；两计数由仿射计数
  公式决定（探针全量验真，形式化登记为残差 `K5AffineCount6`，
  见 `K5RescueAudit.lean`）。
-/

import LonelyRunner.K5G6

namespace LonelyRunner

open Finset

/-- 纤维坏集（全指标版，N=6）：纤维 `s₀` 内使 `s₀ + j·W ∈ badAll6 W v`
的 `j < 6`。 -/
def fiberBadAll6 (W v s₀ : ℕ) : Finset ℕ :=
  (Finset.range 6).filter (fun j => s₀ + j * W ∈ badAll6 W v)

/-- 纤维坏集（G6 版）：纤维 `s₀` 内使 `s₀ + j·W ∈ badG6 W v` 的 `j < 6`。 -/
def fiberBad6 (W v s₀ : ℕ) : Finset ℕ :=
  (Finset.range 6).filter (fun j => s₀ + j * W ∈ badG6 W v)

/-- 纤维值的坏性判据（纯算术，N=6）：`σ < W`、`β < 6` 时
`min (σ + Wβ) (6W − (σ + Wβ)) < W ⟺ β = 0 ∨ (β = 5 ∧ 0 < σ)`。 -/
theorem min_fiber_bad6_iff {W σ β : ℕ} (hW : 0 < W) (hσ : σ < W) (hβ : β < 6) :
    min (σ + W * β) (6 * W - (σ + W * β)) < W ↔ β = 0 ∨ (β = 5 ∧ 0 < σ) := by
  interval_cases β <;> omega

/-- **纤维值公式（N=6）**：`(s₀ + jW)·v` 在模 `6W` 下的值由纤维数据
`(σ, q) = ((s₀v) % W, (s₀v) / W)` 决定：
`((s₀ + jW)·v) % (6W) = σ + W·((q + j·v) % 6)`。 -/
theorem fiber_value6 (W v s₀ j : ℕ) (hW : 0 < W) :
    ((s₀ + j * W) * v) % (6 * W)
      = (s₀ * v) % W + W * (((s₀ * v) / W + j * v) % 6) := by
  have hdecomp : (s₀ * v) % W + W * ((s₀ * v) / W) = s₀ * v :=
    Nat.mod_add_div (s₀ * v) W
  have e1 : (s₀ + j * W) * v
      = (s₀ * v) % W + W * ((s₀ * v) / W + j * v) := by
    calc (s₀ + j * W) * v = s₀ * v + W * (j * v) := by ring
      _ = (s₀ * v) % W + W * ((s₀ * v) / W) + W * (j * v) := by rw [hdecomp]
      _ = (s₀ * v) % W + W * ((s₀ * v) / W + j * v) := by ring
  rw [e1]
  have e2 : W * ((s₀ * v) / W + j * v)
      = W * (((s₀ * v) / W + j * v) % 6)
        + (6 * W) * (((s₀ * v) / W + j * v) / 6) := by
    have h := Nat.div_add_mod ((s₀ * v) / W + j * v) 6
    calc W * ((s₀ * v) / W + j * v)
        = W * (6 * (((s₀ * v) / W + j * v) / 6)
            + ((s₀ * v) / W + j * v) % 6) := by rw [h]
      _ = W * (((s₀ * v) / W + j * v) % 6)
            + (6 * W) * (((s₀ * v) / W + j * v) / 6) := by ring
  rw [e2, ← Nat.add_assoc, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have hσ : (s₀ * v) % W < W := Nat.mod_lt _ hW
  have hm : ((s₀ * v) / W + j * v) % 6 ≤ 5 := by
    have h6 := Nat.mod_lt ((s₀ * v) / W + j * v) (show 0 < 6 by norm_num)
    omega
  have hle : W * (((s₀ * v) / W + j * v) % 6) ≤ 5 * W := by
    calc W * (((s₀ * v) / W + j * v) % 6) ≤ W * 5 :=
          Nat.mul_le_mul_left _ hm
      _ = 5 * W := by ring
  omega

/-- **纤维坏性刻画（N=6）**：`j ∈ fiberBadAll6 W v s₀` ⟺ `j < 6` 且
`β = 0 ∨ (β = 5 ∧ 0 < σ)`，其中 `σ = (s₀v) % W`、`β = ((s₀v)/W + j·v) % 6`。 -/
theorem mem_fiberBadAll6 {W v s₀ j : ℕ} (hW : 0 < W) (hs₀ : s₀ < W) :
    j ∈ fiberBadAll6 W v s₀ ↔ j < 6 ∧
      (((s₀ * v) / W + j * v) % 6 = 0 ∨
        (((s₀ * v) / W + j * v) % 6 = 5 ∧ 0 < (s₀ * v) % W)) := by
  simp only [fiberBadAll6, Finset.mem_filter, Finset.mem_range, mem_badAll6]
  constructor
  · rintro ⟨hj, -, hbad⟩
    refine ⟨hj, ?_⟩
    rw [fiber_value6 W v s₀ j hW] at hbad
    exact (min_fiber_bad6_iff hW (Nat.mod_lt _ hW)
      (Nat.mod_lt _ (show 0 < 6 by norm_num))).mp hbad
  · rintro ⟨hj, hβ⟩
    have hu : s₀ + j * W < 6 * W := by
      have hle : j * W ≤ 5 * W := Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨hj, hu, ?_⟩
    rw [fiber_value6 W v s₀ j hW]
    exact (min_fiber_bad6_iff hW (Nat.mod_lt _ hW)
      (Nat.mod_lt _ (show 0 < 6 by norm_num))).mpr hβ

/-- **通用纤维计数恒等式（N=6）**：`A ⊆ [0, 6W)` 时 `A` 的基数等于其
`W` 条纤维的纤维计数之和。 -/
theorem card_eq_sum_fiber6 (W : ℕ) (hW : 0 < W) (A : Finset ℕ)
    (hA : ∀ u ∈ A, u < 6 * W) :
    A.card = ∑ s₀ ∈ Finset.range W,
      ((Finset.range 6).filter (fun j => s₀ + j * W ∈ A)).card := by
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
    · have hu6 : u < W * 6 := by
        have h := hA u huA
        omega
      exact Nat.div_lt_of_lt_mul hu6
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
    obtain ⟨hj6, hjA⟩ := hj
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

/-- `6 ∤ s₀` 时 G6 纤维坏集与全指标版相同（`6 ∣ W` 下纤维点
`s₀ + jW` 的 `6 ∤ ·` 由 `6 ∤ s₀` 给出）。 -/
theorem fiberBad6_eq_fiberBadAll6 {W v s₀ : ℕ} (h6 : 6 ∣ W) (hs₀ : ¬ 6 ∣ s₀) :
    fiberBad6 W v s₀ = fiberBadAll6 W v s₀ := by
  classical
  ext j
  simp only [fiberBad6, fiberBadAll6, Finset.mem_filter, Finset.mem_range,
    mem_badG6, mem_badAll6]
  constructor
  · rintro ⟨hj, hu, -, hbad⟩
    exact ⟨hj, hu, hbad⟩
  · rintro ⟨hj, hu, hbad⟩
    refine ⟨hj, hu, ?_, hbad⟩
    intro hd
    apply hs₀
    obtain ⟨a, ha⟩ := hd
    have h3 : (6 : ℕ) ∣ j * W := dvd_mul_of_dvd_right h6 j
    obtain ⟨b, hb⟩ := h3
    exact ⟨a - b, by omega⟩

/-- `6 ∣ s₀` 时 G6 纤维坏集为空（`6 ∣ W` 下纤维点全被 6 整除）。 -/
theorem fiberBad6_eq_empty {W v s₀ : ℕ} (h6 : 6 ∣ W) (hs₀ : 6 ∣ s₀) :
    fiberBad6 W v s₀ = ∅ := by
  classical
  ext j
  simp only [fiberBad6, Finset.mem_filter, Finset.mem_range, mem_badG6,
    Finset.notMem_empty, iff_false]
  rintro ⟨-, -, h6u, -⟩
  apply h6u
  exact dvd_add hs₀ (dvd_mul_of_dvd_right h6 j)

/-- 纤维分解与四杀手并集相容（G6 版）。 -/
theorem fiber_union_badG6 (W v₀ v₁ v₂ v₃ s₀ : ℕ) :
    (Finset.range 6).filter
        (fun j => s₀ + j * W ∈ badG6 W v₀ ∪ badG6 W v₁
          ∪ badG6 W v₂ ∪ badG6 W v₃)
      = fiberBad6 W v₀ s₀ ∪ fiberBad6 W v₁ s₀
        ∪ fiberBad6 W v₂ s₀ ∪ fiberBad6 W v₃ s₀ := by
  ext j
  simp only [fiberBad6, Finset.mem_filter, Finset.mem_range, Finset.mem_union]
  tauto

/-- **纤维基数分解**：纤维坏集基数 = `β = 0` 的 `j` 计数
+（`σ > 0` 时）`β = 5` 的 `j` 计数（`σ = 0` 时第二项消失）。 -/
theorem fiberBadAll6_card_decomp {W v s₀ : ℕ} (hW : 0 < W) (hs₀ : s₀ < W) :
    (fiberBadAll6 W v s₀).card
      = ((Finset.range 6).filter
          (fun j => ((s₀ * v) / W + j * v) % 6 = 0)).card
        + (if (s₀ * v) % W = 0 then 0
          else ((Finset.range 6).filter
            (fun j => ((s₀ * v) / W + j * v) % 6 = 5)).card) := by
  classical
  have hset : fiberBadAll6 W v s₀
      = (Finset.range 6).filter
          (fun j => ((s₀ * v) / W + j * v) % 6 = 0
            ∨ (((s₀ * v) / W + j * v) % 6 = 5 ∧ 0 < (s₀ * v) % W)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [mem_fiberBadAll6 hW hs₀]
  rw [hset]
  by_cases hσ : (s₀ * v) % W = 0
  · rw [if_pos hσ]
    have hcongr : (Finset.range 6).filter
          (fun j => ((s₀ * v) / W + j * v) % 6 = 0
            ∨ (((s₀ * v) / W + j * v) % 6 = 5 ∧ 0 < (s₀ * v) % W))
        = (Finset.range 6).filter
            (fun j => ((s₀ * v) / W + j * v) % 6 = 0) := by
      apply Finset.filter_congr
      intro j _
      rw [hσ]
      simp
    rw [hcongr, Nat.add_zero]
  · rw [if_neg hσ]
    have hσpos : 0 < (s₀ * v) % W := Nat.pos_of_ne_zero hσ
    have hunion : (Finset.range 6).filter
          (fun j => ((s₀ * v) / W + j * v) % 6 = 0
            ∨ (((s₀ * v) / W + j * v) % 6 = 5 ∧ 0 < (s₀ * v) % W))
        = (Finset.range 6).filter
            (fun j => ((s₀ * v) / W + j * v) % 6 = 0)
          ∪ (Finset.range 6).filter
            (fun j => ((s₀ * v) / W + j * v) % 6 = 5) := by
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
    rw [hunion, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_filter] at hj1 hj2
    omega

/-- `6 ∣ W` 时被 6 整除的纤维指标计数：`#{s₀ < W : 6 ∣ s₀} = W / 6`。 -/
theorem card_fiber_dvd6 (W : ℕ) (h6 : 6 ∣ W) :
    ((Finset.range W).filter (fun s₀ => 6 ∣ s₀)).card = W / 6 := by
  classical
  obtain ⟨k, hk⟩ := h6
  have himg : (Finset.range (6 * k)).filter (fun s₀ => 6 ∣ s₀)
      = (Finset.range k).image (fun j => 6 * j) := by
    ext s₀
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hs, ⟨j, rfl⟩⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, ⟨j, rfl⟩⟩
  rw [hk, himg, Finset.card_image_of_injOn, Finset.card_range]
  · simp
  · intro a _ b _ hab
    simp only [] at hab
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : (0 : ℕ) < 6) hab

/-- **计数界（平凡界，N=6）**：`6 ∣ W` 时四杀手 G6 坏并集基数
`≤ 5W`：dead 纤维（`6 ∣ s₀`，共 `W/6` 条）贡献 0，active 纤维
（`5W/6` 条）各至多 6 点。`K5RescueS'` 需要严格界 `< 5W`，
差在「某 active 纤维不满」——逐字残差 `K5FiberGapS`
（`K5RescueAudit.lean`）。 -/
theorem union_badG6_le_five_mul (W v₀ v₁ v₂ v₃ : ℕ) (hW : 0 < W)
    (h6 : 6 ∣ W) :
    (badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃).card ≤ 5 * W := by
  classical
  set A := badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃ with hA
  have hsub : ∀ u ∈ A, u < 6 * W := by
    intro u hu
    rw [hA] at hu
    simp only [Finset.mem_union] at hu
    rcases hu with ((h0 | h1) | h2) | h3
    · rw [mem_badG6] at h0; exact h0.1
    · rw [mem_badG6] at h1; exact h1.1
    · rw [mem_badG6] at h2; exact h2.1
    · rw [mem_badG6] at h3; exact h3.1
  rw [card_eq_sum_fiber6 W hW A hsub]
  -- 逐纤维重写为纤维坏集并集
  have hterm : ∀ s₀ ∈ Finset.range W,
      ((Finset.range 6).filter (fun j => s₀ + j * W ∈ A)).card
        ≤ if 6 ∣ s₀ then 0 else 6 := by
    intro s₀ hs₀
    rw [Finset.mem_range] at hs₀
    have hEq : (Finset.range 6).filter (fun j => s₀ + j * W ∈ A)
        = fiberBad6 W v₀ s₀ ∪ fiberBad6 W v₁ s₀
          ∪ fiberBad6 W v₂ s₀ ∪ fiberBad6 W v₃ s₀ :=
      fiber_union_badG6 W v₀ v₁ v₂ v₃ s₀
    rw [hEq]
    by_cases hd : 6 ∣ s₀
    · rw [if_pos hd, fiberBad6_eq_empty h6 hd, fiberBad6_eq_empty h6 hd,
        fiberBad6_eq_empty h6 hd, fiberBad6_eq_empty h6 hd]
      simp
    · rw [if_neg hd]
      have hle : (fiberBad6 W v₀ s₀ ∪ fiberBad6 W v₁ s₀
          ∪ fiberBad6 W v₂ s₀ ∪ fiberBad6 W v₃ s₀).card
          ≤ (Finset.range 6).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_union, fiberBad6, Finset.mem_filter,
          Finset.mem_range] at hj ⊢
        rcases hj with ((h | h) | h) | h <;> exact h.1
      rwa [Finset.card_range] at hle
  refine le_trans (Finset.sum_le_sum hterm) ?_
  have hcount : ((Finset.range W).filter (fun s₀ => ¬ 6 ∣ s₀)).card
      = W - W / 6 := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.range W) (fun s₀ => 6 ∣ s₀)
    rw [card_fiber_dvd6 W h6, Finset.card_range] at h1
    omega
  have hsum : (∑ s₀ ∈ Finset.range W, if 6 ∣ s₀ then (0 : ℕ) else 6)
      = 6 * ((Finset.range W).filter (fun s₀ => ¬ 6 ∣ s₀)).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s₀ _
    by_cases h : 6 ∣ s₀ <;> simp [h]
  rw [hsum, hcount]
  obtain ⟨k, hk⟩ := h6
  have hdiv : W / 6 = k := by omega
  omega

end LonelyRunner
