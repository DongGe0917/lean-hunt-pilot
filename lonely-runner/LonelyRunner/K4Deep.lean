/-
# Lonely Runner — k=4 深缺陷杀手的伴随结构（里程碑 10，K4-1b）

对应进展-10.md：进展-09 断 4 曾称深缺陷杀手（`W' = 5, e5Of = −5`，
单项贡献 `g·e = −W`）在失败构型中不出现——探针 `probe_m10.py`
全量复核**否定**该括注：它在带重叠失败中出现 14 次（`W ∈ {15, 20, 40}`），
但恒伴随刚性放电结构（两名同伴杀手 `g = 5`、`ΣgE5 = 0`、`R = W/5`，
计算级）。本文件落其算术层：深缺陷杀手的坏集基数恰为 `W/5`，
且失败方程迫使另两名杀手的缺陷和恰等于 `5R`——不交时为 0、
带重叠时至少 5（即可放电的正缺陷伴随）。伴随刚性的图样层证明
（同伴 `g = 5` 的必然性）列为卡点 K4-1b′（进展-10 §2）。
-/

import LonelyRunner.K4Main

namespace LonelyRunner

open Finset

/-- 深缺陷杀手（`W' = 5`、`e5Of = −5`）的坏集基数恰为 `W/5`
（由 `five_mul_badF5_card`：`5·|Bad| = 2W + g·(−5) = 2W − W`，
其中 `5g = W` 由 `W' = W/g = 5` 读出）。 -/
theorem deep_killer_card {W v : ℕ} (hWp : W / v.gcd W = 5)
    (he : e5Of W v = -5) : (BadF5 W v).card = W / 5 := by
  have hg : v.gcd W * 5 = W := by
    have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
    rw [hWp] at h
    exact h
  have hW : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h | h
    · subst h; simp at hWp
    · exact h
  have hcard := five_mul_badF5_card (W := W) (v := v) hW
  rw [he] at hcard
  have hgZ : (v.gcd W : ℤ) * 5 = (W : ℤ) := by exact_mod_cast hg
  have hW5 : W / 5 = v.gcd W := by
    conv_lhs => rw [← hg]
    exact Nat.mul_div_cancel _ (by norm_num)
  omega

/-- **深缺陷伴随方程（算术层）**：杀手 0 为深缺陷（`W' = 5`、
`e5Of = −5`）且对径失败时，另两名杀手的缺陷和恰为 `5R`
（`R = Ω₀₁ + Ω₀₂ + Ω₁₂ − Ω₀₁₂`）——深缺陷的 `−W` 与失败方程的
`W` 精确抵消。 -/
theorem fail_deep_accomp {W v₀ v₁ v₂ : ℕ} (hWp : W / v₀.gcd W = 5)
    (he : e5Of W v₀ = -5) (hEq : K4FailEq W v₀ v₁ v₂) :
    (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
      = 5 * (((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ)
        + ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ)
        + ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
        - ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)) := by
  have hg : (v₀.gcd W : ℤ) * 5 = (W : ℤ) := by
    have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)
    rw [hWp] at h
    exact_mod_cast h
  unfold K4FailEq at hEq
  rw [he] at hEq
  omega

/-- 三重交集基数不超过每个两两交集（容斥量 `R ≥ 0` 与
「`R = 0 ⟺ 全不交`」的算术来源）。 -/
theorem triple_card_le_pair {W v₀ v₁ v₂ : ℕ} :
    (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card
      ≤ (BadF5 W v₀ ∩ BadF5 W v₁).card
    ∧ (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card
      ≤ (BadF5 W v₀ ∩ BadF5 W v₂).card
    ∧ (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card
      ≤ (BadF5 W v₁ ∩ BadF5 W v₂).card := by
  refine ⟨Finset.card_le_card Finset.inter_subset_left,
    Finset.card_le_card ?_, Finset.card_le_card ?_⟩
  · intro x hx
    rw [Finset.mem_inter, Finset.mem_inter] at hx
    exact Finset.mem_inter.mpr ⟨hx.1.1, hx.2⟩
  · intro x hx
    rw [Finset.mem_inter, Finset.mem_inter] at hx
    exact Finset.mem_inter.mpr ⟨hx.1.2, hx.2⟩

/-- **深缺陷伴随（不交支）**：深缺陷 + 对径失败 + 三坏集两两不交
（三重交亦空）⟹ 另两名杀手缺陷和恰为 0。 -/
theorem fail_deep_sum_eq_zero_of_disjoint {W v₀ v₁ v₂ : ℕ}
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hEq : K4FailEq W v₀ v₁ v₂)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (h012 : (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card = 0) :
    (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂ = 0 := by
  have h := fail_deep_accomp hWp he hEq
  rw [h01, h02, h12, h012] at h
  omega

/-- **深缺陷伴随（带重叠支，可放电的正缺陷）**：深缺陷 + 对径失败
且并非全不交（三对两两交集与三重交集不全为零）时，另两名杀手
缺陷和至少为 5——深缺陷杀手在带重叠失败中必须伴随足量正缺陷，
这是进展-09 断 4 所缺的伴随结构之算术层（探针 14/14 例中该和
恒为 `5R = W`，即 `ΣgE5 = 0`；图样层刚性见进展-10 §2）。 -/
theorem fail_deep_accomp_ge_five_of_overlap {W v₀ v₁ v₂ : ℕ}
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hEq : K4FailEq W v₀ v₁ v₂)
    (hov : ¬ ((BadF5 W v₀ ∩ BadF5 W v₁).card = 0
      ∧ (BadF5 W v₀ ∩ BadF5 W v₂).card = 0
      ∧ (BadF5 W v₁ ∩ BadF5 W v₂).card = 0
      ∧ (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card = 0)) :
    5 ≤ (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂ := by
  have h := fail_deep_accomp hWp he hEq
  have hle := triple_card_le_pair (W := W) (v₀ := v₀) (v₁ := v₁) (v₂ := v₂)
  obtain ⟨h1, h2, h3⟩ := hle
  have h1' : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
      ≤ ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ) := by exact_mod_cast h1
  have h2' : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
      ≤ ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ) := by exact_mod_cast h2
  have h3' : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
      ≤ ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) := by exact_mod_cast h3
  omega

end LonelyRunner
