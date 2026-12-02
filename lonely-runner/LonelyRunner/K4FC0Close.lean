/-
# Lonely Runner — k=4 支 (ii) 的 FC0 层关闭：K4-1d-FC0（里程碑 26）

进展-25 的残余命题 **K4-1d-FC0**：`5∣W ∧ W % 4 = 2 ∧ FC0 ∧
K4FailEq` 时深杀手个数 `k ∉ {0, 2}`（等价地 k = 1）。M25 判定
其本质是纯 BadF5 覆盖层命题；本文件给出点级证明——**20-影子点**：

`W % 20 = 10` 时写 `u = W / 10`（奇）。对奇数 `j < 20`，网格点
`t = j / 20` 恒在对径族内：`m_j = (u * j - 1) / 2` 满足
`2 * m_j + 1 = u * j`，且成员资格只经 `v % 20` 读出
（`mem_badF5_shadow`）：`m_j ∈ BadF5 W v ⟺ shadowBad5 j v`。

- **k = 0（点 `j = 5`，即 `t = 1 / 4`）**：浅杀手
  `(5v) % 20 ∈ {5, 10, 15}`，坏条件恒不成立
  （`not_shadowBad5_five_of_shallow`）；只有深杀手能盖 `m_5`。
  此案不需要 FC0。
- **k = 2（点 `j ∈ {1, 3, 7}`）**：深杀手在 FC0 下
  `(jv) % 20 ∈ {4, 8, 12, 16}`（`j` 奇、`5 ∤ j`），坏条件恒
  不成立（`not_shadowBad5_of_deep`）——FC0 在此处必需：探针
  见无 FC0 的 k=2 覆盖存在（如 W = 30 的 (4, 10, 20)，深杀手
  20 ≡ 0 (mod 20) 盖满影子点）。于是唯一的浅杀手须独盖
  `m_1, m_3, m_7` 三点，而 `v % 20` 的 20 格分案显示不可能
  （`not_shadowBad5_137_of_shallow`：盖 `j = 1` 迫使
  `v % 20 ∈ {1, 2, 3, 17, 18, 19}`，盖 `j = 3` 再迫使
  `∈ {1, 19}`，两者都盖不了 `j = 7`）。

合流：覆盖层先给 `k ∉ {0, 2}`（`fc0_deepCount_not_zero_two_of_cover`，
只需覆盖、不需要 K4FailEq 的方程面），`k = 3` 由 M25 的
`fc0_not_all_deep` 排除，主命题 `k4_1d_fc0` 得 `deepCount = 1`。
**假设 (ii) 全程未使用**；互异性亦不需要（探针 Part D 印证）。

探针：`notes/probe_m26.py`（本地与 insta-dgnew 双跑逐字节一致，
结果 md5 `04fefbd0aee929a6b06869e6ac68f377`）：Part A 纯影子
算术（v ≤ 4000）、Part B 点级等价 9,800 次核对、Part C/D
FC0 覆盖普查（W ≤ 130，互异与非互异）覆盖构型恒 k = 1。
既有文件陈述零改动，`Statement.lean` 一字节未动。
-/

import LonelyRunner.K4FC0

namespace LonelyRunner

/-- **20-影子坏条件**：影子点 `t = j / 20` 处杀手 `v` 的坏条件
在模 20 读出后的形状（`5 * min ((jv) % 20) (20 - (jv) % 20) < 20`）。 -/
def shadowBad5 (j v : ℕ) : Prop :=
  5 * min ((j * v) % 20) (20 - (j * v) % 20) < 20

/-- 影子点在指标范围内：`W % 20 = 10`、`j < 20` 时
`m_j = (W / 10 * j - 1) / 2 < W`。 -/
theorem shadow_pt_lt {W : ℕ} (hW : W % 20 = 10) {j : ℕ}
    (hj20 : j < 20) : ((W / 10) * j - 1) / 2 < W := by
  have h1 : (W / 10) * j ≤ (W / 10) * 19 :=
    Nat.mul_le_mul (le_refl _) (by omega)
  have h2 : W = 10 * (W / 10) := by omega
  have h3 : 0 < W / 10 := by omega
  omega

/-- **影子点成员资格（点级等价）**：`W % 20 = 10`、奇 `j < 20` 时
`m_j ∈ BadF5 W v ⟺ shadowBad5 j v`。机制：`2 * m_j + 1 = u * j`
（`u = W / 10` 奇），剩余 `((u * j) * v) % (20 * u)` 经
`Nat.mul_mod_mul_left` 剥出公因子 `u`，坏条件随之约掉 `u`。 -/
theorem mem_badF5_shadow {W v : ℕ} (hW : W % 20 = 10) {j : ℕ}
    (hj : Odd j) (hj20 : j < 20) :
    ((W / 10) * j - 1) / 2 ∈ BadF5 W v ↔ shadowBad5 j v := by
  set u := W / 10 with hu_def
  have hu : Odd u := by
    have h2 : u = 2 * (W / 20) + 1 := by omega
    exact ⟨W / 20, h2⟩
  have hWu : W = 10 * u := by omega
  have hu0 : 0 < u := by omega
  have hm2 : 2 * ((u * j - 1) / 2) + 1 = u * j := by
    obtain ⟨c, hc⟩ := hu.mul hj
    omega
  have hmlt : ((u * j - 1) / 2) < W := by
    have h1 : u * j ≤ u * 19 := Nat.mul_le_mul (le_refl _) (by omega)
    omega
  have hkey : badCond5 (2 * W) (((2 * ((u * j - 1) / 2) + 1) * v) % (2 * W))
      ↔ shadowBad5 j v := by
    rw [hm2]
    have e1 : u * j * v = u * (j * v) := by ring
    have e2 : 2 * W = u * 20 := by omega
    rw [e1, e2, Nat.mul_mod_mul_left]
    unfold badCond5 shadowBad5
    have hsub : u * 20 - u * ((j * v) % 20) = u * (20 - (j * v) % 20) := by
      rw [← Nat.mul_sub_left_distrib]
    rw [hsub, ← mul_min]
    constructor
    · intro h
      have h2 : u * (5 * min ((j * v) % 20) (20 - (j * v) % 20)) < u * 20 := by
        have h3 : 5 * (u * min ((j * v) % 20) (20 - (j * v) % 20))
            = u * (5 * min ((j * v) % 20) (20 - (j * v) % 20)) := by ring
        rw [h3] at h
        exact h
      exact (Nat.mul_lt_mul_left hu0).mp h2
    · intro h
      have h2 : u * (5 * min ((j * v) % 20) (20 - (j * v) % 20)) < u * 20 :=
        (Nat.mul_lt_mul_left hu0).mpr h
      have h3 : 5 * (u * min ((j * v) % 20) (20 - (j * v) % 20))
          = u * (5 * min ((j * v) % 20) (20 - (j * v) % 20)) := by ring
      rw [h3]
      exact h2
  rw [mem_badF5]
  exact ⟨fun h => hkey.mp h.2, fun h => ⟨hmlt, hkey.mpr h⟩⟩

/-- **深杀手盖不了 `5 ∤ j` 的影子点**：`4 ∣ v ∧ 5 ∤ v` 时
`(jv) % 20 ∈ {4, 8, 12, 16}`，坏条件 `min < 4` 不成立
（`j ∈ {1, 3, 7}`，omega 逐案）。 -/
theorem not_shadowBad5_of_deep {j v : ℕ} (h4 : 4 ∣ v) (h5 : ¬ 5 ∣ v)
    (hj : j = 1 ∨ j = 3 ∨ j = 7) : ¬ shadowBad5 j v := by
  unfold shadowBad5
  rcases hj with rfl | rfl | rfl <;> omega

/-- **浅杀手盖不了 `j = 5` 影子点**（即 `t = 1 / 4`）：
`¬ 4 ∣ v` 时 `(5v) % 20 ∈ {5, 10, 15}`，坏条件不成立。
这是 k = 0 案的全部内容，且不需要 FC0。 -/
theorem not_shadowBad5_five_of_shallow {v : ℕ} (h : ¬ 4 ∣ v) :
    ¬ shadowBad5 5 v := by
  unfold shadowBad5
  omega

/-- **浅杀手不能同盖 `j = 1, 3, 7` 三个影子点**：`v % 20`
20 格分案——盖 `j = 1` 迫使 `v % 20 ∈ {1, 2, 3, 17, 18, 19}`，
盖 `j = 3` 再迫使 `∈ {1, 19}`，而 `v % 20 ∈ {1, 19}` 时
`(7v) % 20 ∈ {7, 13}`，盖不了 `j = 7`。 -/
theorem not_shadowBad5_137_of_shallow {v : ℕ} (h : ¬ 4 ∣ v) :
    ¬ (shadowBad5 1 v ∧ shadowBad5 3 v ∧ shadowBad5 7 v) := by
  rintro ⟨h1, h3, h7⟩
  unfold shadowBad5 at h1 h3 h7
  set r := v % 20 with hr_def
  have hr : r < 20 := Nat.mod_lt _ (by norm_num)
  have hm1 : (1 * v) % 20 = (1 * r) % 20 := by omega
  have hm3 : (3 * v) % 20 = (3 * r) % 20 := by omega
  have hm7 : (7 * v) % 20 = (7 * r) % 20 := by omega
  have h4 : r % 4 ≠ 0 := by
    have hmod4 : v % 4 = r % 4 := by omega
    have hne : ¬ v % 4 = 0 := by
      rwa [Nat.dvd_iff_mod_eq_zero] at h
    omega
  rw [hm1] at h1
  rw [hm3] at h3
  rw [hm7] at h7
  interval_cases r <;> omega

/-- **两深一浅的覆盖层荒谬**：`W % 20 = 10` 时，两名深杀手
（`4 ∣ ·`、FC0）与一名浅杀手无法覆盖——`m_1, m_3, m_7` 三点
深杀手盖不了、浅杀手独盖不了。 -/
theorem fc0_two_deep_absurd {W a b c : ℕ} (hW20 : W % 20 = 10)
    (ha4 : 4 ∣ a) (hb4 : 4 ∣ b) (hc4 : ¬ 4 ∣ c)
    (ha5 : ¬ 5 ∣ a) (hb5 : ¬ 5 ∣ b)
    (hm1 : ((W / 10) * 1 - 1) / 2 ∈ BadF5 W a
      ∨ ((W / 10) * 1 - 1) / 2 ∈ BadF5 W b
      ∨ ((W / 10) * 1 - 1) / 2 ∈ BadF5 W c)
    (hm3 : ((W / 10) * 3 - 1) / 2 ∈ BadF5 W a
      ∨ ((W / 10) * 3 - 1) / 2 ∈ BadF5 W b
      ∨ ((W / 10) * 3 - 1) / 2 ∈ BadF5 W c)
    (hm7 : ((W / 10) * 7 - 1) / 2 ∈ BadF5 W a
      ∨ ((W / 10) * 7 - 1) / 2 ∈ BadF5 W b
      ∨ ((W / 10) * 7 - 1) / 2 ∈ BadF5 W c) :
    False := by
  have key : ∀ j : ℕ, j = 1 ∨ j = 3 ∨ j = 7 → shadowBad5 j c := by
    intro j hj
    have hjodd : Odd j :=
      Nat.odd_iff.mpr (by rcases hj with rfl | rfl | rfl <;> norm_num)
    have hj20 : j < 20 := by rcases hj with rfl | rfl | rfl <;> norm_num
    have hmj : ((W / 10) * j - 1) / 2 ∈ BadF5 W a
        ∨ ((W / 10) * j - 1) / 2 ∈ BadF5 W b
        ∨ ((W / 10) * j - 1) / 2 ∈ BadF5 W c := by
      rcases hj with rfl | rfl | rfl
      · exact hm1
      · exact hm3
      · exact hm7
    rcases hmj with h | h | h
    · exact absurd ((mem_badF5_shadow hW20 hjodd hj20).mp h)
        (not_shadowBad5_of_deep ha4 ha5 hj)
    · exact absurd ((mem_badF5_shadow hW20 hjodd hj20).mp h)
        (not_shadowBad5_of_deep hb4 hb5 hj)
    · exact (mem_badF5_shadow hW20 hjodd hj20).mp h
  exact not_shadowBad5_137_of_shallow hc4
    ⟨key 1 (Or.inl rfl), key 3 (Or.inr (Or.inl rfl)),
     key 7 (Or.inr (Or.inr rfl))⟩

/-- `deepCount` 在 `W % 4 = 2` 时即 `4 ∣ vᵢ` 的计数
（经 M25 的 t=1 桥 `even_div_gcd_iff`）。 -/
theorem deepCount_eq_four_dvd_count {W v₀ v₁ v₂ : ℕ} (hW4 : W % 4 = 2) :
    deepCount W v₀ v₁ v₂
      = (if 4 ∣ v₀ then 1 else 0) + (if 4 ∣ v₁ then 1 else 0)
        + (if 4 ∣ v₂ then 1 else 0) := by
  have e0 : (if Even (v₀ / v₀.gcd W) then (1 : ℕ) else 0)
      = (if 4 ∣ v₀ then 1 else 0) := by
    by_cases h : Even (v₀ / v₀.gcd W)
    · rw [if_pos h, if_pos ((even_div_gcd_iff hW4).mp h)]
    · rw [if_neg h, if_neg (fun hd => h ((even_div_gcd_iff hW4).mpr hd))]
  have e1 : (if Even (v₁ / v₁.gcd W) then (1 : ℕ) else 0)
      = (if 4 ∣ v₁ then 1 else 0) := by
    by_cases h : Even (v₁ / v₁.gcd W)
    · rw [if_pos h, if_pos ((even_div_gcd_iff hW4).mp h)]
    · rw [if_neg h, if_neg (fun hd => h ((even_div_gcd_iff hW4).mpr hd))]
  have e2 : (if Even (v₂ / v₂.gcd W) then (1 : ℕ) else 0)
      = (if 4 ∣ v₂ then 1 else 0) := by
    by_cases h : Even (v₂ / v₂.gcd W)
    · rw [if_pos h, if_pos ((even_div_gcd_iff hW4).mp h)]
    · rw [if_neg h, if_neg (fun hd => h ((even_div_gcd_iff hW4).mpr hd))]
  unfold deepCount
  rw [e0, e1, e2]

/-- **覆盖层主引理**：FC0 三杀手在 `W % 4 = 2`（连同 `5 ∣ W`）
覆盖对径族时深杀手个数 `∉ {0, 2}`——纯覆盖层结论，
不需要 `K4FailEq` 的方程面，更不需要互异性与假设 (ii)。 -/
theorem fc0_deepCount_not_zero_two_of_cover {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W) (hW4 : W % 4 = 2)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    deepCount W v₀ v₁ v₂ ≠ 0 ∧ deepCount W v₀ v₁ v₂ ≠ 2 := by
  have hW20 : W % 20 = 10 := by
    obtain ⟨m, hm⟩ := h5
    omega
  have h5v : ∀ v : ℕ, ¬ 5 ∣ v.gcd W → ¬ 5 ∣ v :=
    fun v hv h5v => hv (Nat.dvd_gcd h5v h5)
  have hmem : ∀ j : ℕ, Odd j → j < 20 →
      ((W / 10) * j - 1) / 2 ∈ BadF5 W v₀
        ∨ ((W / 10) * j - 1) / 2 ∈ BadF5 W v₁
        ∨ ((W / 10) * j - 1) / 2 ∈ BadF5 W v₂ := by
    intro j hj hj20
    have hlt : ((W / 10) * j - 1) / 2 < W := shadow_pt_lt hW20 hj20
    have hmem : ((W / 10) * j - 1) / 2 ∈ Finset.range W :=
      Finset.mem_range.mpr hlt
    rw [← hcov] at hmem
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hdc := deepCount_eq_four_dvd_count (W := W) (v₀ := v₀)
    (v₁ := v₁) (v₂ := v₂) hW4
  by_cases hd0 : 4 ∣ v₀ <;> by_cases hd1 : 4 ∣ v₁ <;>
    by_cases hd2 : 4 ∣ v₂
  · -- k = 3：本引理不排除（由 fc0_not_all_deep 在主定理中排除）
    rw [hdc, if_pos hd0, if_pos hd1, if_pos hd2]
    norm_num
  · -- k = 2（浅 = v₂）
    exfalso
    exact fc0_two_deep_absurd hW20 hd0 hd1 hd2 (h5v v₀ h0) (h5v v₁ h1)
      (hmem 1 ⟨0, rfl⟩ (by norm_num)) (hmem 3 ⟨1, rfl⟩ (by norm_num))
      (hmem 7 ⟨3, rfl⟩ (by norm_num))
  · -- k = 2（浅 = v₁）
    exfalso
    have hm1 : ((W / 10) * 1 - 1) / 2 ∈ BadF5 W v₀
        ∨ ((W / 10) * 1 - 1) / 2 ∈ BadF5 W v₂
        ∨ ((W / 10) * 1 - 1) / 2 ∈ BadF5 W v₁ := by
      rcases hmem 1 ⟨0, rfl⟩ (by norm_num) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hm3 : ((W / 10) * 3 - 1) / 2 ∈ BadF5 W v₀
        ∨ ((W / 10) * 3 - 1) / 2 ∈ BadF5 W v₂
        ∨ ((W / 10) * 3 - 1) / 2 ∈ BadF5 W v₁ := by
      rcases hmem 3 ⟨1, rfl⟩ (by norm_num) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hm7 : ((W / 10) * 7 - 1) / 2 ∈ BadF5 W v₀
        ∨ ((W / 10) * 7 - 1) / 2 ∈ BadF5 W v₂
        ∨ ((W / 10) * 7 - 1) / 2 ∈ BadF5 W v₁ := by
      rcases hmem 7 ⟨3, rfl⟩ (by norm_num) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    exact fc0_two_deep_absurd hW20 hd0 hd2 hd1 (h5v v₀ h0) (h5v v₂ h2)
      hm1 hm3 hm7
  · -- k = 1
    rw [hdc, if_pos hd0, if_neg hd1, if_neg hd2]
    norm_num
  · -- k = 2（浅 = v₀）
    exfalso
    have hm1 : ((W / 10) * 1 - 1) / 2 ∈ BadF5 W v₁
        ∨ ((W / 10) * 1 - 1) / 2 ∈ BadF5 W v₂
        ∨ ((W / 10) * 1 - 1) / 2 ∈ BadF5 W v₀ := by
      rcases hmem 1 ⟨0, rfl⟩ (by norm_num) with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hm3 : ((W / 10) * 3 - 1) / 2 ∈ BadF5 W v₁
        ∨ ((W / 10) * 3 - 1) / 2 ∈ BadF5 W v₂
        ∨ ((W / 10) * 3 - 1) / 2 ∈ BadF5 W v₀ := by
      rcases hmem 3 ⟨1, rfl⟩ (by norm_num) with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have hm7 : ((W / 10) * 7 - 1) / 2 ∈ BadF5 W v₁
        ∨ ((W / 10) * 7 - 1) / 2 ∈ BadF5 W v₂
        ∨ ((W / 10) * 7 - 1) / 2 ∈ BadF5 W v₀ := by
      rcases hmem 7 ⟨3, rfl⟩ (by norm_num) with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    exact fc0_two_deep_absurd hW20 hd1 hd2 hd0 (h5v v₁ h1) (h5v v₂ h2)
      hm1 hm3 hm7
  · -- k = 1
    rw [hdc, if_neg hd0, if_pos hd1, if_neg hd2]
    norm_num
  · -- k = 1
    rw [hdc, if_neg hd0, if_neg hd1, if_pos hd2]
    norm_num
  · -- k = 0：点 m_5（t = 1/4）无杀手可盖
    exfalso
    rcases hmem 5 ⟨2, rfl⟩ (by norm_num) with h | h | h
    · exact not_shadowBad5_five_of_shallow hd0
        ((mem_badF5_shadow hW20 ⟨2, rfl⟩ (by norm_num)).mp h)
    · exact not_shadowBad5_five_of_shallow hd1
        ((mem_badF5_shadow hW20 ⟨2, rfl⟩ (by norm_num)).mp h)
    · exact not_shadowBad5_five_of_shallow hd2
        ((mem_badF5_shadow hW20 ⟨2, rfl⟩ (by norm_num)).mp h)

/-- **K4-1d-FC0（进展-25 §5 残余命题，本里程碑关闭）**：
`0 < W`、`5 ∣ W`、`W % 4 = 2`、三杀手均 FC0、`K4FailEq`
时深杀手个数恰为 1——特别地 `∉ {0, 2}`（原陈述形状）。
覆盖层给 `∉ {0, 2}`（`fc0_deepCount_not_zero_two_of_cover`），
`= 3` 由 M25 的 `fc0_not_all_deep`（重叠 mod 4 + 鸽笼）排除。
假设 (ii) 与互异性均未使用。 -/
theorem k4_1d_fc0 {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hW4 : W % 4 = 2) (hEq : K4FailEq W v₀ v₁ v₂)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    deepCount W v₀ v₁ v₂ = 1 := by
  have hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W :=
    (antipodal5_fail_iff hW).mpr hEq
  obtain ⟨hn0, hn2⟩ :=
    fc0_deepCount_not_zero_two_of_cover hW h5 hW4 h0 h1 h2 hcov
  have hle : deepCount W v₀ v₁ v₂ ≤ 3 := by
    unfold deepCount
    split_ifs <;> omega
  by_cases h3 : deepCount W v₀ v₁ v₂ = 3
  · exfalso
    unfold deepCount at h3
    have hb : ∀ v : ℕ, (if Even (v / v.gcd W) then (1 : ℕ) else 0) ≤ 1 := by
      intro v
      split_ifs <;> omega
    have hE : ∀ v : ℕ, (if Even (v / v.gcd W) then (1 : ℕ) else 0) = 1
        → Even (v / v.gcd W) := by
      intro v hv
      by_cases h : Even (v / v.gcd W)
      · exact h
      · rw [if_neg h] at hv
        omega
    have h01 : (if Even (v₀ / v₀.gcd W) then (1 : ℕ) else 0) = 1 := by
      have hb0 := hb v₀
      have hb1 := hb v₁
      have hb2 := hb v₂
      omega
    have h11 : (if Even (v₁ / v₁.gcd W) then (1 : ℕ) else 0) = 1 := by
      have hb0 := hb v₀
      have hb1 := hb v₁
      have hb2 := hb v₂
      omega
    have h21 : (if Even (v₂ / v₂.gcd W) then (1 : ℕ) else 0) = 1 := by
      have hb0 := hb v₀
      have hb1 := hb v₁
      have hb2 := hb v₂
      omega
    exact fc0_not_all_deep hW h5 hW4 hEq h0 h1 h2
      (hE v₀ h01) (hE v₁ h11) (hE v₂ h21)
  · omega

/-- **K4-1d-FC0 的 `4 ∣ vᵢ` 计数形状**（进展-25 §5 的
`#{i ∈ {0,1,2} : 4 ∣ vᵢ}` 读法）：同假设下该计数恰为 1。 -/
theorem k4_1d_fc0_four_dvd_count {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ W) (hW4 : W % 4 = 2) (hEq : K4FailEq W v₀ v₁ v₂)
    (h0 : ¬ 5 ∣ v₀.gcd W) (h1 : ¬ 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W) :
    (if 4 ∣ v₀ then 1 else 0) + (if 4 ∣ v₁ then 1 else 0)
      + (if 4 ∣ v₂ then 1 else 0) = 1 := by
  rw [← deepCount_eq_four_dvd_count hW4]
  exact k4_1d_fc0 hW h5 hW4 hEq h0 h1 h2

end LonelyRunner
