/-
# Lonely Runner k=5：G6 救援基础与 W=6 模态类放电（里程碑 42，果实 6）

对应 `进展-42.md`。K4G5 三件套（K4G5 / K4G5Gen / K4G5Fib）的 5→6 移植：

1. **badG6 基数闭式**：网格 `{u/(6W) : 6∤u}`（共 `5W` 个活点，锚自动
   安全）上速度 `v` 的坏集 `badG6 W v`。单位情形
   `badG6_card_of_coprime`（移植 `badG5_card_of_coprime`）与一般情形
   `badG6_card_general`（经 `card_scaled_min_le` 缩放计数，移植
   `badG5_card_general`）：
   `|badG6 W v| = gcd(v,6W)·(2·((W−1)/gcd(v,6W)) + 1)
     − gcd(v,W)·(2·(((W−1)/6)/gcd(v,W)) + 1)`。
   探针 6,160 对参数全量拟合 0 违例（进展-42 §1）。
2. **G6 救援桥**：四杀手坏并集基数 `< 5W` ⟹ 孤独时刻存在
   （`exists_lonely_of_badG6_union_lt`，经 `g6_kill` 放电）。
3. **W=6 模态类放电**：M41 刚性（`w6_modal_rigid` /
   `w6_modal_has_typeB`）+ 杀手类型分类 + mod 36 剩余类有限核查
   （`check6`，10,368 组、探针最小裕量 2）⟹ 模态类孤独点存在
   （`w6_modal_lonely`），收口进展-41 §3 的装配差。
-/

import LonelyRunner.K4G5Gen
import LonelyRunner.K5W6

namespace LonelyRunner

open Finset

/-- G6 网格上速度 `v` 的坏指标集：`u < 6W`、`6 ∤ u`、且 `t = u/(6W)` 处
圆距离 `< 1/6`（整数形式 `min … < W`）。 -/
def badG6 (W v : ℕ) : Finset ℕ :=
  (Finset.range (6 * W)).filter
    (fun u => ¬ 6 ∣ u ∧ min ((u * v) % (6 * W)) (6 * W - (u * v) % (6 * W)) < W)

/-- G6 坏性的「全指标」版（不要求 `6 ∤ u`），计数用。 -/
def badAll6 (W v : ℕ) : Finset ℕ :=
  (Finset.range (6 * W)).filter
    (fun u => min ((u * v) % (6 * W)) (6 * W - (u * v) % (6 * W)) < W)

theorem mem_badG6 {W v u : ℕ} : u ∈ badG6 W v ↔
    u < 6 * W ∧ ¬ 6 ∣ u ∧
      min ((u * v) % (6 * W)) (6 * W - (u * v) % (6 * W)) < W := by
  simp only [badG6, Finset.mem_filter, Finset.mem_range]

theorem mem_badAll6 {W v u : ℕ} : u ∈ badAll6 W v ↔
    u < 6 * W ∧ min ((u * v) % (6 * W)) (6 * W - (u * v) % (6 * W)) < W := by
  simp only [badAll6, Finset.mem_filter, Finset.mem_range]

/-- `(6u' · v) % (6W) = 6 · ((u'v) % W)`。 -/
theorem six_mul_mod_six_mul (u' v W : ℕ) :
    (6 * u' * v) % (6 * W) = 6 * ((u' * v) % W) := by
  have h : (6 * u' * v) = 6 * (u' * v) := by ring
  rw [h, Nat.mul_mod_mul_left]

/-- 坏剩余类集的基数：`min r (6W−r) < W`（`r < 6W`）恰 `2W − 1` 个。 -/
theorem card_bad_residues6 (W : ℕ) (hW : 0 < W) :
    ((Finset.range (6 * W)).filter (fun r => min r (6 * W - r) < W)).card
      = 2 * W - 1 := by
  have hset : (Finset.range (6 * W)).filter (fun r => min r (6 * W - r) < W)
      = Finset.range W ∪ Finset.Ico (5 * W + 1) (6 * W) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ico]
    omega
  rw [hset, Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2
    omega

/-- 化约坏类集 `T₆` 的基数：`6 * min y (W−y) < W`（`y < W`）恰
`2·((W−1)/6) + 1` 个（两端区间 `y ≤ (W−1)/6` 与 `W − y ≤ (W−1)/6`）。 -/
theorem card_T6 (W : ℕ) (hW : 0 < W) :
    ((Finset.range W).filter (fun y => 6 * min y (W - y) < W)).card
      = 2 * ((W - 1) / 6) + 1 := by
  have hset : (Finset.range W).filter (fun y => 6 * min y (W - y) < W)
      = Finset.range ((W - 1) / 6 + 1) ∪ Finset.Ico (W - (W - 1) / 6) W := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ico]
    omega
  rw [hset, Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_range, Finset.mem_Ico] at hy1 hy2
    omega

/-- 单位纤维下全指标坏集的基数：置换不变性 + 坏剩余类计数。 -/
theorem card_badAll6_of_coprime (W v : ℕ) (hW : 0 < W)
    (hv : Nat.Coprime v (6 * W)) :
    (badAll6 W v).card = 2 * W - 1 := by
  have h := card_filter_comp_mul_mod (6 * W) v (by omega) hv
    (fun r => min r (6 * W - r) < W)
  have hshow : (badAll6 W v).card
      = ((Finset.range (6 * W)).filter
          (fun u => min ((u * v) % (6 * W)) (6 * W - (u * v) % (6 * W)) < W)).card :=
    rfl
  rw [hshow, h]
  exact card_bad_residues6 W hW

/-- `6 ∣ u` 纤维的基数（单位情形）：经 `u = 6u'` 与模 `W` 置换化约到 `T₆`。 -/
theorem card_badAll6_filter_dvd (W v : ℕ) (hW : 0 < W)
    (hv : Nat.Coprime v (6 * W)) :
    ((badAll6 W v).filter (fun u => 6 ∣ u)).card = 2 * ((W - 1) / 6) + 1 := by
  classical
  have hvW : Nat.Coprime v W := (Nat.coprime_mul_iff_right.mp hv).2
  have hcard : ((Finset.range W).filter
        (fun u' => 6 * min ((u' * v) % W) (W - (u' * v) % W) < W)).card
      = 2 * ((W - 1) / 6) + 1 := by
    have h := card_filter_comp_mul_mod W v hW hvW
      (fun y => 6 * min y (W - y) < W)
    rw [h]
    exact card_T6 W hW
  rw [← hcard]
  have hmin : ∀ y : ℕ, y ≤ W →
      min (6 * y) (6 * W - 6 * y) = 6 * min y (W - y) := by
    intro y hy
    have hsub : 6 * W - 6 * y = 6 * (W - y) := by omega
    rw [hsub, Nat.mul_min_mul_left]
  apply Finset.card_bij' (fun u _ => u / 6) (fun u' _ => 6 * u')
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact Nat.mul_div_cancel' hu.2
  · intro u' _
    show (6 * u') / 6 = u'
    omega
  · intro u hu
    rw [Finset.mem_filter, mem_badAll6] at hu
    rw [Finset.mem_filter, Finset.mem_range]
    obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
    obtain ⟨u', rfl⟩ := hu3
    have hdiv : (6 * u') / 6 = u' := by omega
    rw [hdiv]
    have hu'W : u' < W := by omega
    refine ⟨hu'W, ?_⟩
    have hmod := six_mul_mod_six_mul u' v W
    rw [hmod] at hu2
    rw [hmin _ (le_of_lt (Nat.mod_lt _ hW))] at hu2
    exact hu2
  · intro u' hu'
    rw [Finset.mem_filter, Finset.mem_range] at hu'
    rw [Finset.mem_filter, mem_badAll6]
    obtain ⟨hu1, hu2⟩ := hu'
    refine ⟨⟨by omega, ?_⟩, ⟨u', rfl⟩⟩
    have hmod := six_mul_mod_six_mul u' v W
    rw [hmod, hmin _ (le_of_lt (Nat.mod_lt _ hW))]
    exact hu2

/-- **G6 单位纤维闭式**：`Nat.Coprime v (6W)` 时
`|badG6 W v| = 2W − 2 − 2·((W−1)/6)`。 -/
theorem badG6_card_of_coprime (W v : ℕ) (hW : 0 < W)
    (hv : Nat.Coprime v (6 * W)) :
    (badG6 W v).card = 2 * W - 2 - 2 * ((W - 1) / 6) := by
  classical
  have h1 := card_badAll6_of_coprime W v hW hv
  have h2 := card_badAll6_filter_dvd W v hW hv
  have h3 := Finset.card_filter_add_card_filter_not
    (s := badAll6 W v) (fun u => 6 ∣ u)
  have h4 : (badAll6 W v).filter (fun u => ¬ 6 ∣ u) = badG6 W v := by
    ext u
    simp only [Finset.mem_filter, mem_badAll6, mem_badG6, Finset.mem_range]
    tauto
  rw [h4] at h3
  omega

/-- 界 1（N=6）：`2·((W−1)/d) + 1 ≤ 6W/d`，其中 `d = gcd v (6W)`。 -/
theorem bound_main6 (W v : ℕ) (hW : 0 < W) :
    2 * ((W - 1) / Nat.gcd v (6 * W)) + 1 ≤ 6 * W / Nat.gcd v (6 * W) := by
  set d := Nat.gcd v (6 * W) with hd_def
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right v (by omega)
  have hdM : d * (6 * W / d) = 6 * W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v (6 * W))
  have hq : d * ((W - 1) / d) ≤ W - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  by_cases hcase : (W - 1) / d = 0
  · rw [hcase]
    have hpos : 0 < 6 * W / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right v (6 * W)))
        hdpos
    omega
  · have hqpos : 1 ≤ (W - 1) / d := Nat.pos_of_ne_zero hcase
    have hdle : d ≤ W - 1 := by
      have h2 := mul_le_mul (le_refl d) hqpos (Nat.zero_le 1) (Nat.zero_le d)
      rw [Nat.mul_one] at h2
      exact le_trans h2 hq
    have key : d * (2 * ((W - 1) / d) + 1) ≤ d * (6 * W / d) := by
      rw [hdM]
      have e : d * (2 * ((W - 1) / d) + 1)
          = 2 * (d * ((W - 1) / d)) + d := by ring
      rw [e]
      omega
    exact Nat.le_of_mul_le_mul_left key hdpos

/-- 界 2（N=6）：`2·(((W−1)/6)/d₂) + 1 ≤ W/d₂`，其中 `d₂ = gcd v W`。 -/
theorem bound_fiber6 (W v : ℕ) (hW : 0 < W) :
    2 * (((W - 1) / 6) / Nat.gcd v W) + 1 ≤ W / Nat.gcd v W := by
  set d₂ := Nat.gcd v W with hd₂_def
  set Q := (W - 1) / 6 with hQ_def
  have hdpos : 0 < d₂ := Nat.gcd_pos_of_pos_right v hW
  have hdM : d₂ * (W / d₂) = W := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
  have hq : d₂ * (Q / d₂) ≤ Q := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hQ : Q * 6 ≤ W - 1 := Nat.div_mul_le_self _ _
  by_cases hcase : Q / d₂ = 0
  · rw [hcase]
    have hpos : 0 < W / d₂ :=
      Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v W)) hdpos
    omega
  · have hqpos : 1 ≤ Q / d₂ := Nat.pos_of_ne_zero hcase
    have hdle : d₂ ≤ Q := by
      have h2 := mul_le_mul (le_refl d₂) hqpos (Nat.zero_le 1) (Nat.zero_le d₂)
      rw [Nat.mul_one] at h2
      exact le_trans h2 hq
    have key : d₂ * (2 * (Q / d₂) + 1) ≤ d₂ * (W / d₂) := by
      rw [hdM]
      have e : d₂ * (2 * (Q / d₂) + 1) = 2 * (d₂ * (Q / d₂)) + d₂ := by ring
      rw [e]
      omega
    exact Nat.le_of_mul_le_mul_left key hdpos

/-- **G6 一般闭式之一**：全指标坏集的一般闭式（`gcd` 任意）。 -/
theorem card_badAll6_general (W v : ℕ) (hW : 0 < W) :
    (badAll6 W v).card
      = Nat.gcd v (6 * W) * (2 * ((W - 1) / Nat.gcd v (6 * W)) + 1) := by
  classical
  have h := card_scaled_min_le (6 * W) v (W - 1) (by omega)
    (bound_main6 W v hW)
  have hset : badAll6 W v = (Finset.range (6 * W)).filter
      (fun u => min ((u * v) % (6 * W)) (6 * W - (u * v) % (6 * W))
        ≤ W - 1) := by
    ext u
    simp only [mem_badAll6, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hset]
  exact h

/-- **G6 一般闭式之二**：`6 ∣ u` 纤维的一般闭式（`gcd` 任意）。
纤维经 `u = 6u'` 化约为模 `W`、阈值 `(W−1)/6` 的缩放计数。 -/
theorem card_badAll6_filter_dvd_general (W v : ℕ) (hW : 0 < W) :
    ((badAll6 W v).filter (fun u => 6 ∣ u)).card
      = Nat.gcd v W * (2 * (((W - 1) / 6) / Nat.gcd v W) + 1) := by
  classical
  have hstep : ((badAll6 W v).filter (fun u => 6 ∣ u)).card
      = ((Finset.range W).filter
          (fun u' => min ((u' * v) % W) (W - (u' * v) % W)
            ≤ (W - 1) / 6)).card := by
    have hmin : ∀ y : ℕ, y ≤ W →
        min (6 * y) (6 * W - 6 * y) = 6 * min y (W - y) := by
      intro y hy
      have hsub : 6 * W - 6 * y = 6 * (W - y) := by omega
      rw [hsub, Nat.mul_min_mul_left]
    apply Finset.card_bij' (fun u _ => u / 6) (fun u' _ => 6 * u')
    · intro u hu
      rw [Finset.mem_filter] at hu
      exact Nat.mul_div_cancel' hu.2
    · intro u' _
      show (6 * u') / 6 = u'
      omega
    · intro u hu
      rw [Finset.mem_filter, mem_badAll6] at hu
      rw [Finset.mem_filter, Finset.mem_range]
      obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
      obtain ⟨u', rfl⟩ := hu3
      have hdiv : (6 * u') / 6 = u' := by omega
      rw [hdiv]
      have hu'W : u' < W := by omega
      refine ⟨hu'W, ?_⟩
      have hmod := six_mul_mod_six_mul u' v W
      rw [hmod] at hu2
      rw [hmin _ (le_of_lt (Nat.mod_lt _ hW))] at hu2
      omega
    · intro u' hu'
      rw [Finset.mem_filter, Finset.mem_range] at hu'
      rw [Finset.mem_filter, mem_badAll6]
      obtain ⟨hu1, hu2⟩ := hu'
      refine ⟨⟨by omega, ?_⟩, ⟨u', rfl⟩⟩
      have hmod := six_mul_mod_six_mul u' v W
      rw [hmod, hmin _ (le_of_lt (Nat.mod_lt _ hW))]
      omega
  rw [hstep]
  exact card_scaled_min_le W v ((W - 1) / 6) hW (bound_fiber6 W v hW)

/-- **G6 一般闭式（主结果）**：对一切 `W ≥ 1` 与一切 `v`，
`|badG6 W v| = gcd(v,6W)·(2·((W−1)/gcd(v,6W)) + 1)
  − gcd(v,W)·(2·(((W−1)/6)/gcd(v,W)) + 1)`。
`gcd = 1` 时退化为单位纤维闭式 `2W − 2 − 2·((W−1)/6)`。 -/
theorem badG6_card_general (W v : ℕ) (hW : 0 < W) :
    (badG6 W v).card
      = Nat.gcd v (6 * W) * (2 * ((W - 1) / Nat.gcd v (6 * W)) + 1)
        - Nat.gcd v W * (2 * (((W - 1) / 6) / Nat.gcd v W) + 1) := by
  classical
  have h1 := card_badAll6_general W v hW
  have h2 := card_badAll6_filter_dvd_general W v hW
  have h3 := Finset.card_filter_add_card_filter_not
    (s := badAll6 W v) (fun u => 6 ∣ u)
  have h4 : (badAll6 W v).filter (fun u => ¬ 6 ∣ u) = badG6 W v := by
    ext u
    simp only [Finset.mem_filter, mem_badAll6, mem_badG6]
    tauto
  rw [h4] at h3
  omega

/-- G6 指标全集的基数：`{u < 6W : 6 ∤ u}` 恰 `5W` 个。 -/
theorem card_g6_index (W : ℕ) (hW : 0 < W) :
    ((Finset.range (6 * W)).filter (fun u => ¬ 6 ∣ u)).card = 5 * W := by
  classical
  have himg : (Finset.range (6 * W)).filter (fun u => 6 ∣ u)
      = (Finset.range W).image (fun j => 6 * j) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, ⟨j, rfl⟩⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, ⟨j, rfl⟩⟩
  have hcardimg : ((Finset.range W).image (fun j => 6 * j)).card = W := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ hab
    simp only [] at hab
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : (0:ℕ) < 6) hab
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.range (6 * W)) (fun u => 6 ∣ u)
  rw [himg, hcardimg] at h3
  simp only [Finset.card_range] at h3
  omega

private theorem two_mul_mod6 (x W : ℕ) (hW : 0 < W) :
    (2 * x) % (12 * W) = 2 * (x % (6 * W)) := by
  have key : 2 * x = 2 * (x % (6 * W)) + (12 * W) * (x / (6 * W)) := by
    conv_lhs => rw [← Nat.div_add_mod x (6 * W)]
    ring
  rw [key, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by
    have h := Nat.mod_lt x (show 0 < 6 * W by omega)
    omega)

private theorem min_two_mul6 (r W : ℕ) :
    min (2 * r) (12 * W - 2 * r) = 2 * min r (6 * W - r) := by
  rcases min_choice r (6 * W - r) with h | h
  · have hle : r ≤ 6 * W - r := by
      have h2 := min_le_right r (6 * W - r)
      omega
    rw [h, min_eq_left (show 2 * r ≤ 12 * W - 2 * r by omega)]
  · have hle : 6 * W - r ≤ r := by
      have h2 := min_le_left r (6 * W - r)
      omega
    rw [h, min_eq_right (show 12 * W - 2 * r ≤ 2 * r by omega)]
    omega

/-- **G6 距离桥**：整数条件 `W ≤ min ((u·v) % 6W) (6W − …)` 给出候选时刻
`t = u/(6W)` 处速度 `v` 的圆距离 `≥ 1/6`（`g5_kill` 的 5→6 移植）。 -/
theorem g6_kill {W v u : ℕ} (hW : 0 < W)
    (h : W ≤ min ((u * v) % (6 * W)) (6 * W - (u * v) % (6 * W))) :
    dist ((((u : ℝ) / ((6 * W : ℕ) : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0
      ≥ 1 / ((6 : ℕ) : ℝ) := by
  have hcast : ((2 * u : ℕ) : ℝ) / ((2 * (6 * W) : ℕ) : ℝ)
      = (u : ℝ) / ((6 * W : ℕ) : ℝ) := by
    have h1 : ((2 * (6 * W) : ℕ) : ℝ) = 2 * ((6 * W : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((2 * u : ℕ) : ℝ) = 2 * (u : ℝ) := by push_cast; ring
    have h3 : ((6 * W : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show 6 * W ≠ 0 by omega)
    rw [h1, h2, mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num)]
  have hbridge := (dist_candidate_ge_iff (2 * u) v (6 * W) 6 (by omega)
    (by norm_num)).mpr (by
    have e1 : 2 * (6 * W) = 12 * W := by ring
    have e2 : (2 * u) * v = 2 * (u * v) := by ring
    rw [e1, e2, two_mul_mod6 _ _ hW, min_two_mul6]
    omega)
  rwa [hcast] at hbridge

/-- **G6 救援桥（一般 `W`）**：四杀手 G6 坏点并集基数 `< 5W` ⟹ 存在
`t ≥ 0` 使锚（速度 `W`）与四杀手在 `t` 处圆距离都 `≥ 1/6`。 -/
theorem exists_lonely_of_badG6_union_lt (W v₀ v₁ v₂ v₃ : ℕ) (hW : 0 < W)
    (h : (badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃).card < 5 * W) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
  classical
  have hsub : badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃
      ⊆ (Finset.range (6 * W)).filter (fun u => ¬ 6 ∣ u) := by
    intro u hu
    simp only [Finset.mem_union] at hu
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hu with ((h0 | h1) | h2) | h3
    · rw [mem_badG6] at h0; exact ⟨h0.1, h0.2.1⟩
    · rw [mem_badG6] at h1; exact ⟨h1.1, h1.2.1⟩
    · rw [mem_badG6] at h2; exact ⟨h2.1, h2.2.1⟩
    · rw [mem_badG6] at h3; exact ⟨h3.1, h3.2.1⟩
  have hcardG := card_g6_index W hW
  obtain ⟨u, huG, huU⟩ :
      ∃ u ∈ (Finset.range (6 * W)).filter (fun u => ¬ 6 ∣ u),
        u ∉ (badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃) := by
    by_contra hcon
    push_neg at hcon
    have hle := Finset.card_le_card (s := (Finset.range (6 * W)).filter
      (fun u => ¬ 6 ∣ u)) (t := badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃)
      (fun u hu => hcon u hu)
    omega
  rw [Finset.mem_filter, Finset.mem_range] at huG
  obtain ⟨hu6W, hu6⟩ := huG
  have hu0 : u ∉ badG6 W v₀ :=
    fun hh => huU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hh)))
  have hu1 : u ∉ badG6 W v₁ :=
    fun hh => huU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hh)))
  have hu2 : u ∉ badG6 W v₂ :=
    fun hh => huU (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
  have hu3 : u ∉ badG6 W v₃ :=
    fun hh => huU (Finset.mem_union_right _ hh)
  have key : ∀ v : ℕ, u ∉ badG6 W v →
      W ≤ min ((u * v) % (6 * W)) (6 * W - (u * v) % (6 * W)) := by
    intro v hv
    rw [mem_badG6] at hv
    push_neg at hv
    exact hv hu6W hu6
  have hanchor : W ≤ min ((u * W) % (6 * W)) (6 * W - (u * W) % (6 * W)) := by
    have hmod : (u * W) % (6 * W) = W * (u % 6) := by
      have e1 : u * W = W * u := by ring
      have e2 : (6 : ℕ) * W = W * 6 := by ring
      rw [e1, e2, Nat.mul_mod_mul_left]
    have hu6' : u % 6 ≠ 0 := fun h0 => hu6 (Nat.dvd_of_mod_eq_zero h0)
    have hge : 1 ≤ u % 6 := Nat.pos_of_ne_zero hu6'
    have hlt : u % 6 < 6 := Nat.mod_lt u (by norm_num)
    rw [hmod]
    interval_cases h : u % 6 <;> (apply le_min <;> omega)
  refine ⟨(u : ℝ) / ((6 * W : ℕ) : ℝ), by positivity,
    g6_kill hW hanchor, g6_kill hW (key v₀ hu0), g6_kill hW (key v₁ hu1),
    g6_kill hW (key v₂ hu2), g6_kill hW (key v₃ hu3)⟩

/-! ## W = 6 模态类放电：类型分类 + mod 36 剩余类有限核查 -/

/-- `gcd (v % 36) m = gcd v m`（`m ∣ 36` 时）：两边互整除。 -/
private theorem gcd_mod36 (v m : ℕ) (hm : m ∣ 36) : (v % 36).gcd m = v.gcd m := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : (v % 36).gcd m ∣ v % 36 := Nat.gcd_dvd_left _ _
      have h2 : (v % 36).gcd m ∣ m := Nat.gcd_dvd_right _ _
      have h3 : (v % 36).gcd m ∣ 36 * (v / 36) :=
        dvd_mul_of_dvd_left (dvd_trans h2 hm) _
      have h5 : (v % 36).gcd m ∣ 36 * (v / 36) + v % 36 := Nat.dvd_add h3 h1
      rwa [Nat.div_add_mod] at h5
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · have h1 : v.gcd m ∣ v := Nat.gcd_dvd_left _ _
      have h2 : v.gcd m ∣ m := Nat.gcd_dvd_right _ _
      have h3 : v.gcd m ∣ 36 * (v / 36) :=
        dvd_mul_of_dvd_left (dvd_trans h2 hm) _
      have h6 : v % 36 = v - 36 * (v / 36) := by
        have h := Nat.div_add_mod v 36
        omega
      rw [h6]
      exact Nat.dvd_sub h1 h3
    · exact Nat.gcd_dvd_right _ _

/-- **类型分类（空杀手）**：`BadF6 6 v = ∅` ⟹ E 型
（`g = 3`，或 `g = 2 ∧ v'` 奇）——由 `killer_six_cases` 的
`g·e = −12` 分支与单杀手案表读出。 -/
theorem type_empty_of_badF6_eq_empty {v : ℕ} (hv : ¬ 6 ∣ v)
    (he : BadF6 6 v = ∅) :
    v.gcd 6 = 3 ∨ (v.gcd 6 = 2 ∧ Odd (v / v.gcd 6)) := by
  rcases killer_six_cases hv with ⟨hge, hcard⟩ | ⟨hge, -⟩
  · rw [he] at hcard
    simp at hcard
  · rcases gcd_six_cases v with hg | hg | hg | hg
    · have h := e6Of_six_of_gcd_eq_one hg
      rw [hg, h] at hge
      norm_num at hge
    · rcases Nat.even_or_odd (v / v.gcd 6) with hev | hodd
      · have h := e6Of_six_of_gcd_eq_two_even hg hev
        rw [hg, h] at hge
        norm_num at hge
      · exact Or.inr ⟨hg, hodd⟩
    · exact Or.inl hg
    · exfalso
      apply hv
      have h := Nat.gcd_dvd_left v 6
      rw [hg] at h
      exact h

/-- **类型分类（覆盖杀手）**：`|BadF6 6 v| = 2` ⟹ A 型或 B 型
（`g = 1`，或 `g = 2 ∧ v'` 偶）——`killer_six_cases` 的 `g·e = 0` 分支。 -/
theorem type_cover_of_badF6_card_two {v : ℕ} (hv : ¬ 6 ∣ v)
    (hcard : (BadF6 6 v).card = 2) :
    v.gcd 6 = 1 ∨ (v.gcd 6 = 2 ∧ Even (v / v.gcd 6)) := by
  rcases killer_six_cases hv with ⟨hge, -⟩ | ⟨hge, he⟩
  · rcases gcd_six_cases v with hg | hg | hg | hg
    · exact Or.inl hg
    · rcases Nat.even_or_odd (v / v.gcd 6) with hev | hodd
      · exact Or.inr ⟨hg, hev⟩
      · have h := e6Of_six_of_gcd_eq_two_odd hg hodd
        rw [hg, h] at hge
        norm_num at hge
    · have h := e6Of_six_of_gcd_eq_three hg
      rw [hg, h] at hge
      norm_num at hge
    · exfalso
      apply hv
      have h := Nat.gcd_dvd_left v 6
      rw [hg] at h
      exact h
  · rw [he] at hcard
    simp at hcard

/-- A 型剩余类（mod 36）：与 36 互素的 12 个。 -/
def resA36 : List ℕ := (List.range 36).filter (fun r => decide (r.gcd 36 = 1))

/-- B 型剩余类（mod 36）：`g = 2 ∧ r % 4 = 0` 的 6 个。 -/
def resB36 : List ℕ :=
  (List.range 36).filter (fun r => decide (r.gcd 6 = 2 ∧ r % 4 = 0))

/-- E 型剩余类（mod 36）：`g = 3` 或 `g = 2 ∧ r % 4 = 2` 的 12 个。 -/
def resE36 : List ℕ :=
  (List.range 36).filter
    (fun r => decide (r.gcd 6 = 3 ∨ (r.gcd 6 = 2 ∧ r % 4 = 2)))

theorem mem_resA36 {v : ℕ} (h : v.gcd 6 = 1) : v % 36 ∈ resA36 := by
  have hc : Nat.Coprime v 36 := by
    have h2 := (show Nat.Coprime v 6 from h).pow_right 2
    norm_num at h2
    exact h2
  rw [resA36, List.mem_filter]
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
  simp only [decide_eq_true_eq]
  rw [gcd_mod36 v 36 (dvd_refl 36)]
  exact hc

theorem mem_resB36 {v : ℕ} (h : v.gcd 6 = 2) (he : Even (v / v.gcd 6)) :
    v % 36 ∈ resB36 := by
  have h2v : 2 ∣ v := by
    have hd := Nat.gcd_dvd_left v 6
    rw [h] at hd
    exact hd
  have hveq : v / 2 * 2 = v := Nat.div_mul_cancel h2v
  rw [h] at he
  obtain ⟨k, hk⟩ := he
  rw [resB36, List.mem_filter]
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
  simp only [decide_eq_true_eq]
  refine ⟨by rw [gcd_mod36 v 6 (by norm_num)]; exact h, ?_⟩
  rw [Nat.mod_mod_of_dvd v (show 4 ∣ 36 by norm_num)]
  omega

theorem mem_resE36 {v : ℕ}
    (h : v.gcd 6 = 3 ∨ (v.gcd 6 = 2 ∧ Odd (v / v.gcd 6))) :
    v % 36 ∈ resE36 := by
  rw [resE36, List.mem_filter]
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
  simp only [decide_eq_true_eq]
  rcases h with hg | ⟨hg, ho⟩
  · exact Or.inl (by rw [gcd_mod36 v 6 (by norm_num)]; exact hg)
  · refine Or.inr ⟨by rw [gcd_mod36 v 6 (by norm_num)]; exact hg, ?_⟩
    have h2v : 2 ∣ v := by
      have hd := Nat.gcd_dvd_left v 6
      rw [hg] at hd
      exact hd
    have hveq : v / 2 * 2 = v := Nat.div_mul_cancel h2v
    rw [hg] at ho
    obtain ⟨k, hk⟩ := ho
    rw [Nat.mod_mod_of_dvd v (show 4 ∣ 36 by norm_num)]
    omega

/-- G6 网格上四名杀手残差 `e a1 a2 b` 在指标 `u` 处的好性 Bool 判定：
`6 ∤ u`（锚安全）且每名杀手的圆距离 `≥ 1/6`（整数形式
`6 ≤ min ((u·x) % 36) (36 − (u·x) % 36)`）。 -/
def g6Good (e a1 a2 b u : ℕ) : Bool :=
  decide (¬ 6 ∣ u)
    && decide (6 ≤ min ((u * e) % 36) (36 - (u * e) % 36))
    && decide (6 ≤ min ((u * a1) % 36) (36 - (u * a1) % 36))
    && decide (6 ≤ min ((u * a2) % 36) (36 - (u * a2) % 36))
    && decide (6 ≤ min ((u * b) % 36) (36 - (u * b) % 36))

theorem g6Good_iff {e a1 a2 b u : ℕ} (h : g6Good e a1 a2 b u = true) :
    ¬ 6 ∣ u ∧ 6 ≤ min ((u * e) % 36) (36 - (u * e) % 36)
      ∧ 6 ≤ min ((u * a1) % 36) (36 - (u * a1) % 36)
      ∧ 6 ≤ min ((u * a2) % 36) (36 - (u * a2) % 36)
      ∧ 6 ≤ min ((u * b) % 36) (36 - (u * b) % 36) := by
  simp only [g6Good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **W = 6 模态类有限核查**：每个 `(E, A, A, B)` 型剩余类组合在
G6 网格上都有孤独点（内核判定；探针同口径全量 10,368 组、
最小裕量 2，进展-42 §1）。 -/
def check6 : Bool :=
  resE36.all (fun e => resA36.all (fun a1 => resA36.all (fun a2 =>
    resB36.all (fun b => (List.range 36).any (fun u => g6Good e a1 a2 b u)))))

set_option maxHeartbeats 0 in
theorem check6_eq : check6 = true := by decide

theorem g6_exists_of_check6 {e a1 a2 b : ℕ} (he : e ∈ resE36)
    (ha1 : a1 ∈ resA36) (ha2 : a2 ∈ resA36) (hb : b ∈ resB36) :
    ∃ u : ℕ, u < 36 ∧ ¬ 6 ∣ u
      ∧ 6 ≤ min ((u * e) % 36) (36 - (u * e) % 36)
      ∧ 6 ≤ min ((u * a1) % 36) (36 - (u * a1) % 36)
      ∧ 6 ≤ min ((u * a2) % 36) (36 - (u * a2) % 36)
      ∧ 6 ≤ min ((u * b) % 36) (36 - (u * b) % 36) := by
  have h : resE36.all (fun e => resA36.all (fun a1 => resA36.all (fun a2 =>
      resB36.all (fun b => (List.range 36).any (fun u => g6Good e a1 a2 b u)))))
      = true := check6_eq
  rw [List.all_eq_true] at h
  specialize h e he
  rw [List.all_eq_true] at h
  specialize h a1 ha1
  rw [List.all_eq_true] at h
  specialize h a2 ha2
  rw [List.all_eq_true] at h
  specialize h b hb
  rw [List.any_eq_true] at h
  obtain ⟨u, hu, hu2⟩ := h
  rw [List.mem_range] at hu
  have hg := g6Good_iff hu2
  exact ⟨u, hu, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩

/-- 残差转移：`(u·v) % 36` 只依赖 `v % 36`。 -/
private theorem mul_mod36_of_mod36 (u v : ℕ) :
    (u * v) % 36 = (u * (v % 36)) % 36 := by
  have h1 : (u * (v % 36)) % 36 = ((u % 36) * (v % 36)) % 36 := by
    rw [Nat.mul_mod, Nat.mod_mod]
  rw [h1]
  exact Nat.mul_mod u v 36

/-- **模态类放电（类型序形）**：四名速度分属 E / A / A / B 型
（以 mod 36 剩余类为据）时，G6 网格孤独点给出真实孤独时刻：
锚 `6` 与四名速度在 `t` 处距离皆 `≥ 1/6`。 -/
theorem w6_modal_lonely_of_types {e a1 a2 b : ℕ}
    (he : e % 36 ∈ resE36) (ha1 : a1 % 36 ∈ resA36) (ha2 : a2 % 36 ∈ resA36)
    (hb : b % 36 ∈ resB36) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((6 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (e : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (a1 : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (a2 : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (b : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
  obtain ⟨u, hu36, hu6, hge, hga1, hga2, hgb⟩ :=
    g6_exists_of_check6 he ha1 ha2 hb
  have key : ∀ x : ℕ, 6 ≤ min ((u * (x % 36)) % 36) (36 - (u * (x % 36)) % 36) →
      6 ≤ min ((u * x) % 36) (36 - (u * x) % 36) := by
    intro x hx
    rwa [← mul_mod36_of_mod36] at hx
  have hanchor : 6 ≤ min ((u * 6) % 36) (36 - (u * 6) % 36) := by
    have hmod : (u * 6) % 36 = 6 * (u % 6) := by
      have h := six_mul_mod_six_mul u 1 6
      simp only [Nat.mul_one] at h
      have e1 : (6 : ℕ) * 6 = 36 := by norm_num
      rw [e1] at h
      have e2 : u * 6 = 6 * u := by ring
      rw [e2]
      exact h
    have hu6' : u % 6 ≠ 0 := fun h0 => hu6 (Nat.dvd_of_mod_eq_zero h0)
    have hge : 1 ≤ u % 6 := Nat.pos_of_ne_zero hu6'
    have hlt : u % 6 < 6 := Nat.mod_lt u (by norm_num)
    have hmin6 : min (6 * (u % 6)) (36 - 6 * (u % 6))
        = 6 * min (u % 6) (6 - u % 6) := by
      have hsub : 36 - 6 * (u % 6) = 6 * (6 - u % 6) := by omega
      rw [hsub, Nat.mul_min_mul_left]
    rw [hmod, hmin6]
    have hmin1 : 1 ≤ min (u % 6) (6 - u % 6) := by omega
    omega
  refine ⟨(u : ℝ) / ((6 * 6 : ℕ) : ℝ), by positivity,
    g6_kill (show (0:ℕ) < 6 by norm_num) hanchor,
    g6_kill (show (0:ℕ) < 6 by norm_num) (key e hge),
    g6_kill (show (0:ℕ) < 6 by norm_num) (key a1 hga1),
    g6_kill (show (0:ℕ) < 6 by norm_num) (key a2 hga2),
    g6_kill (show (0:ℕ) < 6 by norm_num) (key b hgb)⟩

/-- 两两不交 + 基数 2 ⟹ 坏集不等（`w6_modal_rigid` 内部论证的独立版）。 -/
private theorem badF6_ne_of_disjoint_card_two {x y : ℕ}
    (hxy : (BadF6 6 x ∩ BadF6 6 y).card = 0) (hx : (BadF6 6 x).card = 2) :
    BadF6 6 x ≠ BadF6 6 y := by
  intro heq
  have hy : (BadF6 6 y).card = 2 := heq ▸ hx
  rw [heq, Finset.inter_self] at hxy
  omega

/-- **A 型判定**：覆盖杀手 `x` 若与已知 B 型杀手 `b`（坏集 `{1,4}`）
坏集不等，则 `x` 是 A 型——否则 `x` 亦为 B 型、坏集同为 `{1,4}`。 -/
theorem mem_resA36_of_cover {x b : ℕ} (hx : ¬ 6 ∣ x)
    (hcard : (BadF6 6 x).card = 2)
    (hb : b.gcd 6 = 2 ∧ Even (b / b.gcd 6) ∧ BadF6 6 b = {1, 4})
    (hne : BadF6 6 x ≠ BadF6 6 b) :
    x % 36 ∈ resA36 := by
  rcases type_cover_of_badF6_card_two hx hcard with hg | ⟨hg, hev⟩
  · exact mem_resA36 hg
  · exfalso
    exact hne (by rw [badF6_six_eq_of_gcd_two_even hg hev, hb.2.2])

/-- **W = 6 模态类放电（主定理，收口进展-41 §3 装配差）**：
`W = 6` 的不交失败构型（四杀手两两不交、并集全覆盖对径族）必有
对径族之外的孤独时刻：`t` 使锚 `6` 与四杀手距离皆 `≥ 1/6`。
路由：算术层定空杀手位置（`w6_disjoint_fail_cases`）+ B 型杀手
存在（`w6_modal_has_typeB`）+ 类型分类定剩余类 + 有限核查
（`check6`）+ G6 距离桥（`g6_kill`）。 -/
theorem w6_modal_lonely {v₀ v₁ v₂ v₃ : ℕ}
    (hv₀ : ¬ 6 ∣ v₀) (hv₁ : ¬ 6 ∣ v₁) (hv₂ : ¬ 6 ∣ v₂) (hv₃ : ¬ 6 ∣ v₃)
    (hfail : BadF6 6 v₀ ∪ BadF6 6 v₁ ∪ BadF6 6 v₂ ∪ BadF6 6 v₃ = Finset.range 6)
    (h01 : (BadF6 6 v₀ ∩ BadF6 6 v₁).card = 0)
    (h02 : (BadF6 6 v₀ ∩ BadF6 6 v₂).card = 0)
    (h03 : (BadF6 6 v₀ ∩ BadF6 6 v₃).card = 0)
    (h12 : (BadF6 6 v₁ ∩ BadF6 6 v₂).card = 0)
    (h13 : (BadF6 6 v₁ ∩ BadF6 6 v₃).card = 0)
    (h23 : (BadF6 6 v₂ ∩ BadF6 6 v₃).card = 0) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((6 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
  have hcases := w6_disjoint_fail_cases hv₀ hv₁ hv₂ hv₃ hfail
    h01 h02 h03 h12 h13 h23
  have hB := w6_modal_has_typeB hv₀ hv₁ hv₂ hv₃ hfail
    h01 h02 h03 h12 h13 h23
  rcases hcases with ⟨he0, hc1, hc2, hc3⟩ | ⟨he1, hc0, hc2, hc3⟩
    | ⟨he2, hc0, hc1, hc3⟩ | ⟨he3, hc0, hc1, hc2⟩
  · -- 空杀手 v₀
    have hE : v₀ % 36 ∈ resE36 :=
      mem_resE36 (type_empty_of_badF6_eq_empty hv₀ he0)
    rcases hB with ⟨hg, hev, hbad⟩ | ⟨hg, hev, hbad⟩ | ⟨hg, hev, hbad⟩
      | ⟨hg, hev, hbad⟩
    · rw [hbad] at he0
      exact absurd he0 (by decide)
    · -- B 杀手 v₁；A 杀手 v₂ v₃
      have hcb : (BadF6 6 v₁).card = 2 := by rw [hbad]; decide
      have hA2 : v₂ % 36 ∈ resA36 := mem_resA36_of_cover hv₂ hc2
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h12 hcb) heq.symm)
      have hA3 : v₃ % 36 ∈ resA36 := mem_resA36_of_cover hv₃ hc3
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h13 hcb) heq.symm)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA2 hA3 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, de, db, da1, da2⟩
    · -- B 杀手 v₂；A 杀手 v₁ v₃
      have hA1 : v₁ % 36 ∈ resA36 := mem_resA36_of_cover hv₁ hc1
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h12 hc1)
      have hcb : (BadF6 6 v₂).card = 2 := by rw [hbad]; decide
      have hA3 : v₃ % 36 ∈ resA36 := mem_resA36_of_cover hv₃ hc3
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h23 hcb) heq.symm)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA1 hA3 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, de, da1, db, da2⟩
    · -- B 杀手 v₃；A 杀手 v₁ v₂
      have hA1 : v₁ % 36 ∈ resA36 := mem_resA36_of_cover hv₁ hc1
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h13 hc1)
      have hA2 : v₂ % 36 ∈ resA36 := mem_resA36_of_cover hv₂ hc2
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h23 hc2)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA1 hA2 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, de, da1, da2, db⟩
  · -- 空杀手 v₁
    have hE : v₁ % 36 ∈ resE36 :=
      mem_resE36 (type_empty_of_badF6_eq_empty hv₁ he1)
    rcases hB with ⟨hg, hev, hbad⟩ | ⟨hg, hev, hbad⟩ | ⟨hg, hev, hbad⟩
      | ⟨hg, hev, hbad⟩
    · -- B 杀手 v₀；A 杀手 v₂ v₃
      have hcb : (BadF6 6 v₀).card = 2 := by rw [hbad]; decide
      have hA2 : v₂ % 36 ∈ resA36 := mem_resA36_of_cover hv₂ hc2
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h02 hcb) heq.symm)
      have hA3 : v₃ % 36 ∈ resA36 := mem_resA36_of_cover hv₃ hc3
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h03 hcb) heq.symm)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA2 hA3 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, db, de, da1, da2⟩
    · rw [hbad] at he1
      exact absurd he1 (by decide)
    · -- B 杀手 v₂；A 杀手 v₀ v₃
      have hA0 : v₀ % 36 ∈ resA36 := mem_resA36_of_cover hv₀ hc0
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h02 hc0)
      have hcb : (BadF6 6 v₂).card = 2 := by rw [hbad]; decide
      have hA3 : v₃ % 36 ∈ resA36 := mem_resA36_of_cover hv₃ hc3
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h23 hcb) heq.symm)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA0 hA3 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, da1, de, db, da2⟩
    · -- B 杀手 v₃；A 杀手 v₀ v₂
      have hA0 : v₀ % 36 ∈ resA36 := mem_resA36_of_cover hv₀ hc0
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h03 hc0)
      have hA2 : v₂ % 36 ∈ resA36 := mem_resA36_of_cover hv₂ hc2
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h23 hc2)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA0 hA2 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, da1, de, da2, db⟩
  · -- 空杀手 v₂
    have hE : v₂ % 36 ∈ resE36 :=
      mem_resE36 (type_empty_of_badF6_eq_empty hv₂ he2)
    rcases hB with ⟨hg, hev, hbad⟩ | ⟨hg, hev, hbad⟩ | ⟨hg, hev, hbad⟩
      | ⟨hg, hev, hbad⟩
    · -- B 杀手 v₀；A 杀手 v₁ v₃
      have hcb : (BadF6 6 v₀).card = 2 := by rw [hbad]; decide
      have hA1 : v₁ % 36 ∈ resA36 := mem_resA36_of_cover hv₁ hc1
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h01 hcb) heq.symm)
      have hA3 : v₃ % 36 ∈ resA36 := mem_resA36_of_cover hv₃ hc3
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h03 hcb) heq.symm)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA1 hA3 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, db, da1, de, da2⟩
    · -- B 杀手 v₁；A 杀手 v₀ v₃
      have hA0 : v₀ % 36 ∈ resA36 := mem_resA36_of_cover hv₀ hc0
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h01 hc0)
      have hcb : (BadF6 6 v₁).card = 2 := by rw [hbad]; decide
      have hA3 : v₃ % 36 ∈ resA36 := mem_resA36_of_cover hv₃ hc3
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h13 hcb) heq.symm)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA0 hA3 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, da1, db, de, da2⟩
    · rw [hbad] at he2
      exact absurd he2 (by decide)
    · -- B 杀手 v₃；A 杀手 v₀ v₁
      have hA0 : v₀ % 36 ∈ resA36 := mem_resA36_of_cover hv₀ hc0
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h03 hc0)
      have hA1 : v₁ % 36 ∈ resA36 := mem_resA36_of_cover hv₁ hc1
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h13 hc1)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA0 hA1 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, da1, da2, de, db⟩
  · -- 空杀手 v₃
    have hE : v₃ % 36 ∈ resE36 :=
      mem_resE36 (type_empty_of_badF6_eq_empty hv₃ he3)
    rcases hB with ⟨hg, hev, hbad⟩ | ⟨hg, hev, hbad⟩ | ⟨hg, hev, hbad⟩
      | ⟨hg, hev, hbad⟩
    · -- B 杀手 v₀；A 杀手 v₁ v₂
      have hcb : (BadF6 6 v₀).card = 2 := by rw [hbad]; decide
      have hA1 : v₁ % 36 ∈ resA36 := mem_resA36_of_cover hv₁ hc1
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h01 hcb) heq.symm)
      have hA2 : v₂ % 36 ∈ resA36 := mem_resA36_of_cover hv₂ hc2
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h02 hcb) heq.symm)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA1 hA2 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, db, da1, da2, de⟩
    · -- B 杀手 v₁；A 杀手 v₀ v₂
      have hA0 : v₀ % 36 ∈ resA36 := mem_resA36_of_cover hv₀ hc0
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h01 hc0)
      have hcb : (BadF6 6 v₁).card = 2 := by rw [hbad]; decide
      have hA2 : v₂ % 36 ∈ resA36 := mem_resA36_of_cover hv₂ hc2
        ⟨hg, hev, hbad⟩
        (fun heq => (badF6_ne_of_disjoint_card_two h12 hcb) heq.symm)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA0 hA2 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, da1, db, da2, de⟩
    · -- B 杀手 v₂；A 杀手 v₀ v₁
      have hA0 : v₀ % 36 ∈ resA36 := mem_resA36_of_cover hv₀ hc0
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h02 hc0)
      have hA1 : v₁ % 36 ∈ resA36 := mem_resA36_of_cover hv₁ hc1
        ⟨hg, hev, hbad⟩ (badF6_ne_of_disjoint_card_two h12 hc1)
      obtain ⟨t, ht, hanc, de, da1, da2, db⟩ :=
        w6_modal_lonely_of_types hE hA0 hA1 (mem_resB36 hg hev)
      exact ⟨t, ht, hanc, da1, da2, db, de⟩
    · rw [hbad] at he3
      exact absurd he3 (by decide)

end LonelyRunner
