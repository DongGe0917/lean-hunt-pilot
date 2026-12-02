/-
# Lonely Runner — k=5 B1 分支放电（里程碑 49）

对应进展-49.md §4：把 `K5B1C1/C2/C3` 的 12 块有限核查组装为
B1 分支（`K5OvSmall`，装配口径下 `W = 6`）的放电定理：

- 桥：`badRep6_eq_true_iff`（Bool 坏性 ⟺ `BadF6 6` 成员）、
  `cover6B_eq_true_iff`（Bool 覆盖 ⟺ 对径族全覆盖）、
  `badF6_six_mod36`（坏集只依赖杀手 mod 36）、
  `calib6_of_maximal`（正性 + 锚极大性 ⟹ 剩余类口径）；
- 核查组装：`exists_good_of_checkB1From`（单块，仿
  `check_of_wCheckBFrom`）+ `exists_good_of_checkB1`（12 块按
  `a` 的区间分拆合并）；
- 放电：`w6_lonely_of_g6Good`（网格孤独点 ⟹ 实数孤独时刻，
  仿 `w6_modal_lonely_of_types` 的桥身）+ 主定理
  `w6_lonely_of_cover` / `w6_lonely_of_fail6`（K5FailEq 形）。

结论口径与 `w6_modal_lonely` 逐字同形：`t` 使锚 `6` 与四杀手
距离皆 `≥ 1/6`。主定理假设面 = 覆盖 + 每名杀手正性与锚极大性
（`6 ∣ v → v ≤ 6`）——无口径版本已被探针证伪（进展-49 §4），
极大性是装配自带的（锚 = 最大 6 倍数速度），非额外假设。
-/

import LonelyRunner.K5B1C1
import LonelyRunner.K5B1C2
import LonelyRunner.K5B1C3

namespace LonelyRunner

open Finset

/-! ## Bool 桥 -/

/-- Bool 坏性 ⟺ `BadF6 6` 成员资格（`badRep_eq_true_iff` 的 W=6 版）。 -/
theorem badRep6_eq_true_iff {v m : ℕ} (hm : m < 6) :
    badRep6 v m = true ↔ m ∈ BadF6 6 v := by
  rw [mem_badF6]
  constructor
  · intro h
    have h' : badCond6 (2 * 6) (((2 * m + 1) * v) % (2 * 6)) := by
      simpa [badRep6] using h
    exact ⟨hm, h'⟩
  · intro h
    have h' : badCond6 (2 * 6) (((2 * m + 1) * v) % (2 * 6)) := h.2
    simpa [badRep6] using h'

/-- Bool 覆盖 ⟺ 四杀手坏集并集 = 对径族 `range 6`。 -/
theorem cover6B_eq_true_iff {a b c d : ℕ} :
    cover6B a b c d = true ↔
      BadF6 6 a ∪ BadF6 6 b ∪ BadF6 6 c ∪ BadF6 6 d = Finset.range 6 := by
  constructor
  · intro h
    have hall : ∀ m < 6, ((badRep6 a m = true ∨ badRep6 b m = true)
        ∨ badRep6 c m = true) ∨ badRep6 d m = true := by
      intro m hm
      have h' : (List.range 6).all (fun m => badRep6 a m || badRep6 b m
          || badRep6 c m || badRep6 d m) = true := h
      have h2 := List.all_eq_true.mp h' m (List.mem_range.mpr hm)
      simp only [Bool.or_eq_true] at h2
      exact h2
    ext m
    simp only [Finset.mem_range]
    constructor
    · intro hm
      rcases Finset.mem_union.mp hm with h1 | h1
      · rcases Finset.mem_union.mp h1 with h2 | h2
        · rcases Finset.mem_union.mp h2 with h3 | h3
          · exact (mem_badF6.mp h3).1
          · exact (mem_badF6.mp h3).1
        · exact (mem_badF6.mp h2).1
      · exact (mem_badF6.mp h1).1
    · intro hm
      rcases hall m hm with h1 | h1
      · rcases h1 with h1 | h1
        · rcases h1 with h1 | h1
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
              (Or.inl (Finset.mem_union.mpr (Or.inl ((badRep6_eq_true_iff hm).mp h1))))))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
              (Or.inl (Finset.mem_union.mpr (Or.inr ((badRep6_eq_true_iff hm).mp h1))))))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inr ((badRep6_eq_true_iff hm).mp h1))))
      · exact Finset.mem_union.mpr (Or.inr ((badRep6_eq_true_iff hm).mp h1))
  · intro h
    have h' : (List.range 6).all (fun m => badRep6 a m || badRep6 b m
        || badRep6 c m || badRep6 d m) = true := by
      rw [List.all_eq_true]
      intro m hm
      rw [List.mem_range] at hm
      have hmem : m ∈ Finset.range 6 := Finset.mem_range.mpr hm
      rw [← h] at hmem
      simp only [Bool.or_eq_true]
      rcases Finset.mem_union.mp hmem with h1 | h1
      · rcases Finset.mem_union.mp h1 with h2 | h2
        · rcases Finset.mem_union.mp h2 with h3 | h3
          · exact Or.inl (Or.inl (Or.inl ((badRep6_eq_true_iff hm).mpr h3)))
          · exact Or.inl (Or.inl (Or.inr ((badRep6_eq_true_iff hm).mpr h3)))
        · exact Or.inl (Or.inr ((badRep6_eq_true_iff hm).mpr h2))
      · exact Or.inr ((badRep6_eq_true_iff hm).mpr h1)
    exact h'

/-- 坏集只依赖杀手 mod 36（经 mod 12：坏性模数是 `2·6 = 12 ∣ 36`）。 -/
theorem badF6_six_mod36 {v : ℕ} : BadF6 6 (v % 36) = BadF6 6 v := by
  ext m
  have hmod : ((2 * m + 1) * (v % 36)) % (2 * 6)
      = ((2 * m + 1) * v) % (2 * 6) :=
    (show v % 36 ≡ v [MOD 2 * 6] from
      Nat.mod_mod_of_dvd v (by norm_num)).mul_left (2 * m + 1)
  simp only [mem_badF6, hmod]

/-- 正性 + 锚极大性 ⟹ 剩余类满足核查口径 `calib6`。 -/
theorem calib6_of_maximal {x : ℕ} (hx : 0 < x) (hmax : 6 ∣ x → x ≤ 6) :
    calib6 (x % 36) = true := by
  have hmod6 : (x % 36) % 6 = x % 6 := Nat.mod_mod_of_dvd x (by norm_num)
  unfold calib6
  rw [decide_eq_true_eq]
  by_cases h6 : 6 ∣ x
  · right
    have hx6 : x = 6 := by
      have hle := hmax h6
      omega
    rw [hx6]
  · left
    rw [hmod6]
    exact fun h => h6 (Nat.dvd_of_mod_eq_zero h)

/-! ## 核查组装 -/

/-- 单块组装：`checkB1From lo hi = true` ⟹ 区间内口径+覆盖四元组
有网格孤独点（`check_of_wCheckBFrom` 的同款构件）。 -/
theorem exists_good_of_checkB1From {lo hi a b c d : ℕ}
    (h : checkB1From lo hi = true)
    (ha : a < 36) (hlo : lo ≤ a) (hhi : a < hi)
    (hb : b < 36) (hc : c < 36) (hd : d < 36)
    (hca : calib6 a = true) (hcb : calib6 b = true)
    (hcc : calib6 c = true) (hcd : calib6 d = true)
    (hcover : cover6B a b c d = true) :
    ∃ u ∈ List.range 36, g6Good a b c d u = true := by
  have h' : (List.range' lo (hi - lo)).all (fun a => (List.range 36).all
      (fun b => (List.range 36).all (fun c => (List.range 36).all (fun d =>
        if calib6 a && calib6 b && calib6 c && calib6 d && cover6B a b c d then
          (List.range 36).any (fun u => g6Good a b c d u)
        else true)))) = true := h
  have h1 := List.all_eq_true.mp h' a
    (List.mem_range'.mpr ⟨a - lo, by omega, by omega⟩)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr hc)
  have hT : (if calib6 a && calib6 b && calib6 c && calib6 d
        && cover6B a b c d then
        (List.range 36).any (fun u => g6Good a b c d u)
      else true) = true :=
    List.all_eq_true.mp h3 d (List.mem_range.mpr hd)
  have hcond : (calib6 a && calib6 b && calib6 c && calib6 d
      && cover6B a b c d) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨hca, hcb⟩, hcc⟩, hcd⟩, hcover⟩
  rw [if_pos hcond] at hT
  exact List.any_eq_true.mp hT

/-- 12 块合并：口径内且覆盖的任意剩余类四元组有网格孤独点。 -/
theorem exists_good_of_checkB1 {a b c d : ℕ}
    (ha : a < 36) (hb : b < 36) (hc : c < 36) (hd : d < 36)
    (hca : calib6 a = true) (hcb : calib6 b = true)
    (hcc : calib6 c = true) (hcd : calib6 d = true)
    (hcover : cover6B a b c d = true) :
    ∃ u ∈ List.range 36, g6Good a b c d u = true := by
  have hsplit : (a < 3) ∨ (3 ≤ a ∧ a < 6) ∨ (6 ≤ a ∧ a < 9) ∨ (9 ≤ a ∧ a < 12)
      ∨ (12 ≤ a ∧ a < 15) ∨ (15 ≤ a ∧ a < 18) ∨ (18 ≤ a ∧ a < 21)
      ∨ (21 ≤ a ∧ a < 24) ∨ (24 ≤ a ∧ a < 27) ∨ (27 ≤ a ∧ a < 30)
      ∨ (30 ≤ a ∧ a < 33) ∨ (33 ≤ a ∧ a < 36) := by omega
  rcases hsplit with h | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact exists_good_of_checkB1From checkB1From_0_3 ha (Nat.zero_le _) h
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_3_6 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_6_9 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_9_12 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_12_15 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_15_18 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_18_21 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_21_24 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_24_27 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_27_30 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_30_33 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover
  · exact exists_good_of_checkB1From checkB1From_33_36 ha hlo hhi
      hb hc hd hca hcb hcc hcd hcover

/-! ## 放电 -/

/-- 残差转移：`(u·v) % 36` 只依赖 `v % 36`
（K5G6 中同名私有引理的复刻，供本文件桥身使用）。 -/
private theorem mul_mod36_of_mod36' (u v : ℕ) :
    (u * v) % 36 = (u * (v % 36)) % 36 := by
  have h1 : (u * (v % 36)) % 36 = ((u % 36) * (v % 36)) % 36 := by
    rw [Nat.mul_mod, Nat.mod_mod]
  rw [h1]
  exact Nat.mul_mod u v 36

/-- 网格孤独点 ⟹ 实数孤独时刻（桥身仿 `w6_modal_lonely_of_types`：
锚 `6` 的安全性 ⟺ `6 ∤ u`，四杀手经 `g6_kill` 在 `t = u/36` 放电）。 -/
theorem w6_lonely_of_g6Good {v₀ v₁ v₂ v₃ u : ℕ}
    (h : g6Good (v₀ % 36) (v₁ % 36) (v₂ % 36) (v₃ % 36) u = true) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((6 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
  obtain ⟨hu6, hg0, hg1, hg2, hg3⟩ := g6Good_iff h
  have key : ∀ x : ℕ, 6 ≤ min ((u * (x % 36)) % 36) (36 - (u * (x % 36)) % 36) →
      6 ≤ min ((u * x) % 36) (36 - (u * x) % 36) := by
    intro x hx
    rwa [← mul_mod36_of_mod36'] at hx
  have hanchor : 6 ≤ min ((u * 6) % 36) (36 - (u * 6) % 36) := by
    have hmod : (u * 6) % 36 = 6 * (u % 6) := by
      have hh := six_mul_mod_six_mul u 1 6
      simp only [Nat.mul_one] at hh
      have e1 : (6 : ℕ) * 6 = 36 := by norm_num
      rw [e1] at hh
      have e2 : u * 6 = 6 * u := by ring
      rw [e2]
      exact hh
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
    g6_kill (show (0 : ℕ) < 6 by norm_num) hanchor,
    g6_kill (show (0 : ℕ) < 6 by norm_num) (key v₀ hg0),
    g6_kill (show (0 : ℕ) < 6 by norm_num) (key v₁ hg1),
    g6_kill (show (0 : ℕ) < 6 by norm_num) (key v₂ hg2),
    g6_kill (show (0 : ℕ) < 6 by norm_num) (key v₃ hg3)⟩

/-- **B1 分支放电（覆盖形）**：`W = 6` 的任意覆盖构型——四杀手
正性 + 锚极大性（`6 ∣ v → v ≤ 6`）——必有对径族之外的孤独时刻。 -/
theorem w6_lonely_of_cover {v₀ v₁ v₂ v₃ : ℕ}
    (h0 : 0 < v₀) (h1 : 0 < v₁) (h2 : 0 < v₂) (h3 : 0 < v₃)
    (hm0 : 6 ∣ v₀ → v₀ ≤ 6) (hm1 : 6 ∣ v₁ → v₁ ≤ 6)
    (hm2 : 6 ∣ v₂ → v₂ ≤ 6) (hm3 : 6 ∣ v₃ → v₃ ≤ 6)
    (hcover : BadF6 6 v₀ ∪ BadF6 6 v₁ ∪ BadF6 6 v₂ ∪ BadF6 6 v₃
      = Finset.range 6) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((6 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
  have hcovB : cover6B (v₀ % 36) (v₁ % 36) (v₂ % 36) (v₃ % 36) = true := by
    rw [cover6B_eq_true_iff, badF6_six_mod36, badF6_six_mod36,
      badF6_six_mod36, badF6_six_mod36]
    exact hcover
  obtain ⟨u, -, hgood⟩ := exists_good_of_checkB1
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (calib6_of_maximal h0 hm0) (calib6_of_maximal h1 hm1)
    (calib6_of_maximal h2 hm2) (calib6_of_maximal h3 hm3) hcovB
  exact w6_lonely_of_g6Good hgood

/-- **B1 分支放电（K5FailEq 形）**：与 `fail_cases_v1` 的失败
假设面逐字衔接——`K5OvSmall W`（即 `W < 12`）在装配口径
（`W = 6`、锚极大性、正性）下被放电。 -/
theorem w6_lonely_of_fail6 {W v₀ v₁ v₂ v₃ : ℕ} (hW : W = 6)
    (_hsmall : K5OvSmall W v₀ v₁ v₂ v₃)
    (h0 : 0 < v₀) (h1 : 0 < v₁) (h2 : 0 < v₂) (h3 : 0 < v₃)
    (hm0 : 6 ∣ v₀ → v₀ ≤ 6) (hm1 : 6 ∣ v₁ → v₁ ≤ 6)
    (hm2 : 6 ∣ v₂ → v₂ ≤ 6) (hm3 : 6 ∣ v₃ → v₃ ≤ 6)
    (hfail : K5FailEq W v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((W : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
  subst hW
  exact w6_lonely_of_cover h0 h1 h2 h3 hm0 hm1 hm2 hm3
    ((antipodal6_fail_iff (show (0 : ℕ) < 6 by norm_num)).mpr hfail)

end LonelyRunner
