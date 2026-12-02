/-
# Lonely Runner — k=5 B3 分支 W=12 子层放电 + 残差登记（里程碑 50）

对应进展-50.md §3–§4：把 `K5Tri12C1`–`C4` 的四块有限核查组装为
B3 分支（`K5OvTri`）在 `W = 12` 子层的放电，并逐字登记其余
`W ≥ 18` 的残差。

- 核查应用：`triGood_of_mem`（四块按 a-代表元合并）+
  `union_card_lt_of_checkTri12`（代表元四元组 + 覆盖/B3 划分
  ⟹ G6 并集基数 `< 60`，桥在 `K5Tri12Bridge.lean`）；
- 装配：`tri12_union_bound`——任意杀手经 mod 72 剩余类 +
  类型完备性（`exists_rep_of_calib12`）落到代表元，划分与
  并集界随集合等式转移；
- 放电接线：`tri12_lonely_of_cover`（覆盖形）与
  `tri12_lonely_of_fail12`（`K5FailEq` 形，与 `fail_cases_v1`
  的 B3 析取支 `K5OvTri W` 在 `W = 12` 处逐字衔接）；
- 截面-3 下降工具：三重/四重交的截面恒等式
  `badF6_triple_inter_classP_three_card` /
  `badF6_quad_inter_classP_three_card` 与分量和形
  `tripSum6_section_three_eq` / `quadCard6_section_three_eq`
  （M49 登记的「分量形分解未展开」中三重/四重部分，本期补齐）；
- 残差：`K5OvTriResid`（逐字登记，未证）——装配口径下
  `W ≥ 18` 的 B3 并集界。普查证据与约化路线见进展-50 §1/§4：
  本原口径下 B3 出现于 W ∈ {24,30,36,42,48,60}（W ≤ 60），
  普查最小裕量皆 ≥ 12；W=18/54 处本原 B3 恒空（探针事实，
  机制未证）；并集界在 ×k 提升下恰乘 k
  （`badG6_union_card_mul`，M47 已证）而 BadF6 图样按块
  周期复制（纸面论证，形式化缺口在进展-50 §4 逐字登记）。
-/

import LonelyRunner.K5Tri12Bridge
import LonelyRunner.K5Tri12C1
import LonelyRunner.K5Tri12C2
import LonelyRunner.K5Tri12C3
import LonelyRunner.K5Tri12C4

namespace LonelyRunner

open Finset

/-! ## 核查应用 -/

/-- 31 个单代表元核查（`K5Tri12C1`–`C4`）的合并分派。 -/
theorem checkTri12From_of_mem {a : ℕ} (ha : a ∈ repTri12) :
    checkTri12From [a] = true := by
  have hrep : repTri12
      = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17,
        19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35] := rfl
  rw [hrep] at ha
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkTri12From_1
  · exact checkTri12From_2
  · exact checkTri12From_3
  · exact checkTri12From_4
  · exact checkTri12From_5
  · exact checkTri12From_6
  · exact checkTri12From_7
  · exact checkTri12From_8
  · exact checkTri12From_9
  · exact checkTri12From_10
  · exact checkTri12From_11
  · exact checkTri12From_13
  · exact checkTri12From_14
  · exact checkTri12From_15
  · exact checkTri12From_16
  · exact checkTri12From_17
  · exact checkTri12From_19
  · exact checkTri12From_20
  · exact checkTri12From_21
  · exact checkTri12From_22
  · exact checkTri12From_23
  · exact checkTri12From_25
  · exact checkTri12From_26
  · exact checkTri12From_27
  · exact checkTri12From_28
  · exact checkTri12From_29
  · exact checkTri12From_31
  · exact checkTri12From_32
  · exact checkTri12From_33
  · exact checkTri12From_34
  · exact checkTri12From_35
/-- 代表元四元组的好性（按 `a` 分派到 31 个单代表元核查
`checkTri12From_of_mem`，再逐层展开 `List.all`）。 -/
theorem triGood_of_mem {a b c d : ℕ} (ha : a ∈ repTri12) (hb : b ∈ repTri12)
    (hc : c ∈ repTri12) (hd : d ∈ repTri12) : triGood12 a b c d = true := by
  have key : ∀ (L : List ℕ), checkTri12From L = true → a ∈ L →
      triGood12 a b c d = true := by
    intro L hL haL
    have h1 : repTri12.all (fun b => repTri12.all (fun c =>
        repTri12.all (fun d => triGood12 a b c d))) = true :=
      List.all_eq_true.mp hL a haL
    have h2 : repTri12.all (fun c =>
        repTri12.all (fun d => triGood12 a b c d)) = true :=
      List.all_eq_true.mp h1 b hb
    have h3 : repTri12.all (fun d => triGood12 a b c d) = true :=
      List.all_eq_true.mp h2 c hc
    exact List.all_eq_true.mp h3 d hd
  exact key [a] (checkTri12From_of_mem ha) (List.mem_singleton_self a)

/-- 逐点好指标 ⟹ 四名杀手在 `u` 处都不杀（`good12` 的展开，
经 `mem_badG6` 对读）。 -/
theorem good12_not_mem {a b c d u : ℕ} (h : good12 a b c d u = true) :
    ¬ 6 ∣ u ∧ u ∉ badG6 12 a ∧ u ∉ badG6 12 b
      ∧ u ∉ badG6 12 c ∧ u ∉ badG6 12 d := by
  unfold good12 at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨of_decide_eq_true h1, ?_, ?_, ?_, ?_⟩
  · intro hmem
    have hm := (mem_badG6.mp hmem).2.2
    have hge := of_decide_eq_true h2
    omega
  · intro hmem
    have hm := (mem_badG6.mp hmem).2.2
    have hge := of_decide_eq_true h3
    omega
  · intro hmem
    have hm := (mem_badG6.mp hmem).2.2
    have hge := of_decide_eq_true h4
    omega
  · intro hmem
    have hm := (mem_badG6.mp hmem).2.2
    have hge := of_decide_eq_true h5
    omega

/-- 环境集基数：`{u < 72 : ¬ 6 ∣ u}` 恰 60 个元素（有限判定）。 -/
theorem ambient12_card :
    ((Finset.range 72).filter (fun u => ¬ 6 ∣ u)).card = 60 := by
  decide

/-- 核查应用：代表元四元组 + 覆盖/B3 划分（Finset 形）⟹
G6 并集基数 `< 60`（经 Bool 桥把划分转回核查谓词；核查给出的
逐点好指标使并集成为环境集（基数 60）的真子集）。 -/
theorem union_card_lt_of_checkTri12 {a b c d : ℕ}
    (ha : a ∈ repTri12) (hb : b ∈ repTri12)
    (hc : c ∈ repTri12) (hd : d ∈ repTri12)
    (hpart : BadF6 12 a ∪ BadF6 12 b ∪ BadF6 12 c ∪ BadF6 12 d
        = Finset.range 12
      ∧ quadCard6 12 a b c d = 0 ∧ 1 ≤ tripSum6 12 a b c d) :
    (badG6 12 a ∪ badG6 12 b ∪ badG6 12 c ∪ badG6 12 d).card < 60 := by
  have hgood := triGood_of_mem ha hb hc hd
  have hcov : covB12 a b c d = true := covB12_eq_true_iff.mpr hpart.1
  have htri : triB12 a b c d = true := triB12_eq_true_iff.mpr hpart.2.2
  have hquad : quadB12 a b c d = false := by
    cases hq : quadB12 a b c d with
    | false => rfl
    | true =>
      exfalso
      have h1 := quadB12_eq_true_iff.mp hq
      omega
  have hcond : (covB12 a b c d && triB12 a b c d && !quadB12 a b c d)
      = true := by
    simp only [hcov, htri, hquad, Bool.not_false, Bool.and_true]
  unfold triGood12 at hgood
  rw [if_pos hcond] at hgood
  obtain ⟨u, hu72, hu⟩ := List.any_eq_true.mp hgood
  rw [List.mem_range] at hu72
  obtain ⟨hu6, hna, hnb, hnc, hnd⟩ := good12_not_mem hu
  have hsub : badG6 12 a ∪ badG6 12 b ∪ badG6 12 c ∪ badG6 12 d
      ⊆ (Finset.range 72).filter (fun u => ¬ 6 ∣ u) := by
    intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with ((hx' | hx') | hx') | hx' <;>
      · have hm := mem_badG6.mp hx'
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm.1, hm.2.1⟩
  have huamb : u ∈ (Finset.range 72).filter (fun u => ¬ 6 ∣ u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu72, hu6⟩
  have hnu : u ∉ badG6 12 a ∪ badG6 12 b ∪ badG6 12 c ∪ badG6 12 d := by
    simp only [Finset.mem_union]
    tauto
  have hne : badG6 12 a ∪ badG6 12 b ∪ badG6 12 c ∪ badG6 12 d
      ≠ (Finset.range 72).filter (fun u => ¬ 6 ∣ u) := by
    intro heq
    apply hnu
    rw [heq]
    exact huamb
  have hss : badG6 12 a ∪ badG6 12 b ∪ badG6 12 c ∪ badG6 12 d
      ⊂ (Finset.range 72).filter (fun u => ¬ 6 ∣ u) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  have hlt := Finset.card_lt_card hss
  rw [ambient12_card] at hlt
  exact hlt

/-! ## 装配：W = 12 子层放电 -/

/-- **B3 的 W=12 子层并集界（无条件）**：`W = 12` 的 B3 失败
构型（覆盖 + `K5OvTri`）在装配口径（杀手正性 + 锚极大性
`6 ∣ v → v < 12`）下满足 G6 并集界。路线：剩余类（mod 72）
→ 类型代表元（`exists_rep_of_calib12`）→ 划分转移 →
有限核查（`union_card_lt_of_checkTri12`）→ 集合等式转回。 -/
theorem tri12_union_bound {v₀ v₁ v₂ v₃ : ℕ}
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < 12) (hmax1 : 6 ∣ v₁ → v₁ < 12)
    (hmax2 : 6 ∣ v₂ → v₂ < 12) (hmax3 : 6 ∣ v₃ → v₃ < 12)
    (hcover : BadF6 12 v₀ ∪ BadF6 12 v₁ ∪ BadF6 12 v₂ ∪ BadF6 12 v₃
      = Finset.range 12)
    (htri : K5OvTri 12 v₀ v₁ v₂ v₃) :
    K5UnionBound 12 v₀ v₁ v₂ v₃ := by
  obtain ⟨ρ₀, hρ₀mem, hρ₀F, hρ₀G⟩ := exists_rep_of_calib12
    (Nat.mod_lt _ (show 0 < 72 by norm_num)) (calib12_of_maximal hv0 hmax0)
  obtain ⟨ρ₁, hρ₁mem, hρ₁F, hρ₁G⟩ := exists_rep_of_calib12
    (Nat.mod_lt _ (show 0 < 72 by norm_num)) (calib12_of_maximal hv1 hmax1)
  obtain ⟨ρ₂, hρ₂mem, hρ₂F, hρ₂G⟩ := exists_rep_of_calib12
    (Nat.mod_lt _ (show 0 < 72 by norm_num)) (calib12_of_maximal hv2 hmax2)
  obtain ⟨ρ₃, hρ₃mem, hρ₃F, hρ₃G⟩ := exists_rep_of_calib12
    (Nat.mod_lt _ (show 0 < 72 by norm_num)) (calib12_of_maximal hv3 hmax3)
  have hF0 : BadF6 12 ρ₀ = BadF6 12 v₀ := hρ₀F.trans badF6_twelve_mod72
  have hF1 : BadF6 12 ρ₁ = BadF6 12 v₁ := hρ₁F.trans badF6_twelve_mod72
  have hF2 : BadF6 12 ρ₂ = BadF6 12 v₂ := hρ₂F.trans badF6_twelve_mod72
  have hF3 : BadF6 12 ρ₃ = BadF6 12 v₃ := hρ₃F.trans badF6_twelve_mod72
  have hG0 : badG6 12 ρ₀ = badG6 12 v₀ := hρ₀G.trans badG6_twelve_mod72
  have hG1 : badG6 12 ρ₁ = badG6 12 v₁ := hρ₁G.trans badG6_twelve_mod72
  have hG2 : badG6 12 ρ₂ = badG6 12 v₂ := hρ₂G.trans badG6_twelve_mod72
  have hG3 : badG6 12 ρ₃ = badG6 12 v₃ := hρ₃G.trans badG6_twelve_mod72
  have htri' : quadCard6 12 v₀ v₁ v₂ v₃ = 0
      ∧ 1 ≤ tripSum6 12 v₀ v₁ v₂ v₃ := htri
  have hpart : BadF6 12 ρ₀ ∪ BadF6 12 ρ₁ ∪ BadF6 12 ρ₂ ∪ BadF6 12 ρ₃
        = Finset.range 12
      ∧ quadCard6 12 ρ₀ ρ₁ ρ₂ ρ₃ = 0
      ∧ 1 ≤ tripSum6 12 ρ₀ ρ₁ ρ₂ ρ₃ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hF0, hF1, hF2, hF3]; exact hcover
    · have hq := htri'.1
      unfold quadCard6 at hq ⊢
      rw [hF0, hF1, hF2, hF3]
      exact hq
    · have ht := htri'.2
      unfold tripSum6 at ht ⊢
      rw [hF0, hF1, hF2, hF3]
      exact ht
  have hlt := union_card_lt_of_checkTri12 hρ₀mem hρ₁mem hρ₂mem hρ₃mem hpart
  unfold K5UnionBound
  rw [← hG0, ← hG1, ← hG2, ← hG3]
  exact hlt

/-- **B3 的 W=12 子层放电（覆盖形）**：`W = 12` 的覆盖 + B3
构型在装配口径下必有对径族之外的孤独时刻（经救援桥
`lonely_of_union_bound`）。 -/
theorem tri12_lonely_of_cover {v₀ v₁ v₂ v₃ : ℕ}
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < 12) (hmax1 : 6 ∣ v₁ → v₁ < 12)
    (hmax2 : 6 ∣ v₂ → v₂ < 12) (hmax3 : 6 ∣ v₃ → v₃ < 12)
    (hcover : BadF6 12 v₀ ∪ BadF6 12 v₁ ∪ BadF6 12 v₂ ∪ BadF6 12 v₃
      = Finset.range 12)
    (htri : K5OvTri 12 v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((12 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  lonely_of_union_bound (show (0 : ℕ) < 12 by norm_num)
    (tri12_union_bound hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3 hcover htri)

/-- **B3 的 W=12 子层放电（`K5FailEq` 形）**：与 `fail_cases_v1`
的失败假设面逐字衔接——其 B3 析取支 `K5OvTri W` 在
`W = 12`（装配口径、正性 + 锚极大性）下被放电。
至此 B3 分支在普查人口的 78.24%（W=12 子层）上关闭；
其余 `W ≥ 18` 部分见残差 `K5OvTriResid`。 -/
theorem tri12_lonely_of_fail12 {v₀ v₁ v₂ v₃ : ℕ}
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < 12) (hmax1 : 6 ∣ v₁ → v₁ < 12)
    (hmax2 : 6 ∣ v₂ → v₂ < 12) (hmax3 : 6 ∣ v₃ → v₃ < 12)
    (hfail : K5FailEq 12 v₀ v₁ v₂ v₃)
    (htri : K5OvTri 12 v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((12 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  tri12_lonely_of_cover hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
    ((antipodal6_fail_iff (show (0 : ℕ) < 12 by norm_num)).mpr hfail) htri

/-! ## 截面-3 下降工具（三重/四重分量形） -/

/-- **三重交的截面恒等式**（下降推论 4）：三杀手交集在截面-3 上
的点数等于约化层交集的点数——同一双射（`mem_badF6_section_three`）
逐点同时保持三杀手的坏性。与 M49 的成对交版同法。 -/
theorem badF6_triple_inter_classP_three_card {W v u s : ℕ}
    (hW : 0 < W) (h3 : 3 ∣ W) :
    ((BadF6 W v ∩ BadF6 W u ∩ BadF6 W s) ∩ classP 3 W).card
      = (BadF6 (W / 3) v ∩ BadF6 (W / 3) u ∩ BadF6 (W / 3) s).card := by
  classical
  have hW3 : W = 3 * (W / 3) := (Nat.mul_div_cancel' h3).symm
  refine Finset.card_bij' (i := fun m _ => (m - 1) / 3)
    (j := fun k _ => 3 * k + 1) (hi := ?_) (hj := ?_)
    (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, mem_classP] at hm
    obtain ⟨⟨⟨hmv, hmu⟩, hms⟩, -, hm0⟩ := hm
    have hm3 : m % 3 = 1 := by omega
    have hmeq : 3 * ((m - 1) / 3) + 1 = m := by omega
    have hmemv : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W v := by
      rw [hmeq]; exact hmv
    have hmemu : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W u := by
      rw [hmeq]; exact hmu
    have hmems : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W s := by
      rw [hmeq]; exact hms
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr
        ⟨(mem_badF6_section_three hW h3).mp hmemv,
         (mem_badF6_section_three hW h3).mp hmemu⟩,
       (mem_badF6_section_three hW h3).mp hmems⟩
  · intro k hk
    rw [Finset.mem_inter, Finset.mem_inter] at hk
    obtain ⟨⟨hkv, hku⟩, hks⟩ := hk
    have hklt : k < W / 3 := (mem_badF6.mp hkv).1
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, mem_classP]
    exact ⟨⟨⟨(mem_badF6_section_three hW h3).mpr hkv,
      (mem_badF6_section_three hW h3).mpr hku⟩,
      (mem_badF6_section_three hW h3).mpr hks⟩, by omega, by omega⟩
  · intro m hm
    rw [Finset.mem_inter, mem_classP] at hm
    have hm3 : m % 3 = 1 := by omega
    show 3 * ((m - 1) / 3) + 1 = m
    omega
  · intro k _
    show ((3 * k + 1) - 1) / 3 = k
    omega

/-- **四重交的截面恒等式**（下降推论 5）：四杀手交集在截面-3 上
的点数等于约化层交集的点数（同法）。 -/
theorem badF6_quad_inter_classP_three_card {W v u s t : ℕ}
    (hW : 0 < W) (h3 : 3 ∣ W) :
    ((BadF6 W v ∩ BadF6 W u ∩ BadF6 W s ∩ BadF6 W t) ∩ classP 3 W).card
      = (BadF6 (W / 3) v ∩ BadF6 (W / 3) u ∩ BadF6 (W / 3) s
        ∩ BadF6 (W / 3) t).card := by
  classical
  have hW3 : W = 3 * (W / 3) := (Nat.mul_div_cancel' h3).symm
  refine Finset.card_bij' (i := fun m _ => (m - 1) / 3)
    (j := fun k _ => 3 * k + 1) (hi := ?_) (hj := ?_)
    (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter,
      Finset.mem_inter, mem_classP] at hm
    obtain ⟨⟨⟨⟨hmv, hmu⟩, hms⟩, hmt⟩, -, hm0⟩ := hm
    have hm3 : m % 3 = 1 := by omega
    have hmeq : 3 * ((m - 1) / 3) + 1 = m := by omega
    have hmemv : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W v := by
      rw [hmeq]; exact hmv
    have hmemu : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W u := by
      rw [hmeq]; exact hmu
    have hmems : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W s := by
      rw [hmeq]; exact hms
    have hmemt : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W t := by
      rw [hmeq]; exact hmt
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr
          ⟨(mem_badF6_section_three hW h3).mp hmemv,
           (mem_badF6_section_three hW h3).mp hmemu⟩,
         (mem_badF6_section_three hW h3).mp hmems⟩,
       (mem_badF6_section_three hW h3).mp hmemt⟩
  · intro k hk
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter] at hk
    obtain ⟨⟨⟨hkv, hku⟩, hks⟩, hkt⟩ := hk
    have hklt : k < W / 3 := (mem_badF6.mp hkv).1
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter,
      Finset.mem_inter, mem_classP]
    exact ⟨⟨⟨⟨(mem_badF6_section_three hW h3).mpr hkv,
      (mem_badF6_section_three hW h3).mpr hku⟩,
      (mem_badF6_section_three hW h3).mpr hks⟩,
      (mem_badF6_section_three hW h3).mpr hkt⟩, by omega, by omega⟩
  · intro m hm
    rw [Finset.mem_inter, mem_classP] at hm
    have hm3 : m % 3 = 1 := by omega
    show 3 * ((m - 1) / 3) + 1 = m
    omega
  · intro k _
    show ((3 * k + 1) - 1) / 3 = k
    omega

/-- **`tripSum6` 的截面分解**：`3 ∣ W` 时，四个三重交在截面-3 上
的点数之和恰等于约化层 `W/3` 的 `tripSum6` 全量
（`badF6_triple_inter_classP_three_card` 逐分量求和）。 -/
theorem tripSum6_section_three_eq {W v₀ v₁ v₂ v₃ : ℕ}
    (hW : 0 < W) (h3 : 3 ∣ W) :
    ((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂) ∩ classP 3 W).card
      + ((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₃) ∩ classP 3 W).card
      + ((BadF6 W v₀ ∩ BadF6 W v₂ ∩ BadF6 W v₃) ∩ classP 3 W).card
      + ((BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃) ∩ classP 3 W).card
    = tripSum6 (W / 3) v₀ v₁ v₂ v₃ := by
  unfold tripSum6
  rw [badF6_triple_inter_classP_three_card hW h3,
    badF6_triple_inter_classP_three_card hW h3,
    badF6_triple_inter_classP_three_card hW h3,
    badF6_triple_inter_classP_three_card hW h3]

/-- **`quadCard6` 的截面恒等式**：`3 ∣ W` 时，四重交在截面-3 上的
点数等于约化层 `W/3` 的 `quadCard6`。 -/
theorem quadCard6_section_three_eq {W v₀ v₁ v₂ v₃ : ℕ}
    (hW : 0 < W) (h3 : 3 ∣ W) :
    ((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃) ∩ classP 3 W).card
    = quadCard6 (W / 3) v₀ v₁ v₂ v₃ := by
  unfold quadCard6
  exact badF6_quad_inter_classP_three_card hW h3

/-! ## B3 残差（逐字登记，未证） -/

/-- **B3 残差（逐字登记，未证）**：装配口径（`6 ∣ W` + 杀手正性
+ 锚极大性）下 `W ≥ 18` 的 B3 失败构型满足 G6 并集界。
与本文件已证的 `tri12_union_bound` 合取即 B3 分支在装配
口径下的全量放电（经 `lonely_of_union_bound`）。

证据与路线（进展-50 §1/§4，皆为探针级、不冒充证明）：
本原口径普查（`w₄ ≤ 60`）中 B3 出现于
W ∈ {24, 30, 36, 42, 48, 60}，普查构型最小裕量依次为
12/20/24/24/30/42，恒正；W = 18 与 W = 54 处本原 B3
恒为 0（`v₂(W)=1 ∧ v₃(W)≥2` 形，机制未证——装配口径下
W=18 的非本原构型不被此事实排除，仍在本残差面内）。
约化路线：(i) 缩放——并集界在 ×k 提升下恰乘 k
（`badG6_union_card_mul` 已证），BadF6 图样按块周期复制
（纸面论证，`tripSum6`/`quadCard6` 的缩放等式未形式化，
缺口逐字登记于进展-50 §4），故非本原构型约化到本原
构型；(ii) 截面-3 下降——`tripSum6_section_three_eq` /
`quadCard6_section_three_eq` 已备接口，但失败性（覆盖）
在其余两截面上的残量无闭式（与 `K5OvBalancedDescent`
同根），不构成放电。本残差与不交层的
`K5FiberOverlapS` 同属计数-分布墙外侧，登记待后续。 -/
def K5OvTriResid : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W → 6 ∣ W → 18 ≤ W →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    K5OvTri W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

end LonelyRunner
