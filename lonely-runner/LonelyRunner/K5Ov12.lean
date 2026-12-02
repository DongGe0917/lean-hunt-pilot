/-
# Lonely Runner — k=5 B2/B4 分支 W=12 子层放电 + W=6 接线 + 残差登记（里程碑 51）

对应进展-51.md §3–§4：把 `K5Ov12QC1`–`C4` 与 `K5Ov12PC1`–`C4`
的两组分块有限核查组装为 B2 分支（`K5OvQuad`）与 B4 分支
（`K5OvPairCarr`）在 `W = 12` 子层的放电，并逐字登记其余
`W ≥ 18` 的残差。

- 核查应用：`quadGood_of_mem` / `pcGood_of_mem`（分块按
  a-代表元合并）+ `union_card_lt_of_checkQuad12` /
  `union_card_lt_of_checkPc12`（代表元四元组 + 覆盖/分支
  划分 ⟹ G6 并集基数 `< 60`；逐点好指标桥 `good12_not_mem`
  与环境基数 `ambient12_card` 复用 `K5Tri12.lean`）；
- 装配：`quad12_union_bound` / `paircarr12_union_bound`——
  任意杀手经 mod 72 剩余类 + 类型完备性
  （`exists_rep_of_calib12`）落到代表元，划分与并集界随
  集合等式转移（B4 的载体划分经
  `carrier_iff_badF6_empty` 以坏集为空的形式转移）；
- 放电接线：`quad12_lonely_of_cover` / `quad12_lonely_of_fail12`
  与 `paircarr12_lonely_of_cover` / `paircarr12_lonely_of_fail12`
  （`K5FailEq` 形与 `fail_cases_v1` 的 B2/B4 析取支在
  `W = 12` 处逐字衔接）；W=6 子层经 M49 的
  `w6_lonely_of_cover` 以 `quad6_lonely_of_fail6` /
  `paircarr6_lonely_of_fail6` 接线（该核查只用覆盖假设、
  与分支无关；普查内 W=6 处 B2/B4 恒为 0，进展-51 §1）；
- 残差：`K5OvQuadResid` / `K5OvPairCarrResid`（逐字登记，
  未证）——装配口径下 `W ≥ 18` 的 B2/B4 并集界。证据与
  路线见进展-51 §1/§4：B2 普查（`w₄ ≤ 60`）出现于
  W ∈ {18, 24, 30, 36, 42, 48, 54, 60}（W=12 之外），
  普查最小裕量 ≥ 4；W=18 层另经剩余类完备扫描定真
  （最小裕量 4，证据级、未内核核查——46 型核查规模约
  为 W=12 的一个数量级，本期未立第二套机器）。B4 普查
  出现于 W ∈ {24, 36, 48, 60}（W=12 之外皆为 12 的
  倍数），普查最小裕量 ≥ 16；W=18 层普查为空、剩余类
  扫描通过（最小裕量 8），纸面空族猜想（×3 缩放 W=6
  空层）依赖未形式化的图样周期引理（进展-50 §4 已
  登记缺口），不据此收窄残差面。
-/

import LonelyRunner.K5Ov12Bridge
import LonelyRunner.K5Tri12
import LonelyRunner.K5B1
import LonelyRunner.K5Ov12QC1
import LonelyRunner.K5Ov12QC2
import LonelyRunner.K5Ov12QC3
import LonelyRunner.K5Ov12QC4
import LonelyRunner.K5Ov12PC1
import LonelyRunner.K5Ov12PC2
import LonelyRunner.K5Ov12PC3
import LonelyRunner.K5Ov12PC4

namespace LonelyRunner

open Finset

/-! ## 核查分派（B2） -/

/-- 31 个单代表元 B2 核查（`K5Ov12QC1`–`C4`）的合并分派。 -/
theorem checkQuad12From_of_mem {a : ℕ} (ha : a ∈ repTri12) :
    checkQuad12From [a] = true := by
  have hrep : repTri12
      = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17,
        19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35] := rfl
  rw [hrep] at ha
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkQuad12From_1
  · exact checkQuad12From_2
  · exact checkQuad12From_3
  · exact checkQuad12From_4
  · exact checkQuad12From_5
  · exact checkQuad12From_6
  · exact checkQuad12From_7
  · exact checkQuad12From_8
  · exact checkQuad12From_9
  · exact checkQuad12From_10
  · exact checkQuad12From_11
  · exact checkQuad12From_13
  · exact checkQuad12From_14
  · exact checkQuad12From_15
  · exact checkQuad12From_16
  · exact checkQuad12From_17
  · exact checkQuad12From_19
  · exact checkQuad12From_20
  · exact checkQuad12From_21
  · exact checkQuad12From_22
  · exact checkQuad12From_23
  · exact checkQuad12From_25
  · exact checkQuad12From_26
  · exact checkQuad12From_27
  · exact checkQuad12From_28
  · exact checkQuad12From_29
  · exact checkQuad12From_31
  · exact checkQuad12From_32
  · exact checkQuad12From_33
  · exact checkQuad12From_34
  · exact checkQuad12From_35

/-- 代表元四元组的 B2 好性（按 `a` 分派到单代表元核查）。 -/
theorem quadGood_of_mem {a b c d : ℕ} (ha : a ∈ repTri12) (hb : b ∈ repTri12)
    (hc : c ∈ repTri12) (hd : d ∈ repTri12) : quadGood12 a b c d = true := by
  have key : ∀ (L : List ℕ), checkQuad12From L = true → a ∈ L →
      quadGood12 a b c d = true := by
    intro L hL haL
    have h1 : repTri12.all (fun b => repTri12.all (fun c =>
        repTri12.all (fun d => quadGood12 a b c d))) = true :=
      List.all_eq_true.mp hL a haL
    have h2 : repTri12.all (fun c =>
        repTri12.all (fun d => quadGood12 a b c d)) = true :=
      List.all_eq_true.mp h1 b hb
    have h3 : repTri12.all (fun d => quadGood12 a b c d) = true :=
      List.all_eq_true.mp h2 c hc
    exact List.all_eq_true.mp h3 d hd
  exact key [a] (checkQuad12From_of_mem ha) (List.mem_singleton_self a)

/-- 核查应用（B2）：代表元四元组 + 覆盖/四重划分（Finset 形）
⟹ G6 并集基数 `< 60`（核查给出的逐点好指标使并集成为
环境集（基数 60）的真子集）。 -/
theorem union_card_lt_of_checkQuad12 {a b c d : ℕ}
    (ha : a ∈ repTri12) (hb : b ∈ repTri12)
    (hc : c ∈ repTri12) (hd : d ∈ repTri12)
    (hpart : BadF6 12 a ∪ BadF6 12 b ∪ BadF6 12 c ∪ BadF6 12 d
        = Finset.range 12
      ∧ 1 ≤ quadCard6 12 a b c d) :
    (badG6 12 a ∪ badG6 12 b ∪ badG6 12 c ∪ badG6 12 d).card < 60 := by
  have hgood := quadGood_of_mem ha hb hc hd
  have hcov : covB12 a b c d = true := covB12_eq_true_iff.mpr hpart.1
  have hquad : quadB12 a b c d = true := quadB12_eq_true_iff.mpr hpart.2
  have hcond : (covB12 a b c d && quadB12 a b c d) = true := by
    simp only [hcov, hquad, Bool.and_true]
  unfold quadGood12 at hgood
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

/-! ## 核查分派（B4） -/

/-- 31 个单代表元 B4 核查（`K5Ov12PC1`–`C4`）的合并分派。 -/
theorem checkPc12From_of_mem {a : ℕ} (ha : a ∈ repTri12) :
    checkPc12From [a] = true := by
  have hrep : repTri12
      = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17,
        19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35] := rfl
  rw [hrep] at ha
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkPc12From_1
  · exact checkPc12From_2
  · exact checkPc12From_3
  · exact checkPc12From_4
  · exact checkPc12From_5
  · exact checkPc12From_6
  · exact checkPc12From_7
  · exact checkPc12From_8
  · exact checkPc12From_9
  · exact checkPc12From_10
  · exact checkPc12From_11
  · exact checkPc12From_13
  · exact checkPc12From_14
  · exact checkPc12From_15
  · exact checkPc12From_16
  · exact checkPc12From_17
  · exact checkPc12From_19
  · exact checkPc12From_20
  · exact checkPc12From_21
  · exact checkPc12From_22
  · exact checkPc12From_23
  · exact checkPc12From_25
  · exact checkPc12From_26
  · exact checkPc12From_27
  · exact checkPc12From_28
  · exact checkPc12From_29
  · exact checkPc12From_31
  · exact checkPc12From_32
  · exact checkPc12From_33
  · exact checkPc12From_34
  · exact checkPc12From_35

/-- 代表元四元组的 B4 好性（按 `a` 分派到单代表元核查）。 -/
theorem pcGood_of_mem {a b c d : ℕ} (ha : a ∈ repTri12) (hb : b ∈ repTri12)
    (hc : c ∈ repTri12) (hd : d ∈ repTri12) : pcGood12 a b c d = true := by
  have key : ∀ (L : List ℕ), checkPc12From L = true → a ∈ L →
      pcGood12 a b c d = true := by
    intro L hL haL
    have h1 : repTri12.all (fun b => repTri12.all (fun c =>
        repTri12.all (fun d => pcGood12 a b c d))) = true :=
      List.all_eq_true.mp hL a haL
    have h2 : repTri12.all (fun c =>
        repTri12.all (fun d => pcGood12 a b c d)) = true :=
      List.all_eq_true.mp h1 b hb
    have h3 : repTri12.all (fun d => pcGood12 a b c d) = true :=
      List.all_eq_true.mp h2 c hc
    exact List.all_eq_true.mp h3 d hd
  exact key [a] (checkPc12From_of_mem ha) (List.mem_singleton_self a)

/-- 核查应用（B4）：代表元四元组 + 覆盖/无三重/载体划分
（Finset 形）⟹ G6 并集基数 `< 60`（载体划分经
`carrier_iff_badF6_empty` 与 `carrB12_eq_true_iff` 转入
核查谓词）。 -/
theorem union_card_lt_of_checkPc12 {a b c d : ℕ}
    (ha : a ∈ repTri12) (hb : b ∈ repTri12)
    (hc : c ∈ repTri12) (hd : d ∈ repTri12)
    (hpart : BadF6 12 a ∪ BadF6 12 b ∪ BadF6 12 c ∪ BadF6 12 d
        = Finset.range 12
      ∧ tripSum6 12 a b c d = 0 ∧ K5OvCarrier 12 a b c d) :
    (badG6 12 a ∪ badG6 12 b ∪ badG6 12 c ∪ badG6 12 d).card < 60 := by
  have hgood := pcGood_of_mem ha hb hc hd
  have hcov : covB12 a b c d = true := covB12_eq_true_iff.mpr hpart.1
  have hnotri : noTriB12 a b c d = true := noTriB12_eq_true_iff.mpr hpart.2.1
  have hcarr : (carrB12 a || carrB12 b || carrB12 c || carrB12 d)
      = true := by
    rcases hpart.2.2 with h | h | h | h
    · have he : BadF6 12 a = ∅ :=
        (carrier_iff_badF6_empty (show (0 : ℕ) < 12 by norm_num)).mp h
      have hca : carrB12 a = true := carrB12_eq_true_iff.mpr he
      simp [hca]
    · have he : BadF6 12 b = ∅ :=
        (carrier_iff_badF6_empty (show (0 : ℕ) < 12 by norm_num)).mp h
      have hcb : carrB12 b = true := carrB12_eq_true_iff.mpr he
      simp [hcb]
    · have he : BadF6 12 c = ∅ :=
        (carrier_iff_badF6_empty (show (0 : ℕ) < 12 by norm_num)).mp h
      have hcc : carrB12 c = true := carrB12_eq_true_iff.mpr he
      simp [hcc]
    · have he : BadF6 12 d = ∅ :=
        (carrier_iff_badF6_empty (show (0 : ℕ) < 12 by norm_num)).mp h
      have hcd : carrB12 d = true := carrB12_eq_true_iff.mpr he
      simp [hcd]
  have hcond : (covB12 a b c d && noTriB12 a b c d
      && (carrB12 a || carrB12 b || carrB12 c || carrB12 d)) = true := by
    simp only [hcov, hnotri, hcarr, Bool.and_true]
  unfold pcGood12 at hgood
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

/-! ## 装配：W = 12 子层放电（B2） -/

/-- **B2 的 W=12 子层并集界（无条件）**：`W = 12` 的 B2 失败
构型（覆盖 + `K5OvQuad`）在装配口径（杀手正性 + 锚极大性
`6 ∣ v → v < 12`）下满足 G6 并集界。 -/
theorem quad12_union_bound {v₀ v₁ v₂ v₃ : ℕ}
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < 12) (hmax1 : 6 ∣ v₁ → v₁ < 12)
    (hmax2 : 6 ∣ v₂ → v₂ < 12) (hmax3 : 6 ∣ v₃ → v₃ < 12)
    (hcover : BadF6 12 v₀ ∪ BadF6 12 v₁ ∪ BadF6 12 v₂ ∪ BadF6 12 v₃
      = Finset.range 12)
    (hquad : K5OvQuad 12 v₀ v₁ v₂ v₃) :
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
  have hq' : 1 ≤ quadCard6 12 v₀ v₁ v₂ v₃ := hquad
  have hpart : BadF6 12 ρ₀ ∪ BadF6 12 ρ₁ ∪ BadF6 12 ρ₂ ∪ BadF6 12 ρ₃
        = Finset.range 12
      ∧ 1 ≤ quadCard6 12 ρ₀ ρ₁ ρ₂ ρ₃ := by
    refine ⟨?_, ?_⟩
    · rw [hF0, hF1, hF2, hF3]; exact hcover
    · unfold quadCard6 at hq' ⊢
      rw [hF0, hF1, hF2, hF3]
      exact hq'
  have hlt := union_card_lt_of_checkQuad12 hρ₀mem hρ₁mem hρ₂mem hρ₃mem hpart
  unfold K5UnionBound
  rw [← hG0, ← hG1, ← hG2, ← hG3]
  exact hlt

/-- **B2 的 W=12 子层放电（覆盖形）**：`W = 12` 的覆盖 + B2
构型在装配口径下必有对径族之外的孤独时刻（经救援桥
`lonely_of_union_bound`）。 -/
theorem quad12_lonely_of_cover {v₀ v₁ v₂ v₃ : ℕ}
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < 12) (hmax1 : 6 ∣ v₁ → v₁ < 12)
    (hmax2 : 6 ∣ v₂ → v₂ < 12) (hmax3 : 6 ∣ v₃ → v₃ < 12)
    (hcover : BadF6 12 v₀ ∪ BadF6 12 v₁ ∪ BadF6 12 v₂ ∪ BadF6 12 v₃
      = Finset.range 12)
    (hquad : K5OvQuad 12 v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((12 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  lonely_of_union_bound (show (0 : ℕ) < 12 by norm_num)
    (quad12_union_bound hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3 hcover hquad)

/-- **B2 的 W=12 子层放电（`K5FailEq` 形）**：与 `fail_cases_v1`
的失败假设面逐字衔接——其 B2 析取支 `K5OvQuad W` 在
`W = 12`（装配口径、正性 + 锚极大性）下被放电。
至此 B2 分支在普查人口的 43.92%（W=12 子层）上关闭，
W=6 子层见 `quad6_lonely_of_fail6`；其余 `W ≥ 18` 部分
见残差 `K5OvQuadResid`。 -/
theorem quad12_lonely_of_fail12 {v₀ v₁ v₂ v₃ : ℕ}
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < 12) (hmax1 : 6 ∣ v₁ → v₁ < 12)
    (hmax2 : 6 ∣ v₂ → v₂ < 12) (hmax3 : 6 ∣ v₃ → v₃ < 12)
    (hfail : K5FailEq 12 v₀ v₁ v₂ v₃)
    (hquad : K5OvQuad 12 v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((12 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  quad12_lonely_of_cover hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
    ((antipodal6_fail_iff (show (0 : ℕ) < 12 by norm_num)).mpr hfail) hquad

/-! ## 装配：W = 12 子层放电（B4） -/

/-- **B4 的 W=12 子层并集界（无条件）**：`W = 12` 的 B4 失败
构型（覆盖 + `K5OvPairCarr`）在装配口径（杀手正性 +
锚极大性 `6 ∣ v → v < 12`）下满足 G6 并集界。载体划分
经坏集为空的形式随集合等式转移
（`carrier_iff_badF6_empty`）。 -/
theorem paircarr12_union_bound {v₀ v₁ v₂ v₃ : ℕ}
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < 12) (hmax1 : 6 ∣ v₁ → v₁ < 12)
    (hmax2 : 6 ∣ v₂ → v₂ < 12) (hmax3 : 6 ∣ v₃ → v₃ < 12)
    (hcover : BadF6 12 v₀ ∪ BadF6 12 v₁ ∪ BadF6 12 v₂ ∪ BadF6 12 v₃
      = Finset.range 12)
    (hpc : K5OvPairCarr 12 v₀ v₁ v₂ v₃) :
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
  have hpc' : tripSum6 12 v₀ v₁ v₂ v₃ = 0
      ∧ K5OvCarrier 12 v₀ v₁ v₂ v₃ := hpc
  have hpart : BadF6 12 ρ₀ ∪ BadF6 12 ρ₁ ∪ BadF6 12 ρ₂ ∪ BadF6 12 ρ₃
        = Finset.range 12
      ∧ tripSum6 12 ρ₀ ρ₁ ρ₂ ρ₃ = 0
      ∧ K5OvCarrier 12 ρ₀ ρ₁ ρ₂ ρ₃ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hF0, hF1, hF2, hF3]; exact hcover
    · have ht := hpc'.1
      unfold tripSum6 at ht ⊢
      rw [hF0, hF1, hF2, hF3]
      exact ht
    · rcases hpc'.2 with h | h | h | h
      · exact Or.inl ((carrier_iff_badF6_empty
          (show (0 : ℕ) < 12 by norm_num)).mpr (hF0.trans
            ((carrier_iff_badF6_empty
              (show (0 : ℕ) < 12 by norm_num)).mp h)))
      · exact Or.inr (Or.inl ((carrier_iff_badF6_empty
          (show (0 : ℕ) < 12 by norm_num)).mpr (hF1.trans
            ((carrier_iff_badF6_empty
              (show (0 : ℕ) < 12 by norm_num)).mp h))))
      · exact Or.inr (Or.inr (Or.inl ((carrier_iff_badF6_empty
          (show (0 : ℕ) < 12 by norm_num)).mpr (hF2.trans
            ((carrier_iff_badF6_empty
              (show (0 : ℕ) < 12 by norm_num)).mp h)))))
      · exact Or.inr (Or.inr (Or.inr ((carrier_iff_badF6_empty
          (show (0 : ℕ) < 12 by norm_num)).mpr (hF3.trans
            ((carrier_iff_badF6_empty
              (show (0 : ℕ) < 12 by norm_num)).mp h)))))
  have hlt := union_card_lt_of_checkPc12 hρ₀mem hρ₁mem hρ₂mem hρ₃mem hpart
  unfold K5UnionBound
  rw [← hG0, ← hG1, ← hG2, ← hG3]
  exact hlt

/-- **B4 的 W=12 子层放电（覆盖形）**：`W = 12` 的覆盖 + B4
构型在装配口径下必有对径族之外的孤独时刻（经救援桥
`lonely_of_union_bound`）。 -/
theorem paircarr12_lonely_of_cover {v₀ v₁ v₂ v₃ : ℕ}
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < 12) (hmax1 : 6 ∣ v₁ → v₁ < 12)
    (hmax2 : 6 ∣ v₂ → v₂ < 12) (hmax3 : 6 ∣ v₃ → v₃ < 12)
    (hcover : BadF6 12 v₀ ∪ BadF6 12 v₁ ∪ BadF6 12 v₂ ∪ BadF6 12 v₃
      = Finset.range 12)
    (hpc : K5OvPairCarr 12 v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((12 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  lonely_of_union_bound (show (0 : ℕ) < 12 by norm_num)
    (paircarr12_union_bound hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3 hcover hpc)

/-- **B4 的 W=12 子层放电（`K5FailEq` 形）**：与 `fail_cases_v1`
的失败假设面逐字衔接——其 B4 析取支 `K5OvPairCarr W` 在
`W = 12`（装配口径、正性 + 锚极大性）下被放电。
至此 B4 分支在普查人口的 93.40%（W=12 子层）上关闭，
W=6 子层见 `paircarr6_lonely_of_fail6`；其余 `W ≥ 18`
部分见残差 `K5OvPairCarrResid`。 -/
theorem paircarr12_lonely_of_fail12 {v₀ v₁ v₂ v₃ : ℕ}
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < 12) (hmax1 : 6 ∣ v₁ → v₁ < 12)
    (hmax2 : 6 ∣ v₂ → v₂ < 12) (hmax3 : 6 ∣ v₃ → v₃ < 12)
    (hfail : K5FailEq 12 v₀ v₁ v₂ v₃)
    (hpc : K5OvPairCarr 12 v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((12 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  paircarr12_lonely_of_cover hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
    ((antipodal6_fail_iff (show (0 : ℕ) < 12 by norm_num)).mpr hfail) hpc

/-! ## W = 6 子层接线（两支共用 M49 的 B1 放电） -/

/-- **B2 的 W=6 子层放电（`K5FailEq` 形）**：`W = 6` 的 B2
失败构型在装配口径（正性 + 锚极大性 `6 ∣ v → v < 6`）下
被放电——经 M49 的 `w6_lonely_of_cover`（其有限核查只用
覆盖假设、与分支无关；分支假设 `_hquad` 不被使用）。
普查内 W=6 处 B2 恒为 0（进展-51 §1），本接线使
`fail_cases_v1` 的 B2 析取支在 W=6 处亦有显式放电。 -/
theorem quad6_lonely_of_fail6 {W v₀ v₁ v₂ v₃ : ℕ} (hW : W = 6)
    (_hquad : K5OvQuad W v₀ v₁ v₂ v₃)
    (h0 : 0 < v₀) (h1 : 0 < v₁) (h2 : 0 < v₂) (h3 : 0 < v₃)
    (hm0 : 6 ∣ v₀ → v₀ < W) (hm1 : 6 ∣ v₁ → v₁ < W)
    (hm2 : 6 ∣ v₂ → v₂ < W) (hm3 : 6 ∣ v₃ → v₃ < W)
    (hfail : K5FailEq W v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((W : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
  subst hW
  exact w6_lonely_of_cover h0 h1 h2 h3
    (fun h6 => le_of_lt (hm0 h6)) (fun h6 => le_of_lt (hm1 h6))
    (fun h6 => le_of_lt (hm2 h6)) (fun h6 => le_of_lt (hm3 h6))
    ((antipodal6_fail_iff (show (0 : ℕ) < 6 by norm_num)).mpr hfail)

/-- **B4 的 W=6 子层放电（`K5FailEq` 形）**：同
`quad6_lonely_of_fail6`，经 M49 的 `w6_lonely_of_cover`
（分支假设 `_hpc` 不被使用）。普查内 W=6 处 B4 恒为 0
（进展-51 §1）。 -/
theorem paircarr6_lonely_of_fail6 {W v₀ v₁ v₂ v₃ : ℕ} (hW : W = 6)
    (_hpc : K5OvPairCarr W v₀ v₁ v₂ v₃)
    (h0 : 0 < v₀) (h1 : 0 < v₁) (h2 : 0 < v₂) (h3 : 0 < v₃)
    (hm0 : 6 ∣ v₀ → v₀ < W) (hm1 : 6 ∣ v₁ → v₁ < W)
    (hm2 : 6 ∣ v₂ → v₂ < W) (hm3 : 6 ∣ v₃ → v₃ < W)
    (hfail : K5FailEq W v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((W : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
  subst hW
  exact w6_lonely_of_cover h0 h1 h2 h3
    (fun h6 => le_of_lt (hm0 h6)) (fun h6 => le_of_lt (hm1 h6))
    (fun h6 => le_of_lt (hm2 h6)) (fun h6 => le_of_lt (hm3 h6))
    ((antipodal6_fail_iff (show (0 : ℕ) < 6 by norm_num)).mpr hfail)

/-! ## B2/B4 残差（逐字登记，未证） -/

/-- **B2 残差（逐字登记，未证）**：装配口径（`6 ∣ W` + 杀手
正性 + 锚极大性）下 `W ≥ 18` 的 B2 失败构型满足 G6 并集界。
与本文件已证的 `quad12_union_bound` 及 M49 的 W=6 放电
合取即 B2 分支在装配口径下的全量放电（经
`lonely_of_union_bound`）。

证据与路线（进展-51 §1/§2，皆为探针级、不冒充证明）：
本原口径普查（`w₄ ≤ 60`）中 B2 出现于
W ∈ {18, 24, 30, 36, 42, 48, 54, 60}，普查最小裕量依次为
4/8/10/14/24/20/32/34，恒正；W=18 层另经装配口径剩余类
完备扫描（mod 108、46 型）定真：通过四元组加权 186,624
个、最小裕量 4、裕量 ≤ 0 者 0（证据级——46 型内核核查
规模约为 W=12 机器的一个数量级，本期未立第二套机器）。
约化路线：(i) 缩放——并集界在 ×k 提升下恰乘 k
（`badG6_union_card_mul` 已证），BadF6 图样按块周期
复制为纸面论证，其形式化缺口（图样周期引理与
`quadCard6` 的缩放等式）已逐字登记于进展-50 §4；
(ii) 截面-3 下降——`quadCard6_section_three_eq`（M50）
已备接口，但覆盖（失败性）在其余两截面上的残量无
闭式（与 `K5OvBalancedDescent` 同根），不构成放电。
本残差与 B3 残差 `K5OvTriResid` 同属计数-分布墙外侧，
登记待后续里程碑。 -/
def K5OvQuadResid : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W → 6 ∣ W → 18 ≤ W →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    K5OvQuad W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **B4 残差（逐字登记，未证）**：装配口径（`6 ∣ W` + 杀手
正性 + 锚极大性）下 `W ≥ 18` 的 B4 失败构型满足 G6 并集界。
与本文件已证的 `paircarr12_union_bound` 及 M49 的 W=6
放电合取即 B4 分支在装配口径下的全量放电（经
`lonely_of_union_bound`）。

证据与路线（进展-51 §1/§2，皆为探针级、不冒充证明）：
本原口径普查（`w₄ ≤ 60`）中 B4 出现于
W ∈ {24, 36, 48, 60}（W=12 之外皆为 12 的倍数），普查
最小裕量依次为 16/32/32/48，恒正；每构型载体恰 1 名、
载体情形只有 `(W', v' 奇) = (2, ·)` 与 `(3, ·)` 两格
（W'=1 格从未出现）。W=18 层普查为空、装配口径剩余类
完备扫描（mod 108、46 型）通过加权 108,864 个、最小
裕量 8、裕量 ≤ 0 者 0；纸面空族猜想（W=18 构型 =
W=6 构型的 ×3 提升，而 W=6 处 B4 在普查口径恒空）
依赖未形式化的图样周期引理（进展-50 §4 已登记缺口），
不据此收窄本残差面。一般 W 的结构路线：载体形状已
由 M43 钉死（三格），但其余三杀手的纯两两覆盖在 G6
网格上的并集界仍需三杀手 badG6 的两两交下界，与
不交层 `K5FiberOverlapS` 同族的计数-分布缺口，无
现成闭式。本残差登记待后续里程碑。 -/
def K5OvPairCarrResid : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W → 6 ∣ W → 18 ≤ W →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    K5OvPairCarr W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

end LonelyRunner
