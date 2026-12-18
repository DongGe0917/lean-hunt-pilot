module

public import CaccettaHaggkvist.Theorem1
public import CaccettaHaggkvist.Theorem85
public import CaccettaHaggkvist.Girth
public import CaccettaHaggkvist.Ball
public import CaccettaHaggkvist.Subgraph
public import CaccettaHaggkvist.CycleRotate
public import Mathlib.Tactic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

open Classical

/-!
# CH(4) 的 n ≤ 20 有限情形分析（M2 第二十九棒）

Hoàng–Reed 1987, Theorem 2, Case 1（k=4）：t = ⌈n/4⌉ ≤ 5 的情形。
t ≥ 6（n ≥ 21）已由 `shen_theorem81` 覆盖；本文件做 t ≤ 5。

- `exists_cycle_of_girth_le`：girth 取到引理（供日后总装配）。
- `card_ge_five_of_four_le_outDegree`：δ⁺ ≥ 4 + 无环 ⟹ n ≥ 5。
- `girth_le_four_of_card_le_twelve`：t=3 归约（M(3) 排 g ≥ 5）。
- `girth_le_six_of_card_le_twenty`：t=4,5 归约（Corollary 8.6）。
- `sphere_two_card_ge_four_of_girth_ge_five`：Lemma A（girth ≥ 5 时 |S₂| ≥ 4）。
- `cycle_le_four_of_card_le_fourteen`：t=4、n ∈ {13,14} 闭合
 （`step1_good` + Lemma A；n ∈ {15,16} 的平均论证差 1–2，见进展-01.md 卡点）。
- `two_cycle_of_card_le_eight`：t=2 全闭（弧计数）。
-/

namespace Digraph

-- 本文件统一用 `Type`（与 `shen_M_all_chi` / `shen_corollary86` 的 `V : Type`
-- 对齐；用 `Type*` 作 section 变量时传给它们会报 universe 失配）。
variable {V : Type} {G : Digraph V} [Fintype V]

/-- girth 取到：有圈（δ⁺ ≥ 1）且 girth ≤ m 时，有长 ℓ ∈ [2, m] 的圈。 -/
public theorem exists_cycle_of_girth_le [Nonempty V] (hirr : ∀ v, ¬ G.Adj v v)
    (hδ : ∀ v, 1 ≤ G.outDegree v) {m : ℕ} (hm : G.girth ≤ m) (h2 : 2 ≤ G.girth) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ m ∧ G.HasCycleOfLength ℓ := by
  obtain ⟨ℓ₀, hℓ₀2, -, hℓ₀cyc⟩ :=
    exists_hasCycleOfLength_of_forall_one_le_outDegree (G := G) hirr hδ
  have hne : {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ}.Nonempty := ⟨ℓ₀, hℓ₀2, hℓ₀cyc⟩
  have hmem := Nat.sInf_mem hne
  exact ⟨G.girth, h2, hm, hmem.2⟩

/-- δ⁺ ≥ 4 + 无环 ⟹ n ≥ 5（出邻 4 个皆异于自身）。 -/
public theorem card_ge_five_of_four_le_outDegree [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v) :
    5 ≤ Fintype.card V := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h4 := hδ v₀
  rw [outDegree_eq_card_filter] at h4
  have hsub : Finset.univ.filter (fun w => G.Adj v₀ w) ⊆ Finset.univ.erase v₀ := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_erase]
    exact ⟨fun h => hirr v₀ (h ▸ hw.2), Finset.mem_univ w⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hle
  omega

/-- t=3 归约：n ≤ 12 时 girth ≤ 4（M(3) 排 g ≥ 5；剩 g=4 为硬核，见进展-01.md）。 -/
public theorem girth_le_four_of_card_le_twelve [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn : Fintype.card V ≤ 12) : G.girth ≤ 4 := by
  by_cases hg : 5 ≤ G.girth
  · have hδ1 : ∀ v, 1 ≤ G.outDegree v := fun v => le_trans (by norm_num) (hδ v)
    have hM := shen_M_all_chi 3 (by norm_num) (by norm_num) V G hδ1 hg hirr
    have ht0 : G.deficiency 3 = 0 :=
      (deficiency_eq_zero_iff G 3).mpr (fun v => le_trans (by norm_num) (hδ v))
    rw [ht0, Nat.add_zero] at hM
    omega
  · omega

/-- t=4,5 归约：n ≤ 20 时 girth ≤ 6（Corollary 8.6；剩 g=6 / g∈{5,6} 为硬核）。 -/
public theorem girth_le_six_of_card_le_twenty [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn : Fintype.card V ≤ 20) : G.girth ≤ 6 := by
  have hcor := shen_corollary86 G 4 (by norm_num) (by norm_num) hirr hδ
  have hle : (Fintype.card V + 4 - 1) / 4 ≤ 6 := by omega
  exact le_trans hcor (max_le hle (le_refl 6))

/-- 2-圈构造：双向边给出长 2 的圈。 -/
public theorem hasCycleOfLength_two_of_adj {u v : V} (huv : G.Adj u v)
    (hvu : G.Adj v u) (hne : u ≠ v) : G.HasCycleOfLength 2 := by
  refine ⟨![u, v], ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro i
    fin_cases i
    · show G.Adj u v
      exact huv
    · show G.Adj v u
      exact hvu

/-- Lemma A：girth ≥ 5 时 |S₂| ≥ 4。
若 |S₂| ≤ 3，则每点 y ∈ S₁ 在 S₁ 内有出邻（4 个出邻全在 S₁ ∪ S₂ 内），
故 S₁ 的诱导子图 δ⁺ ≥ 1，含长 ≤ |S₁| = 4 的圈，与 girth ≥ 5 矛盾。
（本引理要求每点出度恰为 4；t=4 闭合时由规整化供给。） -/
public theorem sphere_two_card_ge_four_of_girth_ge_five
    (hreg : ∀ v, G.outDegree v = 4) (hirr : ∀ v, ¬ G.Adj v v)
    (hg : 5 ≤ G.girth) (x : V) :
    4 ≤ (Sphere G x 2).card := by
  by_contra hcon
  push_neg at hcon
  -- dist = 1 即邻接
  have hdist1 : ∀ {y : V}, Reachable G x y → dist G x y = 1 → G.Adj x y := by
    intro y hreach hdist
    have hw1 := exists_walk_dist hreach
    rw [hdist] at hw1
    cases hw1 with
    | step hAdj hw0 =>
      have h := Walk.eq_of_length_zero hw0
      rwa [h] at hAdj
  -- S₁ = 出邻集，故 |S₁| = 4
  have hS1eq : Sphere G x 1 = Finset.univ.filter (fun w => G.Adj x w) := by
    ext w
    simp only [mem_sphere, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hreach, hdist⟩
      exact hdist1 hreach hdist
    · intro hAdj
      have hne : w ≠ x := fun h => hirr x (h ▸ hAdj)
      refine ⟨reachable_of_walk (Walk.of_adj hAdj), ?_⟩
      have hle : dist G x w ≤ 1 := dist_le_of_walk (Walk.of_adj hAdj)
      have h0 : dist G x w ≠ 0 := by
        intro h0
        exact hne (eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hAdj)) h0).symm
      omega
  have hS1card : (Sphere G x 1).card = 4 := by
    rw [hS1eq, ← outDegree_eq_card_filter]
    exact hreg x
  -- S₁ 与 S₂ 不交
  have hdisj : Disjoint (Sphere G x 1) (Sphere G x 2) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_sphere] at hw1 hw2
    omega
  -- 每点 y ∈ S₁ 的出邻全在 S₁ ∪ S₂ 内
  have hout : ∀ y ∈ Sphere G x 1, ∀ w, G.Adj y w → w ∈ Sphere G x 1 ∪ Sphere G x 2 := by
    intro y hy w hw
    have hy' := hy
    rw [mem_sphere] at hy'
    have hxy : G.Adj x y := hdist1 hy'.1 hy'.2
    have hne : x ≠ y := by
      intro h
      subst h
      have h0 := dist_self (G := G) x
      omega
    have hwball : w ∈ Ball G x 2 := succ_mem_ball hy hw
    have hball2 : Ball G x 2 = Ball G x 1 ∪ Sphere G x 2 := ball_succ x 1
    have hball1 : Ball G x 1 = Ball G x 0 ∪ Sphere G x 1 := ball_succ x 0
    rw [hball2, hball1, ball_zero] at hwball
    rcases Finset.mem_union.mp hwball with hmem | hmem
    · rcases Finset.mem_union.mp hmem with hmem | hmem
      · rw [Finset.mem_singleton] at hmem
        subst hmem
        exfalso
        have h2cyc := hasCycleOfLength_two_of_adj (G := G) hxy hw hne
        have hg2 : G.girth ≤ 2 := G.girth_le_of_hasCycleOfLength (by norm_num) h2cyc
        omega
      · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ hmem
  -- 每点 y ∈ S₁ 在 S₁ 内至少有一个出邻
  have hone : ∀ y ∈ Sphere G x 1,
      1 ≤ (Finset.univ.filter (fun w => w ∈ Sphere G x 1 ∧ G.Adj y w)).card := by
    intro y hy
    have hcard : (Finset.univ.filter (fun w => G.Adj y w)).card = 4 := by
      rw [← outDegree_eq_card_filter]
      exact hreg y
    have hsub : Finset.univ.filter (fun w => G.Adj y w) ⊆ Sphere G x 1 ∪ Sphere G x 2 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      exact hout y hy w hw.2
    have hsplit : Finset.univ.filter (fun w => G.Adj y w) =
        (Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 1) ∪
        (Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 2) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hw := hsub (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h)
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    have hdisj2 : Disjoint
        ((Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 1))
        ((Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 2)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      exact Finset.disjoint_left.mp hdisj hw1.2 hw2.2
    have hle2 : ((Finset.univ.filter (fun w => G.Adj y w)).filter
        (· ∈ Sphere G x 2)).card ≤ (Sphere G x 2).card := by
      apply Finset.card_le_card
      intro w hw
      rw [Finset.mem_filter] at hw
      exact hw.2
    have hsum : (Finset.univ.filter (fun w => G.Adj y w)).card =
        ((Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 1)).card +
        ((Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 2)).card := by
      rw [← Finset.card_union_of_disjoint hdisj2, ← hsplit]
    have heq : (Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 1)
        = Finset.univ.filter (fun w => w ∈ Sphere G x 1 ∧ G.Adj y w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [heq] at hsum
    omega
  -- S₁ 非空，取一点供 Nonempty 实例
  have hne1 : (Sphere G x 1).Nonempty := by
    rw [← Finset.card_pos, hS1card]
    norm_num
  obtain ⟨y₀, hy₀⟩ := hne1
  haveI : Nonempty (Sphere G x 1) := ⟨⟨y₀, hy₀⟩⟩
  -- S₁ 诱导子图每点出度 ≥ 1
  have hδ1 : ∀ a : Sphere G x 1, 1 ≤ (G.inducedSubgraph (Sphere G x 1)).outDegree a := by
    intro a
    have h := outDegree_induced_eq (G := G) (Sphere G x 1) a.2
    exact h ▸ hone a.1 a.2
  obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ :=
    exists_hasCycleOfLength_of_forall_one_le_outDegree
      (G := G.inducedSubgraph (Sphere G x 1))
      (fun a => inducedSubgraph_irrefl hirr a) hδ1
  have hcardS1 : Fintype.card (Sphere G x 1) = 4 := by
    rw [Fintype.card_coe, hS1card]
  have hℓ4 : ℓ ≤ 4 := by rw [hcardS1] at hℓle; exact hℓle
  have hℓG := hasCycleOfLength_of_induced (G := G) hℓcyc
  have hg4 : G.girth ≤ 4 := le_trans (G.girth_le_of_hasCycleOfLength hℓ2 hℓG) hℓ4
  omega

/-- t=4、n ∈ {13,14} 闭合：`step1_good`（t 偶、t·k₁=16 ≥ n+2）供步骤 (1)，
i=2 得 |S₂| ≤ 2，与 Lemma A 的 |S₂| ≥ 4 矛盾。
n ∈ {15,16} 时平均论证差 1–2，步骤 (1) 未供，见进展-01.md 卡点。 -/
public theorem cycle_le_four_of_card_le_fourteen [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn13 : 13 ≤ Fintype.card V) (hn14 : Fintype.card V ≤ 14) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ 4 ∧ G.HasCycleOfLength ℓ := by
  by_contra hno
  push_neg at hno
  -- 反设无长 ≤ 4 的圈 ⟹ IsCounterexample 4 G（ℓ ≤ 4 时 ℓ*4 ≤ 16 < n+4）
  have hce : IsCounterexample 4 G := by
    refine ⟨hirr, hδ, ?_⟩
    rintro ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩
    have hℓ4 : ℓ ≤ 4 := by
      by_contra hc
      push_neg at hc
      have h5 : 5 ≤ ℓ := hc
      omega
    exact hno ℓ hℓ2 hℓ4 hℓcyc
  obtain ⟨H, hsub, hdegH, hceH⟩ := exists_regular_counterexample G hce
  -- step1_good 供步骤 (1)：t = 4
  obtain ⟨x, i, hi_pos, hi_le, hi_small, -⟩ :=
    step1_good (G := H) hceH (n := Fintype.card V) (t := 4)
      rfl (by omega) (by omega) (by norm_num) (by norm_num) (by omega)
  -- |S₁| ≥ 4，|T₁| = 1 + |S₁| ≥ 5
  have hS1 : 4 ≤ (Sphere H x 1).card := by
    have hsub1 : Finset.univ.filter (fun w => H.Adj x w) ⊆ Sphere H x 1 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨-, hwx⟩ := hw
      rw [mem_sphere]
      refine ⟨reachable_of_walk (Walk.of_adj hwx), ?_⟩
      have hle : dist H x w ≤ 1 := dist_le_of_walk (Walk.of_adj hwx)
      have hne : w ≠ x := by
        intro h
        rw [h] at hwx
        exact hceH.1 x hwx
      have h0 : dist H x w ≠ 0 := by
        intro h0
        have hwx' := eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hwx)) h0
        exact hne hwx'.symm
      omega
    have hdeg1 : 4 ≤ (Finset.univ.filter (fun w => H.Adj x w)).card := by
      rw [← outDegree_eq_card_filter, hdegH x]
    exact le_trans hdeg1 (Finset.card_le_card hsub1)
  have hT1 : (Ball H x 1).card = 1 + (Sphere H x 1).card := by
    have h := card_ball_succ (G := H) x 0
    rw [ball_zero, Finset.card_singleton] at h
    exact h
  -- i = 2（i=1 时 |T₁| ≥ 5 > 4，与 hi_small 矛盾）
  have hi2 : i = 2 := by
    by_cases hi1 : i = 1
    · subst hi1
      omega
    · omega
  subst hi2
  -- |T₂| < 8 且 |T₁| ≥ 5，故 |S₂| ≤ 2
  have hT2 : (Ball H x 2).card = (Ball H x 1).card + (Sphere H x 2).card := by
    have h := card_ball_succ (G := H) x 1
    exact h
  have hS2le : (Sphere H x 2).card ≤ 2 := by omega
  -- girth H ≥ 5（H 是反例，故无长 ≤ 4 的圈），Lemma A 得 |S₂| ≥ 4，矛盾
  have hg5 : 5 ≤ H.girth := by
    by_contra hc
    push_neg at hc
    have hδ1 : ∀ v, 1 ≤ H.outDegree v := fun v => by rw [hdegH v]; norm_num
    obtain ⟨ℓ₀, hℓ₀2, -, hℓ₀cyc⟩ :=
      exists_hasCycleOfLength_of_forall_one_le_outDegree (G := H) hceH.1 hδ1
    have hne : {ℓ | 2 ≤ ℓ ∧ H.HasCycleOfLength ℓ}.Nonempty := ⟨ℓ₀, hℓ₀2, hℓ₀cyc⟩
    have hmem := Nat.sInf_mem hne
    have hg4 : H.girth ≤ 4 := by omega
    exact hceH.2.2 ⟨H.girth, hmem.1, by omega, hmem.2⟩
  have hS2ge := sphere_two_card_ge_four_of_girth_ge_five (G := H) hdegH hceH.1 hg5 x
  omega

/-- t=2 全闭：n ≤ 8 时有 2-圈（弧计数：无 2-圈则弧数 ≤ C(n,2)，但弧数 ≥ 4n）。 -/
public theorem two_cycle_of_card_le_eight [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn : Fintype.card V ≤ 8) : G.HasCycleOfLength 2 := by
  by_contra hno
  -- 无 2-圈：双向边不存在
  have hno2 : ∀ u v, G.Adj u v → ¬ G.Adj v u := by
    intro u v huv hvu
    have hne : u ≠ v := fun h => hirr u (h ▸ huv)
    exact hno (hasCycleOfLength_two_of_adj huv hvu hne)
  -- 纤维：v 的出弧集与 {w | Adj v w} 的像一一对应
  have hfib : ∀ v : V, {p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) |
        p.1 = v}
        = (Finset.univ.filter (fun w => G.Adj v w)).image (fun w => (v, w)) := by
    intro v
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      obtain ⟨hAdj, rfl⟩ := h
      exact ⟨b, hAdj, rfl⟩
    · rintro ⟨w, hw, hvw⟩
      obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq v w a b).mp hvw
      exact ⟨hw, rfl⟩
  -- |A| ≥ 4n：fiberwise 计数
  have hcardA : 4 * Fintype.card V ≤
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card := by
    have hfibsum : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card
        = ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (s := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2))
        (t := Finset.univ) (fun p _ => Finset.mem_univ p.1)]
      apply Finset.sum_congr rfl
      intro v _
      rw [hfib v, Finset.card_image_of_injective _
        (fun a b h => congrArg Prod.snd h)]
    rw [hfibsum]
    have hsum4 : (∑ _v : V, 4) = 4 * Fintype.card V := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    calc 4 * Fintype.card V = ∑ _v : V, 4 := hsum4.symm
      _ ≤ ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card := by
            apply Finset.sum_le_sum
            intro v _
            rw [← outDegree_eq_card_filter]
            exact hδ v
  -- 弧 → 无序对是单射（无 2-圈 + 无环）
  have hinj : Set.InjOn (fun p : V × V => ({p.1, p.2} : Finset V))
      ↑(Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)) := by
    intro p hp q hq hpq
    have hpq' : ({p.1, p.2} : Finset V) = ({q.1, q.2} : Finset V) := hpq
    have hpAdj : G.Adj p.1 p.2 := by
      have hmem : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := hp
      rw [Finset.mem_filter] at hmem
      exact hmem.2
    have hqAdj : G.Adj q.1 q.2 := by
      have hmem : q ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := hq
      rw [Finset.mem_filter] at hmem
      exact hmem.2
    have hpne : p.1 ≠ p.2 := fun h => hirr p.1 (h ▸ hpAdj)
    have hqne : q.1 ≠ q.2 := fun h => hirr q.1 (h ▸ hqAdj)
    have hq1 : q.1 = p.1 ∨ q.1 = p.2 := by
      have hmem : q.1 ∈ ({p.1, p.2} : Finset V) := by rw [hpq']; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
    have hq2 : q.2 = p.1 ∨ q.2 = p.2 := by
      have hmem : q.2 ∈ ({p.1, p.2} : Finset V) := by rw [hpq']; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
    rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hqne
    · exact Prod.ext h1.symm h2.symm
    · exfalso
      rw [h1, h2] at hqAdj
      exact hno2 p.1 p.2 hpAdj hqAdj
    · exact absurd (h1.trans h2.symm) hqne
  have hmaps : Set.MapsTo (fun p : V × V => ({p.1, p.2} : Finset V))
      ↑(Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2))
      ↑(Finset.powersetCard 2 (Finset.univ : Finset V)) := by
    intro p hp
    have hpAdj : G.Adj p.1 p.2 := by
      have hmem : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := hp
      rw [Finset.mem_filter] at hmem
      exact hmem.2
    have hpne : p.1 ≠ p.2 := fun h => hirr p.1 (h ▸ hpAdj)
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hpne⟩
  -- 4n ≤ C(n,2) = n(n−1)/2 ⟹ n ≥ 9，矛盾
  have hle := Finset.card_le_card_of_injOn (fun p : V × V => ({p.1, p.2} : Finset V))
    hmaps hinj
  rw [Finset.card_powersetCard, Finset.card_univ, Nat.choose_two_right] at hle
  have hn1 : 0 < Fintype.card V := Fintype.card_pos
  have hle2 : 4 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) / 2 :=
    le_trans hcardA hle
  have h8 : 4 * Fintype.card V * 2 ≤ Fintype.card V * (Fintype.card V - 1) :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hle2
  have h9 : 8 ≤ Fintype.card V - 1 :=
    Nat.le_of_mul_le_mul_left
      (by calc Fintype.card V * 8 = 4 * Fintype.card V * 2 := by ring
        _ ≤ Fintype.card V * (Fintype.card V - 1) := h8) hn1
  have h5 : 5 ≤ Fintype.card V := card_ge_five_of_four_le_outDegree hirr hδ
  omega

/-- 逐点 |S₂| ≥ 3（girth ≥ 4 时）：S₁ 内弧 ≤ C(4,2)=6，故 S₁→S₂ 弧 ≥ 10，|S₂| ≥ 3。
证明：每点 y ∈ S₁ 的 4 条出边全在 S₁ ∪ S₂ 内；S₁ 内弧 ≤ 6（无 2-圈，
弧 → 无序对单射）；故 S₁→S₂ 弧 ≥ 16−6 = 10，而每点 z ∈ S₂ 至多收 4 条，
得 4|S₂| ≥ 10。 -/
public theorem sphere_two_card_ge_three_of_girth_ge_four
    (hreg : ∀ v, G.outDegree v = 4) (hirr : ∀ v, ¬ G.Adj v v)
    (hg : 4 ≤ G.girth) (x : V) :
    3 ≤ (Sphere G x 2).card := by
  -- dist = 1 即邻接（与 Lemma A 同）
  have hdist1 : ∀ {y : V}, Reachable G x y → dist G x y = 1 → G.Adj x y := by
    intro y hreach hdist
    have hw1 := exists_walk_dist hreach
    rw [hdist] at hw1
    cases hw1 with
    | step hAdj hw0 =>
      have h := Walk.eq_of_length_zero hw0
      rwa [h] at hAdj
  -- S₁ = 出邻集，故 |S₁| = 4
  have hS1eq : Sphere G x 1 = Finset.univ.filter (fun w => G.Adj x w) := by
    ext w
    simp only [mem_sphere, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hreach, hdist⟩
      exact hdist1 hreach hdist
    · intro hAdj
      have hne : w ≠ x := fun h => hirr x (h ▸ hAdj)
      refine ⟨reachable_of_walk (Walk.of_adj hAdj), ?_⟩
      have hle : dist G x w ≤ 1 := dist_le_of_walk (Walk.of_adj hAdj)
      have h0 : dist G x w ≠ 0 := by
        intro h0
        exact hne (eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hAdj)) h0).symm
      omega
  have hS1card : (Sphere G x 1).card = 4 := by
    rw [hS1eq, ← outDegree_eq_card_filter]
    exact hreg x
  -- S₁ 与 S₂ 不交
  have hdisj : Disjoint (Sphere G x 1) (Sphere G x 2) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_sphere] at hw1 hw2
    omega
  -- 每点 y ∈ S₁ 的出邻全在 S₁ ∪ S₂ 内（girth ≥ 4 已够排 2-圈）
  have hout : ∀ y ∈ Sphere G x 1, ∀ w, G.Adj y w → w ∈ Sphere G x 1 ∪ Sphere G x 2 := by
    intro y hy w hw
    have hy' := hy
    rw [mem_sphere] at hy'
    have hxy : G.Adj x y := hdist1 hy'.1 hy'.2
    have hne : x ≠ y := by
      intro h
      subst h
      have h0 := dist_self (G := G) x
      omega
    have hwball : w ∈ Ball G x 2 := succ_mem_ball hy hw
    have hball2 : Ball G x 2 = Ball G x 1 ∪ Sphere G x 2 := ball_succ x 1
    have hball1 : Ball G x 1 = Ball G x 0 ∪ Sphere G x 1 := ball_succ x 0
    rw [hball2, hball1, ball_zero] at hwball
    rcases Finset.mem_union.mp hwball with hmem | hmem
    · rcases Finset.mem_union.mp hmem with hmem | hmem
      · rw [Finset.mem_singleton] at hmem
        subst hmem
        exfalso
        have h2cyc := hasCycleOfLength_two_of_adj (G := G) hxy hw hne
        have hg2 : G.girth ≤ 2 := G.girth_le_of_hasCycleOfLength (by norm_num) h2cyc
        omega
      · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ hmem
  -- 每点 y ∈ S₁ 的出邻在 S₁/S₂ 内按 4 分配
  have hsplit4 : ∀ y ∈ Sphere G x 1,
      (Finset.univ.filter (fun w => w ∈ Sphere G x 1 ∧ G.Adj y w)).card +
        (Finset.univ.filter (fun w => w ∈ Sphere G x 2 ∧ G.Adj y w)).card = 4 := by
    intro y hy
    have hcard : (Finset.univ.filter (fun w => G.Adj y w)).card = 4 := by
      rw [← outDegree_eq_card_filter]
      exact hreg y
    have hsub : Finset.univ.filter (fun w => G.Adj y w) ⊆ Sphere G x 1 ∪ Sphere G x 2 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      exact hout y hy w hw.2
    have hsplit : Finset.univ.filter (fun w => G.Adj y w) =
        (Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 1) ∪
        (Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 2) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hw := hsub (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h)
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    have hdisj2 : Disjoint
        ((Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 1))
        ((Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 2)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      exact Finset.disjoint_left.mp hdisj hw1.2 hw2.2
    have heq1 : (Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 1)
        = Finset.univ.filter (fun w => w ∈ Sphere G x 1 ∧ G.Adj y w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have heq2 : (Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 2)
        = Finset.univ.filter (fun w => w ∈ Sphere G x 2 ∧ G.Adj y w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum : (Finset.univ.filter (fun w => G.Adj y w)).card =
        ((Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 1)).card +
        ((Finset.univ.filter (fun w => G.Adj y w)).filter (· ∈ Sphere G x 2)).card := by
      rw [← Finset.card_union_of_disjoint hdisj2, ← hsplit]
    rw [heq1, heq2] at hsum
    omega
  -- 弧集 A（S₁ 内）：|A| ≤ 6
  have hA : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1)).card ≤ 6 := by
    have hinj : Set.InjOn (fun p : V × V => ({p.1, p.2} : Finset V))
        ↑(Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1)) := by
      intro p hp q hq hpq
      have hpq' : ({p.1, p.2} : Finset V) = ({q.1, q.2} : Finset V) := hpq
      have hpAdj : G.Adj p.1 p.2 := by
        have hmem : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1) := hp
        rw [Finset.mem_filter] at hmem
        exact hmem.2.1
      have hqAdj : G.Adj q.1 q.2 := by
        have hmem : q ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1) := hq
        rw [Finset.mem_filter] at hmem
        exact hmem.2.1
      have hpne : p.1 ≠ p.2 := fun h => hirr p.1 (h ▸ hpAdj)
      have hqne : q.1 ≠ q.2 := fun h => hirr q.1 (h ▸ hqAdj)
      have hq1 : q.1 = p.1 ∨ q.1 = p.2 := by
        have hmem : q.1 ∈ ({p.1, p.2} : Finset V) := by rw [hpq']; simp
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem
      have hq2 : q.2 = p.1 ∨ q.2 = p.2 := by
        have hmem : q.2 ∈ ({p.1, p.2} : Finset V) := by rw [hpq']; simp
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        exact hmem
      rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hqne
      · exact Prod.ext h1.symm h2.symm
      · exfalso
        rw [h1, h2] at hqAdj
        have h2cyc := hasCycleOfLength_two_of_adj (G := G) hpAdj hqAdj hpne
        have hg2 : G.girth ≤ 2 := G.girth_le_of_hasCycleOfLength (by norm_num) h2cyc
        omega
      · exact absurd (h1.trans h2.symm) hqne
    have hmaps : Set.MapsTo (fun p : V × V => ({p.1, p.2} : Finset V))
        ↑(Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1))
        ↑(Finset.powersetCard 2 (Sphere G x 1)) := by
      intro p hp
      have hpAdj : G.Adj p.1 p.2 := by
        have hmem : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1) := hp
        rw [Finset.mem_filter] at hmem
        exact hmem.2.1
      have hp1 : p.1 ∈ Sphere G x 1 := by
        have hmem : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1) := hp
        rw [Finset.mem_filter] at hmem
        exact hmem.2.2.1
      have hp2 : p.2 ∈ Sphere G x 1 := by
        have hmem : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1) := hp
        rw [Finset.mem_filter] at hmem
        exact hmem.2.2.2
      have hpne : p.1 ≠ p.2 := fun h => hirr p.1 (h ▸ hpAdj)
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.insert_subset hp1 (Finset.singleton_subset_iff.mpr hp2), Finset.card_pair hpne⟩
    have hle := Finset.card_le_card_of_injOn (fun p : V × V => ({p.1, p.2} : Finset V)) hmaps hinj
    rw [Finset.card_powersetCard, hS1card] at hle
    have h6 : Nat.choose 4 2 = 6 := by decide
    omega
  -- fiberwise：|A| = Σ_{y∈S₁} |{w∈S₁ : y→w}|
  have hsumA : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1)).card
      = ∑ y ∈ Sphere G x 1, (Finset.univ.filter (fun w => w ∈ Sphere G x 1 ∧ G.Adj y w)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (s := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1))
      (t := Sphere G x 1) (fun p hp => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hp; exact hp.2.2.1)]
    apply Finset.sum_congr rfl
    intro y hy
    have hbij : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1)).filter (fun p => p.1 = y)
        = (Finset.univ.filter (fun w => w ∈ Sphere G x 1 ∧ G.Adj y w)).image (fun w => (y, w)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨⟨hAdj, -, hb1⟩, rfl⟩ := h
        exact ⟨b, ⟨hb1, hAdj⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hAdj⟩, hvw⟩
        obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq y w a b).mp hvw
        exact ⟨⟨hAdj, hy, hw⟩, rfl⟩
    rw [hbij, Finset.card_image_of_injective _
      (fun a b h => congrArg Prod.snd h)]
  -- fiberwise：|B| = Σ_{y∈S₁} |{w∈S₂ : y→w}|
  have hsumB : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 2)).card
      = ∑ y ∈ Sphere G x 1, (Finset.univ.filter (fun w => w ∈ Sphere G x 2 ∧ G.Adj y w)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (s := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 2))
      (t := Sphere G x 1) (fun p hp => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hp; exact hp.2.2.1)]
    apply Finset.sum_congr rfl
    intro y hy
    have hbij : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 2)).filter (fun p => p.1 = y)
        = (Finset.univ.filter (fun w => w ∈ Sphere G x 2 ∧ G.Adj y w)).image (fun w => (y, w)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨⟨hAdj, -, hb1⟩, rfl⟩ := h
        exact ⟨b, ⟨hb1, hAdj⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hAdj⟩, hvw⟩
        obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq y w a b).mp hvw
        exact ⟨⟨hAdj, hy, hw⟩, rfl⟩
    rw [hbij, Finset.card_image_of_injective _
      (fun a b h => congrArg Prod.snd h)]
  -- fiberwise（第二坐标）：|B| = Σ_{z∈S₂} |{y∈S₁ : y→z}|
  have hsumB2 : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 2)).card
      = ∑ z ∈ Sphere G x 2, (Finset.univ.filter (fun y => y ∈ Sphere G x 1 ∧ G.Adj y z)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
      (s := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 2))
      (t := Sphere G x 2) (fun p hp => by
        simp only [Finset.mem_coe, Finset.mem_filter] at hp; exact hp.2.2.2)]
    apply Finset.sum_congr rfl
    intro z hz
    have hbij : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 2)).filter (fun p => p.2 = z)
        = (Finset.univ.filter (fun y => y ∈ Sphere G x 1 ∧ G.Adj y z)).image (fun y => (y, z)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨⟨hAdj, ha1, -⟩, rfl⟩ := h
        exact ⟨a, ⟨ha1, hAdj⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hAdj⟩, hvw⟩
        obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq y z a b).mp hvw
        exact ⟨⟨hAdj, hy, hz⟩, rfl⟩
    rw [hbij, Finset.card_image_of_injective _
      (fun a b h => congrArg Prod.fst h)]
  -- 总数：16 = |A| + |B|
  have htot : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 1)).card +
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 2)).card = 16 := by
    have h16 : ∑ _y ∈ Sphere G x 1, (4 : ℕ) = 16 := by
      rw [Finset.sum_const, hS1card]
      norm_num
    have hper : ∑ y ∈ Sphere G x 1, ((Finset.univ.filter (fun w => w ∈ Sphere G x 1 ∧ G.Adj y w)).card +
        (Finset.univ.filter (fun w => w ∈ Sphere G x 2 ∧ G.Adj y w)).card) = 16 := by
      rw [← h16]
      apply Finset.sum_congr rfl
      intro y hy
      exact hsplit4 y hy
    rw [Finset.sum_add_distrib] at hper
    rw [← hsumA, ← hsumB] at hper
    exact hper
  -- |B| ≤ 4|S₂|
  have hB : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ p.1 ∈ Sphere G x 1 ∧ p.2 ∈ Sphere G x 2)).card
      ≤ 4 * (Sphere G x 2).card := by
    rw [hsumB2]
    calc ∑ z ∈ Sphere G x 2, (Finset.univ.filter (fun y => y ∈ Sphere G x 1 ∧ G.Adj y z)).card
        ≤ ∑ _z ∈ Sphere G x 2, (4 : ℕ) := by
          apply Finset.sum_le_sum
          intro z _
          calc (Finset.univ.filter (fun y => y ∈ Sphere G x 1 ∧ G.Adj y z)).card
              ≤ (Sphere G x 1).card := by
                apply Finset.card_le_card
                intro y hy
                rw [Finset.mem_filter] at hy
                exact hy.2.1
            _ = 4 := hS1card
      _ = 4 * (Sphere G x 2).card := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  omega

/-- 平均论证（反向球版，`step1_avg` 的特例）：逐点 |T₂| ≥ c 时某点 |U₂| ≥ c。
证明：双计数 Σ|U₂| = Σ|T₂| ≥ c·n，故平均 ≥ c。 -/
public theorem exists_rev_ball_two_ge_of_forall_ge [Nonempty V] {c : ℕ}
    (h : ∀ x : V, c ≤ (Ball G x 2).card) :
    ∃ x₀ : V, c ≤ (Ball G.reverse x₀ 2).card := by
  by_contra hcon
  push_neg at hcon
  have hsum : ∑ x : V, (Ball G.reverse x 2).card < Fintype.card V * c := by
    have h1 : ∑ x : V, (Ball G.reverse x 2).card < ∑ _x : V, c := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro x _
      exact hcon x
    rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  rw [← sum_card_ball_eq_sum_card_ball_reverse (G := G) 2] at hsum
  have hle : Fintype.card V * c ≤ ∑ x : V, (Ball G x 2).card := by
    have h2 : (∑ _x : V, c) ≤ ∑ x : V, (Ball G x 2).card := by
      apply Finset.sum_le_sum
      intro x _
      exact h x
    rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

/-- t=4、n ∈ {15,16} 闭合：Lemma A 给逐点 |T₂| ≥ 9，平均论证得某点
|T₂| + |U₂| ≥ 18 ≥ n+2，交集给长 ≤ 4 的闭游走。 -/
public theorem cycle_le_four_of_card_le_sixteen [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn15 : 15 ≤ Fintype.card V) (hn16 : Fintype.card V ≤ 16) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ 4 ∧ G.HasCycleOfLength ℓ := by
  by_contra hno
  push_neg at hno
  -- 反设无长 ≤ 4 的圈 ⟹ IsCounterexample 4 G
  have hce : IsCounterexample 4 G := by
    refine ⟨hirr, hδ, ?_⟩
    rintro ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩
    have hℓ4 : ℓ ≤ 4 := by
      by_contra hc
      push_neg at hc
      have h5 : 5 ≤ ℓ := hc
      omega
    exact hno ℓ hℓ2 hℓ4 hℓcyc
  obtain ⟨H, hsub, hdegH, hceH⟩ := exists_regular_counterexample G hce
  -- girth H ≥ 5（H 是反例，故无长 ≤ 4 的圈）
  have hg5 : 5 ≤ H.girth := by
    by_contra hc
    push_neg at hc
    have hδ1 : ∀ v, 1 ≤ H.outDegree v := fun v => by rw [hdegH v]; norm_num
    obtain ⟨ℓ₀, hℓ₀2, -, hℓ₀cyc⟩ :=
      exists_hasCycleOfLength_of_forall_one_le_outDegree (G := H) hceH.1 hδ1
    have hne : {ℓ | 2 ≤ ℓ ∧ H.HasCycleOfLength ℓ}.Nonempty := ⟨ℓ₀, hℓ₀2, hℓ₀cyc⟩
    have hmem := Nat.sInf_mem hne
    have hg4 : H.girth ≤ 4 := by omega
    exact hceH.2.2 ⟨H.girth, hmem.1, by omega, hmem.2⟩
  -- 逐点 |T₂| ≥ 9：|T₁| = 5，|S₂| ≥ 4（Lemma A）
  have hT2 : ∀ x : V, 9 ≤ (Ball H x 2).card := by
    intro x
    have hS2ge := sphere_two_card_ge_four_of_girth_ge_five (G := H) hdegH hceH.1 hg5 x
    have hT1 : (Ball H x 1).card = 1 + (Sphere H x 1).card := by
      have h := card_ball_succ (G := H) x 0
      rw [ball_zero, Finset.card_singleton] at h
      exact h
    have hS1 : (Sphere H x 1).card = 4 := by
      have hS1eq : Sphere H x 1 = Finset.univ.filter (fun w => H.Adj x w) := by
        ext w
        simp only [mem_sphere, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hreach, hdist⟩
          have hw1 := exists_walk_dist hreach
          rw [hdist] at hw1
          cases hw1 with
          | step hAdj hw0 =>
            have hh := Walk.eq_of_length_zero hw0
            rwa [hh] at hAdj
        · intro hAdj
          have hne : w ≠ x := fun h => hceH.1 x (h ▸ hAdj)
          refine ⟨reachable_of_walk (Walk.of_adj hAdj), ?_⟩
          have hle : dist H x w ≤ 1 := dist_le_of_walk (Walk.of_adj hAdj)
          have h0 : dist H x w ≠ 0 := by
            intro h0
            exact hne (eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hAdj)) h0).symm
          omega
      rw [hS1eq, ← outDegree_eq_card_filter]
      exact hdegH x
    have hT2eq : (Ball H x 2).card = (Ball H x 1).card + (Sphere H x 2).card := by
      have h := card_ball_succ (G := H) x 1
      exact h
    omega
  -- 平均论证：某点 |T₂| + |U₂| ≥ 18
  obtain ⟨x₀, hU2⟩ := exists_rev_ball_two_ge_of_forall_ge (G := H) (c := 9) hT2
  have havg : 18 ≤ (Ball H x₀ 2).card + (Ball H.reverse x₀ 2).card := by
    have h1 := hT2 x₀
    omega
  -- 交集基数 ≥ 2
  have hinter : 2 ≤ (Ball H x₀ 2 ∩ Ball H.reverse x₀ 2).card := by
    have hunion : (Ball H x₀ 2 ∪ Ball H.reverse x₀ 2).card ≤ Fintype.card V := by
      calc (Ball H x₀ 2 ∪ Ball H.reverse x₀ 2).card
          ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := by rw [Finset.card_univ]
    have hcard := Finset.card_union_add_card_inter (Ball H x₀ 2) (Ball H.reverse x₀ 2)
    omega
  -- 取交集中 ≠ x₀ 的点
  obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := Finset.one_lt_card_iff.mp
    (show 1 < (Ball H x₀ 2 ∩ Ball H.reverse x₀ 2).card by omega)
  have hy : ∃ y ∈ Ball H x₀ 2 ∩ Ball H.reverse x₀ 2, y ≠ x₀ := by
    by_cases h1 : y₁ = x₀
    · exact ⟨y₂, hy₂, fun h => hne (by rw [h1, h])⟩
    · exact ⟨y₁, hy₁, h1⟩
  obtain ⟨y, hy_mem, hy_ne⟩ := hy
  rw [Finset.mem_inter, mem_ball, mem_ball_reverse] at hy_mem
  obtain ⟨⟨hreach1, hd1⟩, ⟨hreach2, hd2⟩⟩ := hy_mem
  -- 两段 dist 都 ≥ 1
  have hd1pos : 1 ≤ dist H x₀ y := by
    rcases Nat.eq_zero_or_pos (dist H x₀ y) with h0 | hpos
    · exfalso
      have hxy : x₀ = y := eq_of_dist_eq_zero hreach1 h0
      exact hy_ne hxy.symm
    · exact hpos
  have hd2pos : 1 ≤ dist H y x₀ := by
    rcases Nat.eq_zero_or_pos (dist H y x₀) with h0 | hpos
    · exfalso
      have hxy : y = x₀ := eq_of_dist_eq_zero hreach2 h0
      exact hy_ne hxy
    · exact hpos
  -- 闭游走含圈 ≤ 4，矛盾
  have hwalk : Walk H x₀ x₀ (dist H x₀ y + dist H y x₀) :=
    Walk.trans (exists_walk_dist hreach1) (exists_walk_dist hreach2)
  obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ := closedWalk_contains_cycle hceH.1
    (by omega : 1 ≤ dist H x₀ y + dist H y x₀) (closedWalk_of_walk hwalk)
  have hℓlt : ℓ * 4 < Fintype.card V + 4 := by omega
  exact hceH.2.2 ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩

/-- 3-圈构造：三条弧成圈给出长 3 的圈。 -/
public theorem hasCycleOfLength_three_of_adj {u v w : V} (huv : G.Adj u v)
    (hvw : G.Adj v w) (hwu : G.Adj w u) (hne1 : u ≠ v) (hne2 : v ≠ w) (hne3 : w ≠ u) :
    G.HasCycleOfLength 3 := by
  refine ⟨![u, v, w], ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  · intro i
    fin_cases i
    · show G.Adj u v
      exact huv
    · show G.Adj v w
      exact hvw
    · show G.Adj w u
      exact hwu

/-- CH(3) 于 ≤ 7 点图：δ⁺ ≥ 3、n ≤ 7 ⟹ 圈 ≤ 3。
证明：反设无圈 ≤ 3；无 2-圈故弧 ≤ C(n,2)，弧 ≥ 3n，得 n ≥ 7，从而 n = 7、
弧 = 21，弧 → 无序对为满射（锦标赛）；取最小出度点 v，任取 u ∈ N⁺(v)，
则 N⁺(u) ⊆ N⁺(v) ∖ {u}（指回 v 得 2-圈，指到 N⁻(v) 得 3-圈），
与最小性矛盾。 -/
public theorem cycle_le_three_of_card_le_seven [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 3 ≤ G.outDegree v)
    (hn : Fintype.card V ≤ 7) : ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ 3 ∧ G.HasCycleOfLength ℓ := by
  by_contra hno
  push_neg at hno
  -- 无 2-圈
  have hno2 : ∀ u v, G.Adj u v → ¬ G.Adj v u := by
    intro u v huv hvu
    have hne : u ≠ v := fun h => hirr u (h ▸ huv)
    exact hno 2 (by norm_num) (by norm_num) (hasCycleOfLength_two_of_adj huv hvu hne)
  -- n ≥ 4
  have hn4 : 4 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h3 := hδ v₀
    rw [outDegree_eq_card_filter] at h3
    have hsub : Finset.univ.filter (fun w => G.Adj v₀ w) ⊆ Finset.univ.erase v₀ := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [Finset.mem_erase]
      exact ⟨fun h => hirr v₀ (h ▸ hw.2), Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hle
    omega
  -- 弧数 ≥ 3n（fiberwise）
  have hcardA : 3 * Fintype.card V ≤
      (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card := by
    have hfib : ∀ v : V, {p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) |
          p.1 = v}
          = (Finset.univ.filter (fun w => G.Adj v w)).image (fun w => (v, w)) := by
      intro v
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨hAdj, rfl⟩ := h
        exact ⟨b, hAdj, rfl⟩
      · rintro ⟨w, hw, hvw⟩
        obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq v w a b).mp hvw
        exact ⟨hw, rfl⟩
    have hfibsum : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card
        = ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (s := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2))
        (t := Finset.univ) (fun p _ => Finset.mem_univ p.1)]
      apply Finset.sum_congr rfl
      intro v _
      rw [hfib v, Finset.card_image_of_injective _
        (fun a b h => congrArg Prod.snd h)]
    rw [hfibsum]
    have hsum3 : (∑ _v : V, 3) = 3 * Fintype.card V := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    calc 3 * Fintype.card V = ∑ _v : V, 3 := hsum3.symm
      _ ≤ ∑ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card := by
            apply Finset.sum_le_sum
            intro v _
            rw [← outDegree_eq_card_filter]
            exact hδ v
  -- 弧 → 无序对单射（无 2-圈 + 无环）
  have hinj : Set.InjOn (fun p : V × V => ({p.1, p.2} : Finset V))
      ↑(Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)) := by
    intro p hp q hq hpq
    have hpq' : ({p.1, p.2} : Finset V) = ({q.1, q.2} : Finset V) := hpq
    have hpAdj : G.Adj p.1 p.2 := by
      have hmem : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := hp
      rw [Finset.mem_filter] at hmem
      exact hmem.2
    have hqAdj : G.Adj q.1 q.2 := by
      have hmem : q ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := hq
      rw [Finset.mem_filter] at hmem
      exact hmem.2
    have hpne : p.1 ≠ p.2 := fun h => hirr p.1 (h ▸ hpAdj)
    have hqne : q.1 ≠ q.2 := fun h => hirr q.1 (h ▸ hqAdj)
    have hq1 : q.1 = p.1 ∨ q.1 = p.2 := by
      have hmem : q.1 ∈ ({p.1, p.2} : Finset V) := by rw [hpq']; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
    have hq2 : q.2 = p.1 ∨ q.2 = p.2 := by
      have hmem : q.2 ∈ ({p.1, p.2} : Finset V) := by rw [hpq']; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem
    rcases hq1 with h1 | h1 <;> rcases hq2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hqne
    · exact Prod.ext h1.symm h2.symm
    · exfalso
      rw [h1, h2] at hqAdj
      exact hno2 p.1 p.2 hpAdj hqAdj
    · exact absurd (h1.trans h2.symm) hqne
  have hmaps : Set.MapsTo (fun p : V × V => ({p.1, p.2} : Finset V))
      ↑(Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2))
      ↑(Finset.powersetCard 2 (Finset.univ : Finset V)) := by
    intro p hp
    have hpAdj : G.Adj p.1 p.2 := by
      have hmem : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := hp
      rw [Finset.mem_filter] at hmem
      exact hmem.2
    have hpne : p.1 ≠ p.2 := fun h => hirr p.1 (h ▸ hpAdj)
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_pair hpne⟩
  have hle := Finset.card_le_card_of_injOn (fun p : V × V => ({p.1, p.2} : Finset V))
    hmaps hinj
  rw [Finset.card_powersetCard, Finset.card_univ, Nat.choose_two_right] at hle
  -- 3n ≤ n(n−1)/2 ⟹ n ≥ 7
  have hn1 : 0 < Fintype.card V := Fintype.card_pos
  have hle2 : 3 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) / 2 :=
    le_trans hcardA hle
  have h8 : 3 * Fintype.card V * 2 ≤ Fintype.card V * (Fintype.card V - 1) :=
    (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp hle2
  have hn7 : 7 ≤ Fintype.card V := by
    have h6 : 6 ≤ Fintype.card V - 1 :=
      Nat.le_of_mul_le_mul_left
        (by calc Fintype.card V * 6 = 3 * Fintype.card V * 2 := by ring
          _ ≤ Fintype.card V * (Fintype.card V - 1) := h8) hn1
    omega
  have hn7eq : Fintype.card V = 7 := by omega
  -- 弧数 = 21 = C(7,2)，故满射（锦标赛）
  have harcs : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).card = 21 := by
    have h21 : Fintype.card V * (Fintype.card V - 1) / 2 = 21 := by
      rw [hn7eq]
    omega
  have htourn : ∀ {a b : V}, a ≠ b → G.Adj a b ∨ G.Adj b a := by
    intro a b hab
    have hmem : ({a, b} : Finset V) ∈ Finset.powersetCard 2 (Finset.univ : Finset V) := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hab⟩
    have himg : (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).image
        (fun p : V × V => ({p.1, p.2} : Finset V)) = Finset.powersetCard 2 (Finset.univ : Finset V) := by
      apply Finset.eq_of_subset_of_card_le
      · intro s hs
        rw [Finset.mem_image] at hs
        obtain ⟨p, hp, rfl⟩ := hs
        have hpAdj : G.Adj p.1 p.2 := by
          have hmem2 : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := hp
          rw [Finset.mem_filter] at hmem2
          exact hmem2.2
        have hpne : p.1 ≠ p.2 := fun h => hirr p.1 (h ▸ hpAdj)
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair hpne⟩
      · rw [Finset.card_image_of_injOn hinj, harcs]
        rw [Finset.card_powersetCard, Finset.card_univ, hn7eq]
        decide
    have hmem2 : ({a, b} : Finset V) ∈ (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)).image
        (fun p : V × V => ({p.1, p.2} : Finset V)) := by rw [himg]; exact hmem
    rw [Finset.mem_image] at hmem2
    obtain ⟨p, hp, hpq⟩ := hmem2
    have hpAdj : G.Adj p.1 p.2 := by
      have hmem3 : p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2) := hp
      rw [Finset.mem_filter] at hmem3
      exact hmem3.2
    have hpa : p.1 = a ∨ p.1 = b := by
      have hmem4 : p.1 ∈ ({a, b} : Finset V) := by rw [← hpq]; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem4
      exact hmem4
    have hpb : p.2 = a ∨ p.2 = b := by
      have hmem4 : p.2 ∈ ({a, b} : Finset V) := by rw [← hpq]; simp
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem4
      exact hmem4
    have hpne : p.1 ≠ p.2 := fun h => hirr p.1 (h ▸ hpAdj)
    rcases hpa with h1 | h1 <;> rcases hpb with h2 | h2
    · exact absurd (h1.trans h2.symm) hpne
    · rw [h1, h2] at hpAdj
      exact Or.inl hpAdj
    · rw [h1, h2] at hpAdj
      exact Or.inr hpAdj
    · exact absurd (h1.trans h2.symm) hpne
  -- 最小出度点 v，取 u ∈ N⁺(v)
  obtain ⟨v, -, hvmin⟩ := Finset.exists_min_image Finset.univ
    (fun v => (Finset.univ.filter (fun w => G.Adj v w)).card) Finset.univ_nonempty
  have hv3 : 3 ≤ (Finset.univ.filter (fun w => G.Adj v w)).card := by
    rw [← outDegree_eq_card_filter]
    exact hδ v
  have hne : (Finset.univ.filter (fun w => G.Adj v w)).Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_filter] at hu
  have huAdj : G.Adj v u := hu.2
  -- N⁺(u) ⊆ N⁺(v) ∖ {u}
  have hsub : Finset.univ.filter (fun w => G.Adj u w) ⊆
      (Finset.univ.filter (fun w => G.Adj v w)).erase u := by
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨-, huw⟩ := hw
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨?_, Finset.mem_univ w, ?_⟩
    · rintro rfl
      exact hirr _ huw
    · by_cases hvw : G.Adj v w
      · exact hvw
      · exfalso
        have hwne : w ≠ v := by
          intro h
          rw [h] at huw
          exact hno2 u v huw huAdj
        have hwv : G.Adj w v := by
          rcases htourn hwne.symm with h1 | h1
          · exact absurd h1 hvw
          · exact h1
        have hne1 : v ≠ u := by rintro rfl; exact hirr _ huAdj
        have hne2 : u ≠ w := by rintro rfl; exact hirr _ huw
        have hne3 : w ≠ v := by rintro rfl; exact hirr _ hwv
        have h3cyc := hasCycleOfLength_three_of_adj huAdj huw hwv hne1 hne2 hne3
        exact hno 3 (by norm_num) (by norm_num) h3cyc
  have hcard_le : (Finset.univ.filter (fun w => G.Adj u w)).card ≤
      (Finset.univ.filter (fun w => G.Adj v w)).card - 1 := by
    have h1 := Finset.card_le_card hsub
    have h2 : u ∈ Finset.univ.filter (fun w => G.Adj v w) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ u, huAdj⟩
    rw [Finset.card_erase_of_mem h2] at h1
    omega
  have hvmin_u := hvmin u (Finset.mem_univ u)
  omega

/-- 平均论证（反向球版，9 界）：逐点 |T₂| ≥ 8 且某点 ≥ 9 时某点 |U₂| ≥ 9。 -/
public theorem exists_rev_ball_two_ge_nine_of_exists_ge_nine [Nonempty V]
    (h8 : ∀ x : V, 8 ≤ (Ball G x 2).card)
    (h9 : ∃ x₁ : V, 9 ≤ (Ball G x₁ 2).card) :
    ∃ x₀ : V, 9 ≤ (Ball G.reverse x₀ 2).card := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨x₁, hx₁⟩ := h9
  have hsumT : Fintype.card V * 8 + 1 ≤ ∑ x : V, (Ball G x 2).card := by
    have h2 : (∑ x : V, (Ball G x 2).card)
        = (∑ _x : V, 8) + ∑ x : V, ((Ball G x 2).card - 8) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      have hx := h8 x
      omega
    have h3 : 1 ≤ ∑ x : V, ((Ball G x 2).card - 8) := by
      have h4 := Finset.single_le_sum (f := fun x => (Ball G x 2).card - 8)
        (fun x _ => Nat.zero_le _) (Finset.mem_univ x₁)
      omega
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    omega
  have hsumU : ∑ x : V, (Ball G.reverse x 2).card ≤ Fintype.card V * 8 := by
    have h1 : ∑ x : V, (Ball G.reverse x 2).card ≤ ∑ _x : V, 8 := by
      apply Finset.sum_le_sum
      intro x _
      have hx := hcon x
      omega
    rwa [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  rw [← sum_card_ball_eq_sum_card_ball_reverse (G := G) 2] at hsumU
  omega

/-- t=3 交集引理：|T₁(x₀)| = 5 且 |U₂(x₀)| ≥ c、n+2 ≤ 5+c 时，
T₁ ∩ U₂ 中有 ≠ x₀ 的点，给出长 ≤ 3 的闭游走，与反例假设矛盾。 -/
public theorem false_of_ball_inter_three [Nonempty V] {H : Digraph V}
    (hceH : IsCounterexample 4 H) (hn9 : 9 ≤ Fintype.card V)
    {x₀ : V} (hT1 : (Ball H x₀ 1).card = 5)
    {c : ℕ} (hU2 : c ≤ (Ball H.reverse x₀ 2).card)
    (hsum : Fintype.card V + 2 ≤ 5 + c) : False := by
  have hinter : 2 ≤ (Ball H x₀ 1 ∩ Ball H.reverse x₀ 2).card := by
    have hunion : (Ball H x₀ 1 ∪ Ball H.reverse x₀ 2).card ≤ Fintype.card V := by
      calc (Ball H x₀ 1 ∪ Ball H.reverse x₀ 2).card
          ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := by rw [Finset.card_univ]
    have hcard := Finset.card_union_add_card_inter (Ball H x₀ 1) (Ball H.reverse x₀ 2)
    omega
  obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := Finset.one_lt_card_iff.mp
    (show 1 < (Ball H x₀ 1 ∩ Ball H.reverse x₀ 2).card by omega)
  have hy : ∃ y ∈ Ball H x₀ 1 ∩ Ball H.reverse x₀ 2, y ≠ x₀ := by
    by_cases h1 : y₁ = x₀
    · exact ⟨y₂, hy₂, fun h => hne (by rw [h1, h])⟩
    · exact ⟨y₁, hy₁, h1⟩
  obtain ⟨y, hy_mem, hy_ne⟩ := hy
  rw [Finset.mem_inter, mem_ball, mem_ball_reverse] at hy_mem
  obtain ⟨⟨hreach1, hd1⟩, ⟨hreach2, hd2⟩⟩ := hy_mem
  have hd1pos : 1 ≤ dist H x₀ y := by
    rcases Nat.eq_zero_or_pos (dist H x₀ y) with h0 | hpos
    · exfalso
      have hxy : x₀ = y := eq_of_dist_eq_zero hreach1 h0
      exact hy_ne hxy.symm
    · exact hpos
  have hd2pos : 1 ≤ dist H y x₀ := by
    rcases Nat.eq_zero_or_pos (dist H y x₀) with h0 | hpos
    · exfalso
      have hxy : y = x₀ := eq_of_dist_eq_zero hreach2 h0
      exact hy_ne hxy
    · exact hpos
  have hwalk : Walk H x₀ x₀ (dist H x₀ y + dist H y x₀) :=
    Walk.trans (exists_walk_dist hreach1) (exists_walk_dist hreach2)
  obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ := closedWalk_contains_cycle hceH.1
    (by omega : 1 ≤ dist H x₀ y + dist H y x₀) (closedWalk_of_walk hwalk)
  have hℓlt : ℓ * 4 < Fintype.card V + 4 := by omega
  exact hceH.2.2 ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩

/-- 规整化反例的 H 侧事实：girth ≥ 4、|S₁|=4、|T₁|=5、|T₂|=5+|S₂|、逐点 |T₂|≥8。 -/
public theorem facts_of_regular_counterexample [Nonempty V] {H : Digraph V}
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn9 : 9 ≤ Fintype.card V) :
    4 ≤ H.girth ∧ (∀ x : V, (Sphere H x 1).card = 4) ∧
    (∀ x : V, (Ball H x 1).card = 5) ∧
    (∀ x : V, (Ball H x 2).card = 5 + (Sphere H x 2).card) ∧
    (∀ x : V, 8 ≤ (Ball H x 2).card) := by
  have hg4 : 4 ≤ H.girth := by
    by_contra hc
    push_neg at hc
    have hδ1 : ∀ v, 1 ≤ H.outDegree v := fun v => by rw [hdegH v]; norm_num
    obtain ⟨ℓ₀, hℓ₀2, -, hℓ₀cyc⟩ :=
      exists_hasCycleOfLength_of_forall_one_le_outDegree (G := H) hceH.1 hδ1
    have hne : {ℓ | 2 ≤ ℓ ∧ H.HasCycleOfLength ℓ}.Nonempty := ⟨ℓ₀, hℓ₀2, hℓ₀cyc⟩
    have hmem := Nat.sInf_mem hne
    have hg3 : H.girth ≤ 3 := by omega
    exact hceH.2.2 ⟨H.girth, hmem.1, by omega, hmem.2⟩
  have hS1 : ∀ x : V, (Sphere H x 1).card = 4 := by
    intro x
    have hS1eq : Sphere H x 1 = Finset.univ.filter (fun w => H.Adj x w) := by
      ext w
      simp only [mem_sphere, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hreach, hdist⟩
        have hw1 := exists_walk_dist hreach
        rw [hdist] at hw1
        cases hw1 with
        | step hAdj hw0 =>
          have hh := Walk.eq_of_length_zero hw0
          rwa [hh] at hAdj
      · intro hAdj
        have hne : w ≠ x := fun h => hceH.1 x (h ▸ hAdj)
        refine ⟨reachable_of_walk (Walk.of_adj hAdj), ?_⟩
        have hle : dist H x w ≤ 1 := dist_le_of_walk (Walk.of_adj hAdj)
        have h0 : dist H x w ≠ 0 := by
          intro h0
          exact hne (eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hAdj)) h0).symm
        omega
    rw [hS1eq, ← outDegree_eq_card_filter]
    exact hdegH x
  have hT1 : ∀ x : V, (Ball H x 1).card = 5 := by
    intro x
    have h := card_ball_succ (G := H) x 0
    rw [ball_zero, Finset.card_singleton] at h
    rw [h, hS1 x]
  have hT2eq : ∀ x : V, (Ball H x 2).card = 5 + (Sphere H x 2).card := by
    intro x
    have h := card_ball_succ (G := H) x 1
    rw [hT1 x] at h
    exact h
  have hT2 : ∀ x : V, 8 ≤ (Ball H x 2).card := by
    intro x
    have hS2ge := sphere_two_card_ge_three_of_girth_ge_four (G := H) hdegH hceH.1 hg4 x
    rw [hT2eq x]
    omega
  exact ⟨hg4, hS1, hT1, hT2eq, hT2⟩

/-- t=3 装配的公共前置：规整化 + girth ≥ 4 + |S₁|=4、|T₁|=5、|T₂|=5+|S₂|、
逐点 |T₂| ≥ 8。 -/
public theorem exists_regular_girth_ge_four [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn9 : 9 ≤ Fintype.card V) (hn12 : Fintype.card V ≤ 12)
    (hno : ∀ ℓ, 2 ≤ ℓ → ℓ ≤ 3 → ¬ G.HasCycleOfLength ℓ) :
    ∃ H : Digraph V, (∀ v, H.outDegree v = 4) ∧ IsCounterexample 4 H ∧
      4 ≤ H.girth ∧ (∀ x : V, (Sphere H x 1).card = 4) ∧
      (∀ x : V, (Ball H x 1).card = 5) ∧
      (∀ x : V, (Ball H x 2).card = 5 + (Sphere H x 2).card) ∧
      (∀ x : V, 8 ≤ (Ball H x 2).card) := by
  have hce : IsCounterexample 4 G := by
    refine ⟨hirr, hδ, ?_⟩
    rintro ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩
    have hℓ3 : ℓ ≤ 3 := by
      by_contra hc
      push_neg at hc
      have h4 : 4 ≤ ℓ := hc
      omega
    exact hno ℓ hℓ2 hℓ3 hℓcyc
  obtain ⟨H, -, hdegH, hceH⟩ := exists_regular_counterexample G hce
  obtain ⟨hg4, hS1, hT1, hT2eq, hT2⟩ := facts_of_regular_counterexample hceH hdegH hn9
  exact ⟨H, hdegH, hceH, hg4, hS1, hT1, hT2eq, hT2⟩

/-- t=3、n ≤ 11 闭合（情形 A）：平均论证得某点 |U₂| ≥ 8，
|T₁| + |U₂| ≥ 13 ≥ n+2，交集给长 ≤ 3 的圈。 -/
public theorem cycle_le_three_of_card_le_eleven [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn9 : 9 ≤ Fintype.card V) (hn11 : Fintype.card V ≤ 11) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ 3 ∧ G.HasCycleOfLength ℓ := by
  by_contra hno
  push_neg at hno
  obtain ⟨H, -, hceH, -, -, hT1, -, hT2⟩ :=
    exists_regular_girth_ge_four hirr hδ hn9 (by omega) hno
  obtain ⟨x₀, hU2⟩ := exists_rev_ball_two_ge_of_forall_ge (G := H) (c := 8) hT2
  exact false_of_ball_inter_three hceH hn9 (hT1 x₀) hU2 (by omega)

/-- t=3、n = 12、情形 B（在规整化图 H 内）：某点 |S₂^H| ≥ 4 时该点 |T₂^H| ≥ 9，
平均论证得某点 |U₂^H| ≥ 9，|T₁| + |U₂| ≥ 14 = n+2，交集给长 ≤ 3 的圈。
（情形分流必须在 H 内做：H ⊆ G，G 的 |S₂| ≥ 4 搬不到 H。） -/
public theorem false_of_exists_sphere_two_ge_four [Nonempty V] {H : Digraph V}
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn9 : 9 ≤ Fintype.card V) (hn12 : Fintype.card V = 12)
    (hB : ∃ x : V, 4 ≤ (Sphere H x 2).card) : False := by
  obtain ⟨-, -, hT1, hT2eq, hT2⟩ := facts_of_regular_counterexample hceH hdegH hn9
  obtain ⟨x₁, hx₁⟩ := hB
  have hT2x1 : 9 ≤ (Ball H x₁ 2).card := by
    rw [hT2eq x₁]
    omega
  obtain ⟨x₀, hU2⟩ := exists_rev_ball_two_ge_nine_of_exists_ge_nine (G := H) hT2 ⟨x₁, hT2x1⟩
  exact false_of_ball_inter_three hceH hn9 (hT1 x₀) hU2 (by omega)

/-- dist = 2 的点有 S₁ 中的前驱：`u ∈ S₂(x)` 时 ∃y ∈ S₁(x)，y → u。 -/
public theorem exists_sphere_one_adj_of_mem_sphere_two {x u : V}
    (hu : u ∈ Sphere G x 2) : ∃ y, y ∈ Sphere G x 1 ∧ G.Adj y u := by
  rw [mem_sphere] at hu
  obtain ⟨hreach, hdist⟩ := hu
  have hw := exists_walk_dist hreach
  rw [hdist] at hw
  cases hw with
  | step hAdj hw1 =>
    cases hw1 with
    | step hAdj2 hw0 =>
      rename_i y z
      have hz : z = u := Walk.eq_of_length_zero hw0
      rw [hz] at hAdj2
      refine ⟨y, ?_, hAdj2⟩
      rw [mem_sphere]
      refine ⟨reachable_of_walk (Walk.of_adj hAdj), ?_⟩
      have hle : dist G x y ≤ 1 := dist_le_of_walk (Walk.of_adj hAdj)
      have h0 : dist G x y ≠ 0 := by
        intro h0
        have hxy : x = y := eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hAdj)) h0
        rw [← hxy] at hAdj2
        have hle2 : dist G x u ≤ 1 := dist_le_of_walk (Walk.of_adj hAdj2)
        omega
      omega

/-- 情形 C 步骤 (a) 前半：入邻集与 T₂ 不交（u→x 时 u∉T₂(x)；u=x 为环、
u∈S₁ 给 2-圈、u∈S₂ 给 3-圈，均与 girth≥4 矛盾）。 -/
public theorem inNeighbors_not_mem_ball_two {H : Digraph V}
    (hirr : ∀ v, ¬ H.Adj v v) (hg : 4 ≤ H.girth)
    {x u : V} (hu : H.Adj u x) : u ∉ Ball H x 2 := by
  rw [mem_ball]
  rintro ⟨hreach, hdist⟩
  rcases Nat.lt_or_ge (dist H x u) 1 with hlt1 | hge1
  · have hxu : x = u := eq_of_dist_eq_zero hreach (by omega)
    exact hirr x (hxu ▸ hu)
  · rcases Nat.lt_or_ge (dist H x u) 2 with hlt2 | hge2
    · have hd1 : dist H x u = 1 := by omega
      have hw := exists_walk_dist hreach
      rw [hd1] at hw
      cases hw with
      | step hAdj hw0 =>
        have h := Walk.eq_of_length_zero hw0
        rw [h] at hAdj
        have hne : x ≠ u := fun he => hirr x (he ▸ hAdj)
        have h2cyc := hasCycleOfLength_two_of_adj (G := H) hAdj hu hne
        have hg2 : H.girth ≤ 2 := H.girth_le_of_hasCycleOfLength (by norm_num) h2cyc
        omega
    · have hd2 : dist H x u = 2 := by omega
      have hmem : u ∈ Sphere H x 2 := by
        rw [mem_sphere]
        exact ⟨hreach, hd2⟩
      obtain ⟨y, hy1, hy2⟩ := exists_sphere_one_adj_of_mem_sphere_two (G := H) hmem
      rw [mem_sphere] at hy1
      obtain ⟨hyreach, hydist⟩ := hy1
      have hxy : H.Adj x y := by
        have hw := exists_walk_dist hyreach
        rw [hydist] at hw
        cases hw with
        | step hAdj hw0 =>
          have h := Walk.eq_of_length_zero hw0
          rwa [h] at hAdj
      have hne1 : x ≠ y := fun he => hirr x (he ▸ hxy)
      have hne2 : y ≠ u := fun he => hirr y (he ▸ hy2)
      have hne3 : u ≠ x := fun he => hirr u (he ▸ hu)
      have h3cyc := hasCycleOfLength_three_of_adj (G := H) hxy hy2 hu hne1 hne2 hne3
      have hg3 : H.girth ≤ 3 := H.girth_le_of_hasCycleOfLength (by norm_num) h3cyc
      omega

/-- 情形 C 步骤 (a) 后半：入度恒 4（每点入度 ≤ 4，双计数 Σ入度 = Σ出度 = 4n）。 -/
public theorem inNeighbors_card_eq_four [Nonempty V] {H : Digraph V}
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn9 : 9 ≤ Fintype.card V) (hn12 : Fintype.card V = 12)
    (hS2 : ∀ x : V, (Sphere H x 2).card = 3) (x : V) :
    (Finset.univ.filter (fun u => H.Adj u x)).card = 4 := by
  obtain ⟨hg4, -, -, hT2eq, -⟩ := facts_of_regular_counterexample hceH hdegH hn9
  -- 每点入度 ≤ 4：入邻集与 T₂ 不交，|T₂| = 8，n = 12
  have hle : ∀ z : V, (Finset.univ.filter (fun u => H.Adj u z)).card ≤ 4 := by
    intro z
    have hdisj : Disjoint (Ball H z 2) (Finset.univ.filter (fun u => H.Adj u z)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [Finset.mem_filter] at hu2
      exact inNeighbors_not_mem_ball_two hceH.1 hg4 hu2.2 hu1
    have hunion : (Ball H z 2 ∪ Finset.univ.filter (fun u => H.Adj u z)).card ≤ 12 := by
      calc (Ball H z 2 ∪ Finset.univ.filter (fun u => H.Adj u z)).card
          ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
        _ = 12 := hn12
    rw [Finset.card_union_of_disjoint hdisj] at hunion
    have hT2z : (Ball H z 2).card = 8 := by rw [hT2eq z, hS2 z]
    omega
  -- 双计数：Σ_z |U(z)| = 弧数 = Σ_u outDegree(u) = 4n
  have hsum : ∑ z : V, (Finset.univ.filter (fun u => H.Adj u z)).card
      = 4 * Fintype.card V := by
    have hfib1 : ∀ v : V, {p ∈ Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2) |
          p.1 = v}
          = (Finset.univ.filter (fun w => H.Adj v w)).image (fun w => (v, w)) := by
      intro v
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨hAdj, rfl⟩ := h
        exact ⟨b, hAdj, rfl⟩
      · rintro ⟨w, hw, hvw⟩
        obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq v w a b).mp hvw
        exact ⟨hw, rfl⟩
    have hfib2 : ∀ z : V, {p ∈ Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2) |
          p.2 = z}
          = (Finset.univ.filter (fun u => H.Adj u z)).image (fun u => (u, z)) := by
      intro z
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨hAdj, rfl⟩ := h
        exact ⟨a, hAdj, rfl⟩
      · rintro ⟨u, hu, huv⟩
        obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq u z a b).mp huv
        exact ⟨hu, rfl⟩
    have hsum1 : (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)).card
        = ∑ v : V, (Finset.univ.filter (fun w => H.Adj v w)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
        (s := Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2))
        (t := Finset.univ) (fun p _ => Finset.mem_univ p.1)]
      apply Finset.sum_congr rfl
      intro v _
      rw [hfib1 v, Finset.card_image_of_injective _
        (fun a b h => congrArg Prod.snd h)]
    have hsum2 : (Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)).card
        = ∑ z : V, (Finset.univ.filter (fun u => H.Adj u z)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (s := Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2))
        (t := Finset.univ) (fun p _ => Finset.mem_univ p.2)]
      apply Finset.sum_congr rfl
      intro z _
      rw [hfib2 z, Finset.card_image_of_injective _
        (fun a b h => congrArg Prod.fst h)]
    rw [← hsum2, hsum1]
    have hsum4 : (∑ _v : V, 4) = 4 * Fintype.card V := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]
    calc ∑ v : V, (Finset.univ.filter (fun w => H.Adj v w)).card
        = ∑ _v : V, 4 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [← outDegree_eq_card_filter]
          exact hdegH v
      _ = 4 * Fintype.card V := hsum4
  -- 每点 ≤ 4 且和 = 4n，故每点 = 4
  by_contra hcon
  have hz3 : (Finset.univ.filter (fun u => H.Adj u x)).card ≤ 3 := by
    have h := hle x
    omega
  have hlt : ∑ z : V, (Finset.univ.filter (fun u => H.Adj u z)).card
      < ∑ _z : V, 4 := by
    apply Finset.sum_lt_sum
    · intro z _
      exact hle z
    · exact ⟨x, Finset.mem_univ x, by omega⟩
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  omega

/-- 情形 C 步骤 (a) 收官：V = T₂(x) ⊔ U(x)（不交并）。 -/
public theorem partition_ball_two_inNeighbors [Nonempty V] {H : Digraph V}
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn9 : 9 ≤ Fintype.card V) (hn12 : Fintype.card V = 12)
    (hS2 : ∀ x : V, (Sphere H x 2).card = 3) (x : V) :
    Disjoint (Ball H x 2) (Finset.univ.filter (fun u => H.Adj u x)) ∧
      Ball H x 2 ∪ Finset.univ.filter (fun u => H.Adj u x) = Finset.univ := by
  obtain ⟨hg4, -, -, hT2eq, -⟩ := facts_of_regular_counterexample hceH hdegH hn9
  have hdisj : Disjoint (Ball H x 2) (Finset.univ.filter (fun u => H.Adj u x)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_filter] at hu2
    exact inNeighbors_not_mem_ball_two hceH.1 hg4 hu2.2 hu1
  refine ⟨hdisj, ?_⟩
  have hcard4 := inNeighbors_card_eq_four hceH hdegH hn9 hn12 hS2 x
  have hT2x : (Ball H x 2).card = 8 := by rw [hT2eq x, hS2 x]
  have hunion : (Ball H x 2 ∪ Finset.univ.filter (fun u => H.Adj u x)).card
      = Fintype.card V := by
    rw [Finset.card_union_of_disjoint hdisj, hT2x, hcard4, hn12]
  exact Finset.eq_univ_of_card _ hunion

/-- S₁ = 出邻集（无环图）。 -/
public theorem sphere_one_eq_filter (hirr : ∀ v, ¬ G.Adj v v) (x : V) :
    Sphere G x 1 = Finset.univ.filter (fun w => G.Adj x w) := by
  ext w
  simp only [mem_sphere, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hreach, hdist⟩
    have hw1 := exists_walk_dist hreach
    rw [hdist] at hw1
    cases hw1 with
    | step hAdj hw0 =>
      have h := Walk.eq_of_length_zero hw0
      rwa [h] at hAdj
  · intro hAdj
    have hne : w ≠ x := fun h => hirr x (h ▸ hAdj)
    refine ⟨reachable_of_walk (Walk.of_adj hAdj), ?_⟩
    have hle : dist G x w ≤ 1 := dist_le_of_walk (Walk.of_adj hAdj)
    have h0 : dist G x w ≠ 0 := by
      intro h0
      exact hne (eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hAdj)) h0).symm
    omega

/-- y ∈ S₁(x) ⟹ x → y。 -/
public theorem adj_of_mem_sphere_one (hirr : ∀ v, ¬ G.Adj v v) {x y : V}
    (hy : y ∈ Sphere G x 1) : G.Adj x y := by
  rw [sphere_one_eq_filter hirr x] at hy
  exact (Finset.mem_filter.mp hy).2

/-- S₁ 中点的出邻全在 S₁ ∪ S₂ 内（girth ≥ 3 已够排 2-圈）。 -/
public theorem outNeighbors_of_sphere_one_subset
    (hirr : ∀ v, ¬ G.Adj v v) (hg : 3 ≤ G.girth) (x : V) :
    ∀ y ∈ Sphere G x 1, ∀ w, G.Adj y w → w ∈ Sphere G x 1 ∪ Sphere G x 2 := by
  intro y hy w hw
  have hxy : G.Adj x y := adj_of_mem_sphere_one hirr hy
  have hne : x ≠ y := by
    intro h
    subst h
    have h0 := dist_self (G := G) x
    rw [mem_sphere] at hy
    omega
  have hwball : w ∈ Ball G x 2 := succ_mem_ball hy hw
  have hball2 : Ball G x 2 = Ball G x 1 ∪ Sphere G x 2 := ball_succ x 1
  have hball1 : Ball G x 1 = Ball G x 0 ∪ Sphere G x 1 := ball_succ x 0
  rw [hball2, hball1, ball_zero] at hwball
  rcases Finset.mem_union.mp hwball with hmem | hmem
  · rcases Finset.mem_union.mp hmem with hmem | hmem
    · rw [Finset.mem_singleton] at hmem
      subst hmem
      exfalso
      have h2cyc := hasCycleOfLength_two_of_adj (G := G) hxy hw hne
      have hg2 : G.girth ≤ 2 := G.girth_le_of_hasCycleOfLength (by norm_num) h2cyc
      omega
    · exact Finset.mem_union_left _ hmem
  · exact Finset.mem_union_right _ hmem

/-- |S₂| = 3 时每点 y ∈ S₁ 在 S₁ 内至少有 1 条出边
（4 条出边在 S₁ ∪ S₂ 内，全在 S₂ 则 |S₂| ≥ 4）。 -/
public theorem exists_outNeighbor_in_sphere_one {H : Digraph V}
    (hreg : ∀ v, H.outDegree v = 4) (hirr : ∀ v, ¬ H.Adj v v)
    (hg : 3 ≤ H.girth) (hS2 : ∀ x : V, (Sphere H x 2).card = 3)
    {x y : V} (hy : y ∈ Sphere H x 1) :
    ∃ y' ∈ Sphere H x 1, H.Adj y y' := by
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.univ.filter (fun w => H.Adj y w) ⊆ Sphere H x 2 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hw' := outNeighbors_of_sphere_one_subset (G := H) hirr hg x y hy w hw.2
    rcases Finset.mem_union.mp hw' with h1 | h2
    · exact absurd hw.2 (hcon w h1)
    · exact h2
  have hle : (Finset.univ.filter (fun w => H.Adj y w)).card ≤ 3 := by
    calc (Finset.univ.filter (fun w => H.Adj y w)).card
        ≤ (Sphere H x 2).card := Finset.card_le_card hsub
      _ = 3 := hS2 x
  have h4 : (Finset.univ.filter (fun w => H.Adj y w)).card = 4 := by
    rw [← outDegree_eq_card_filter]
    exact hreg y
  omega

/-- S₁ 含 4-圈：|S₂| = 3 且 girth ≥ 4 时，S₁ 的诱导子图 δ⁺ ≥ 1 得圈，
girth ≥ 4 迫其长恰 4、用尽 S₁。 -/
public theorem exists_four_cycle_in_sphere_one [Nonempty V] {H : Digraph V}
    (hreg : ∀ v, H.outDegree v = 4) (hirr : ∀ v, ¬ H.Adj v v)
    (hg : 4 ≤ H.girth) (hS2 : ∀ x : V, (Sphere H x 2).card = 3)
    (hS1 : ∀ x : V, (Sphere H x 1).card = 4) (x : V) :
    ∃ f : Fin 4 → V, Function.Injective f ∧
      Finset.univ.image f = Sphere H x 1 ∧
      ∀ i, H.Adj (f i) (f (finRotate 4 i)) := by
  have hne1 : (Sphere H x 1).Nonempty := by
    rw [← Finset.card_pos, hS1 x]
    norm_num
  obtain ⟨y₀, hy₀⟩ := hne1
  haveI : Nonempty (Sphere H x 1) := ⟨⟨y₀, hy₀⟩⟩
  have hδ1 : ∀ a : Sphere H x 1, 1 ≤ (H.inducedSubgraph (Sphere H x 1)).outDegree a := by
    intro a
    have h := outDegree_induced_eq (G := H) (Sphere H x 1) a.2
    obtain ⟨y', hy'1, hy'2⟩ := exists_outNeighbor_in_sphere_one hreg hirr (by omega) hS2 a.2
    have hmem : y' ∈ Finset.univ.filter (fun w => w ∈ Sphere H x 1 ∧ H.Adj a.1 w) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ y', hy'1, hy'2⟩
    exact h ▸ (Finset.card_pos.mpr ⟨y', hmem⟩)
  obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ :=
    exists_hasCycleOfLength_of_forall_one_le_outDegree
      (G := H.inducedSubgraph (Sphere H x 1))
      (fun a => inducedSubgraph_irrefl hirr a) hδ1
  have hcardS1 : Fintype.card (Sphere H x 1) = 4 := by
    rw [Fintype.card_coe, hS1 x]
  have hℓ4 : ℓ = 4 := by
    have hle : ℓ ≤ 4 := by rw [hcardS1] at hℓle; exact hℓle
    have hℓG := hasCycleOfLength_of_induced (G := H) hℓcyc
    have hg4 : 4 ≤ ℓ := by
      have hgle : H.girth ≤ ℓ := H.girth_le_of_hasCycleOfLength hℓ2 hℓG
      omega
    omega
  subst hℓ4
  obtain ⟨f', hinj', hadj'⟩ := hℓcyc
  set f : Fin 4 → V := fun i => (f' i : V) with hf
  have hinj : Function.Injective f := Function.Injective.comp Subtype.val_injective hinj'
  have himg : Finset.univ.image f = Sphere H x 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨i, -, rfl⟩ := hv
      exact (f' i).2
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hS1 x]
  refine ⟨f, hinj, himg, ?_⟩
  intro i
  exact inducedSubgraph_adj.mp (hadj' i)

/-- S₁ → S₂ 全连：y ∈ S₁ 的 4 条出边在 S₁ ∪ S₂ 内，S₁ 内恰 1 条（弦引理），
故 S₂ 内恰 3 条 = |S₂|，于是全连。 -/
public theorem sphere_one_to_sphere_two_full [Nonempty V] {H : Digraph V}
    (hreg : ∀ v, H.outDegree v = 4) (hirr : ∀ v, ¬ H.Adj v v)
    (hg : 4 ≤ H.girth) (hS2 : ∀ x : V, (Sphere H x 2).card = 3)
    (hS1 : ∀ x : V, (Sphere H x 1).card = 4)
    {x y : V} (hy : y ∈ Sphere H x 1) (z : V) (hz : z ∈ Sphere H x 2) :
    H.Adj y z := by
  obtain ⟨f, hinj, himg, hadj⟩ := exists_four_cycle_in_sphere_one hreg hirr hg hS2 hS1 x
  have hyf : ∃ i, f i = y := by
    have hmem : y ∈ Finset.univ.image f := by rw [himg]; exact hy
    rw [Finset.mem_image] at hmem
    obtain ⟨i, -, rfl⟩ := hmem
    exact ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := hyf
  have hyS1 : f i ∈ Sphere H x 1 := by
    rw [← himg]
    exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hdisj : Disjoint (Sphere H x 1) (Sphere H x 2) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_sphere] at hw1 hw2
    omega
  -- y = f i 在 S₁ 内的出邻恰为单点 {f (succ i)}（弦引理）
  have hsing : Finset.univ.filter (fun w => w ∈ Sphere H x 1 ∧ H.Adj (f i) w)
      = {f (finRotate 4 i)} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    constructor
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, hadj i⟩
      rw [← himg]
      exact Finset.mem_image_of_mem f (Finset.mem_univ _)
    · intro w hw
      rw [Finset.mem_filter] at hw
      have hwf : ∃ j, f j = w := by
        have hmem : w ∈ Finset.univ.image f := by rw [himg]; exact hw.2.1
        rw [Finset.mem_image] at hmem
        obtain ⟨j, -, rfl⟩ := hmem
        exact ⟨j, rfl⟩
      obtain ⟨j, rfl⟩ := hwf
      have hch := cycle_four_chord (G := H) hirr hg hadj hw.2.2
      rw [hch]
  -- 出边按 S₁/S₂ 分配：4 = 1 + 3
  have hsplit4 : (Finset.univ.filter (fun w => w ∈ Sphere H x 1 ∧ H.Adj (f i) w)).card +
      (Finset.univ.filter (fun w => w ∈ Sphere H x 2 ∧ H.Adj (f i) w)).card = 4 := by
    have hcard : (Finset.univ.filter (fun w => H.Adj (f i) w)).card = 4 := by
      rw [← outDegree_eq_card_filter]
      exact hreg (f i)
    have hsub : Finset.univ.filter (fun w => H.Adj (f i) w) ⊆ Sphere H x 1 ∪ Sphere H x 2 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      exact outNeighbors_of_sphere_one_subset (G := H) hirr (by omega) x (f i) hyS1 w hw.2
    have hsplit : Finset.univ.filter (fun w => H.Adj (f i) w) =
        (Finset.univ.filter (fun w => H.Adj (f i) w)).filter (· ∈ Sphere H x 1) ∪
        (Finset.univ.filter (fun w => H.Adj (f i) w)).filter (· ∈ Sphere H x 2) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hw := hsub (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h)
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Or.inl ⟨h, h1⟩
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    have hdisj2 : Disjoint
        ((Finset.univ.filter (fun w => H.Adj (f i) w)).filter (· ∈ Sphere H x 1))
        ((Finset.univ.filter (fun w => H.Adj (f i) w)).filter (· ∈ Sphere H x 2)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      exact Finset.disjoint_left.mp hdisj hw1.2 hw2.2
    have heq1 : (Finset.univ.filter (fun w => H.Adj (f i) w)).filter (· ∈ Sphere H x 1)
        = Finset.univ.filter (fun w => w ∈ Sphere H x 1 ∧ H.Adj (f i) w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have heq2 : (Finset.univ.filter (fun w => H.Adj (f i) w)).filter (· ∈ Sphere H x 2)
        = Finset.univ.filter (fun w => w ∈ Sphere H x 2 ∧ H.Adj (f i) w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum : (Finset.univ.filter (fun w => H.Adj (f i) w)).card =
        ((Finset.univ.filter (fun w => H.Adj (f i) w)).filter (· ∈ Sphere H x 1)).card +
        ((Finset.univ.filter (fun w => H.Adj (f i) w)).filter (· ∈ Sphere H x 2)).card := by
      rw [← Finset.card_union_of_disjoint hdisj2, ← hsplit]
    rw [heq1, heq2] at hsum
    omega
  have hc1 : (Finset.univ.filter (fun w => w ∈ Sphere H x 1 ∧ H.Adj (f i) w)).card = 1 := by
    rw [hsing, Finset.card_singleton]
  have hc2 : (Finset.univ.filter (fun w => w ∈ Sphere H x 2 ∧ H.Adj (f i) w)).card = 3 := by
    omega
  have hsub2 : Finset.univ.filter (fun w => w ∈ Sphere H x 2 ∧ H.Adj (f i) w) ⊆ Sphere H x 2 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact hw.2.1
  have heq : Finset.univ.filter (fun w => w ∈ Sphere H x 2 ∧ H.Adj (f i) w) = Sphere H x 2 := by
    apply Finset.eq_of_subset_of_card_le hsub2
    rw [hc2, hS2 x]
  rw [← heq] at hz
  rw [Finset.mem_filter] at hz
  exact hz.2.2

/-- S₂ 有汇 u：若每点 z ∈ S₂ 在 S₂ 内有出边，则 S₂ 诱导子图 δ⁺ ≥ 1 得圈 ≤ 3，
与 girth ≥ 4 矛盾。 -/
public theorem exists_sink_in_sphere_two [Nonempty V] {H : Digraph V}
    (hirr : ∀ v, ¬ H.Adj v v) (hg : 4 ≤ H.girth)
    (hS2 : ∀ x : V, (Sphere H x 2).card = 3) (x : V) :
    ∃ u ∈ Sphere H x 2, ∀ w ∈ Sphere H x 2, ¬ H.Adj u w := by
  by_contra hcon
  push_neg at hcon
  have hne2 : (Sphere H x 2).Nonempty := by
    rw [← Finset.card_pos, hS2 x]
    norm_num
  obtain ⟨u₀, hu₀⟩ := hne2
  haveI : Nonempty (Sphere H x 2) := ⟨⟨u₀, hu₀⟩⟩
  have hδ1 : ∀ a : Sphere H x 2, 1 ≤ (H.inducedSubgraph (Sphere H x 2)).outDegree a := by
    intro a
    have h := outDegree_induced_eq (G := H) (Sphere H x 2) a.2
    obtain ⟨w, hw2, hwAdj⟩ := hcon a.1 a.2
    have hmem : w ∈ Finset.univ.filter (fun w' => w' ∈ Sphere H x 2 ∧ H.Adj a.1 w') := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ w, hw2, hwAdj⟩
    exact h ▸ (Finset.card_pos.mpr ⟨w, hmem⟩)
  obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ :=
    exists_hasCycleOfLength_of_forall_one_le_outDegree
      (G := H.inducedSubgraph (Sphere H x 2))
      (fun a => inducedSubgraph_irrefl hirr a) hδ1
  have hcardS2 : Fintype.card (Sphere H x 2) = 3 := by
    rw [Fintype.card_coe, hS2 x]
  have hle : ℓ ≤ 3 := by rw [hcardS2] at hℓle; exact hℓle
  have hℓG := hasCycleOfLength_of_induced (G := H) hℓcyc
  have hg3 : H.girth ≤ 3 := le_trans (H.girth_le_of_hasCycleOfLength hℓ2 hℓG) hle
  omega

/-- 汇 u → U(x) 的每一点：u 的出边不在 T₂ 内（x 情形给三角、S₁ 情形给 2-圈、
S₂ 情形违汇性），故全在 U(x) 内；|U| = 4 = 出度，于是全连。 -/
public theorem sink_outNeighbors_eq_inNeighbors [Nonempty V] {H : Digraph V}
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn9 : 9 ≤ Fintype.card V) (hn12 : Fintype.card V = 12)
    (hS2 : ∀ x : V, (Sphere H x 2).card = 3)
    {x u : V} (hu : u ∈ Sphere H x 2)
    (hsink : ∀ w ∈ Sphere H x 2, ¬ H.Adj u w) :
    ∀ a ∈ Finset.univ.filter (fun w => H.Adj w x), H.Adj u a := by
  obtain ⟨hg4, hS1, -, -, -⟩ := facts_of_regular_counterexample hceH hdegH hn9
  have hirr : ∀ v, ¬ H.Adj v v := hceH.1
  obtain ⟨-, hpart⟩ := partition_ball_two_inNeighbors hceH hdegH hn9 hn12 hS2 x
  have hU : (Finset.univ.filter (fun u => H.Adj u x)).card = 4 :=
    inNeighbors_card_eq_four hceH hdegH hn9 hn12 hS2 x
  have hsub : Finset.univ.filter (fun w => H.Adj u w) ⊆ Finset.univ.filter (fun w => H.Adj w x) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ w, ?_⟩
    have hmem : w ∈ Ball H x 2 ∪ Finset.univ.filter (fun w' => H.Adj w' x) := by
      rw [hpart]
      exact Finset.mem_univ w
    rcases Finset.mem_union.mp hmem with hB | hU'
    · have hball2 : Ball H x 2 = Ball H x 1 ∪ Sphere H x 2 := ball_succ x 1
      have hball1 : Ball H x 1 = Ball H x 0 ∪ Sphere H x 1 := ball_succ x 0
      rw [hball2, hball1, ball_zero] at hB
      rcases Finset.mem_union.mp hB with hB1 | hB2
      · rcases Finset.mem_union.mp hB1 with hBx | hB1'
        · rw [Finset.mem_singleton] at hBx
          exfalso
          rw [hBx] at hw
          obtain ⟨y, hy1, hyu⟩ := exists_sphere_one_adj_of_mem_sphere_two hu
          have hxy : H.Adj x y := adj_of_mem_sphere_one hirr hy1
          have hw3 : Walk H x x 3 :=
            (Walk.of_adj hxy).trans ((Walk.of_adj hyu).trans (Walk.of_adj hw.2))
          obtain ⟨m, hm2, hmle, hmcyc⟩ :=
            closedWalk_contains_cycle hirr (by norm_num : 1 ≤ 3) (closedWalk_of_walk hw3)
          have hg3 : H.girth ≤ 3 := le_trans (H.girth_le_of_hasCycleOfLength hm2 hmcyc) (by omega)
          omega
        · exfalso
          have hwu : H.Adj w u := sphere_one_to_sphere_two_full hdegH hirr hg4 hS2 hS1 hB1' u hu
          have hne : w ≠ u := by
            rintro rfl
            exact hirr _ hw.2
          have h2cyc := hasCycleOfLength_two_of_adj (G := H) hwu hw.2 hne
          have hg2 : H.girth ≤ 2 := H.girth_le_of_hasCycleOfLength (by norm_num) h2cyc
          omega
      · exact absurd hw.2 (hsink w hB2)
    · exact (Finset.mem_filter.mp hU').2
  have hcard : (Finset.univ.filter (fun w => H.Adj u w)).card = 4 := by
    rw [← outDegree_eq_card_filter]
    exact hdegH u
  have heq : Finset.univ.filter (fun w => H.Adj u w) = Finset.univ.filter (fun w => H.Adj w x) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard, hU]
  intro a ha
  rw [← heq] at ha
  rw [Finset.mem_filter] at ha
  exact ha.2

/-- ①-C 收官：n = 12、∀x |S₂^H(x)| = 3 时矛盾（S₂ 汇 u → 全 U(x)；
有 a ∈ U 指回 S₁ 则 a → y → u → a 三角；否则 S₂ ∪ U 上 7 点诱导子图 δ⁺ ≥ 3，
CH(3) 引理给三角）。 -/
public theorem false_of_forall_sphere_two_eq_three [Nonempty V] {H : Digraph V}
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn9 : 9 ≤ Fintype.card V) (hn12 : Fintype.card V = 12)
    (hS2 : ∀ x : V, (Sphere H x 2).card = 3) : False := by
  obtain ⟨hg4, hS1, -, -, -⟩ := facts_of_regular_counterexample hceH hdegH hn9
  have hirr : ∀ v, ¬ H.Adj v v := hceH.1
  obtain ⟨x⟩ : Nonempty V := inferInstance
  obtain ⟨u, hu, hsink⟩ := exists_sink_in_sphere_two hirr hg4 hS2 x
  have huU : ∀ a ∈ Finset.univ.filter (fun w => H.Adj w x), H.Adj u a :=
    sink_outNeighbors_eq_inNeighbors hceH hdegH hn9 hn12 hS2 hu hsink
  by_cases hcase : ∃ a ∈ Finset.univ.filter (fun w => H.Adj w x), ∃ y ∈ Sphere H x 1, H.Adj a y
  · obtain ⟨a, haU, y, hy1, hay⟩ := hcase
    have hyu : H.Adj y u := sphere_one_to_sphere_two_full hdegH hirr hg4 hS2 hS1 hy1 u hu
    have hua : H.Adj u a := huU a haU
    have hw3 : Walk H a a 3 :=
      (Walk.of_adj hay).trans ((Walk.of_adj hyu).trans (Walk.of_adj hua))
    obtain ⟨m, hm2, hmle, hmcyc⟩ :=
      closedWalk_contains_cycle hirr (by norm_num : 1 ≤ 3) (closedWalk_of_walk hw3)
    have hg3 : H.girth ≤ 3 := le_trans (H.girth_le_of_hasCycleOfLength hm2 hmcyc) (by omega)
    omega
  · push_neg at hcase
    set J : Finset V := Sphere H x 2 ∪ Finset.univ.filter (fun w => H.Adj w x) with hJ
    obtain ⟨-, hpart⟩ := partition_ball_two_inNeighbors hceH hdegH hn9 hn12 hS2 x
    have hUcard : (Finset.univ.filter (fun w => H.Adj w x)).card = 4 :=
      inNeighbors_card_eq_four hceH hdegH hn9 hn12 hS2 x
    have hdisj : Disjoint (Sphere H x 2) (Finset.univ.filter (fun w => H.Adj w x)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw2
      exfalso
      obtain ⟨y, hy1, hyw⟩ := exists_sphere_one_adj_of_mem_sphere_two hw1
      have hxy : H.Adj x y := adj_of_mem_sphere_one hirr hy1
      have hw3 : Walk H x x 3 :=
        (Walk.of_adj hxy).trans ((Walk.of_adj hyw).trans (Walk.of_adj hw2.2))
      obtain ⟨m, hm2, hmle, hmcyc⟩ :=
        closedWalk_contains_cycle hirr (by norm_num : 1 ≤ 3) (closedWalk_of_walk hw3)
      have hg3 : H.girth ≤ 3 := le_trans (H.girth_le_of_hasCycleOfLength hm2 hmcyc) (by omega)
      omega
    have hcardJ : J.card = 7 := by
      rw [hJ, Finset.card_union_of_disjoint hdisj, hS2 x, hUcard]
    have hball2 : Ball H x 2 = Ball H x 1 ∪ Sphere H x 2 := ball_succ x 1
    have hball1 : Ball H x 1 = Ball H x 0 ∪ Sphere H x 1 := ball_succ x 0
    have hwJ : ∀ {a : V}, ∀ w, H.Adj a w → w ≠ x → w ∉ Sphere H x 1 → w ∈ J := by
      intro a w hwAd hwx hwS1
      have hmem : w ∈ Ball H x 2 ∪ Finset.univ.filter (fun w' => H.Adj w' x) := by
        rw [hpart]; exact Finset.mem_univ w
      rcases Finset.mem_union.mp hmem with hB | hUw
      · rw [hball2, hball1, ball_zero] at hB
        rcases Finset.mem_union.mp hB with hB1 | hB2
        · rcases Finset.mem_union.mp hB1 with hBx | hB1'
          · exact absurd (Finset.mem_singleton.mp hBx) hwx
          · exact absurd hB1' hwS1
        · exact Finset.mem_union_left _ hB2
      · exact Finset.mem_union_right _ hUw
    have hδ3 : ∀ a : J, 3 ≤ (H.inducedSubgraph J).outDegree a := by
      intro a
      have h := outDegree_induced_eq (G := H) J a.2
      have ha2U : a.1 ∈ Sphere H x 2 ∪ Finset.univ.filter (fun w => H.Adj w x) := a.2
      rcases Finset.mem_union.mp ha2U with ha2 | haU
      · have hne_x : ∀ w, H.Adj a.1 w → w ≠ x := by
          intro w hwAd hwx
          rw [hwx] at hwAd
          obtain ⟨y, hy1, hya⟩ := exists_sphere_one_adj_of_mem_sphere_two ha2
          have hxy : H.Adj x y := adj_of_mem_sphere_one hirr hy1
          have hw3 : Walk H x x 3 :=
            (Walk.of_adj hxy).trans ((Walk.of_adj hya).trans (Walk.of_adj hwAd))
          obtain ⟨m, hm2, hmle, hmcyc⟩ :=
            closedWalk_contains_cycle hirr (by norm_num : 1 ≤ 3) (closedWalk_of_walk hw3)
          have hg3 : H.girth ≤ 3 := le_trans (H.girth_le_of_hasCycleOfLength hm2 hmcyc) (by omega)
          omega
        have hne_S1 : ∀ w, H.Adj a.1 w → w ∉ Sphere H x 1 := by
          intro w hwAd hwS1
          have hwa : H.Adj w a.1 := sphere_one_to_sphere_two_full hdegH hirr hg4 hS2 hS1 hwS1 a.1 ha2
          have hne : a.1 ≠ w := by
            rintro rfl
            exact hirr _ hwAd
          have h2cyc := hasCycleOfLength_two_of_adj (G := H) hwAd hwa hne
          have hg2 : H.girth ≤ 2 := H.girth_le_of_hasCycleOfLength (by norm_num) h2cyc
          omega
        have hsub : Finset.univ.filter (fun w => H.Adj a.1 w) ⊆ Finset.univ.filter (fun w => w ∈ J ∧ H.Adj a.1 w) := by
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          exact ⟨Finset.mem_univ w, hwJ w hw.2 (hne_x w hw.2) (hne_S1 w hw.2), hw.2⟩
        have h4 : (Finset.univ.filter (fun w => H.Adj a.1 w)).card = 4 := by
          rw [← outDegree_eq_card_filter]; exact hdegH a.1
        have hle := Finset.card_le_card hsub
        exact h ▸ (by omega : 3 ≤ (Finset.univ.filter (fun w => w ∈ J ∧ H.Adj a.1 w)).card)
      · have haU' : H.Adj a.1 x := by
          rw [Finset.mem_filter] at haU
          exact haU.2
        have hcard4 : (Finset.univ.filter (fun w => H.Adj a.1 w)).card = 4 := by
          rw [← outDegree_eq_card_filter]; exact hdegH a.1
        have hunion : Finset.univ.filter (fun w => H.Adj a.1 w ∧ w ≠ x) ∪ {x} = Finset.univ.filter (fun w => H.Adj a.1 w) := by
          ext w
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨hAdj, -⟩ | rfl)
            · exact hAdj
            · exact haU'
          · intro hAdj
            by_cases hwx : w = x
            · exact Or.inr hwx
            · exact Or.inl ⟨hAdj, hwx⟩
        have hdisjT : Disjoint (Finset.univ.filter (fun w => H.Adj a.1 w ∧ w ≠ x)) {x} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_filter]
          rintro ⟨-, hAdj⟩
          exact hAdj.2 rfl
        have hT : (Finset.univ.filter (fun w => H.Adj a.1 w ∧ w ≠ x)).card = 3 := by
          have hcu := Finset.card_union_of_disjoint hdisjT
          rw [hunion, Finset.card_singleton] at hcu
          omega
        have hsubT : Finset.univ.filter (fun w => H.Adj a.1 w ∧ w ≠ x) ⊆ Finset.univ.filter (fun w => w ∈ J ∧ H.Adj a.1 w) := by
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          refine ⟨Finset.mem_univ w, ?_, hw.2.1⟩
          apply hwJ w hw.2.1 hw.2.2
          intro hwS1
          exact hcase a.1 haU w hwS1 hw.2.1
        have hle := Finset.card_le_card hsubT
        exact h ▸ (by omega : 3 ≤ (Finset.univ.filter (fun w => w ∈ J ∧ H.Adj a.1 w)).card)
    haveI : Nonempty J := ⟨⟨u, Finset.mem_union_left _ hu⟩⟩
    obtain ⟨ℓ, hℓ2, hℓ3, hℓcyc⟩ :=
      cycle_le_three_of_card_le_seven (G := H.inducedSubgraph J)
        (fun a => inducedSubgraph_irrefl hirr a) hδ3
        (by rw [Fintype.card_coe, hcardJ])
    have hℓG := hasCycleOfLength_of_induced (G := H) hℓcyc
    have hg3 : H.girth ≤ 3 := le_trans (H.girth_le_of_hasCycleOfLength hℓ2 hℓG) hℓ3
    omega

/-- t=3、n = 12：情形分流在 H 内做——∃x |S₂^H| ≥ 4 走情形 B，
否则 ∀x |S₂^H| = 3 走情形 C。 -/
public theorem cycle_le_three_of_card_le_twelve [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn9 : 9 ≤ Fintype.card V) (hn12 : Fintype.card V = 12) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ 3 ∧ G.HasCycleOfLength ℓ := by
  by_contra hno
  push_neg at hno
  obtain ⟨H, hdegH, hceH, hg4, -, -, -, -⟩ :=
    exists_regular_girth_ge_four hirr hδ hn9 (by omega) hno
  by_cases hB : ∃ x : V, 4 ≤ (Sphere H x 2).card
  · exact false_of_exists_sphere_two_ge_four hceH hdegH hn9 hn12 hB
  · push_neg at hB
    have hS2 : ∀ x : V, (Sphere H x 2).card = 3 := by
      intro x
      have h3 := sphere_two_card_ge_three_of_girth_ge_four hdegH hceH.1 hg4 x
      have hle : (Sphere H x 2).card ≤ 3 := by
        have h4 := hB x
        omega
      omega
    exact false_of_forall_sphere_two_eq_three hceH hdegH hn9 hn12 hS2

/-- CH(4) 对 n' < 17 的最小性：任一更小图（δ⁺ ≥ 4、无环）都有圈 ℓ 满足 ℓ·4 < n'+4。
n' ≤ 4 不可能（出度 ≤ n'−1）；5–8 走 2-圈；9–11/12 走 ≤3-圈；13–16 走 ≤4-圈。 -/
public theorem ch4_cycle_of_card_lt_17 [Nonempty V] {H : Digraph V}
    (hirr : ∀ v, ¬ H.Adj v v) (hδ : ∀ v, 4 ≤ H.outDegree v)
    (hn : Fintype.card V < 17) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ * 4 < Fintype.card V + 4 ∧ H.HasCycleOfLength ℓ := by
  by_cases h5 : 5 ≤ Fintype.card V
  · by_cases h9 : 9 ≤ Fintype.card V
    · by_cases h12 : 12 ≤ Fintype.card V
      · by_cases h13 : 13 ≤ Fintype.card V
        · by_cases h15 : 15 ≤ Fintype.card V
          · obtain ⟨ℓ, hℓ2, hℓ4, hℓcyc⟩ := cycle_le_four_of_card_le_sixteen hirr hδ (by omega) (by omega)
            exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩
          · obtain ⟨ℓ, hℓ2, hℓ4, hℓcyc⟩ := cycle_le_four_of_card_le_fourteen hirr hδ (by omega) (by omega)
            exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩
        · obtain ⟨ℓ, hℓ2, hℓ3, hℓcyc⟩ := cycle_le_three_of_card_le_twelve hirr hδ (by omega) (by omega)
          exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩
      · obtain ⟨ℓ, hℓ2, hℓ3, hℓcyc⟩ := cycle_le_three_of_card_le_eleven hirr hδ (by omega) (by omega)
        exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩
    · have h2cyc := two_cycle_of_card_le_eight hirr hδ (by omega)
      exact ⟨2, by norm_num, by omega, h2cyc⟩
  · exfalso
    obtain ⟨v⟩ : Nonempty V := inferInstance
    have hle : H.outDegree v ≤ Fintype.card V - 1 := by
      rw [outDegree_eq_card_filter]
      have hsub : Finset.univ.filter (fun w => H.Adj v w) ⊆ Finset.univ.erase v := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_erase]
        refine ⟨fun h => by rw [h] at hw; exact hirr v hw.2, Finset.mem_univ w⟩
      calc (Finset.univ.filter (fun w => H.Adj v w)).card
          ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have h4d := hδ v
    omega

/-- T₂ 诱导子图的出度下界：a ∈ T₂ 的 4 条出边全在 T₃ = T₂ ∪ S₃ 内，
故在 T₂ 内至少 4 − |S₃| 条。 -/
public theorem outDegree_induced_ball_two_ge {H : Digraph V}
    (hdegH : ∀ v, H.outDegree v = 4)
    {x : V} {a : V} (ha : a ∈ Ball H x 2) :
    4 - (Sphere H x 3).card ≤ (H.inducedSubgraph (Ball H x 2)).outDegree ⟨a, ha⟩ := by
  have h := outDegree_induced_eq (G := H) (Ball H x 2) ha
  have hsub3 : Finset.univ.filter (fun w => H.Adj a w) ⊆ Ball H x 3 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have haR : Reachable H x a := (mem_ball.mp ha).1
    have ha2 : dist H x a ≤ 2 := (mem_ball.mp ha).2
    rw [mem_ball]
    refine ⟨reachable_trans haR (reachable_of_walk (Walk.of_adj hw.2)), ?_⟩
    have hle := dist_le_succ_of_adj haR hw.2
    omega
  have hsplit : (Finset.univ.filter (fun w => H.Adj a w)).card
      = (Finset.univ.filter (fun w => w ∈ Ball H x 2 ∧ H.Adj a w)).card
        + (Finset.univ.filter (fun w => w ∈ Sphere H x 3 ∧ H.Adj a w)).card := by
    have hball3 : Ball H x 3 = Ball H x 2 ∪ Sphere H x 3 := ball_succ x 2
    have hunion : Finset.univ.filter (fun w => H.Adj a w)
        = (Finset.univ.filter (fun w => H.Adj a w)).filter (· ∈ Ball H x 2) ∪
          (Finset.univ.filter (fun w => H.Adj a w)).filter (· ∈ Sphere H x 3) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro hAdj
        have hw := hsub3 (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hAdj)
        rw [hball3] at hw
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Or.inl ⟨hAdj, h1⟩
        · exact Or.inr ⟨hAdj, h2⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    have hdisj2 : Disjoint
        ((Finset.univ.filter (fun w => H.Adj a w)).filter (· ∈ Ball H x 2))
        ((Finset.univ.filter (fun w => H.Adj a w)).filter (· ∈ Sphere H x 3)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      have hdisj : Disjoint (Ball H x 2) (Sphere H x 3) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [mem_ball] at hu1
        rw [mem_sphere] at hu2
        omega
      exact Finset.disjoint_left.mp hdisj hw1.2 hw2.2
    have heq1 : (Finset.univ.filter (fun w => H.Adj a w)).filter (· ∈ Ball H x 2)
        = Finset.univ.filter (fun w => w ∈ Ball H x 2 ∧ H.Adj a w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have heq2 : (Finset.univ.filter (fun w => H.Adj a w)).filter (· ∈ Sphere H x 3)
        = Finset.univ.filter (fun w => w ∈ Sphere H x 3 ∧ H.Adj a w) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum : (Finset.univ.filter (fun w => H.Adj a w)).card =
        ((Finset.univ.filter (fun w => H.Adj a w)).filter (· ∈ Ball H x 2)).card +
        ((Finset.univ.filter (fun w => H.Adj a w)).filter (· ∈ Sphere H x 3)).card := by
      rw [← Finset.card_union_of_disjoint hdisj2, ← hunion]
    rw [heq1, heq2] at hsum
    exact hsum
  have h4 : (Finset.univ.filter (fun w => H.Adj a w)).card = 4 := by
    rw [← outDegree_eq_card_filter]; exact hdegH a
  have hle3 : (Finset.univ.filter (fun w => w ∈ Sphere H x 3 ∧ H.Adj a w)).card ≤ (Sphere H x 3).card := by
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_filter] at hw
    exact hw.2.1
  rw [h]
  omega

/-- 特化步骤 (2) 下界：|T₃| ≤ 11 且 |S₃| ≤ 2 时矛盾。若 |S₃| = 0，
T₂ 诱导子图 δ⁺ ≥ 4、点数 ≤ 11，用 n' < 17 最小性得圈 ℓ ≤ 3；
若 |S₃| ∈ {1,2}，δ⁺ ≥ 2、点数 ≤ 10，Shen 推论 8.6（k=2）得 girth ≤ 5，
girth 达到给圈 ℓ ≤ 5；均与反例性质（ℓ·4 ≥ n+4 ≥ 21）矛盾。 -/
public theorem false_of_sphere_three_le_two [Nonempty V] {H : Digraph V}
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn17 : 17 ≤ Fintype.card V) {x : V}
    (hT3 : (Ball H x 3).card ≤ 11) (hS3 : (Sphere H x 3).card ≤ 2) : False := by
  have hirr : ∀ v, ¬ H.Adj v v := hceH.1
  have hT2 : (Ball H x 2).card = (Ball H x 3).card - (Sphere H x 3).card := by
    have h : (Ball H x 3).card = (Ball H x 2).card + (Sphere H x 3).card :=
      card_ball_succ (G := H) x 2
    omega
  have hx2 : x ∈ Ball H x 2 := mem_ball.mpr ⟨reachable_refl x, by rw [dist_self]; exact Nat.zero_le _⟩
  haveI : Nonempty (Ball H x 2) := ⟨⟨x, hx2⟩⟩
  have hirrF : ∀ a : Ball H x 2, ¬ (H.inducedSubgraph (Ball H x 2)).Adj a a :=
    fun a => inducedSubgraph_irrefl hirr a
  -- F = T₂ 诱导子图的出度下界
  have hδF : ∀ a : Ball H x 2,
      4 - (Sphere H x 3).card ≤ (H.inducedSubgraph (Ball H x 2)).outDegree a := by
    intro a
    exact outDegree_induced_ball_two_ge hdegH a.2
  by_cases hS30 : (Sphere H x 3).card = 0
  · -- |S₃| = 0：δ⁺(F) ≥ 4，n' < 17 最小性
    have hδ4 : ∀ a : Ball H x 2, 4 ≤ (H.inducedSubgraph (Ball H x 2)).outDegree a := by
      intro a
      have := hδF a
      rw [hS30] at this
      omega
    have hFlt : Fintype.card (Ball H x 2) < 17 := by
      rw [Fintype.card_coe, hT2]
      omega
    obtain ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩ :=
      ch4_cycle_of_card_lt_17 (H := H.inducedSubgraph (Ball H x 2)) hirrF hδ4 hFlt
    have hℓG := hasCycleOfLength_of_induced (G := H) hℓcyc
    rw [Fintype.card_coe] at hℓlt
    exact hceH.2.2 ⟨ℓ, hℓ2, by omega, hℓG⟩
  · -- |S₃| ∈ {1,2}：δ⁺(F) ≥ 2，|F| ≤ 10，Shen 推论 8.6（k=2）
    have hδ2 : ∀ a : Ball H x 2, 2 ≤ (H.inducedSubgraph (Ball H x 2)).outDegree a := by
      intro a
      have := hδF a
      omega
    have hFle : Fintype.card (Ball H x 2) ≤ 10 := by
      rw [Fintype.card_coe, hT2]
      omega
    have hgF : (H.inducedSubgraph (Ball H x 2)).girth ≤ 5 := by
      have h := shen_corollary86 (G := H.inducedSubgraph (Ball H x 2)) 2 (by norm_num) (by norm_num) hirrF hδ2
      rw [Fintype.card_coe] at h
      have hle : (Fintype.card (Ball H x 2) + 2 - 1) / 2 ≤ 5 := by omega
      omega
    have hδ1 : ∀ a : Ball H x 2, 1 ≤ (H.inducedSubgraph (Ball H x 2)).outDegree a :=
      fun a => le_trans (by norm_num) (hδ2 a)
    obtain ⟨ℓ₀, hℓ₀2, -, hℓ₀cyc⟩ :=
      exists_hasCycleOfLength_of_forall_one_le_outDegree
        (G := H.inducedSubgraph (Ball H x 2)) hirrF hδ1
    have hne : {ℓ | 2 ≤ ℓ ∧ (H.inducedSubgraph (Ball H x 2)).HasCycleOfLength ℓ}.Nonempty :=
      ⟨ℓ₀, hℓ₀2, hℓ₀cyc⟩
    have hmem := Nat.sInf_mem hne
    have hℓcycF : (H.inducedSubgraph (Ball H x 2)).HasCycleOfLength
        (H.inducedSubgraph (Ball H x 2)).girth := hmem.2
    have hℓG := hasCycleOfLength_of_induced (G := H) hℓcycF
    exact hceH.2.2 ⟨(H.inducedSubgraph (Ball H x 2)).girth, hmem.1, by omega, hℓG⟩

/-- |S₂(x)| = 3（单点版）时每点 y ∈ S₁(x) 在 S₁(x) 内至少有 1 条出边
（4 条出边在 S₁ ∪ S₂ 内，全在 S₂ 则 |S₂| ≥ 4）。 -/
public theorem exists_outNeighbor_in_sphere_one_of_card {H : Digraph V}
    (hreg : ∀ v, H.outDegree v = 4) (hirr : ∀ v, ¬ H.Adj v v)
    (hg : 3 ≤ H.girth) {x : V} (hS2x : (Sphere H x 2).card = 3)
    {y : V} (hy : y ∈ Sphere H x 1) :
    ∃ y' ∈ Sphere H x 1, H.Adj y y' := by
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.univ.filter (fun w => H.Adj y w) ⊆ Sphere H x 2 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    have hw' := outNeighbors_of_sphere_one_subset (G := H) hirr hg x y hy w hw.2
    rcases Finset.mem_union.mp hw' with h1 | h2
    · exact absurd hw.2 (hcon w h1)
    · exact h2
  have hle : (Finset.univ.filter (fun w => H.Adj y w)).card ≤ 3 := by
    calc (Finset.univ.filter (fun w => H.Adj y w)).card
        ≤ (Sphere H x 2).card := Finset.card_le_card hsub
      _ = 3 := hS2x
  have h4 : (Finset.univ.filter (fun w => H.Adj y w)).card = 4 := by
    rw [← outDegree_eq_card_filter]
    exact hreg y
  omega

/-- ③ 总装配：t=5、g=6、n∈{17,18} 时有长 ≤5 的圈。(2,3) 配对得某点 |T₃|≤11；
最小 i=3；特化步骤 (2) 下界得 |S₃|=3，从而 |T₂|=8、|S₂|=3；S₁-圈捷径给圈 ≤4。 -/
public theorem cycle_le_five_of_card_le_eighteen [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn17 : 17 ≤ Fintype.card V) (hn18 : Fintype.card V ≤ 18) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ 5 ∧ G.HasCycleOfLength ℓ := by
  by_contra hno
  push_neg at hno
  have hce : IsCounterexample 4 G := by
    refine ⟨hirr, hδ, ?_⟩
    rintro ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩
    have hℓ5 : ℓ ≤ 5 := by
      by_contra hc
      push_neg at hc
      have h24 : 24 ≤ ℓ * 4 := by omega
      omega
    exact hno ℓ hℓ2 hℓ5 hℓcyc
  obtain ⟨H, hsub, hdegH, hceH⟩ := exists_regular_counterexample G hce
  have hg6 : 6 ≤ H.girth := by
    by_contra hc
    push_neg at hc
    have hδ1 : ∀ v, 1 ≤ H.outDegree v := fun v => by rw [hdegH v]; norm_num
    obtain ⟨ℓ₀, hℓ₀2, -, hℓ₀cyc⟩ :=
      exists_hasCycleOfLength_of_forall_one_le_outDegree (G := H) hceH.1 hδ1
    have hne : {ℓ | 2 ≤ ℓ ∧ H.HasCycleOfLength ℓ}.Nonempty := ⟨ℓ₀, hℓ₀2, hℓ₀cyc⟩
    have hmem := Nat.sInf_mem hne
    have hg5 : H.girth ≤ 5 := by omega
    exact hceH.2.2 ⟨H.girth, hmem.1, by omega, hmem.2⟩
  have hg4 : 4 ≤ H.girth := by omega
  have hS1 : ∀ x : V, (Sphere H x 1).card = 4 := by
    intro x
    rw [sphere_one_eq_filter (G := H) hceH.1 x, ← outDegree_eq_card_filter]
    exact hdegH x
  have hT1 : ∀ x : V, (Ball H x 1).card = 5 := by
    intro x
    have hb : (Ball H x 1).card = (Ball H x 0).card + (Sphere H x 1).card :=
      card_ball_succ (G := H) x 0
    rw [ball_zero, Finset.card_singleton, hS1 x] at hb
    exact hb
  have hS2ge : ∀ x : V, 3 ≤ (Sphere H x 2).card :=
    fun x => sphere_two_card_ge_three_of_girth_ge_four hdegH hceH.1 hg4 x
  have hT2ge : ∀ x : V, 8 ≤ (Ball H x 2).card := by
    intro x
    have hb : (Ball H x 2).card = (Ball H x 1).card + (Sphere H x 2).card :=
      card_ball_succ (G := H) x 1
    rw [hT1 x] at hb
    have hs2 := hS2ge x
    omega
  -- (2,3) 配对
  by_cases hT3 : ∀ x : V, 12 ≤ (Ball H x 3).card
  · obtain ⟨x₀, havg⟩ := step1_avg (G := H) (k₁ := 4) (m := 3) (a := 2) (b := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun x i hi1 hi3 => by
        interval_cases i
        · have h1 := hT1 x; omega
        · have h2 := hT2ge x; omega
        · have h3 := hT3 x; omega)
    have hunion : (Ball H x₀ 2 ∪ Ball H.reverse x₀ 3).card ≤ Fintype.card V := by
      calc (Ball H x₀ 2 ∪ Ball H.reverse x₀ 3).card
          ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V := Finset.card_univ
    have hinter : 2 ≤ (Ball H x₀ 2 ∩ Ball H.reverse x₀ 3).card := by
      have hcard := Finset.card_union_add_card_inter (Ball H x₀ 2) (Ball H.reverse x₀ 3)
      omega
    obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := Finset.one_lt_card_iff.mp
      (show 1 < (Ball H x₀ 2 ∩ Ball H.reverse x₀ 3).card by omega)
    have hy : ∃ y ∈ Ball H x₀ 2 ∩ Ball H.reverse x₀ 3, y ≠ x₀ := by
      by_cases h1 : y₁ = x₀
      · exact ⟨y₂, hy₂, fun h => hne (by rw [h1, h])⟩
      · exact ⟨y₁, hy₁, h1⟩
    obtain ⟨y, hy_mem, hy_ne⟩ := hy
    rw [Finset.mem_inter, mem_ball, mem_ball_reverse] at hy_mem
    obtain ⟨⟨hreach1, hd1⟩, ⟨hreach2, hd2⟩⟩ := hy_mem
    have hd1pos : 1 ≤ dist H x₀ y := by
      rcases Nat.eq_zero_or_pos (dist H x₀ y) with h0 | hpos
      · exfalso
        have hxy : x₀ = y := eq_of_dist_eq_zero hreach1 h0
        exact hy_ne hxy.symm
      · exact hpos
    have hd2pos : 1 ≤ dist H y x₀ := by
      rcases Nat.eq_zero_or_pos (dist H y x₀) with h0 | hpos
      · exfalso
        have hxy : y = x₀ := eq_of_dist_eq_zero hreach2 h0
        exact hy_ne hxy
      · exact hpos
    have hwalk : Walk H x₀ x₀ (dist H x₀ y + dist H y x₀) :=
      Walk.trans (exists_walk_dist hreach1) (exists_walk_dist hreach2)
    obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ := closedWalk_contains_cycle hceH.1
      (by omega : 1 ≤ dist H x₀ y + dist H y x₀) (closedWalk_of_walk hwalk)
    have hℓ5 : ℓ ≤ 5 := by omega
    have hℓG := hasCycleOfLength_of_adj_mono hsub hℓcyc
    exact hno ℓ hℓ2 hℓ5 hℓG
  · push_neg at hT3
    obtain ⟨x, hx3⟩ := hT3
    have hT3le : (Ball H x 3).card ≤ 11 := by omega
    have hS3le : (Sphere H x 3).card ≤ 3 := by
      have hb : (Ball H x 3).card = (Ball H x 2).card + (Sphere H x 3).card :=
        card_ball_succ (G := H) x 2
      have h2 := hT2ge x
      omega
    have hS3ge : 3 ≤ (Sphere H x 3).card := by
      by_contra hc
      push_neg at hc
      exact false_of_sphere_three_le_two hceH hdegH hn17 hT3le (by omega)
    have hS3eq : (Sphere H x 3).card = 3 := by omega
    have hT2eq : (Ball H x 2).card = 8 := by
      have hb : (Ball H x 3).card = (Ball H x 2).card + (Sphere H x 3).card :=
        card_ball_succ (G := H) x 2
      have h2 := hT2ge x
      omega
    have hS2eq : (Sphere H x 2).card = 3 := by
      have hb : (Ball H x 2).card = (Ball H x 1).card + (Sphere H x 2).card :=
        card_ball_succ (G := H) x 1
      have h1 := hT1 x
      omega
    -- S₁-圈捷径：S₁ 诱导子图 δ⁺ ≥ 1，得圈 ℓ ∈ [2,4]
    have hne1 : (Sphere H x 1).Nonempty := by
      rw [← Finset.card_pos, hS1 x]
      norm_num
    obtain ⟨y₀, hy₀⟩ := hne1
    haveI : Nonempty (Sphere H x 1) := ⟨⟨y₀, hy₀⟩⟩
    have hδ1 : ∀ a : Sphere H x 1, 1 ≤ (H.inducedSubgraph (Sphere H x 1)).outDegree a := by
      intro a
      have h := outDegree_induced_eq (G := H) (Sphere H x 1) a.2
      obtain ⟨y', hy'1, hy'2⟩ :=
        exists_outNeighbor_in_sphere_one_of_card hdegH hceH.1 (by omega) hS2eq a.2
      have hmem : y' ∈ Finset.univ.filter (fun w => w ∈ Sphere H x 1 ∧ H.Adj a.1 w) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ y', hy'1, hy'2⟩
      exact h ▸ (Finset.card_pos.mpr ⟨y', hmem⟩)
    obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ :=
      exists_hasCycleOfLength_of_forall_one_le_outDegree
        (G := H.inducedSubgraph (Sphere H x 1))
        (fun a => inducedSubgraph_irrefl hceH.1 a) hδ1
    have hcardS1 : Fintype.card (Sphere H x 1) = 4 := by
      rw [Fintype.card_coe, hS1 x]
    have hℓ4 : ℓ ≤ 4 := by rw [hcardS1] at hℓle; exact hℓle
    have hℓH := hasCycleOfLength_of_induced (G := H) hℓcyc
    have hℓG := hasCycleOfLength_of_adj_mono hsub hℓH
    exact hno ℓ hℓ2 (by omega) hℓG

/-- CH(4) 在 n ≤ 18 时成立：n ≤ 4 不可能；5–8 走 2-圈；9–11/12 走 ≤3-圈；
13–16 走 ≤4-圈；17–18 走 ≤5-圈。n ∈ {19,20} 不在此列（见卡点）。 -/
public theorem caccetta_haggkvist_four_of_card_le_eighteen [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn : Fintype.card V ≤ 18) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ * 4 < Fintype.card V + 4 ∧ G.HasCycleOfLength ℓ := by
  by_cases h5 : 5 ≤ Fintype.card V
  · by_cases h9 : 9 ≤ Fintype.card V
    · by_cases h12 : 12 ≤ Fintype.card V
      · by_cases h13 : 13 ≤ Fintype.card V
        · by_cases h15 : 15 ≤ Fintype.card V
          · by_cases h17 : 17 ≤ Fintype.card V
            · obtain ⟨ℓ, hℓ2, hℓ5, hℓcyc⟩ := cycle_le_five_of_card_le_eighteen hirr hδ (by omega) (by omega)
              exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩
            · obtain ⟨ℓ, hℓ2, hℓ4, hℓcyc⟩ := cycle_le_four_of_card_le_sixteen hirr hδ (by omega) (by omega)
              exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩
          · obtain ⟨ℓ, hℓ2, hℓ4, hℓcyc⟩ := cycle_le_four_of_card_le_fourteen hirr hδ (by omega) (by omega)
            exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩
        · obtain ⟨ℓ, hℓ2, hℓ3, hℓcyc⟩ := cycle_le_three_of_card_le_twelve hirr hδ (by omega) (by omega)
          exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩
      · obtain ⟨ℓ, hℓ2, hℓ3, hℓcyc⟩ := cycle_le_three_of_card_le_eleven hirr hδ (by omega) (by omega)
        exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩
    · have h2cyc := two_cycle_of_card_le_eight hirr hδ (by omega)
      exact ⟨2, by norm_num, by omega, h2cyc⟩
  · exfalso
    obtain ⟨v⟩ : Nonempty V := inferInstance
    have hle : G.outDegree v ≤ Fintype.card V - 1 := by
      rw [outDegree_eq_card_filter]
      have hsub : Finset.univ.filter (fun w => G.Adj v w) ⊆ Finset.univ.erase v := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_erase]
        refine ⟨fun h => by rw [h] at hw; exact hirr v hw.2, Finset.mem_univ w⟩
      calc (Finset.univ.filter (fun w => G.Adj v w)).card
          ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
        _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have h4d := hδ v
    omega

/-- girth ≥ 6：反例无 ≤5-圈（n ≥ 17 时 ℓ·4 < n+4 迫 ℓ ≤ 5 不可能）。 -/
public theorem girth_ge_six_of_counterexample {H : Digraph V} [Nonempty V]
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn17 : 17 ≤ Fintype.card V) : 6 ≤ H.girth := by
  by_contra hc
  push_neg at hc
  have hδ1 : ∀ v, 1 ≤ H.outDegree v := fun v => by rw [hdegH v]; norm_num
  obtain ⟨ℓ₀, hℓ₀2, -, hℓ₀cyc⟩ :=
    exists_hasCycleOfLength_of_forall_one_le_outDegree (G := H) hceH.1 hδ1
  have hne : {ℓ | 2 ≤ ℓ ∧ H.HasCycleOfLength ℓ}.Nonempty := ⟨ℓ₀, hℓ₀2, hℓ₀cyc⟩
  have hmem := Nat.sInf_mem hne
  have hg5 : H.girth ≤ 5 := by omega
  exact hceH.2.2 ⟨H.girth, hmem.1, by omega, hmem.2⟩

/-- 规整化反例中 |T₁| = 5。 -/
public theorem ball_one_card_eq_five {H : Digraph V} [Nonempty V]
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4) (x : V) :
    (Ball H x 1).card = 5 := by
  have hS1 : (Sphere H x 1).card = 4 := by
    rw [sphere_one_eq_filter (G := H) hceH.1 x, ← outDegree_eq_card_filter]
    exact hdegH x
  have hb : (Ball H x 1).card = (Ball H x 0).card + (Sphere H x 1).card :=
    card_ball_succ (G := H) x 0
  rw [ball_zero, Finset.card_singleton, hS1] at hb
  exact hb

/-- 规整化反例（girth ≥ 6）中 |T₂| ≥ 9（Lemma A：|S₂| ≥ 4）。 -/
public theorem ball_two_card_ge_nine {H : Digraph V} [Nonempty V]
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn17 : 17 ≤ Fintype.card V) (x : V) :
    9 ≤ (Ball H x 2).card := by
  have hg6 : 6 ≤ H.girth := girth_ge_six_of_counterexample hceH hdegH hn17
  have hg5 : 5 ≤ H.girth := by omega
  have hS2 : 4 ≤ (Sphere H x 2).card :=
    sphere_two_card_ge_four_of_girth_ge_five hdegH hceH.1 hg5 x
  have hT1 : (Ball H x 1).card = 5 := ball_one_card_eq_five hceH hdegH x
  have hb : (Ball H x 2).card = (Ball H x 1).card + (Sphere H x 2).card :=
    card_ball_succ (G := H) x 1
  rw [hT1] at hb
  omega

/-- 规整化反例（n ≥ 17）中 |T₃| ≥ 12：若 |T₃| ≤ 11 则 |S₃| ≤ 2，
由已通的 `false_of_sphere_three_le_two` 得矛盾，故 |S₃| ≥ 3。 -/
public theorem ball_three_card_ge_twelve {H : Digraph V} [Nonempty V]
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn17 : 17 ≤ Fintype.card V) (x : V) :
    12 ≤ (Ball H x 3).card := by
  have hT2 : 9 ≤ (Ball H x 2).card := ball_two_card_ge_nine hceH hdegH hn17 x
  by_contra hcon
  push_neg at hcon
  have hS3 : (Sphere H x 3).card ≤ 2 := by
    have hb : (Ball H x 3).card = (Ball H x 2).card + (Sphere H x 3).card :=
      card_ball_succ (G := H) x 2
    omega
  have hT3le : (Ball H x 3).card ≤ 11 := by omega
  exact false_of_sphere_three_le_two hceH hdegH hn17 hT3le hS3

/-- 平均论证通用版（`step1_avg` 的证明只用逐点界）：逐点 |T_a| ≥ A、
|T_b| ≥ B ⟹ 某点 |T_a| + |U_b| ≥ A + B。 -/
public theorem step1_avg_gen {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    {a b A B : ℕ} (hA : ∀ x : V, A ≤ (Ball G x a).card)
    (hB : ∀ x : V, B ≤ (Ball G x b).card) :
    ∃ x₀ : V, A + B ≤ (Ball G x₀ a).card + (Ball G.reverse x₀ b).card := by
  by_contra hcon
  push_neg at hcon
  have hsumT : Fintype.card V * A ≤ ∑ x : V, (Ball G x a).card := by
    have hle : (∑ _x : V, A) ≤ ∑ x : V, (Ball G x a).card := by
      apply Finset.sum_le_sum
      intro x _
      exact hA x
    simp only [Finset.sum_const_nat (fun x _ => rfl), Finset.card_univ] at hle
    exact hle
  have hsumU : Fintype.card V * B ≤ ∑ x : V, (Ball G.reverse x b).card := by
    rw [← sum_card_ball_eq_sum_card_ball_reverse (G := G) b]
    have hle : (∑ _x : V, B) ≤ ∑ x : V, (Ball G x b).card := by
      apply Finset.sum_le_sum
      intro x _
      exact hB x
    simp only [Finset.sum_const_nat (fun x _ => rfl), Finset.card_univ] at hle
    exact hle
  have htot : Fintype.card V * (A + B)
      ≤ ∑ x : V, ((Ball G x a).card + (Ball G.reverse x b).card) := by
    rw [Finset.sum_add_distrib]
    have hmul : Fintype.card V * (A + B)
        = Fintype.card V * A + Fintype.card V * B := by
      rw [Nat.mul_add]
    rw [hmul]
    exact Nat.add_le_add hsumT hsumU
  have hsum : ∑ x : V, ((Ball G x a).card + (Ball G.reverse x b).card)
      < Fintype.card V * (A + B) := by
    have hlt : ∑ x : V, ((Ball G x a).card + (Ball G.reverse x b).card)
        < ∑ _x : V, (A + B) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro x _
      exact hcon x
    rw [Finset.sum_const_nat (fun x _ => rfl), Finset.card_univ] at hlt
    exact hlt
  omega

/-- 交集论证：|T₂(x₀)| + |U₃(x₀)| ≥ n+2 时有长 ≤5 的圈。 -/
public theorem exists_cycle_le_five_of_ball_inter {H : Digraph V} [Nonempty V]
    (hceH : IsCounterexample 4 H)
    {x₀ : V} (havg : Fintype.card V + 2 ≤ (Ball H x₀ 2).card + (Ball H.reverse x₀ 3).card) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ 5 ∧ H.HasCycleOfLength ℓ := by
  have hunion : (Ball H x₀ 2 ∪ Ball H.reverse x₀ 3).card ≤ Fintype.card V := by
    calc (Ball H x₀ 2 ∪ Ball H.reverse x₀ 3).card
        ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := Finset.card_univ
  have hinter : 2 ≤ (Ball H x₀ 2 ∩ Ball H.reverse x₀ 3).card := by
    have hcard := Finset.card_union_add_card_inter (Ball H x₀ 2) (Ball H.reverse x₀ 3)
    omega
  obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := Finset.one_lt_card_iff.mp
    (show 1 < (Ball H x₀ 2 ∩ Ball H.reverse x₀ 3).card by omega)
  have hy : ∃ y ∈ Ball H x₀ 2 ∩ Ball H.reverse x₀ 3, y ≠ x₀ := by
    by_cases h1 : y₁ = x₀
    · exact ⟨y₂, hy₂, fun h => hne (by rw [h1, h])⟩
    · exact ⟨y₁, hy₁, h1⟩
  obtain ⟨y, hy_mem, hy_ne⟩ := hy
  rw [Finset.mem_inter, mem_ball, mem_ball_reverse] at hy_mem
  obtain ⟨⟨hreach1, hd1⟩, ⟨hreach2, hd2⟩⟩ := hy_mem
  have hd1pos : 1 ≤ dist H x₀ y := by
    rcases Nat.eq_zero_or_pos (dist H x₀ y) with h0 | hpos
    · exfalso
      have hxy : x₀ = y := eq_of_dist_eq_zero hreach1 h0
      exact hy_ne hxy.symm
    · exact hpos
  have hd2pos : 1 ≤ dist H y x₀ := by
    rcases Nat.eq_zero_or_pos (dist H y x₀) with h0 | hpos
    · exfalso
      have hxy : y = x₀ := eq_of_dist_eq_zero hreach2 h0
      exact hy_ne hxy
    · exact hpos
  have hwalk : Walk H x₀ x₀ (dist H x₀ y + dist H y x₀) :=
    Walk.trans (exists_walk_dist hreach1) (exists_walk_dist hreach2)
  obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ := closedWalk_contains_cycle hceH.1
    (by omega : 1 ≤ dist H x₀ y + dist H y x₀) (closedWalk_of_walk hwalk)
  exact ⟨ℓ, hℓ2, by omega, hℓcyc⟩

/-- 和式逐点化：逐点 ≥ c 且和 = card·c ⟹ 逐点 = c。 -/
public theorem eq_of_forall_ge_of_sum_eq {V : Type} [Fintype V] [Nonempty V]
    {f : V → ℕ} {c : ℕ} (hge : ∀ x, c ≤ f x)
    (hsum : ∑ x, f x = Fintype.card V * c) :
    ∀ x, f x = c := by
  have hsum' : (∑ _x : V, c) = ∑ x, f x := by
    rw [Finset.sum_const_nat (fun x _ => rfl), Finset.card_univ, hsum]
  have hiff := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun _ => c) (g := f) (fun x _ => hge x)).mp hsum'
  intro x
  exact (hiff x (Finset.mem_univ x)).symm

/-- t=5、n=19 全闭：(2,3) 配对给 |T₂|+|U₃| ≥ 21 = n+2。 -/
public theorem cycle_le_five_of_card_nineteen [Nonempty V]
    (hirr : ∀ v, ¬ G.Adj v v) (hδ : ∀ v, 4 ≤ G.outDegree v)
    (hn : Fintype.card V = 19) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ 5 ∧ G.HasCycleOfLength ℓ := by
  by_contra hno
  push_neg at hno
  have hce : IsCounterexample 4 G := by
    refine ⟨hirr, hδ, ?_⟩
    rintro ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩
    have hℓ5 : ℓ ≤ 5 := by
      by_contra hc
      push_neg at hc
      have h24 : 24 ≤ ℓ * 4 := by omega
      omega
    exact hno ℓ hℓ2 hℓ5 hℓcyc
  obtain ⟨H, hsub, hdegH, hceH⟩ := exists_regular_counterexample G hce
  have hn17 : 17 ≤ Fintype.card V := by omega
  have hT2 : ∀ x : V, 9 ≤ (Ball H x 2).card :=
    fun x => ball_two_card_ge_nine hceH hdegH hn17 x
  have hT3 : ∀ x : V, 12 ≤ (Ball H x 3).card :=
    fun x => ball_three_card_ge_twelve hceH hdegH hn17 x
  obtain ⟨x₀, havg⟩ := step1_avg_gen (G := H) (a := 2) (b := 3) (A := 9) (B := 12)
    hT2 hT3
  have havg' : Fintype.card V + 2 ≤ (Ball H x₀ 2).card + (Ball H.reverse x₀ 3).card := by
    omega
  obtain ⟨ℓ, hℓ2, hℓ5, hℓcyc⟩ := exists_cycle_le_five_of_ball_inter hceH havg'
  have hℓG := hasCycleOfLength_of_adj_mono hsub hℓcyc
  exact hno ℓ hℓ2 hℓ5 hℓG

/-- t=5、n=20 二分法：要么有长 ≤5 的圈，要么刚性情形
（∀x, |S₂(x)|=4 ∧ |S₃(x)|=3）。刚性情形是 CH(4) 最后一处缺口。 -/
public theorem dichotomy_twenty {H : Digraph V} [Nonempty V]
    (hceH : IsCounterexample 4 H) (hdegH : ∀ v, H.outDegree v = 4)
    (hn : Fintype.card V = 20) :
    (∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ 5 ∧ H.HasCycleOfLength ℓ) ∨
      (∀ x : V, (Sphere H x 2).card = 4 ∧ (Sphere H x 3).card = 3) := by
  have hn17 : 17 ≤ Fintype.card V := by omega
  have hT2 : ∀ x : V, 9 ≤ (Ball H x 2).card :=
    fun x => ball_two_card_ge_nine hceH hdegH hn17 x
  have hT3 : ∀ x : V, 12 ≤ (Ball H x 3).card :=
    fun x => ball_three_card_ge_twelve hceH hdegH hn17 x
  have hsumT2ge : Fintype.card V * 9 ≤ ∑ x : V, (Ball H x 2).card := by
    have hle : (∑ _x : V, 9) ≤ ∑ x : V, (Ball H x 2).card := by
      apply Finset.sum_le_sum
      intro x _
      exact hT2 x
    simp only [Finset.sum_const_nat (fun x _ => rfl), Finset.card_univ] at hle
    exact hle
  have hsumT3ge : Fintype.card V * 12 ≤ ∑ x : V, (Ball H x 3).card := by
    have hle : (∑ _x : V, 12) ≤ ∑ x : V, (Ball H x 3).card := by
      apply Finset.sum_le_sum
      intro x _
      exact hT3 x
    simp only [Finset.sum_const_nat (fun x _ => rfl), Finset.card_univ] at hle
    exact hle
  have hsumU3 : (∑ x : V, (Ball H.reverse x 3).card) = ∑ x : V, (Ball H x 3).card :=
    (sum_card_ball_eq_sum_card_ball_reverse (G := H) 3).symm
  have hsum_f_split : ∑ x : V, ((Ball H x 2).card + (Ball H.reverse x 3).card)
      = (∑ x : V, (Ball H x 2).card) + (∑ x : V, (Ball H x 3).card) := by
    rw [Finset.sum_add_distrib, hsumU3]
  by_cases hex : ∃ x : V, 22 ≤ (Ball H x 2).card + (Ball H.reverse x 3).card
  · obtain ⟨x₀, hx₀⟩ := hex
    have havg : Fintype.card V + 2 ≤ (Ball H x₀ 2).card + (Ball H.reverse x₀ 3).card := by
      omega
    left
    exact exists_cycle_le_five_of_ball_inter hceH havg
  · push_neg at hex
    right
    have hsum_f_le : ∑ x : V, ((Ball H x 2).card + (Ball H.reverse x 3).card)
        ≤ Fintype.card V * 21 := by
      have hle : ∑ x : V, ((Ball H x 2).card + (Ball H.reverse x 3).card)
          ≤ ∑ _x : V, 21 := by
        apply Finset.sum_le_sum
        intro x _
        have hx := hex x
        omega
      simp only [Finset.sum_const_nat (fun x _ => rfl), Finset.card_univ] at hle
      exact hle
    have hsum_f_ge : Fintype.card V * 21
        ≤ ∑ x : V, ((Ball H x 2).card + (Ball H.reverse x 3).card) := by
      omega
    have hsum_f : ∑ x : V, ((Ball H x 2).card + (Ball H.reverse x 3).card)
        = Fintype.card V * 21 := by omega
    have hsumT2 : (∑ x : V, (Ball H x 2).card) = Fintype.card V * 9 := by omega
    have hsumT3 : (∑ x : V, (Ball H x 3).card) = Fintype.card V * 12 := by omega
    have hT2eq : ∀ x : V, (Ball H x 2).card = 9 :=
      eq_of_forall_ge_of_sum_eq hT2 hsumT2
    have hT3eq : ∀ x : V, (Ball H x 3).card = 12 :=
      eq_of_forall_ge_of_sum_eq hT3 hsumT3
    intro x
    have hT1 : (Ball H x 1).card = 5 := ball_one_card_eq_five hceH hdegH x
    have hb2 : (Ball H x 2).card = (Ball H x 1).card + (Sphere H x 2).card :=
      card_ball_succ (G := H) x 1
    have hb3 : (Ball H x 3).card = (Ball H x 2).card + (Sphere H x 3).card :=
      card_ball_succ (G := H) x 2
    have h2 := hT2eq x
    have h3 := hT3eq x
    omega

end Digraph
