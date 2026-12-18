module

public import CaccettaHaggkvist.Ball
public import CaccettaHaggkvist.Claim2
public import CaccettaHaggkvist.Girth
public import CaccettaHaggkvist.Subgraph
public import CaccettaHaggkvist.Walk
public import Mathlib.Tactic

open Classical

/-!
# Shen 路线：Claim 1（k-linked）

Shen 2000, Theorem 8.5 证明中的 Claim 1（论文 §8.1 L5076–L5096）：
M(k) 的反例 `G` 是 k-linked。原文论证与核出的缺口见 `进展-01.md`
M2 第十六棒一节。

本文件（M2 第十六棒 3 条小引理 + 第十七棒恒等式 + 第十八棒组装）：
- `exists_adj_of_isLinked`（小引理 1）：k-linked + 有亏点 ⟹ 存在边界弧
  `u → v` 使 `deg⁺(u) < k ≤ deg⁺(v)`（下游 t ≥ 2 迭代直接用；Walk 归纳）。
- `not_isLinked_sink`（小引理 2）：¬k-linked ⟹ 汇 `Finset C`（非空、全亏、
  出弧封闭、可达点全亏；论文“取汇 C”）。
- `exists_small_minDegree_of_not_isLinked`（小引理 3）：¬k-linked + 论文假设
  + M(lam) ⟹ 汇的最小出度 lam 满足 `2lam < k`（即原文论证在正确不等式下能
  推到的精确边界；Claim 1 本体在 lam < k/2 时仍待修补）。
- `deficiency_succ_of_forall_lt`（第十七棒）：全亏图上恒等式
  `t(G,k) = t(G,k−1) + n`（lam < k/2 缺口修补核心）。
- `isLinked_of_counterexample`（第十八棒组装）：M(k) 的反例是 k-linked，
  双界论证，全部 `1 ≤ lam ≤ k−1` 闭合。
- 第十九棒：分裂保 k-linked（`walk_splitVertex_inl` /
  `reachable_splitVertex_inl` / `isLinked_splitVertex`），供 t ≥ 2 迭代用。

本棒不做的事：`hn/hu0/hmin` 消去；Corollary 8.6 /
Theorem 8.1 组装；k=5 角落。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- 游走归纳辅助：终点满出度时，要么游走中已有亏点→满点的弧，要么起点本身满出度。 -/
public theorem exists_adj_or_full_of_walk {k : ℕ} {x y : V} {n : ℕ}
    (w : Walk G x y n) (hy : k ≤ G.outDegree y) :
    (∃ a b, G.Adj a b ∧ G.outDegree a < k ∧ k ≤ G.outDegree b) ∨ k ≤ G.outDegree x := by
  revert hy
  induction w with
  | refl v =>
    intro hy
    exact Or.inr hy
  | step h hw ih =>
    rename_i u v w n
    intro hy
    rcases ih hy with h | hv
    · exact Or.inl h
    · by_cases hu : k ≤ G.outDegree u
      · exact Or.inr hu
      · exact Or.inl ⟨u, v, h, by omega, hv⟩

/-- k-linked 的下游形式（小引理 1）：有亏点时必有从亏点到满点的弧。 -/
public theorem exists_adj_of_isLinked {k : ℕ} (hlink : G.IsLinked k) {u : V}
    (hu : G.outDegree u < k) :
    ∃ a b, G.Adj a b ∧ G.outDegree a < k ∧ k ≤ G.outDegree b := by
  have hlink' : ∀ u, G.outDegree u < k → ∃ v, k ≤ G.outDegree v ∧ G.Reachable u v :=
    hlink
  obtain ⟨v, hv, hreach⟩ := hlink' u hu
  obtain ⟨n, w⟩ := exists_walk_of_reachable hreach
  rcases exists_adj_or_full_of_walk w hv with h | h
  · exact h
  · omega

/-- 非 k-linked 时的汇构造（小引理 2）：取从某亏点可达的点集。 -/
public theorem not_isLinked_sink {k : ℕ} [Fintype V] (hnot : ¬ G.IsLinked k) :
    ∃ C : Finset V, C.Nonempty ∧ (∀ u ∈ C, G.outDegree u < k) ∧
      (∀ u ∈ C, ∀ w, G.Adj u w → w ∈ C) ∧
      (∀ u ∈ C, ∀ v, G.Reachable u v → G.outDegree v < k) := by
  have hlink' : G.IsLinked k ↔
      ∀ u, G.outDegree u < k → ∃ v, k ≤ G.outDegree v ∧ G.Reachable u v :=
    Iff.rfl
  rw [hlink'] at hnot
  push_neg at hnot
  obtain ⟨u, hu, hno⟩ := hnot
  refine ⟨Finset.univ.filter (fun v => G.Reachable u v),
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, reachable_refl u⟩⟩, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hcon
    exact hno x (by omega) hx.2
  · intro x hx w hw
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ w, reachable_trans hx.2 (reachable_of_walk (Walk.of_adj hw))⟩
  · intro x hx v hv
    rw [Finset.mem_filter] at hx
    by_contra hcon
    exact hno v (by omega) (reachable_trans hx.2 hv)

/-- 缺口边界（小引理 3）：¬k-linked 时，汇的最小出度 lam 必小于 k/2。
即原文论证在正确不等式下能推到的精确边界：n(C) ≥ lam(g−1)+1（M(lam)）
与 χ(G) ≥ 2·n(C)（汇上每点亏 ≥ 1）只给 2lam(g−1)+2 ≤ χ(G) < k(g−1)+2。
Claim 1 本体（IsLinked）在 lam < k/2 时仍待修补，见进展-01.md。 -/
public theorem exists_small_minDegree_of_not_isLinked {k : ℕ} [Fintype V] [Nonempty V]
    (G : Digraph V) (hk : 2 ≤ k)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hδ : ∀ v, 1 ≤ G.outDegree v)
    (hg : 2 * k - 1 ≤ G.girth)
    (hM : ∀ (S : Finset V) (lam : ℕ),
      1 ≤ lam → lam < k →
      (∀ a : ↥S, 1 ≤ (G.inducedSubgraph S).outDegree a) →
      2 * lam - 1 ≤ (G.inducedSubgraph S).girth →
      (G.inducedSubgraph S).deficiency lam = 0 →
      lam * ((G.inducedSubgraph S).girth - 1) + 1 ≤ S.card)
    (hcontra : Fintype.card V + G.deficiency k < k * (G.girth - 1) + 2)
    (hnot : ¬ G.IsLinked k) :
    ∃ C : Finset V, ∃ lam : ℕ, C.Nonempty ∧ 1 ≤ lam ∧ 2 * lam < k ∧
      (∀ u ∈ C, G.outDegree u < k) ∧ (∀ u ∈ C, lam ≤ G.outDegree u) ∧
      (∃ w ∈ C, G.outDegree w = lam) := by
  obtain ⟨C, hCne, hCdef, hCclosed, -⟩ := not_isLinked_sink (G := G) hnot
  obtain ⟨w, hwC, hwmin⟩ :=
    Finset.exists_min_image C (fun v => G.outDegree v) hCne
  set lam := G.outDegree w with hlamdef
  have hlam1 : 1 ≤ lam := by
    have h := hδ w
    omega
  have hlamk : lam < k := by
    have h1 := hCdef w hwC
    omega
  have hlamle : ∀ u ∈ C, lam ≤ G.outDegree u := hwmin
  -- 汇封闭 ⟹ 诱导子图上的出度等于原图出度
  have hdeg_ind : ∀ a : ↥C, (G.inducedSubgraph C).outDegree a = G.outDegree a.1 := by
    rintro ⟨x, hx⟩
    have hfilter : Finset.univ.filter (fun w => w ∈ C ∧ G.Adj x w)
        = Finset.univ.filter (fun w => G.Adj x w) := by
      apply Finset.filter_congr
      intro y _
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        exact ⟨hCclosed x hx y h, h⟩
    rw [outDegree_induced_eq C hx, outDegree_eq_card_filter, hfilter]
  haveI : Nonempty ↥C := ⟨⟨w, hwC⟩⟩
  have hδ_ind : ∀ a : ↥C, 1 ≤ (G.inducedSubgraph C).outDegree a := by
    intro a
    rw [hdeg_ind a]
    exact hδ a.1
  have hirr_ind : ∀ a : ↥C, ¬ (G.inducedSubgraph C).Adj a a := by
    intro a
    exact inducedSubgraph_irrefl hirr a
  obtain ⟨ℓ, hℓ2, -, hcycle⟩ :=
    exists_hasCycleOfLength_of_forall_one_le_outDegree
      (G := G.inducedSubgraph C) hirr_ind hδ_ind
  have hgirth : G.girth ≤ (G.inducedSubgraph C).girth :=
    girth_le_girth_induced (G := G) ⟨ℓ, hℓ2, hcycle⟩
  have hdef0 : (G.inducedSubgraph C).deficiency lam = 0 := by
    rw [deficiency_eq_zero_iff]
    intro a
    rw [hdeg_ind a]
    exact hlamle a.1 a.2
  have h2lam : 2 * lam - 1 ≤ (G.inducedSubgraph C).girth := by omega
  have hM' := hM C lam hlam1 hlamk hδ_ind h2lam hdef0
  have hCard : lam * (G.girth - 1) + 1 ≤ C.card := by
    have hmono : lam * (G.girth - 1) ≤ lam * ((G.inducedSubgraph C).girth - 1) :=
      Nat.mul_le_mul (le_refl lam) (Nat.sub_le_sub_right hgirth 1)
    omega
  have hnC : C.card ≤ Fintype.card V := Finset.card_le_univ C
  have htC : C.card ≤ G.deficiency k := by
    unfold Digraph.deficiency
    have h1 : ∑ v ∈ C, (k - G.outDegree v) ≤ ∑ v, (k - G.outDegree v) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
        (fun v _ _ => Nat.zero_le _)
    have h2 : C.card ≤ ∑ v ∈ C, (k - G.outDegree v) := by
      have h3 : ∑ _v ∈ C, (1 : ℕ) = C.card := by simp
      rw [← h3]
      apply Finset.sum_le_sum
      intro v hv
      have h4 := hCdef v hv
      omega
    omega
  have h2lam : 2 * lam < k := by
    by_contra hcon
    have hcon' : k ≤ 2 * lam := not_lt.mp hcon
    have hle : k * (G.girth - 1) ≤ 2 * lam * (G.girth - 1) :=
      Nat.mul_le_mul hcon' (le_refl _)
    have heq : 2 * lam * (G.girth - 1) = 2 * (lam * (G.girth - 1)) := by ring
    omega
  exact ⟨C, lam, hCne, hlam1, h2lam, hCdef, hlamle, ⟨w, hwC, hlamdef.symm⟩⟩

/-- 亏量恒等式（第十七棒修补核心）：全亏图上 `t(G,k) = t(G,k−1) + n`。
逐点 `(k − d) = (k−1−d) + 1`（`d < k` 时截断减法即真减法）。 -/
public theorem deficiency_succ_of_forall_lt {k : ℕ} [Fintype V]
    (h : ∀ v, G.outDegree v < k) :
    G.deficiency k = G.deficiency (k - 1) + Fintype.card V := by
  unfold deficiency
  have hterm : ∀ v ∈ (Finset.univ : Finset V),
      k - G.outDegree v = (k - 1 - G.outDegree v) + 1 := by
    intro v _
    have hv := h v
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]

/-- Claim 1 本体（第十八棒组装）：M(k) 的反例是 k-linked。
双界论证（第十七棒）：恒等式 `t(H,k) = t(H,k−1) + n(C)` +
`M(k−1)` 给 `t(H,k−1)` 下界 + `M(lam)` 给 `n(C)` 下界，
全部 `1 ≤ lam ≤ k−1` 闭合。 -/
public theorem isLinked_of_counterexample {k : ℕ} [Fintype V] [Nonempty V]
    (G : Digraph V) (hk : 2 ≤ k)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hδ : ∀ v, 1 ≤ G.outDegree v)
    (hg : 2 * k - 1 ≤ G.girth)
    (hM : ∀ (S : Finset V) [Nonempty ↥S] (r : ℕ),
      1 ≤ r → r < k →
      (∀ a : ↥S, 1 ≤ (G.inducedSubgraph S).outDegree a) →
      2 * r - 1 ≤ (G.inducedSubgraph S).girth →
      r * ((G.inducedSubgraph S).girth - 1) + 1 ≤ S.card + (G.inducedSubgraph S).deficiency r)
    (hcontra : Fintype.card V + G.deficiency k < k * (G.girth - 1) + 2) :
    G.IsLinked k := by
  by_contra hnot
  -- 步 1：汇 C + lam + 出度一致 + girth 单调（小引理 3 的取法）
  obtain ⟨C, hCne, hCdef, hCclosed, -⟩ := not_isLinked_sink (G := G) hnot
  obtain ⟨w, hwC, hwmin⟩ :=
    Finset.exists_min_image C (fun v => G.outDegree v) hCne
  set lam := G.outDegree w with hlamdef
  have hlam1 : 1 ≤ lam := by
    have h := hδ w
    omega
  have hlamk : lam < k := by
    have h1 := hCdef w hwC
    omega
  have hlamle : ∀ u ∈ C, lam ≤ G.outDegree u := hwmin
  have hdeg_ind : ∀ a : ↥C, (G.inducedSubgraph C).outDegree a = G.outDegree a.1 := by
    rintro ⟨x, hx⟩
    have hfilter : Finset.univ.filter (fun w => w ∈ C ∧ G.Adj x w)
        = Finset.univ.filter (fun w => G.Adj x w) := by
      apply Finset.filter_congr
      intro y _
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        exact ⟨hCclosed x hx y h, h⟩
    rw [outDegree_induced_eq C hx, outDegree_eq_card_filter, hfilter]
  haveI : Nonempty ↥C := ⟨⟨w, hwC⟩⟩
  have hδ_ind : ∀ a : ↥C, 1 ≤ (G.inducedSubgraph C).outDegree a := by
    intro a
    rw [hdeg_ind a]
    exact hδ a.1
  have hirr_ind : ∀ a : ↥C, ¬ (G.inducedSubgraph C).Adj a a := by
    intro a
    exact inducedSubgraph_irrefl hirr a
  obtain ⟨ℓ, hℓ2, -, hcycle⟩ :=
    exists_hasCycleOfLength_of_forall_one_le_outDegree
      (G := G.inducedSubgraph C) hirr_ind hδ_ind
  have hgirth : G.girth ≤ (G.inducedSubgraph C).girth :=
    girth_le_girth_induced (G := G) ⟨ℓ, hℓ2, hcycle⟩
  have hdef0 : (G.inducedSubgraph C).deficiency lam = 0 := by
    rw [deficiency_eq_zero_iff]
    intro a
    rw [hdeg_ind a]
    exact hlamle a.1 a.2
  -- 步 2：双界
  have htHG : (G.inducedSubgraph C).deficiency k ≤ G.deficiency k := by
    have hsum : (G.inducedSubgraph C).deficiency k
        = ∑ v ∈ C, (k - G.outDegree v) := by
      unfold Digraph.deficiency
      calc ∑ a : ↥C, (k - (G.inducedSubgraph C).outDegree a)
          = ∑ a : ↥C, (k - G.outDegree (a : V)) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [hdeg_ind a]
        _ = ∑ v ∈ C, (k - G.outDegree v) :=
            Finset.sum_coe_sort C (fun v => k - G.outDegree v)
    rw [hsum]
    unfold Digraph.deficiency
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ C)
      (fun v _ _ => Nat.zero_le _)
  have hnC : C.card ≤ Fintype.card V := Finset.card_le_univ C
  have hChi : C.card + (G.inducedSubgraph C).deficiency k
      ≤ Fintype.card V + G.deficiency k :=
    Nat.add_le_add hnC htHG
  have hId : (G.inducedSubgraph C).deficiency k
      = (G.inducedSubgraph C).deficiency (k - 1) + C.card := by
    have h := deficiency_succ_of_forall_lt (G := G.inducedSubgraph C)
      (fun a => by rw [hdeg_ind a]; exact hCdef a.1 a.2)
    rwa [Fintype.card_coe] at h
  have hMkm1 := hM C (k - 1) (by omega) (by omega) hδ_ind (by omega)
  have hKm1 : (k - 1) * (G.girth - 1) + 1
      ≤ C.card + (G.inducedSubgraph C).deficiency (k - 1) := by
    have hmono : (k - 1) * (G.girth - 1)
        ≤ (k - 1) * ((G.inducedSubgraph C).girth - 1) :=
      Nat.mul_le_mul (le_refl _) (Nat.sub_le_sub_right hgirth 1)
    omega
  have hMlam := hM C lam hlam1 hlamk hδ_ind (by omega)
  have hLam : lam * (G.girth - 1) + 1 ≤ C.card := by
    have hmono : lam * (G.girth - 1)
        ≤ lam * ((G.inducedSubgraph C).girth - 1) :=
      Nat.mul_le_mul (le_refl _) (Nat.sub_le_sub_right hgirth 1)
    rw [hdef0] at hMlam
    omega
  -- 步 3：代数收尾 + omega 与 hcontra 矛盾
  have hAB : k * (G.girth - 1)
      ≤ lam * (G.girth - 1) + (k - 1) * (G.girth - 1) := by
    have h1 : lam * (G.girth - 1) + (k - 1) * (G.girth - 1)
        = (lam + (k - 1)) * (G.girth - 1) := by rw [Nat.add_mul]
    have h2 : lam + (k - 1) = k + (lam - 1) := by omega
    rw [h1, h2, Nat.add_mul]
    omega
  omega

/-- 游走提升（第十九棒步 1）：G 中的游走经 `inl` 提升为分裂图中的游走
（每条边走 `splitVertex_adj_inl_inl`）。 -/
public theorem walk_splitVertex_inl {u v : V} {x y : V} {n : ℕ} (w : Walk G x y n) :
    Walk (G.splitVertex u v) (Sum.inl x) (Sum.inl y) n := by
  induction w with
  | refl v => exact Walk.refl _
  | step h hw ih =>
    rename_i a b c m
    have h1 : Walk (G.splitVertex u v) (Sum.inl a) (Sum.inl b) 1 :=
      Walk.of_adj (splitVertex_adj_inl_inl.mpr h)
    have h2 := Walk.trans h1 ih
    rw [Nat.add_comm 1 m] at h2
    exact h2

/-- 可达性提升：G 中的可达经 `inl` 提升为分裂图中的可达。 -/
public theorem reachable_splitVertex_inl {u v : V} {x y : V} (h : G.Reachable x y) :
    (G.splitVertex u v).Reachable (Sum.inl x) (Sum.inl y) := by
  obtain ⟨n, w⟩ := exists_walk_of_reachable h
  exact reachable_of_walk (walk_splitVertex_inl w)

/-- 分裂保 k-linked（第十九棒步 1）：分裂后亏点仍为原亏点的像（`v'` 满出度，
`u` 处出度只增不减），原满出度点经 `inl` 仍满出度，可达性由游走提升供。 -/
public theorem isLinked_splitVertex {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    {u v : V} (hlink : G.IsLinked k) (hu : G.outDegree u < k) (hv : k ≤ G.outDegree v) :
    (G.splitVertex u v).IsLinked k := by
  obtain ⟨-, hdeg_inl, hdeg_inr, -, -⟩ := splitVertex_props G k hu hv
  have hlink' : ∀ a, G.outDegree a < k →
      ∃ w, k ≤ G.outDegree w ∧ G.Reachable a w := hlink
  show ∀ x, (G.splitVertex u v).outDegree x < k →
    ∃ y, k ≤ (G.splitVertex u v).outDegree y ∧ (G.splitVertex u v).Reachable x y
  intro x hx
  cases x with
  | inl a =>
    have ha : G.outDegree a < k := by
      rw [hdeg_inl a] at hx
      by_cases hau : a = u
      · subst hau
        simp only [ite_true] at hx
        omega
      · simp only [hau, ite_false] at hx
        omega
    obtain ⟨w, hw, hreach⟩ := hlink' a ha
    refine ⟨Sum.inl w, ?_, reachable_splitVertex_inl hreach⟩
    rw [hdeg_inl w]
    by_cases hwv : w = u
    · subst hwv
      simp only [ite_true]
      omega
    · simp only [hwv, ite_false]
      omega
  | inr x =>
    have hx' : (G.splitVertex u v).outDegree (Sum.inr ()) < k := hx
    rw [hdeg_inr] at hx'
    omega

end Digraph
