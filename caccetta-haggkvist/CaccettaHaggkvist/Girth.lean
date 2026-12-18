module

public import CaccettaHaggkvist.Basic
public import CaccettaHaggkvist.Ball
public import CaccettaHaggkvist.Subgraph
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Lattice.Nat

open Classical

/-!
# Shen 路线：girth 与亏量

Jian Shen, "On the girth of digraphs", Discrete Math. 211 (2000), 167–181，
Theorem 8.5（论文 Thm 8.5）所用的定义层。原文核对见 `进展-01.md` 的
“沈路线 M2”一节。

- `Digraph.girth`：最短有向圈长（`sInf`）；无圈时约定为 0。
- `Digraph.deficiency`：亏量 `t(G,r) = Σ_{u: deg⁺(u)<r} (r − deg⁺(u))`，
  截断减法使求和可直接取全顶点。
- `Digraph.IsLinked`：k-linked（Claim 1 用）。
- `shen_corollary86`：已证，见 `Theorem85.lean`（导入环使证明不能留在此文件，
  与 `shen_theorem85` 同例）。
-/

namespace Digraph

variable {V : Type*} (G : Digraph V)

/-- girth：最短有向圈长。无圈时 `sInf ∅ = 0`，故 0 表示无圈。 -/
@[expose] public noncomputable def girth : ℕ :=
  sInf {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ}

/-- 有长 `ℓ ≥ 2` 的圈时，girth 不超过 `ℓ`。 -/
public theorem girth_le_of_hasCycleOfLength {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (h : G.HasCycleOfLength ℓ) : G.girth ≤ ℓ := by
  unfold girth
  exact Nat.sInf_le ⟨hℓ, h⟩

/-- 有长 `ℓ ≥ 2` 的圈时，girth 至少为 2。 -/
public theorem two_le_girth_of_hasCycleOfLength {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (h : G.HasCycleOfLength ℓ) : 2 ≤ G.girth := by
  have hne : {m | 2 ≤ m ∧ G.HasCycleOfLength m}.Nonempty := ⟨ℓ, hℓ, h⟩
  have hmem := Nat.sInf_mem hne
  unfold girth
  exact hmem.1

/-- k-linked：每个亏点都能沿有向路到达一个满出度点。 -/
@[expose] public def IsLinked (k : ℕ) : Prop :=
  ∀ u, G.outDegree u < k → ∃ v, k ≤ G.outDegree v ∧ G.Reachable u v

variable [Fintype V]

/-- 亏量 `t(G,r) = Σ_{u: deg⁺(u)<r} (r − deg⁺(u))`；截断减法使求和取全顶点。 -/
@[expose] public noncomputable def deficiency (r : ℕ) : ℕ :=
  ∑ v, (r - G.outDegree v)

/-- 亏量为 0 当且仅当每点出度都不小于 `r`。 -/
public theorem deficiency_eq_zero_iff (r : ℕ) :
    G.deficiency r = 0 ↔ ∀ v, r ≤ G.outDegree v := by
  unfold deficiency
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Nat.zero_le _)]
  constructor
  · intro h v
    have h' := h v (Finset.mem_univ v)
    omega
  · intro h v _
    have h' := h v
    omega

/-- 亏量差分恒等式（M2 第二十五棒，角落 M(3) 路用）：`t(G,k) = t(G,k−1) + #{v : deg⁺(v) ≤ k−1}`。
逐点：`(k−d) = (k−1−d) + [d ≤ k−1]`（截断减法，`k ≥ 1`）。 -/
public theorem deficiency_succ_eq (k : ℕ) (hk : 1 ≤ k) :
    G.deficiency k = G.deficiency (k - 1) +
      (Finset.univ.filter (fun v => G.outDegree v ≤ k - 1)).card := by
  unfold deficiency
  have hpoint : ∀ v : V, (k - G.outDegree v)
      = (k - 1 - G.outDegree v) + (if G.outDegree v ≤ k - 1 then 1 else 0) := by
    intro v
    by_cases h : G.outDegree v ≤ k - 1
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega
  rw [Finset.sum_congr rfl (fun v _ => hpoint v), Finset.sum_add_distrib,
    Finset.sum_boole, Nat.cast_id]

/-- 亏量上界（M2 第二十五棒，角落 M(3) 路用）：`t(G,k) ≤ k * #{v : deg⁺(v) ≤ k−1}`。
逐点：`(k−d) ≤ k * [d ≤ k−1]`（`d ≤ k−1` 时 `≤ k`，否则左端为 0）。 -/
public theorem deficiency_le_mul_card_le (k : ℕ) (hk : 1 ≤ k) :
    G.deficiency k ≤ k * (Finset.univ.filter (fun v => G.outDegree v ≤ k - 1)).card := by
  unfold deficiency
  have hsum : (∑ v ∈ Finset.univ.filter (fun v => G.outDegree v ≤ k - 1),
        (k - G.outDegree v))
      = ∑ v, (k - G.outDegree v) := by
    apply Finset.sum_subset
    · intro v _
      exact Finset.mem_univ v
    · intro v _ hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hv
      omega
  rw [← hsum]
  calc ∑ v ∈ Finset.univ.filter (fun v => G.outDegree v ≤ k - 1), (k - G.outDegree v)
      ≤ ∑ _v ∈ Finset.univ.filter (fun v => G.outDegree v ≤ k - 1), k :=
        Finset.sum_le_sum (fun v _ => by omega)
    _ = k * (Finset.univ.filter (fun v => G.outDegree v ≤ k - 1)).card := by
        rw [Finset.sum_const]
        simp [Nat.mul_comm]

/-- 有限 `δ⁺ ≥ 1` 的无环图必有圈（M2 第十一棒步 1）：
沿出边迭代 `n+1` 步，鸽巢得重复点，切出闭游走，再由
`closedWalk_contains_cycle` 得长 `ℓ ∈ [2, n]` 的圈。 -/
public theorem exists_hasCycleOfLength_of_forall_one_le_outDegree
    [Nonempty V] (hirr : ∀ v, ¬ G.Adj v v)
    (hδ : ∀ v, 1 ≤ G.outDegree v) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ Fintype.card V ∧ G.HasCycleOfLength ℓ := by
  have hsucc : ∀ v, ∃ w, G.Adj v w := by
    intro v
    have h := hδ v
    rw [outDegree_eq_card_filter] at h
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter (fun w => G.Adj v w)).card)
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose next hnext using hsucc
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set n := Fintype.card V with hn_def
  have hwalk : ∀ m : ℕ, ∀ i : ℕ,
      Walk G (next^[i] v₀) (next^[i + m] v₀) m := by
    intro m
    induction m with
    | zero =>
      intro i
      simpa using Walk.refl (next^[i] v₀)
    | succ m ih =>
      intro i
      have h1 : G.Adj (next^[i] v₀) (next^[i + 1] v₀) := by
        rw [show i + 1 = i.succ from rfl, Function.iterate_succ_apply']
        exact hnext _
      have e : i + (m + 1) = (i + 1) + m := by omega
      rw [e]
      exact Walk.step h1 (ih (i + 1))
  obtain ⟨i, -, j, -, hij, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.univ (α := Fin (n + 1))) (t := Finset.univ (α := V))
      (f := fun i : Fin (n + 1) => next^[i.val] v₀)
      (by simp [hn_def]) (fun a _ => Finset.mem_univ _)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · obtain ⟨m, hm⟩ : ∃ m, j.val = i.val + m ∧ 1 ≤ m :=
      ⟨j.val - i.val, by omega, by omega⟩
    have hw : Walk G (next^[i.val] v₀) (next^[i.val] v₀) m := by
      have h1 := hwalk m i.val
      rw [← hm.1] at h1
      rwa [← hfeq] at h1
    obtain ⟨ℓ, hℓ2, hℓle, hcycle⟩ :=
      closedWalk_contains_cycle hirr hm.2 (closedWalk_of_walk hw)
    exact ⟨ℓ, hℓ2, by omega, hcycle⟩
  · obtain ⟨m, hm⟩ : ∃ m, i.val = j.val + m ∧ 1 ≤ m :=
      ⟨i.val - j.val, by omega, by omega⟩
    have hw : Walk G (next^[j.val] v₀) (next^[j.val] v₀) m := by
      have h1 := hwalk m j.val
      rw [← hm.1] at h1
      rwa [hfeq] at h1
    obtain ⟨ℓ, hℓ2, hℓle, hcycle⟩ :=
      closedWalk_contains_cycle hirr hm.2 (closedWalk_of_walk hw)
    exact ⟨ℓ, hℓ2, by omega, hcycle⟩

omit [Fintype V] in
/-- 诱导子图中的圈提升为原图中的圈（M2 第十一棒步 1）。 -/
public theorem hasCycleOfLength_of_induced {S : Finset V} {ℓ : ℕ}
    (h : (G.inducedSubgraph S).HasCycleOfLength ℓ) : G.HasCycleOfLength ℓ := by
  obtain ⟨f, hinj, hadj⟩ := h
  refine ⟨fun i => (f i : V), ?_, ?_⟩
  · exact Function.Injective.comp Subtype.val_injective hinj
  · intro i
    exact inducedSubgraph_adj.mp (hadj i)

omit [Fintype V] in
/-- girth 单调（M2 第十一棒步 1）：诱导子图有圈时，原图 girth 不超过子图 girth。 -/
public theorem girth_le_girth_induced {S : Finset V}
    (hcyc : ∃ ℓ, 2 ≤ ℓ ∧ (G.inducedSubgraph S).HasCycleOfLength ℓ) :
    G.girth ≤ (G.inducedSubgraph S).girth := by
  obtain ⟨ℓ, hℓ2, hc⟩ := hcyc
  have hne : {m | 2 ≤ m ∧ (G.inducedSubgraph S).HasCycleOfLength m}.Nonempty :=
    ⟨ℓ, hℓ2, hc⟩
  have hmem := Nat.sInf_mem hne
  exact G.girth_le_of_hasCycleOfLength hmem.1
    (hasCycleOfLength_of_induced (G := G) hmem.2)

/-- k=1 基例界（M2 第十一棒步 1）：`δ⁺ ≥ 1` 的无环图，`girth ≤ n`
（即 Theorem 8.5 在 `k=1` 时的第一分支 `n ≥ 1·(g−1)+1`）。 -/
public theorem girth_le_card_of_forall_one_le_outDegree
    [Nonempty V] (hirr : ∀ v, ¬ G.Adj v v)
    (hδ : ∀ v, 1 ≤ G.outDegree v) :
    G.girth ≤ Fintype.card V := by
  obtain ⟨ℓ, hℓ2, hℓn, hcycle⟩ :=
    exists_hasCycleOfLength_of_forall_one_le_outDegree (G := G) hirr hδ
  exact le_trans (G.girth_le_of_hasCycleOfLength hℓ2 hcycle) hℓn

end Digraph
