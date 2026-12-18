module

public import CaccettaHaggkvist.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card

open Classical

/-!
# 诱导子图与子图出度下界

基础设施之三，供 Theorem 1 步骤 (2) 使用。

- `Digraph.inducedSubgraph`：点集 `S` 上的诱导子图（边继承自原图）。
- 出度在诱导子图中的下界：若 `v` 的出邻都落在 `S ∪ T` 内，则它在 `S` 的
  诱导子图中的出度至少是原图出度减去 `|T|`（`outDegree_induced_ge_sub`、
  `minOutDegree_induced_ge`）。论文步骤 (2) 用 `S = T_{i-1}`、`T = S_i`、
  `|T| = r` 的情形：`T_{i-1}` 中每点的出邻都在 `T_i = T_{i-1} ∪ S_i` 内，
  故诱导子图 `F` 上每点出度 `≥ k₁ - r`，再由 `k₁` 的最小性对 `F` 用 C–H。

出度用 `Set.ncard` 定义（见 Basic.lean）；计数全部转成 `Finset.card`
做（`outDegree_eq_card_filter`、`outDegree_induced_eq`）。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- 诱导子图：顶点集 `S` 上的有向图，边继承自 `G`。 -/
@[expose] public def inducedSubgraph (G : Digraph V) (S : Finset V) : Digraph S :=
  ⟨fun a b => G.Adj a.1 b.1⟩

/-- 诱导子图的邻接就是原图的邻接。 -/
public theorem inducedSubgraph_adj {S : Finset V} {a b : S} :
    (G.inducedSubgraph S).Adj a b ↔ G.Adj a.1 b.1 :=
  Iff.rfl

/-- 诱导子图继承无自环（供对子图用 C–H 时的无环条件）。 -/
public theorem inducedSubgraph_irrefl {S : Finset V} (h : ∀ v, ¬ G.Adj v v) (a : S) :
    ¬ (G.inducedSubgraph S).Adj a a :=
  h a.1

variable [Fintype V]

/-- 出度等于出邻集的 `Finset` 基数。 -/
public theorem outDegree_eq_card_filter (v : V) :
    G.outDegree v = (Finset.univ.filter (fun w => G.Adj v w)).card := by
  show {w | G.Adj v w}.ncard = _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- 诱导子图中的出度：等于原图中落在 `S` 内的出邻数。 -/
public theorem outDegree_induced_eq (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.inducedSubgraph S).outDegree ⟨v, hv⟩
      = (Finset.univ.filter (fun w => w ∈ S ∧ G.Adj v w)).card := by
  show {w : S | (G.inducedSubgraph S).Adj ⟨v, hv⟩ w}.ncard = _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have himg : (Finset.univ.filter (fun w : S => (G.inducedSubgraph S).Adj ⟨v, hv⟩ w)).image
      (fun w : S => (w : V))
      = Finset.univ.filter (fun w => w ∈ S ∧ G.Adj v w) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w, hw⟩, hAdj, rfl⟩
      exact ⟨hw, inducedSubgraph_adj.mp hAdj⟩
    · rintro ⟨hw, hAdj⟩
      exact ⟨⟨w, hw⟩, inducedSubgraph_adj.mpr hAdj, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  rfl

/-- 出度分解：诱导子图中的出度加上落在 `S` 外的出邻数，至少是原图出度。 -/
public theorem outDegree_induced_add_card_outside_ge (S : Finset V) {v : V} (hv : v ∈ S) :
    (G.inducedSubgraph S).outDegree ⟨v, hv⟩
      + (Finset.univ.filter (fun w => w ∉ S ∧ G.Adj v w)).card ≥ G.outDegree v := by
  rw [outDegree_induced_eq S hv, outDegree_eq_card_filter]
  have hdisj : Disjoint (Finset.univ.filter (fun w => w ∈ S ∧ G.Adj v w))
      (Finset.univ.filter (fun w => w ∉ S ∧ G.Adj v w)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [Finset.mem_filter] at hw1 hw2
    exact hw2.2.1 hw1.2.1
  have hunion : Finset.univ.filter (fun w => w ∈ S ∧ G.Adj v w)
      ∪ Finset.univ.filter (fun w => w ∉ S ∧ G.Adj v w)
      = Finset.univ.filter (fun w => G.Adj v w) := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      by_cases hw : w ∈ S
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  omega

/-- 子图出度下界（Theorem 1 步骤 (2) 用的形式）：若 `v` 在 `G` 中的出邻
都落在 `S ∪ T` 内，则它在 `S` 的诱导子图中的出度至少是 `G` 中出度减去 `|T|`。 -/
public theorem outDegree_induced_ge_sub (S T : Finset V) {v : V} (hv : v ∈ S)
    (h : ∀ w, G.Adj v w → w ∈ S ∨ w ∈ T) :
    G.outDegree v - T.card ≤ (G.inducedSubgraph S).outDegree ⟨v, hv⟩ := by
  have hle : (Finset.univ.filter (fun w => w ∉ S ∧ G.Adj v w)).card ≤ T.card := by
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨_, hwS, hwAdj⟩ := hw
    exact (h w hwAdj).resolve_left hwS
  have hmain := outDegree_induced_add_card_outside_ge (G := G) S hv
  omega

/-- `outDegree_induced_ge_sub` 的 `r` 版：`|T| ≤ r` 时下界可放宽为减 `r`。 -/
public theorem outDegree_induced_ge_of_card_le (S T : Finset V) {v : V} (hv : v ∈ S)
    (h : ∀ w, G.Adj v w → w ∈ S ∨ w ∈ T) {r : ℕ} (hr : T.card ≤ r) :
    G.outDegree v - r ≤ (G.inducedSubgraph S).outDegree ⟨v, hv⟩ := by
  have hle := outDegree_induced_ge_sub S T hv h
  omega

/-- 诱导子图的最小出度：若 `G` 每点出度 `≥ k` 且每点的出邻都落在 `S ∪ T` 内，
则诱导子图上每点出度 `≥ k - |T|`。 -/
public theorem minOutDegree_induced_ge (S T : Finset V) {k : ℕ}
    (hk : ∀ v, k ≤ G.outDegree v)
    (h : ∀ v, v ∈ S → ∀ w, G.Adj v w → w ∈ S ∨ w ∈ T) :
    ∀ a : S, k - T.card ≤ (G.inducedSubgraph S).outDegree a := by
  intro ⟨v, hv⟩
  have hle := outDegree_induced_ge_sub S T hv (h v hv)
  have hkv := hk v
  omega

end Digraph
