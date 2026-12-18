module

public import CaccettaHaggkvist.Walk
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat

open Classical

/-!
# 可达、最短路与 BFS 层

基础设施之二，供 Theorem 1 使用。

- `Digraph.Reachable`：存在一条游走。
- `Digraph.dist`：最短游走长（`sInf`）；不可达时为 0（`sInf ∅ = 0`），
  故层定义里总与 `Reachable` 配对使用，不可达的点不会进任何层。
- `Digraph.Ball` / `Digraph.Sphere`：论文的 `T_i` / `S_i`（`Finset` 版，
  需 `[Fintype V]`），以及层计数与后继估计。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- 可达：存在一条从 `x` 到 `y` 的游走。 -/
@[expose] public def Reachable (G : Digraph V) (x y : V) : Prop :=
  ∃ n, Nonempty (Walk G x y n)

/-- 最短路长：可达时为最短游走长；不可达时为 0。 -/
@[expose] public noncomputable def dist (G : Digraph V) (x y : V) : ℕ :=
  sInf {n | Nonempty (Walk G x y n)}

/-- 一条游走给出可达性。 -/
public theorem reachable_of_walk {x y : V} {n : ℕ} (w : Walk G x y n) :
    Reachable G x y :=
  ⟨n, ⟨w⟩⟩

/-- 可达是自反的。 -/
public theorem reachable_refl (x : V) : Reachable G x x :=
  reachable_of_walk (Walk.refl x)

/-- 可达是传递的。 -/
public theorem reachable_trans {x y z : V} (hxy : Reachable G x y)
    (hyz : Reachable G y z) : Reachable G x z := by
  obtain ⟨m, ⟨w₁⟩⟩ := hxy
  obtain ⟨n, ⟨w₂⟩⟩ := hyz
  exact reachable_of_walk (Walk.trans w₁ w₂)

/-- 可达即存在游走。 -/
public theorem exists_walk_of_reachable {x y : V} (h : Reachable G x y) :
    ∃ n, Walk G x y n := by
  obtain ⟨n, ⟨w⟩⟩ := h
  exact ⟨n, w⟩

/-- 游走长是 `dist` 的上界。 -/
public theorem dist_le_of_walk {x y : V} {n : ℕ} (w : Walk G x y n) :
    dist G x y ≤ n :=
  Nat.sInf_le ⟨w⟩

/-- `dist x x = 0`。 -/
public theorem dist_self (x : V) : dist G x x = 0 :=
  le_antisymm (dist_le_of_walk (Walk.refl x)) (Nat.zero_le _)

/-- 可达时 `dist` 本身就是一条游走的长度。 -/
public theorem exists_walk_dist {x y : V} (h : Reachable G x y) :
    Walk G x y (dist G x y) := by
  obtain ⟨m, ⟨w⟩⟩ := h
  have hmem : dist G x y ∈ {n | Nonempty (Walk G x y n)} :=
    Nat.sInf_mem ⟨m, ⟨w⟩⟩
  obtain ⟨w'⟩ := hmem
  exact w'

/-- `dist` 不超过给定界时，有不超过该界的游走（须可达，否则 `dist = 0` 是假信号）。 -/
public theorem exists_walk_of_dist_le {x y : V} (h : Reachable G x y) {n : ℕ}
    (hn : dist G x y ≤ n) : ∃ m, m ≤ n ∧ Walk G x y m :=
  ⟨dist G x y, hn, exists_walk_dist h⟩

/-- `dist = 0` 且可达时起止相同。 -/
public theorem eq_of_dist_eq_zero {x y : V} (h : Reachable G x y)
    (h0 : dist G x y = 0) : x = y := by
  obtain ⟨m, hm, w⟩ := exists_walk_of_dist_le h (by omega)
  have hm0 : m = 0 := Nat.le_zero.mp hm
  subst hm0
  exact Walk.eq_of_length_zero w

/-- 三角不等式。 -/
public theorem dist_triangle {x y z : V} (hxy : Reachable G x y)
    (hyz : Reachable G y z) : dist G x z ≤ dist G x y + dist G y z :=
  dist_le_of_walk (Walk.trans (exists_walk_dist hxy) (exists_walk_dist hyz))

/-- 沿一条边走，`dist` 至多 +1。 -/
public theorem dist_le_succ_of_adj {x y z : V} (hxy : Reachable G x y)
    (h : G.Adj y z) : dist G x z ≤ dist G x y + 1 :=
  dist_le_of_walk (Walk.trans (exists_walk_dist hxy) (Walk.of_adj h))

variable [Fintype V]

/-- 论文的 `T_i`：`dist ≤ i` 的可达点。 -/
@[expose] public noncomputable def Ball (G : Digraph V) (x : V) (i : ℕ) : Finset V :=
  Finset.univ.filter (fun y => dist G x y ≤ i ∧ Reachable G x y)

/-- 论文的 `S_i`：`dist = i` 的可达点。 -/
@[expose] public noncomputable def Sphere (G : Digraph V) (x : V) (i : ℕ) : Finset V :=
  Finset.univ.filter (fun y => dist G x y = i ∧ Reachable G x y)

/-- `Ball` 的成员刻画。 -/
public theorem mem_ball {x y : V} {i : ℕ} :
    y ∈ Ball G x i ↔ Reachable G x y ∧ dist G x y ≤ i := by
  show y ∈ Finset.univ.filter (fun z => dist G x z ≤ i ∧ Reachable G x z) ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact and_comm

/-- `Sphere` 的成员刻画。 -/
public theorem mem_sphere {x y : V} {i : ℕ} :
    y ∈ Sphere G x i ↔ Reachable G x y ∧ dist G x y = i := by
  show y ∈ Finset.univ.filter (fun z => dist G x z = i ∧ Reachable G x z) ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact and_comm

/-- 球单调。 -/
public theorem ball_mono {x : V} {i j : ℕ} (hij : i ≤ j) :
    Ball G x i ⊆ Ball G x j := by
  intro y hy
  rw [mem_ball] at hy ⊢
  exact ⟨hy.1, le_trans hy.2 hij⟩

/-- 0 层球就是单点。 -/
public theorem ball_zero (x : V) : Ball G x 0 = {x} := by
  ext y
  rw [mem_ball, Finset.mem_singleton]
  constructor
  · rintro ⟨hreach, hdist⟩
    exact (eq_of_dist_eq_zero hreach (Nat.le_zero.mp hdist)).symm
  · intro hy
    rw [hy]
    exact ⟨reachable_refl x, (dist_self x).le⟩

/-- 0 层球面就是单点。 -/
public theorem sphere_zero (x : V) : Sphere G x 0 = {x} := by
  ext y
  rw [mem_sphere, Finset.mem_singleton]
  constructor
  · rintro ⟨hreach, hdist⟩
    exact (eq_of_dist_eq_zero hreach hdist).symm
  · intro hy
    rw [hy]
    exact ⟨reachable_refl x, dist_self x⟩

/-- 球的递推：`T_{i+1} = T_i ∪ S_{i+1}`。 -/
public theorem ball_succ (x : V) (i : ℕ) :
    Ball G x (i + 1) = Ball G x i ∪ Sphere G x (i + 1) := by
  ext y
  rw [mem_ball, Finset.mem_union, mem_ball, mem_sphere]
  constructor
  · rintro ⟨hreach, hdist⟩
    by_cases hlt : dist G x y ≤ i
    · exact Or.inl ⟨hreach, hlt⟩
    · exact Or.inr ⟨hreach, by omega⟩
  · rintro (⟨hreach, hdist⟩ | ⟨hreach, hdist⟩)
    · exact ⟨hreach, by omega⟩
    · exact ⟨hreach, by omega⟩

/-- `T_i` 与 `S_{i+1}` 不交。 -/
public theorem disjoint_ball_sphere_succ (x : V) (i : ℕ) :
    Disjoint (Ball G x i) (Sphere G x (i + 1)) := by
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  rw [mem_ball] at hy1
  rw [mem_sphere] at hy2
  omega

/-- 球的计数递推。 -/
public theorem card_ball_succ (x : V) (i : ℕ) :
    (Ball G x (i + 1)).card = (Ball G x i).card + (Sphere G x (i + 1)).card := by
  rw [ball_succ, Finset.card_union_of_disjoint (disjoint_ball_sphere_succ x i)]

/-- 球面点的出邻仍在下一层球内。 -/
public theorem succ_mem_ball {x y z : V} {i : ℕ} (hy : y ∈ Sphere G x i)
    (h : G.Adj y z) : z ∈ Ball G x (i + 1) := by
  rw [mem_sphere] at hy
  rw [mem_ball]
  refine ⟨reachable_trans hy.1 (reachable_of_walk (Walk.of_adj h)), ?_⟩
  have hle := dist_le_succ_of_adj hy.1 h
  omega

/-- 长 `≤ i` 的游走终点在 `i` 层球内。 -/
public theorem mem_ball_of_walk {x y : V} {n i : ℕ} (w : Walk G x y n) (hn : n ≤ i) :
    y ∈ Ball G x i := by
  rw [mem_ball]
  exact ⟨reachable_of_walk w, le_trans (dist_le_of_walk w) hn⟩

end Digraph
