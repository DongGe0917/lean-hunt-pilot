module

public import CaccettaHaggkvist.Ball
public import CaccettaHaggkvist.Walk
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

open Classical

/-!
# 反向图、游走反转与双计数

步骤 (1) 的基础设施（见进展-01.md 的步骤 (1) 卡点与基础设施拆分）。

- `Digraph.reverse`：边反向的图。
- `Walk.reverse`：游走反转。
- `dist_reverse` / `reachable_reverse`：距离与可达对反向图对称。
- `mem_ball_reverse`：反向球的成员刻画。
- `sum_card_ball_eq_sum_card_ball_reverse`：双计数 `Σ_x |T_m(x)| = Σ_x |U_m(x)|`。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- 反向图：边反向。 -/
@[expose] public def reverse (G : Digraph V) : Digraph V :=
  ⟨fun a b => G.Adj b a⟩

/-- 反向图的邻接刻画。 -/
public theorem reverse_adj {a b : V} : G.reverse.Adj a b ↔ G.Adj b a :=
  Iff.rfl

/-- 反向两次回到原图。 -/
@[simp] public theorem reverse_reverse : G.reverse.reverse = G :=
  rfl

/-- 游走反转。 -/
public theorem Walk.reverse {x y : V} {n : ℕ} (w : Walk G x y n) :
    Walk G.reverse y x n := by
  induction w with
  | refl v => exact Walk.refl v
  | step h hw ih => exact Walk.trans ih (Walk.of_adj (reverse_adj.mpr h))

/-- 距离对反向图对称。 -/
public theorem dist_reverse (x y : V) : dist G x y = dist G.reverse y x := by
  have hset : {n | Nonempty (Walk G x y n)} =
      {n | Nonempty (Walk G.reverse y x n)} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w⟩
      exact ⟨w.reverse⟩
    · rintro ⟨w⟩
      have w' := w.reverse (G := G.reverse)
      rw [reverse_reverse] at w'
      exact ⟨w'⟩
  show sInf {n | Nonempty (Walk G x y n)} = sInf {n | Nonempty (Walk G.reverse y x n)}
  rw [hset]

/-- 可达对反向图对称。 -/
public theorem reachable_reverse {x y : V} :
    Reachable G x y ↔ Reachable G.reverse y x := by
  constructor
  · rintro ⟨n, ⟨w⟩⟩
    exact ⟨n, ⟨w.reverse⟩⟩
  · rintro ⟨n, ⟨w⟩⟩
    have w' := w.reverse (G := G.reverse)
    rw [reverse_reverse] at w'
    exact ⟨n, ⟨w'⟩⟩

variable [Fintype V]

/-- 反向球的成员刻画：`Ball G.reverse x m` 的点就是能走到 `x`、距离 `≤ m` 的点。 -/
public theorem mem_ball_reverse {x y : V} {m : ℕ} :
    y ∈ Ball G.reverse x m ↔ Reachable G y x ∧ dist G y x ≤ m := by
  rw [mem_ball (G := G.reverse)]
  constructor
  · rintro ⟨hr, hd⟩
    refine ⟨(reachable_reverse (x := y) (y := x)).mpr hr, ?_⟩
    rw [dist_reverse (x := y) (y := x)]
    exact hd
  · rintro ⟨hr, hd⟩
    refine ⟨(reachable_reverse (x := y) (y := x)).mp hr, ?_⟩
    rw [← dist_reverse (x := y) (y := x)]
    exact hd

/-- 双计数：`Σ_x |T_m(x)| = Σ_x |U_m(x)|`。
两边都化为 `∑ x ∑ y, 𝟙[dist x y ≤ m ∧ 可达]` 再换求和次序。 -/
public theorem sum_card_ball_eq_sum_card_ball_reverse (m : ℕ) :
    ∑ x, (Ball G x m).card = ∑ x, (Ball G.reverse x m).card := by
  have h1 : ∀ x : V, (Ball G x m).card =
      ∑ y : V, (if dist G x y ≤ m ∧ Reachable G x y then 1 else 0) := by
    intro x
    show (Finset.univ.filter (fun y => dist G x y ≤ m ∧ Reachable G x y)).card = _
    rw [Finset.card_filter]
  have h2 : ∀ x : V, (Ball G.reverse x m).card =
      ∑ y : V, (if dist G y x ≤ m ∧ Reachable G y x then 1 else 0) := by
    intro x
    have hset : Ball G.reverse x m =
        Finset.univ.filter (fun y => dist G y x ≤ m ∧ Reachable G y x) := by
      ext y
      rw [mem_ball_reverse, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact and_comm
    rw [hset, Finset.card_filter]
  calc ∑ x, (Ball G x m).card
      = ∑ x, ∑ y : V, (if dist G x y ≤ m ∧ Reachable G x y then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => h1 x
    _ = ∑ y : V, ∑ x : V, (if dist G x y ≤ m ∧ Reachable G x y then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ x : V, ∑ y : V, (if dist G y x ≤ m ∧ Reachable G y x then 1 else 0) :=
        rfl
    _ = ∑ x, (Ball G.reverse x m).card :=
        Finset.sum_congr rfl fun x _ => (h2 x).symm

end Digraph
