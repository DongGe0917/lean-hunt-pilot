module

public import CaccettaHaggkvist.Walk
public import CaccettaHaggkvist.Girth
public import Mathlib.Tactic

/-!
# 圈上子游走与旋转

M2 第三十一棒的 API 文件，供 CH(4) 有限情形的最后两处使用。

- `walk_along_cycle`：沿圈从一点走到另一点的游走（`finRotate` 迭代）。
- `val_finRotate_iterate`：`finRotate` 迭代 d 次的 `.val` 公式。
- `cycle_four_chord`：4-圈的弦引理——圈上任一弧必为后继弧，否则与圈上
  回路拼出长 ≤ 3 的闭游走、含长 ≤ 3 的圈（与 girth ≥ 4 矛盾）。
  注意：本引理不需要圈的单射性（闭游走含圈已够）。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- 沿圈走 d 步：从 f i 走到 f ((finRotate ℓ)^[d] i)。 -/
public theorem walk_along_cycle {ℓ : ℕ} {f : Fin ℓ → V}
    (hadj : ∀ i, G.Adj (f i) (f (finRotate ℓ i))) (d : ℕ) (i : Fin ℓ) :
    Walk G (f i) (f ((finRotate ℓ)^[d] i)) d := by
  induction d generalizing i with
  | zero => simpa using Walk.refl (f i)
  | succ d ih =>
    have h1 := ih i
    have h2 := Walk.of_adj (hadj ((finRotate ℓ)^[d] i))
    have h3 := Walk.trans h1 h2
    have e : (finRotate ℓ)^[d + 1] i = finRotate ℓ ((finRotate ℓ)^[d] i) :=
      Function.iterate_succ_apply' _ _ _
    rw [e]
    exact h3

/-- finRotate 迭代 d 次的 .val 公式。 -/
public theorem val_finRotate_iterate {ℓ : ℕ} (hℓ : 0 < ℓ) (d : ℕ) (j : Fin ℓ) :
    ((finRotate ℓ)^[d] j).val = (j.val + d) % ℓ := by
  induction d generalizing j with
  | zero =>
    simp [Nat.mod_eq_of_lt j.isLt]
  | succ d ih =>
    have e : (finRotate ℓ)^[d + 1] j = finRotate ℓ ((finRotate ℓ)^[d] j) :=
      Function.iterate_succ_apply' _ _ _
    rw [e]
    have h1 : (finRotate ℓ ((finRotate ℓ)^[d] j)).val
        = (((finRotate ℓ)^[d] j).val + 1) % ℓ := by
      haveI : NeZero ℓ := ⟨by omega⟩
      rw [finRotate_apply]
      simp [Fin.add_def]
    rw [h1, ih]
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      simp [Nat.mod_one]
    · have h1mod : 1 % ℓ = 1 := Nat.mod_eq_of_lt (by omega)
      have hadd : (j.val + d + 1) % ℓ = ((j.val + d) % ℓ + 1 % ℓ) % ℓ := Nat.add_mod _ _ _
      rw [h1mod] at hadd
      rw [show j.val + (d + 1) = j.val + d + 1 from by omega]
      exact hadd.symm

/-- 4-圈的弦引理：圈上任一弧必为后继弧，否则拼出长 ≤ 3 的圈。 -/
public theorem cycle_four_chord {f : Fin 4 → V}
    (hirr : ∀ v, ¬ G.Adj v v) (hg : 4 ≤ G.girth)
    (hadj : ∀ i, G.Adj (f i) (f (finRotate 4 i)))
    {i j : Fin 4} (h : G.Adj (f i) (f j)) : j = finRotate 4 i := by
  by_contra hcon
  have hne : j ≠ i := by
    rintro rfl
    exact hirr _ h
  set d := (i.val + 4 - j.val) % 4 with hd
  have hjlt : j.val < 4 := j.isLt
  have hilt : i.val < 4 := i.isLt
  have hsucc_val : (finRotate 4 i).val = (i.val + 1) % 4 := by
    haveI : NeZero 4 := ⟨by norm_num⟩
    rw [finRotate_apply]
    simp [Fin.add_def]
  have hd1 : 1 ≤ d := by
    rw [hd]
    by_contra hc
    push_neg at hc
    have hij : i.val = j.val := by omega
    exact hne (Fin.ext hij.symm)
  have hd2 : d ≤ 2 := by
    rw [hd]
    by_contra hc
    push_neg at hc
    have hjv : j.val = (i.val + 1) % 4 := by omega
    exact hcon (by apply Fin.ext; rw [hsucc_val]; exact hjv)
  have hrot : (finRotate 4)^[d] j = i := by
    apply Fin.ext
    rw [val_finRotate_iterate (by norm_num) d j]
    omega
  have hw1 := walk_along_cycle (G := G) hadj d j
  rw [hrot] at hw1
  have hw2 : Walk G (f i) (f i) (d + 1) := by
    have h0 := Walk.of_adj h
    have h1 := Walk.trans h0 hw1
    rwa [Nat.add_comm] at h1
  obtain ⟨m, hm2, hmle, hmcyc⟩ := closedWalk_contains_cycle hirr (by omega : 1 ≤ d + 1)
    (closedWalk_of_walk hw2)
  have hg3 : G.girth ≤ 3 := le_trans (G.girth_le_of_hasCycleOfLength hm2 hmcyc) (by omega)
  omega

end Digraph
