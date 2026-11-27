import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Batch2 · B1: Green70 `five_visible` reduction step R1.H2

Site problem: `Green70.green_70.variants.five_visible`
(lefttosolve.com/p/Green70.green_70.variants.five_visible, kind=known,
difficulty 31). Its decomposition step
`Green70.green_70.variants.five_visible.R1.H2` (solved = false on the site,
checked 2026-11-27) states:

  `∀ P : Finset (ℝ × ℝ), 1 ≤ #P → Green70.HasCollinear 1 P`

"The case k = 1: any nonempty point set has a collinear singleton."

`Green70.HasCollinear` below is copied verbatim from the upstream
formal-conjectures file `FormalConjectures/GreensOpenProblems/70.lean`
(local clone `fc/`, read as plain text only):

  `def HasCollinear (k : ℕ) (P : Finset (ℝ × ℝ)) : Prop :=
     ∃ S ⊆ P, #S = k ∧ Collinear ℝ (S : Set (ℝ × ℝ))`
-/

open scoped Finset

namespace Green70

/-- `HasCollinear k P` says that some `k` points of `P` lie on a line.
    (Same definition as upstream formal-conjectures.) -/
def HasCollinear (k : ℕ) (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ S ⊆ P, #S = k ∧ Collinear ℝ (S : Set (ℝ × ℝ))

end Green70

/-- Step R1.H2 of `Green70.green_70.variants.five_visible`:
any nonempty finite set of points in the plane has 1 collinear point. -/
theorem green70_five_visible_R1_H2 (P : Finset (ℝ × ℝ)) (hP : 1 ≤ #P) :
    Green70.HasCollinear 1 P := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hP
  refine ⟨{p}, Finset.singleton_subset_iff.mpr hp, Finset.card_singleton p, ?_⟩
  simpa using collinear_singleton ℝ p

#print axioms green70_five_visible_R1_H2
