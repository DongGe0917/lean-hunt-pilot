import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Card

/-!
# Batch2 · B2 (attempt, NOT completed): Erdős 672 Obláth variant, component (3, 4)

Site problem: `Erdos672.erdos_672.variants.oblath`
(lefttosolve.com/p/Erdos672.erdos_672.variants.oblath, kind=known,
difficulty 21, solution = null, no decomposition steps, checked 2026-11-27):

  `Erdos672With 5 2 ∧ Erdos672With 3 3 ∧ Erdos672With 3 4 ∧ Erdos672With 3 5`

Definitions below are copied verbatim from upstream formal-conjectures
(`FormalConjectures/ErdosProblems/672.lean` and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`, local clone `fc/`,
read as plain text only); upstream both statements are `sorry` there.

This file only attempts the `(3, 4)` component. The remaining proof is a
`sorry`, deliberately: `#print axioms` shows `sorryAx`, and this file does
**not** count as a completed proof (same convention as batch 1's L4).

## Where it gets stuck (mathematical roadmap)

Unfolding the definitions, the component is: for `n, d > 0` with
`n.gcd d = 1`, the product `n * (n + d) * (n + 2 * d)` is never a 4th power.
Write `a = n`, `b = n + d`, `c = n + 2 * d`; then `a + c = 2 * b`,
`gcd a b = gcd b c = 1`, and `g := gcd a c ∈ {1, 2}`.

* Case `g = 2` (`n` even, `d` odd): `a₁ := a / 2`, `c₁ := c / 2` give
  pairwise coprime `a₁, b, c₁` with `a₁ * b * c₁ = 4 * q₁ ^ 4`, so one of
  `a₁, c₁` is `4 * (odd 4th power)` and the other an odd 4th power, while
  `a₁ + c₁ = b` is a 4th power — impossible mod 16 (odd 4th powers are
  `≡ 1 (mod 16)`, but `1 + 4 ≡ 5 (mod 16)`). This case is elementary.
* Case `g = 1`: pairwise coprime, so Mathlib's
  `Finset.exists_eq_pow_of_mul_eq_pow_of_coprime` gives `a = x ^ 4`,
  `b = y ^ 4`, `c = z ^ 4`, hence `x ^ 4 + z ^ 4 = 2 * y ^ 4`. Killing this
  needs the classical infinite descent for `x ^ 4 + z ^ 4 = 2 * y ^ 4`
  (via Fermat's `a ^ 4 + b ^ 4 ≠ c ^ 2`, which Mathlib does have as
  `Fermat42`, plus a primitive-Pythagorean-triple descent). That descent
  is several hundred lines of parity/coprime bookkeeping and was not
  completed in this batch's time budget. The `(3, 3)`, `(3, 5)` and
  `(5, 2)` components need analogous (harder) descents.
-/

namespace Set

/-- A set `S` is an arithmetic progression of length `l` with first term `a`
and difference `d`. (Same definition as upstream formal-conjectures.) -/
def IsAPOfLengthWith (s : Set ℕ) (l : ℕ∞) (a d : ℕ) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

end Set

namespace Erdos672

/-- Erdős problem 672 with parameters `k, l`. (Same definition as upstream
formal-conjectures.) -/
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ᵉ (n > 0) (d > 0), n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

end Erdos672

/-- Attempt at the `(3, 4)` component of `Erdos672.erdos_672.variants.oblath`.
**Not proved** — the `sorry` is deliberate and documented above; this does
not count toward the batch's completed proofs. -/
theorem erdos672_with_3_4_attempt : Erdos672.Erdos672With 3 4 := by
  sorry

#print axioms erdos672_with_3_4_attempt
