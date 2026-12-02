import LonelyRunner.F17

namespace LonelyRunner

/-- 抽查 1：进展-05 §2 的最小裕量族实例 `(W, a, b) = (20, 16, 7)`：
`eOf` 分别为 `1, 0`，交叠 `Ω = 6`，恒等式 `2Ω = |BadF W a| = 12`。 -/
theorem spot1 : eOf 20 16 = 1 ∧ eOf 20 7 = 0
    ∧ (BadF 20 16 ∩ BadF 20 7).card = 6
    ∧ 2 * (BadF 20 16 ∩ BadF 20 7).card = (BadF 20 16).card := by decide

/-- 抽查 2：`(W, a, b) = (20, 8, 3)`：`Ω = 6`，`2Ω = |BadF 20 8| = 12`。 -/
theorem spot2 : eOf 20 8 = 1 ∧ eOf 20 3 = 0
    ∧ (BadF 20 8 ∩ BadF 20 3).card = 6
    ∧ 2 * (BadF 20 8 ∩ BadF 20 3).card = (BadF 20 8).card := by decide

/-- 抽查 3：`(W, a, b) = (12, 4, 5)`：`Ω = 4`，`2Ω = |BadF 12 4| = 8`。 -/
theorem spot3 : eOf 12 4 = 1 ∧ eOf 12 5 = 0
    ∧ (BadF 12 4 ∩ BadF 12 5).card = 4
    ∧ 2 * (BadF 12 4 ∩ BadF 12 5).card = (BadF 12 4).card := by decide

/-- 抽查 4：残差退化实例 `(W, a, b) = (4, 16, 1)` 的对径失败确实发生
（`W / a.gcd W = 1`，恒等式前提之外）——说明残差假设不可省。 -/
theorem spot4 : eOf 4 16 = 1 ∧ eOf 4 1 = 0
    ∧ BadF 4 16 ∪ BadF 4 1 = Finset.range 4 := by decide

end LonelyRunner

#print axioms LonelyRunner.spot1
#print axioms LonelyRunner.spot2
#print axioms LonelyRunner.spot3
#print axioms LonelyRunner.spot4
