/-
# Lonely Runner — k=5 B1 有限核查块 2/3（a ∈ [12, 24)；里程碑 49）

对应进展-49.md §4。命题口径见 `K5B1Def.lean`。
-/

import LonelyRunner.K5B1Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkB1From_12_15 : checkB1From 12 15 = true := by decide

set_option maxHeartbeats 0 in
theorem checkB1From_15_18 : checkB1From 15 18 = true := by decide

set_option maxHeartbeats 0 in
theorem checkB1From_18_21 : checkB1From 18 21 = true := by decide

set_option maxHeartbeats 0 in
theorem checkB1From_21_24 : checkB1From 21 24 = true := by decide

end LonelyRunner
