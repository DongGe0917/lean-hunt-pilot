/-
# Lonely Runner — k=5 B1 有限核查块 3/3（a ∈ [24, 36)；里程碑 49）

对应进展-49.md §4。命题口径见 `K5B1Def.lean`。
-/

import LonelyRunner.K5B1Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkB1From_24_27 : checkB1From 24 27 = true := by decide

set_option maxHeartbeats 0 in
theorem checkB1From_27_30 : checkB1From 27 30 = true := by decide

set_option maxHeartbeats 0 in
theorem checkB1From_30_33 : checkB1From 30 33 = true := by decide

set_option maxHeartbeats 0 in
theorem checkB1From_33_36 : checkB1From 33 36 = true := by decide

end LonelyRunner
