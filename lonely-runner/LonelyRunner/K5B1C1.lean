/-
# Lonely Runner — k=5 B1 有限核查块 1/3（a ∈ [0, 12)；里程碑 49）

对应进展-49.md §4。每块约 14 万个剩余类四元组，内核 `decide`
逐块核查（单块机上实测约 56 秒）；命题口径见 `K5B1Def.lean`。
-/

import LonelyRunner.K5B1Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkB1From_0_3 : checkB1From 0 3 = true := by decide

set_option maxHeartbeats 0 in
theorem checkB1From_3_6 : checkB1From 3 6 = true := by decide

set_option maxHeartbeats 0 in
theorem checkB1From_6_9 : checkB1From 6 9 = true := by decide

set_option maxHeartbeats 0 in
theorem checkB1From_9_12 : checkB1From 9 12 = true := by decide

end LonelyRunner
