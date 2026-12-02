/-
# Lonely Runner — k=5 B4 纯两两带载体（W=12）有限核查块 PC1（里程碑 51）

对应进展-51.md §3。`a` 逐个取代表元 [1, 2, 3, 4, 5, 6, 7, 8]，
其余三杀手取全体 31 代表元（每定理 31^3 = 29,791 个类型
四元组）；内核 `decide` 逐定理核查。单定理粒度与串行
构建均为 M49/M50 的内存教训修正。命题口径见
`K5Ov12Def.lean`。
-/

import LonelyRunner.K5Ov12Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkPc12From_1 : checkPc12From [1] = true := by decide

set_option maxHeartbeats 0 in
theorem checkPc12From_2 : checkPc12From [2] = true := by decide

set_option maxHeartbeats 0 in
theorem checkPc12From_3 : checkPc12From [3] = true := by decide

set_option maxHeartbeats 0 in
theorem checkPc12From_4 : checkPc12From [4] = true := by decide

set_option maxHeartbeats 0 in
theorem checkPc12From_5 : checkPc12From [5] = true := by decide

set_option maxHeartbeats 0 in
theorem checkPc12From_6 : checkPc12From [6] = true := by decide

set_option maxHeartbeats 0 in
theorem checkPc12From_7 : checkPc12From [7] = true := by decide

set_option maxHeartbeats 0 in
theorem checkPc12From_8 : checkPc12From [8] = true := by decide

end LonelyRunner
