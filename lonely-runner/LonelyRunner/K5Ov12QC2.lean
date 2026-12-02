/-
# Lonely Runner — k=5 B2 四重（W=12）有限核查块 QC2（里程碑 51）

对应进展-51.md §3。`a` 逐个取代表元 [9, 10, 11, 13, 14, 15, 16, 17]，
其余三杀手取全体 31 代表元（每定理 31^3 = 29,791 个类型
四元组）；内核 `decide` 逐定理核查。单定理粒度与串行
构建均为 M49/M50 的内存教训修正。命题口径见
`K5Ov12Def.lean`。
-/

import LonelyRunner.K5Ov12Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkQuad12From_9 : checkQuad12From [9] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_10 : checkQuad12From [10] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_11 : checkQuad12From [11] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_13 : checkQuad12From [13] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_14 : checkQuad12From [14] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_15 : checkQuad12From [15] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_16 : checkQuad12From [16] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_17 : checkQuad12From [17] = true := by decide

end LonelyRunner
