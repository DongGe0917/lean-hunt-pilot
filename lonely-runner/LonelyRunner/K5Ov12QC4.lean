/-
# Lonely Runner — k=5 B2 四重（W=12）有限核查块 QC4（里程碑 51）

对应进展-51.md §3。`a` 逐个取代表元 [28, 29, 31, 32, 33, 34, 35]，
其余三杀手取全体 31 代表元（每定理 31^3 = 29,791 个类型
四元组）；内核 `decide` 逐定理核查。单定理粒度与串行
构建均为 M49/M50 的内存教训修正。命题口径见
`K5Ov12Def.lean`。
-/

import LonelyRunner.K5Ov12Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkQuad12From_28 : checkQuad12From [28] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_29 : checkQuad12From [29] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_31 : checkQuad12From [31] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_32 : checkQuad12From [32] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_33 : checkQuad12From [33] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_34 : checkQuad12From [34] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_35 : checkQuad12From [35] = true := by decide

end LonelyRunner
