/-
# Lonely Runner — k=5 B2 四重（W=12）有限核查块 QC3（里程碑 51）

对应进展-51.md §3。`a` 逐个取代表元 [19, 20, 21, 22, 23, 25, 26, 27]，
其余三杀手取全体 31 代表元（每定理 31^3 = 29,791 个类型
四元组）；内核 `decide` 逐定理核查。单定理粒度与串行
构建均为 M49/M50 的内存教训修正。命题口径见
`K5Ov12Def.lean`。
-/

import LonelyRunner.K5Ov12Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkQuad12From_19 : checkQuad12From [19] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_20 : checkQuad12From [20] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_21 : checkQuad12From [21] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_22 : checkQuad12From [22] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_23 : checkQuad12From [23] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_25 : checkQuad12From [25] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_26 : checkQuad12From [26] = true := by decide

set_option maxHeartbeats 0 in
theorem checkQuad12From_27 : checkQuad12From [27] = true := by decide

end LonelyRunner
