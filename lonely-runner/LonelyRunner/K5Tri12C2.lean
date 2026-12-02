/-
# Lonely Runner — k=5 B3（W=12）有限核查块 C2（里程碑 50）

对应进展-50.md §3。`a` 逐个取代表元 [9, 10, 11, 13, 14, 15, 16, 17]，
其余三杀手取全体 31 代表元（每定理 31³ = 29,791 个类型
四元组）；内核 `decide` 逐定理核查。单定理粒度是内存
教训的修正：初版每块一个 8·31³ 定理，内核 decide 内存
累积至近 8 GB 被迫中止（进展-50 §3）。四块仍须串行
构建（M49 教训）。命题口径见 `K5Tri12Def.lean`。
-/

import LonelyRunner.K5Tri12Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkTri12From_9 : checkTri12From [9] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_10 : checkTri12From [10] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_11 : checkTri12From [11] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_13 : checkTri12From [13] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_14 : checkTri12From [14] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_15 : checkTri12From [15] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_16 : checkTri12From [16] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_17 : checkTri12From [17] = true := by decide

end LonelyRunner
