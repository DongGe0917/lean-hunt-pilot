/-
# Lonely Runner — k=5 B3（W=12）有限核查块 C4（里程碑 50）

对应进展-50.md §3。`a` 逐个取代表元 [28, 29, 31, 32, 33, 34, 35]，
其余三杀手取全体 31 代表元（每定理 31³ = 29,791 个类型
四元组）；内核 `decide` 逐定理核查。单定理粒度是内存
教训的修正：初版每块一个 8·31³ 定理，内核 decide 内存
累积至近 8 GB 被迫中止（进展-50 §3）。四块仍须串行
构建（M49 教训）。命题口径见 `K5Tri12Def.lean`。
-/

import LonelyRunner.K5Tri12Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkTri12From_28 : checkTri12From [28] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_29 : checkTri12From [29] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_31 : checkTri12From [31] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_32 : checkTri12From [32] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_33 : checkTri12From [33] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_34 : checkTri12From [34] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_35 : checkTri12From [35] = true := by decide

end LonelyRunner
