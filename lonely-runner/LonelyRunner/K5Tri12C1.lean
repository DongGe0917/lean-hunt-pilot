/-
# Lonely Runner — k=5 B3（W=12）有限核查块 C1（里程碑 50）

对应进展-50.md §3。`a` 逐个取代表元 [1, 2, 3, 4, 5, 6, 7, 8]，
其余三杀手取全体 31 代表元（每定理 31³ = 29,791 个类型
四元组）；内核 `decide` 逐定理核查。单定理粒度是内存
教训的修正：初版每块一个 8·31³ 定理，内核 decide 内存
累积至近 8 GB 被迫中止（进展-50 §3）。四块仍须串行
构建（M49 教训）。命题口径见 `K5Tri12Def.lean`。
-/

import LonelyRunner.K5Tri12Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkTri12From_1 : checkTri12From [1] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_2 : checkTri12From [2] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_3 : checkTri12From [3] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_4 : checkTri12From [4] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_5 : checkTri12From [5] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_6 : checkTri12From [6] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_7 : checkTri12From [7] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_8 : checkTri12From [8] = true := by decide

end LonelyRunner
