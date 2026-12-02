/-
# Lonely Runner — k=5 B3（W=12）有限核查块 C3（里程碑 50）

对应进展-50.md §3。`a` 逐个取代表元 [19, 20, 21, 22, 23, 25, 26, 27]，
其余三杀手取全体 31 代表元（每定理 31³ = 29,791 个类型
四元组）；内核 `decide` 逐定理核查。单定理粒度是内存
教训的修正：初版每块一个 8·31³ 定理，内核 decide 内存
累积至近 8 GB 被迫中止（进展-50 §3）。四块仍须串行
构建（M49 教训）。命题口径见 `K5Tri12Def.lean`。
-/

import LonelyRunner.K5Tri12Def

namespace LonelyRunner

set_option maxHeartbeats 0 in
theorem checkTri12From_19 : checkTri12From [19] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_20 : checkTri12From [20] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_21 : checkTri12From [21] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_22 : checkTri12From [22] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_23 : checkTri12From [23] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_25 : checkTri12From [25] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_26 : checkTri12From [26] = true := by decide

set_option maxHeartbeats 0 in
theorem checkTri12From_27 : checkTri12From [27] = true := by decide

end LonelyRunner
