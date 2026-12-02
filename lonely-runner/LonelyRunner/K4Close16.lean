/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 16 的 decide 关闭（里程碑 31）

对应进展-31.md §4：V2 族（W₀ = 2^a·s、a ≥ 4、5 ∣ s）的纯 2 幂
原子层 W₀ = 16。下降保 v₂、无奇截面可读、失败方程在该层有
9 个状态解（探针级解剖，见进展-31.md §4），故该层只能逐层
有限关闭：经 K4Sect 的 Bool 全量核查 `wCheckB`（代表元
mod 32，内核 `decide`）+ 桥 `check_of_wCheckB` + 一般组装桥
`no_primitive_disjoint_cover_of_check`。本文件只关闭单层 16，
V2 族（a ≥ 5 与 a = 4 ∧ s > 1 的一般成员）仍开放，见
进展-31.md §4 的逐字残余命题。
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- W₀ = 16 代表元全量 Bool 核查（内核 `decide`）。 -/
theorem w16_checkB : wCheckB 16 = true := by decide

/-- **W₀ = 16 层**：原始不交覆盖在 W₀ = 16 不存在。 -/
theorem no_primitive_disjoint_cover_16 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 16 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 16 v₀ ∩ BadF5 16 v₁).card = 0)
    (h02 : (BadF5 16 v₀ ∩ BadF5 16 v₂).card = 0)
    (h12 : (BadF5 16 v₁ ∩ BadF5 16 v₂).card = 0)
    (hcover : BadF5 16 v₀ ∪ BadF5 16 v₁ ∪ BadF5 16 v₂ = Finset.range 16) :
    False :=
  no_primitive_disjoint_cover_of_check (by norm_num)
    (check_of_wCheckB w16_checkB) hprim h01 h02 h12 hcover

end LonelyRunner
