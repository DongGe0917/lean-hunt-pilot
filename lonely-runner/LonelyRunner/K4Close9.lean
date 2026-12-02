/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 9 的 decide 关闭（里程碑 30）

经 K4Sect 的 Bool 全量核查 `wCheckB`（代表元 mod 18，内核
`decide`）+ 桥 `check_of_wCheckB` + 一般组装桥
`no_primitive_disjoint_cover_of_check` 关闭该层。G 侧（¬5∣W₀）下降不可约层，M30 组装清单所列有限输入。
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- W₀ = 9 代表元全量 Bool 核查（内核 `decide`）。 -/
theorem w9_checkB : wCheckB 9 = true := by decide

/-- **W₀ = 9 层**：原始不交覆盖在 W₀ = 9 不存在。 -/
theorem no_primitive_disjoint_cover_9 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 9 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 9 v₀ ∩ BadF5 9 v₁).card = 0)
    (h02 : (BadF5 9 v₀ ∩ BadF5 9 v₂).card = 0)
    (h12 : (BadF5 9 v₁ ∩ BadF5 9 v₂).card = 0)
    (hcover : BadF5 9 v₀ ∪ BadF5 9 v₁ ∪ BadF5 9 v₂ = Finset.range 9) :
    False :=
  no_primitive_disjoint_cover_of_check (by norm_num)
    (check_of_wCheckB w9_checkB) hprim h01 h02 h12 hcover

end LonelyRunner
