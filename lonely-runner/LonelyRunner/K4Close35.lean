/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 35 的 decide 关闭（里程碑 30）

经 K4Sect 的 Bool 全量核查 `wCheckB`（代表元 mod 70，内核
`decide`）+ 桥 `check_of_wCheckB` + 一般组装桥
`no_primitive_disjoint_cover_of_check` 关闭该层。P-C 硬核层
（5∣W₀、下降不可约），M30 组装约化后单独有限关闭。
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- W₀ = 35 代表元全量 Bool 核查（内核 `decide`）。 -/
theorem w35_checkB : wCheckB 35 = true := by decide

/-- **W₀ = 35 层**：原始不交覆盖在 W₀ = 35 不存在。 -/
theorem no_primitive_disjoint_cover_35 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 35 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 35 v₀ ∩ BadF5 35 v₁).card = 0)
    (h02 : (BadF5 35 v₀ ∩ BadF5 35 v₂).card = 0)
    (h12 : (BadF5 35 v₁ ∩ BadF5 35 v₂).card = 0)
    (hcover : BadF5 35 v₀ ∪ BadF5 35 v₁ ∪ BadF5 35 v₂ = Finset.range 35) :
    False :=
  no_primitive_disjoint_cover_of_check (by norm_num)
    (check_of_wCheckB w35_checkB) hprim h01 h02 h12 hcover

end LonelyRunner
