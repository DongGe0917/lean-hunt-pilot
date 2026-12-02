/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 14 的 decide 关闭（里程碑 30）

经 K4Sect 的 Bool 全量核查 `wCheckB`（代表元 mod 28，内核
`decide`）+ 桥 `check_of_wCheckB` + 一般组装桥
`no_primitive_disjoint_cover_of_check` 关闭该层。G 侧（¬5∣W₀）下降不可约层（2·7），M30 组装清单所列有限输入。
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- W₀ = 14 代表元全量 Bool 核查（内核 `decide`）。 -/
theorem w14_checkB : wCheckB 14 = true := by decide

/-- **W₀ = 14 层**：原始不交覆盖在 W₀ = 14 不存在。 -/
theorem no_primitive_disjoint_cover_14 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 14 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 14 v₀ ∩ BadF5 14 v₁).card = 0)
    (h02 : (BadF5 14 v₀ ∩ BadF5 14 v₂).card = 0)
    (h12 : (BadF5 14 v₁ ∩ BadF5 14 v₂).card = 0)
    (hcover : BadF5 14 v₀ ∪ BadF5 14 v₁ ∪ BadF5 14 v₂ = Finset.range 14) :
    False :=
  no_primitive_disjoint_cover_of_check (by norm_num)
    (check_of_wCheckB w14_checkB) hprim h01 h02 h12 hcover

end LonelyRunner
