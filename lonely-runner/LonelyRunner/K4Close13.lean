/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 13 的 decide 关闭（里程碑 30）

经 K4Sect 的 Bool 全量核查 `wCheckB`（代表元 mod 26，内核
`decide`）+ 桥 `check_of_wCheckB` + 一般组装桥
`no_primitive_disjoint_cover_of_check` 关闭该层。素数层小层：`no_primitive_disjoint_cover_prime` 只覆盖 p > 15，13 单独有限关闭。
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- W₀ = 13 代表元全量 Bool 核查（内核 `decide`）。 -/
theorem w13_checkB : wCheckB 13 = true := by decide

/-- **W₀ = 13 层**：原始不交覆盖在 W₀ = 13 不存在。 -/
theorem no_primitive_disjoint_cover_13 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 13 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 13 v₀ ∩ BadF5 13 v₁).card = 0)
    (h02 : (BadF5 13 v₀ ∩ BadF5 13 v₂).card = 0)
    (h12 : (BadF5 13 v₁ ∩ BadF5 13 v₂).card = 0)
    (hcover : BadF5 13 v₀ ∪ BadF5 13 v₁ ∪ BadF5 13 v₂ = Finset.range 13) :
    False :=
  no_primitive_disjoint_cover_of_check (by norm_num)
    (check_of_wCheckB w13_checkB) hprim h01 h02 h12 hcover

end LonelyRunner
