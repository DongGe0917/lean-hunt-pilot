/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 30 的 decide 关闭（里程碑 23）

对应进展-23.md：经 K4Sect 的 Bool 全量核查 `wCheckB`（代表元
mod 60，内核 `decide`）+ 桥 `check_of_wCheckB` + 一般组装桥
`no_primitive_disjoint_cover_of_check`，关闭 K4-4c-P 在
W₀ = 30 的实例。逐 W₀ 的有限关闭，只对该 W₀ 计数。
（∀-形 decide 在 W₀ ≥ 30 时求值项爆炸、内存失控，故走 Bool 路线，
同 K4Check 先例。）
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- W₀ = 30 代表元全量 Bool 核查（内核 `decide`）。 -/
theorem w30_checkB : wCheckB 30 = true := by decide

/-- **K4-4c-P 的 W₀ = 30 实例**：原始不交覆盖在 W₀ = 30 不存在。 -/
theorem no_primitive_disjoint_cover_30 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 30 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 30 v₀ ∩ BadF5 30 v₁).card = 0)
    (h02 : (BadF5 30 v₀ ∩ BadF5 30 v₂).card = 0)
    (h12 : (BadF5 30 v₁ ∩ BadF5 30 v₂).card = 0)
    (hcover : BadF5 30 v₀ ∪ BadF5 30 v₁ ∪ BadF5 30 v₂ = Finset.range 30) :
    False :=
  no_primitive_disjoint_cover_of_check (by norm_num)
    (check_of_wCheckB w30_checkB) hprim h01 h02 h12 hcover

end LonelyRunner
