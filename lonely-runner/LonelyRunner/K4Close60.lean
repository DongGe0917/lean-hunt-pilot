/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 60 的类型层关闭（里程碑 23）

对应进展-23.md：整体 `decide` 求值在 8 GiB 盒子上 OOM（实测），
改走类型路线：逐杀手类型（筛 + 类 C + 3-截面 + gcd）只有
16 种（`types60`），完备性与类型层无解都由 Lean 内
`decide` 核查（类型表由探针提出、由内核逐 v 验证，不信任探针），
再由 K4Sect 的类型组装定理收口。逐 W₀ 的有限关闭，只对该 W₀ 计数。
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

/-- W₀ = 60 的逐杀手类型表。 -/
def types60 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 30), (0, 0, 0, 60), (60, 12, 4, 12), (100, 4, 0, 10), (100, 4, 4, 4), (100, 4, 10, 5), (100, 4, 20, 20), (120, 0, 8, 6), (120, 0, 8, 12), (120, 4, 8, 1), (120, 4, 8, 2), (120, 6, 8, 3), (120, 8, 8, 4), (150, 6, 10, 15), (200, 8, 0, 20), (300, 12, 20, 60)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型表完备：每个代表元的类型都在表中（内核 `decide` 核查）。 -/
theorem w60_types_mem : (List.range 120).all (fun v => decide (typeOf 60 v ∈ types60)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型层无解：表中无三元组满足三条和条件 + 原始性（内核 `decide`）。 -/
theorem w60_types_sum : ∀ t ∈ types60, ∀ u ∈ types60, ∀ w ∈ types60,
    t.1 + u.1 + w.1 = 5 * 60 → t.2.1 + u.2.1 + w.2.1 = 60 / 5 →
    t.2.2.1 + u.2.2.1 + w.2.2.1 = 60 / 3 →
    Nat.gcd 60 (Nat.gcd t.2.2.2 (Nat.gcd u.2.2.2 w.2.2.2)) = 1 → False := by
  decide

/-- **K4-4c-P 的 W₀ = 60 实例**：原始不交覆盖在 W₀ = 60 不存在。 -/
theorem no_primitive_disjoint_cover_60 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 60 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 60 v₀ ∩ BadF5 60 v₁).card = 0)
    (h02 : (BadF5 60 v₀ ∩ BadF5 60 v₂).card = 0)
    (h12 : (BadF5 60 v₁ ∩ BadF5 60 v₂).card = 0)
    (hcover : BadF5 60 v₀ ∪ BadF5 60 v₁ ∪ BadF5 60 v₂ = Finset.range 60) :
    False :=
  no_primitive_disjoint_cover_of_types (W := 60) (by norm_num) (by norm_num) (by norm_num)
    types60 w60_types_mem w60_types_sum hprim h01 h02 h12 hcover

end LonelyRunner
