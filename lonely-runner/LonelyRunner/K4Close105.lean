/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 105 的类型层关闭（里程碑 23）

对应进展-23.md：整体 `decide` 求值在 8 GiB 盒子上 OOM（实测），
改走类型路线：逐杀手类型（筛 + 类 C + 3-截面 + gcd）只有
16 种（`types105`），完备性与类型层无解都由 Lean 内
`decide` 核查（类型表由探针提出、由内核逐 v 验证，不信任探针），
再由 K4Sect 的类型组装定理收口。逐 W₀ 的有限关闭，只对该 W₀ 计数。
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

/-- W₀ = 105 的逐杀手类型表。 -/
def types105 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 105), (105, 21, 7, 21), (150, 6, 10, 15), (175, 7, 7, 7), (175, 7, 35, 35), (195, 9, 13, 3), (200, 8, 10, 5), (205, 9, 13, 1), (210, 0, 14, 21), (210, 6, 14, 3), (210, 8, 14, 1), (210, 14, 14, 7), (225, 9, 15, 5), (225, 9, 15, 15), (350, 14, 0, 35), (525, 21, 35, 105)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型表完备：每个代表元的类型都在表中（内核 `decide` 核查）。 -/
theorem w105_types_mem : (List.range 210).all (fun v => decide (typeOf 105 v ∈ types105)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型层无解：表中无三元组满足三条和条件 + 原始性（内核 `decide`）。 -/
theorem w105_types_sum : ∀ t ∈ types105, ∀ u ∈ types105, ∀ w ∈ types105,
    t.1 + u.1 + w.1 = 5 * 105 → t.2.1 + u.2.1 + w.2.1 = 105 / 5 →
    t.2.2.1 + u.2.2.1 + w.2.2.1 = 105 / 3 →
    Nat.gcd 105 (Nat.gcd t.2.2.2 (Nat.gcd u.2.2.2 w.2.2.2)) = 1 → False := by
  decide

/-- **K4-4c-P 的 W₀ = 105 实例**：原始不交覆盖在 W₀ = 105 不存在。 -/
theorem no_primitive_disjoint_cover_105 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 105 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 105 v₀ ∩ BadF5 105 v₁).card = 0)
    (h02 : (BadF5 105 v₀ ∩ BadF5 105 v₂).card = 0)
    (h12 : (BadF5 105 v₁ ∩ BadF5 105 v₂).card = 0)
    (hcover : BadF5 105 v₀ ∪ BadF5 105 v₁ ∪ BadF5 105 v₂ = Finset.range 105) :
    False :=
  no_primitive_disjoint_cover_of_types (W := 105) (by norm_num) (by norm_num) (by norm_num)
    types105 w105_types_mem w105_types_sum hprim h01 h02 h12 hcover

end LonelyRunner
