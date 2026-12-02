/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 90 的类型层关闭（里程碑 23）

对应进展-23.md：整体 `decide` 求值在 8 GiB 盒子上 OOM（实测），
改走类型路线：逐杀手类型（筛 + 类 C + 3-截面 + gcd）只有
18 种（`types90`），完备性与类型层无解都由 Lean 内
`decide` 核查（类型表由探针提出、由内核逐 v 验证，不信任探针），
再由 K4Sect 的类型组装定理收口。逐 W₀ 的有限关闭，只对该 W₀ 计数。
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

/-- W₀ = 90 的逐杀手类型表。 -/
def types90 : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 0, 0, 45), (0, 0, 0, 90), (90, 18, 6, 18), (150, 6, 0, 15), (150, 6, 6, 6), (150, 6, 10, 10), (150, 6, 30, 30), (170, 6, 10, 2), (180, 0, 12, 9), (180, 0, 12, 18), (180, 6, 12, 3), (180, 8, 12, 1), (180, 8, 12, 2), (180, 12, 12, 6), (200, 8, 10, 5), (200, 8, 20, 10), (300, 12, 0, 30), (450, 18, 30, 90)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型表完备：每个代表元的类型都在表中（内核 `decide` 核查）。 -/
theorem w90_types_mem : (List.range 180).all (fun v => decide (typeOf 90 v ∈ types90)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型层无解：表中无三元组满足三条和条件 + 原始性（内核 `decide`）。 -/
theorem w90_types_sum : ∀ t ∈ types90, ∀ u ∈ types90, ∀ w ∈ types90,
    t.1 + u.1 + w.1 = 5 * 90 → t.2.1 + u.2.1 + w.2.1 = 90 / 5 →
    t.2.2.1 + u.2.2.1 + w.2.2.1 = 90 / 3 →
    Nat.gcd 90 (Nat.gcd t.2.2.2 (Nat.gcd u.2.2.2 w.2.2.2)) = 1 → False := by
  decide

/-- **K4-4c-P 的 W₀ = 90 实例**：原始不交覆盖在 W₀ = 90 不存在。 -/
theorem no_primitive_disjoint_cover_90 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 90 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 90 v₀ ∩ BadF5 90 v₁).card = 0)
    (h02 : (BadF5 90 v₀ ∩ BadF5 90 v₂).card = 0)
    (h12 : (BadF5 90 v₁ ∩ BadF5 90 v₂).card = 0)
    (hcover : BadF5 90 v₀ ∪ BadF5 90 v₁ ∪ BadF5 90 v₂ = Finset.range 90) :
    False :=
  no_primitive_disjoint_cover_of_types (W := 90) (by norm_num) (by norm_num) (by norm_num)
    types90 w90_types_mem w90_types_sum hprim h01 h02 h12 hcover

end LonelyRunner
