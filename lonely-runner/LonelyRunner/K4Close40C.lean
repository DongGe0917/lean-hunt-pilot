/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 40 的单截面类型关闭（里程碑 31）

对应进展-31.md §1：层 40 是 P-C 的 v₂ = 3 全族（W₀ = 8s、5 ∣ s）
的下降原子——W₀ = 40t（t 奇）经奇下降（d = t）落到 40，故关 40
即关 a = 3 全族。整体 `wCheckB 40` 的内核 `decide` 在 8 GiB
盒子上 OOM（M30 实测 865 s 后 exit 137），且 M23 的双截面类型
路线要求 3 ∣ W 不可用；本文件改走单截面类型路线（K4TypesQ，
q = 5 类 C 截面）：逐杀手类型只有 10 种，完备性与类型层无解
都由内核 `decide` 核查（类型表由探针提出、内核逐 v 验证）。
-/

import LonelyRunner.K4TypesQ
import LonelyRunner.K4Descent

namespace LonelyRunner

/-- W₀ = 40 的逐杀手类型表（单截面版：`(5·|BadF5|, |Bset5 8 v|, gcd)`）。 -/
def types40 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 20), (0, 0, 40), (40, 8, 8), (80, 0, 4), (80, 0, 8),
   (80, 4, 1), (80, 4, 2), (100, 4, 5), (100, 4, 10), (200, 8, 40)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型表完备：每个代表元的类型都在表中（内核 `decide` 核查）。 -/
theorem w40_types_mem : (List.range (2 * 40)).all
    (fun v => decide (typeOfQ 40 5 v ∈ types40)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型层无解：表中无三元组满足两条和条件 + 原始性（内核 `decide`）。 -/
theorem w40_types_sum : ∀ t ∈ types40, ∀ u ∈ types40, ∀ w ∈ types40,
    t.1 + u.1 + w.1 = 5 * 40 → t.2.1 + u.2.1 + w.2.1 = 40 / 5 →
    Nat.gcd 40 (Nat.gcd t.2.2 (Nat.gcd u.2.2 w.2.2)) = 1 → False := by
  decide

/-- **K4-4c-P-C-H40 关闭**：原始不交覆盖在 W₀ = 40 不存在。 -/
theorem no_primitive_disjoint_cover_40 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 40 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 40 v₀ ∩ BadF5 40 v₁).card = 0)
    (h02 : (BadF5 40 v₀ ∩ BadF5 40 v₂).card = 0)
    (h12 : (BadF5 40 v₁ ∩ BadF5 40 v₂).card = 0)
    (hcover : BadF5 40 v₀ ∪ BadF5 40 v₁ ∪ BadF5 40 v₂ = Finset.range 40) :
    False :=
  no_primitive_disjoint_cover_of_typesQ (W := 40) (q := 5) (by norm_num)
    ⟨2, rfl⟩ (by norm_num) types40 w40_types_mem w40_types_sum
    hprim h01 h02 h12 hcover

/-- **组装推论（40 的奇数倍）**：W₀ = 40·t（t 奇）无原始不交
覆盖——下降到本文件关闭的 W₀ = 40。此即 P-C 的 v₂ = 3 全族
（W₀ = 8s、5 ∣ s ⟺ W₀ = 40t、t 奇）。 -/
theorem no_primitive_disjoint_cover_40_mul_odd {t v₀ v₁ v₂ : ℕ}
    (ht : Odd t) (ht0 : 0 < t)
    (hprim : Nat.gcd (40 * t) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (40 * t) v₀ ∩ BadF5 (40 * t) v₁).card = 0)
    (h02 : (BadF5 (40 * t) v₀ ∩ BadF5 (40 * t) v₂).card = 0)
    (h12 : (BadF5 (40 * t) v₁ ∩ BadF5 (40 * t) v₂).card = 0)
    (hcover : BadF5 (40 * t) v₀ ∪ BadF5 (40 * t) v₁
      ∪ BadF5 (40 * t) v₂ = Finset.range (40 * t)) :
    False := by
  have h := primitive_disjoint_cover_descent_odd (40 * t) t
    (Nat.mul_pos (by norm_num) ht0) ht (dvd_mul_left t 40) hprim
    h01 h02 h12 hcover
  have hdiv : (40 * t) / t = 40 := by
    rw [Nat.mul_comm 40 t]; exact Nat.mul_div_cancel_left 40 ht0
  rw [hdiv] at h
  exact no_primitive_disjoint_cover_40 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end LonelyRunner
