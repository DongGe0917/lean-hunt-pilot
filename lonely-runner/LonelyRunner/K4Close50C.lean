/-
# Lonely Runner — k=4 原始不交覆盖 W₀ = 50 的单截面类型关闭（里程碑 31）

对应进展-31.md §2：层 50 是 P-C 的 a = 1 ∧ 25 ∣ s 门控分支
（W₀ = 2s、s 奇、25 ∣ s ⟺ W₀ = 50t、t 奇）的下降原子——经奇
下降（d = t）落到 50。`wCheckB 50` 的内核 `decide` 在 8 GiB
盒子上 OOM（M30 并行批实测 219 s 后 exit 137），本文件走单
截面类型路线（K4TypesQ，q = 5 类 C 截面）：逐杀手类型只有
9 种，完备性与类型层无解都由内核 `decide` 核查。
-/

import LonelyRunner.K4TypesQ
import LonelyRunner.K4Descent

namespace LonelyRunner

/-- W₀ = 50 的逐杀手类型表（单截面版：`(5·|BadF5|, |Bset5 10 v|, gcd)`）。 -/
def types50 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 25), (0, 0, 50), (50, 10, 10), (90, 2, 2), (100, 0, 5),
   (100, 0, 10), (100, 4, 1), (100, 4, 2), (250, 10, 50)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型表完备：每个代表元的类型都在表中（内核 `decide` 核查）。 -/
theorem w50_types_mem : (List.range (2 * 50)).all
    (fun v => decide (typeOfQ 50 5 v ∈ types50)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- 类型层无解：表中无三元组满足两条和条件 + 原始性（内核 `decide`）。 -/
theorem w50_types_sum : ∀ t ∈ types50, ∀ u ∈ types50, ∀ w ∈ types50,
    t.1 + u.1 + w.1 = 5 * 50 → t.2.1 + u.2.1 + w.2.1 = 50 / 5 →
    Nat.gcd 50 (Nat.gcd t.2.2 (Nat.gcd u.2.2 w.2.2)) = 1 → False := by
  decide

/-- **K4-4c-P-C-H50 关闭**：原始不交覆盖在 W₀ = 50 不存在。 -/
theorem no_primitive_disjoint_cover_50 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 50 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 50 v₀ ∩ BadF5 50 v₁).card = 0)
    (h02 : (BadF5 50 v₀ ∩ BadF5 50 v₂).card = 0)
    (h12 : (BadF5 50 v₁ ∩ BadF5 50 v₂).card = 0)
    (hcover : BadF5 50 v₀ ∪ BadF5 50 v₁ ∪ BadF5 50 v₂ = Finset.range 50) :
    False :=
  no_primitive_disjoint_cover_of_typesQ (W := 50) (q := 5) (by norm_num)
    ⟨2, rfl⟩ (by norm_num) types50 w50_types_mem w50_types_sum
    hprim h01 h02 h12 hcover

/-- **组装推论（50 的奇数倍）**：W₀ = 50·t（t 奇）无原始不交
覆盖——下降到本文件关闭的 W₀ = 50。此即 P-C 的 a = 1 ∧ 25 ∣ s
门控族（W₀ = 2s、25 ∣ s ⟺ W₀ = 50t、t 奇）。 -/
theorem no_primitive_disjoint_cover_50_mul_odd {t v₀ v₁ v₂ : ℕ}
    (ht : Odd t) (ht0 : 0 < t)
    (hprim : Nat.gcd (50 * t) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (50 * t) v₀ ∩ BadF5 (50 * t) v₁).card = 0)
    (h02 : (BadF5 (50 * t) v₀ ∩ BadF5 (50 * t) v₂).card = 0)
    (h12 : (BadF5 (50 * t) v₁ ∩ BadF5 (50 * t) v₂).card = 0)
    (hcover : BadF5 (50 * t) v₀ ∪ BadF5 (50 * t) v₁
      ∪ BadF5 (50 * t) v₂ = Finset.range (50 * t)) :
    False := by
  have h := primitive_disjoint_cover_descent_odd (50 * t) t
    (Nat.mul_pos (by norm_num) ht0) ht (dvd_mul_left t 50) hprim
    h01 h02 h12 hcover
  have hdiv : (50 * t) / t = 50 := by
    rw [Nat.mul_comm 50 t]; exact Nat.mul_div_cancel_left 50 ht0
  rw [hdiv] at h
  exact no_primitive_disjoint_cover_50 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end LonelyRunner
