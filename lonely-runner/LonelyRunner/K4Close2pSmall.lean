/-
# Lonely Runner — k=4 原始不交覆盖层 2p 小素数的类型关闭（里程碑 31）

对应进展-31.md §3：层 W = 2p（p ≥ 11 素数）在 p ≥ 31 时由
K4TwoP 的算术引理关闭；小素数 p ∈ {11, 13, 17, 19, 23, 29}
逐层以单截面类型路线（K4TypesQ，q = p，约化层为 2）关闭：
每层逐杀手类型恰 6 种，完备性与类型层无解都由内核 `decide`
核查（类型表由探针提出、内核逐 v 验证）。陈述中 W 写作
`2 * p` 字面形，以便与 K4TwoP 的组装逐字对接。
-/

import LonelyRunner.K4TypesQ

namespace LonelyRunner

/-- W = 22 的逐杀手类型表（q = 11 截面）。 -/
def types22 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 11), (0, 0, 22), (40, 0, 1), (40, 0, 2), (50, 2, 2), (110, 2, 22)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w22_types_mem : (List.range (2 * (2 * 11))).all
    (fun v => decide (typeOfQ (2 * 11) 11 v ∈ types22)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w22_types_sum : ∀ t ∈ types22, ∀ u ∈ types22, ∀ w ∈ types22,
    t.1 + u.1 + w.1 = 5 * (2 * 11) → t.2.1 + u.2.1 + w.2.1 = (2 * 11) / 11 →
    Nat.gcd (2 * 11) (Nat.gcd t.2.2 (Nat.gcd u.2.2 w.2.2)) = 1 → False := by
  decide

/-- 层 W = 2·11：原始不交覆盖不存在。 -/
theorem no_primitive_disjoint_cover_22 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2 * 11) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2 * 11) v₀ ∩ BadF5 (2 * 11) v₁).card = 0)
    (h02 : (BadF5 (2 * 11) v₀ ∩ BadF5 (2 * 11) v₂).card = 0)
    (h12 : (BadF5 (2 * 11) v₁ ∩ BadF5 (2 * 11) v₂).card = 0)
    (hcover : BadF5 (2 * 11) v₀ ∪ BadF5 (2 * 11) v₁ ∪ BadF5 (2 * 11) v₂
      = Finset.range (2 * 11)) :
    False :=
  no_primitive_disjoint_cover_of_typesQ (W := 2 * 11) (q := 11) (by norm_num)
    ⟨5, rfl⟩ (by norm_num) types22 w22_types_mem w22_types_sum
    hprim h01 h02 h12 hcover

/-- W = 26 的逐杀手类型表（q = 13 截面）。 -/
def types26 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 13), (0, 0, 26), (50, 0, 1), (50, 2, 2), (60, 0, 2), (130, 2, 26)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w26_types_mem : (List.range (2 * (2 * 13))).all
    (fun v => decide (typeOfQ (2 * 13) 13 v ∈ types26)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w26_types_sum : ∀ t ∈ types26, ∀ u ∈ types26, ∀ w ∈ types26,
    t.1 + u.1 + w.1 = 5 * (2 * 13) → t.2.1 + u.2.1 + w.2.1 = (2 * 13) / 13 →
    Nat.gcd (2 * 13) (Nat.gcd t.2.2 (Nat.gcd u.2.2 w.2.2)) = 1 → False := by
  decide

/-- 层 W = 2·13：原始不交覆盖不存在。 -/
theorem no_primitive_disjoint_cover_26 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2 * 13) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2 * 13) v₀ ∩ BadF5 (2 * 13) v₁).card = 0)
    (h02 : (BadF5 (2 * 13) v₀ ∩ BadF5 (2 * 13) v₂).card = 0)
    (h12 : (BadF5 (2 * 13) v₁ ∩ BadF5 (2 * 13) v₂).card = 0)
    (hcover : BadF5 (2 * 13) v₀ ∪ BadF5 (2 * 13) v₁ ∪ BadF5 (2 * 13) v₂
      = Finset.range (2 * 13)) :
    False :=
  no_primitive_disjoint_cover_of_typesQ (W := 2 * 13) (q := 13) (by norm_num)
    ⟨6, rfl⟩ (by norm_num) types26 w26_types_mem w26_types_sum
    hprim h01 h02 h12 hcover

/-- W = 34 的逐杀手类型表（q = 17 截面）。 -/
def types34 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 17), (0, 0, 34), (60, 0, 2), (70, 0, 1), (70, 2, 2), (170, 2, 34)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w34_types_mem : (List.range (2 * (2 * 17))).all
    (fun v => decide (typeOfQ (2 * 17) 17 v ∈ types34)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w34_types_sum : ∀ t ∈ types34, ∀ u ∈ types34, ∀ w ∈ types34,
    t.1 + u.1 + w.1 = 5 * (2 * 17) → t.2.1 + u.2.1 + w.2.1 = (2 * 17) / 17 →
    Nat.gcd (2 * 17) (Nat.gcd t.2.2 (Nat.gcd u.2.2 w.2.2)) = 1 → False := by
  decide

/-- 层 W = 2·17：原始不交覆盖不存在。 -/
theorem no_primitive_disjoint_cover_34 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2 * 17) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2 * 17) v₀ ∩ BadF5 (2 * 17) v₁).card = 0)
    (h02 : (BadF5 (2 * 17) v₀ ∩ BadF5 (2 * 17) v₂).card = 0)
    (h12 : (BadF5 (2 * 17) v₁ ∩ BadF5 (2 * 17) v₂).card = 0)
    (hcover : BadF5 (2 * 17) v₀ ∪ BadF5 (2 * 17) v₁ ∪ BadF5 (2 * 17) v₂
      = Finset.range (2 * 17)) :
    False :=
  no_primitive_disjoint_cover_of_typesQ (W := 2 * 17) (q := 17) (by norm_num)
    ⟨8, rfl⟩ (by norm_num) types34 w34_types_mem w34_types_sum
    hprim h01 h02 h12 hcover

/-- W = 38 的逐杀手类型表（q = 19 截面）。 -/
def types38 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 19), (0, 0, 38), (70, 2, 2), (80, 0, 1), (80, 0, 2), (190, 2, 38)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w38_types_mem : (List.range (2 * (2 * 19))).all
    (fun v => decide (typeOfQ (2 * 19) 19 v ∈ types38)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w38_types_sum : ∀ t ∈ types38, ∀ u ∈ types38, ∀ w ∈ types38,
    t.1 + u.1 + w.1 = 5 * (2 * 19) → t.2.1 + u.2.1 + w.2.1 = (2 * 19) / 19 →
    Nat.gcd (2 * 19) (Nat.gcd t.2.2 (Nat.gcd u.2.2 w.2.2)) = 1 → False := by
  decide

/-- 层 W = 2·19：原始不交覆盖不存在。 -/
theorem no_primitive_disjoint_cover_38 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2 * 19) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2 * 19) v₀ ∩ BadF5 (2 * 19) v₁).card = 0)
    (h02 : (BadF5 (2 * 19) v₀ ∩ BadF5 (2 * 19) v₂).card = 0)
    (h12 : (BadF5 (2 * 19) v₁ ∩ BadF5 (2 * 19) v₂).card = 0)
    (hcover : BadF5 (2 * 19) v₀ ∪ BadF5 (2 * 19) v₁ ∪ BadF5 (2 * 19) v₂
      = Finset.range (2 * 19)) :
    False :=
  no_primitive_disjoint_cover_of_typesQ (W := 2 * 19) (q := 19) (by norm_num)
    ⟨9, rfl⟩ (by norm_num) types38 w38_types_mem w38_types_sum
    hprim h01 h02 h12 hcover

/-- W = 46 的逐杀手类型表（q = 23 截面）。 -/
def types46 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 23), (0, 0, 46), (90, 0, 1), (90, 2, 2), (100, 0, 2), (230, 2, 46)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w46_types_mem : (List.range (2 * (2 * 23))).all
    (fun v => decide (typeOfQ (2 * 23) 23 v ∈ types46)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w46_types_sum : ∀ t ∈ types46, ∀ u ∈ types46, ∀ w ∈ types46,
    t.1 + u.1 + w.1 = 5 * (2 * 23) → t.2.1 + u.2.1 + w.2.1 = (2 * 23) / 23 →
    Nat.gcd (2 * 23) (Nat.gcd t.2.2 (Nat.gcd u.2.2 w.2.2)) = 1 → False := by
  decide

/-- 层 W = 2·23：原始不交覆盖不存在。 -/
theorem no_primitive_disjoint_cover_46 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2 * 23) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2 * 23) v₀ ∩ BadF5 (2 * 23) v₁).card = 0)
    (h02 : (BadF5 (2 * 23) v₀ ∩ BadF5 (2 * 23) v₂).card = 0)
    (h12 : (BadF5 (2 * 23) v₁ ∩ BadF5 (2 * 23) v₂).card = 0)
    (hcover : BadF5 (2 * 23) v₀ ∪ BadF5 (2 * 23) v₁ ∪ BadF5 (2 * 23) v₂
      = Finset.range (2 * 23)) :
    False :=
  no_primitive_disjoint_cover_of_typesQ (W := 2 * 23) (q := 23) (by norm_num)
    ⟨11, rfl⟩ (by norm_num) types46 w46_types_mem w46_types_sum
    hprim h01 h02 h12 hcover

/-- W = 58 的逐杀手类型表（q = 29 截面）。 -/
def types58 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 29), (0, 0, 58), (110, 2, 2), (120, 0, 1), (120, 0, 2), (290, 2, 58)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w58_types_mem : (List.range (2 * (2 * 29))).all
    (fun v => decide (typeOfQ (2 * 29) 29 v ∈ types58)) = true := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w58_types_sum : ∀ t ∈ types58, ∀ u ∈ types58, ∀ w ∈ types58,
    t.1 + u.1 + w.1 = 5 * (2 * 29) → t.2.1 + u.2.1 + w.2.1 = (2 * 29) / 29 →
    Nat.gcd (2 * 29) (Nat.gcd t.2.2 (Nat.gcd u.2.2 w.2.2)) = 1 → False := by
  decide

/-- 层 W = 2·29：原始不交覆盖不存在。 -/
theorem no_primitive_disjoint_cover_58 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2 * 29) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2 * 29) v₀ ∩ BadF5 (2 * 29) v₁).card = 0)
    (h02 : (BadF5 (2 * 29) v₀ ∩ BadF5 (2 * 29) v₂).card = 0)
    (h12 : (BadF5 (2 * 29) v₁ ∩ BadF5 (2 * 29) v₂).card = 0)
    (hcover : BadF5 (2 * 29) v₀ ∪ BadF5 (2 * 29) v₁ ∪ BadF5 (2 * 29) v₂
      = Finset.range (2 * 29)) :
    False :=
  no_primitive_disjoint_cover_of_typesQ (W := 2 * 29) (q := 29) (by norm_num)
    ⟨14, rfl⟩ (by norm_num) types58 w58_types_mem w58_types_sum
    hprim h01 h02 h12 hcover

end LonelyRunner
