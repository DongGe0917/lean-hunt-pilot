/-
# Lonely Runner — k=4 单素数截面类型组装（里程碑 31）

M23 的类型路线（`typeOf`，K4Sect）同时记录 5-截面与 3-截面，
其模不变性 `typeOf_mod` 需要 `3 ∣ W ∧ 5 ∣ W`，对 W = 40、50
（3 ∤ W）与层 2p（5 ∤ 2p）不可用。本文件给出**单截面变体**：
类型只记录一个奇素数截面 `q ∣ W` 的约化计数，组装定理
`no_primitive_disjoint_cover_of_typesQ` 与原定理同构（筛 +
q-截面 + 原始性三条和条件）。应用于：W = 40、50（q = 5，
类 C 截面）与层 W = 2p 的小素数（q = p，约化层为 2）。
类型表由探针提出、由内核 `decide` 逐代表元核查完备性，
不信任探针。
-/

import LonelyRunner.K4Sect

namespace LonelyRunner

/-- 单截面逐杀手类型：`(5·|BadF5 W v|, |Bset5 (W/q) v|, gcd v W)`。 -/
def typeOfQ (W q v : ℕ) : ℕ × ℕ × ℕ :=
  (5 * (BadF5 W v).card, (Bset5 (W / q) v).card, Nat.gcd v W)

/-- 单截面类型只依赖杀手 mod `2W`（只需 `q ∣ W`）。 -/
theorem typeOfQ_mod {W q v : ℕ} (hq : q ∣ W) :
    typeOfQ W q (v % (2 * W)) = typeOfQ W q v := by
  unfold typeOfQ
  rw [badF5_mod_eq, bset5_mod_eq hq, gcd_mod_two_mul]

/-- **单截面类型组装定理**：若逐杀手类型表 `L` 经核查完备且
`L` 上无三元组满足两条和条件（筛 + q-截面）+ 原始性，则 W
无原始不交覆盖。和条件来自：筛（Σ|Bad| = W）与 q-截面分划
（`sum_bset5_card_eq_of_disjoint_cover_p`）。 -/
theorem no_primitive_disjoint_cover_of_typesQ {W q : ℕ} (hW : 0 < W)
    (hq : Odd q) (hqW : q ∣ W)
    (L : List (ℕ × ℕ × ℕ))
    (hmem : (List.range (2 * W)).all (fun v => decide (typeOfQ W q v ∈ L)) = true)
    (hsum : ∀ t ∈ L, ∀ u ∈ L, ∀ w ∈ L,
      t.1 + u.1 + w.1 = 5 * W → t.2.1 + u.2.1 + w.2.1 = W / q →
      Nat.gcd W (Nat.gcd t.2.2 (Nat.gcd u.2.2 w.2.2)) = 1 → False)
    {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hcover : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    False := by
  classical
  have hdisj : ∀ {a b : ℕ}, (BadF5 W a ∩ BadF5 W b).card = 0 →
      Disjoint (BadF5 W a) (BadF5 W b) := by
    intro a b hab
    rw [Finset.card_eq_zero] at hab
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have hmi : m ∈ BadF5 W a ∩ BadF5 W b := Finset.mem_inter.mpr ⟨hm1, hm2⟩
    rw [hab] at hmi
    exact Finset.notMem_empty m hmi
  have hsumcards : (BadF5 W v₀).card + (BadF5 W v₁).card
      + (BadF5 W v₂).card = W := by
    have hunion := congrArg Finset.card hcover
    rw [Finset.card_range] at hunion
    have e1 : (BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂).card
        = (BadF5 W v₀ ∪ BadF5 W v₁).card + (BadF5 W v₂).card :=
      Finset.card_union_of_disjoint (disjoint_sup_left.mpr ⟨hdisj h02, hdisj h12⟩)
    have e2 : (BadF5 W v₀ ∪ BadF5 W v₁).card
        = (BadF5 W v₀).card + (BadF5 W v₁).card :=
      Finset.card_union_of_disjoint (hdisj h01)
    omega
  have hqsum := sum_bset5_card_eq_of_disjoint_cover_p hq hW hqW h01 h02 h12 hcover
  have ht0 : typeOfQ W q v₀ ∈ L := by
    have h : decide (typeOfQ W q (v₀ % (2 * W)) ∈ L) = true :=
      List.all_eq_true.mp hmem _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [typeOfQ_mod hqW] at h
    exact of_decide_eq_true h
  have ht1 : typeOfQ W q v₁ ∈ L := by
    have h : decide (typeOfQ W q (v₁ % (2 * W)) ∈ L) = true :=
      List.all_eq_true.mp hmem _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [typeOfQ_mod hqW] at h
    exact of_decide_eq_true h
  have ht2 : typeOfQ W q v₂ ∈ L := by
    have h : decide (typeOfQ W q (v₂ % (2 * W)) ∈ L) = true :=
      List.all_eq_true.mp hmem _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [typeOfQ_mod hqW] at h
    exact of_decide_eq_true h
  refine hsum _ ht0 _ ht1 _ ht2 ?_ ?_ ?_
  · show (typeOfQ W q v₀).1 + (typeOfQ W q v₁).1 + (typeOfQ W q v₂).1 = 5 * W
    have e0 : (typeOfQ W q v₀).1 = 5 * (BadF5 W v₀).card := rfl
    have e1 : (typeOfQ W q v₁).1 = 5 * (BadF5 W v₁).card := rfl
    have e2 : (typeOfQ W q v₂).1 = 5 * (BadF5 W v₂).card := rfl
    omega
  · show (typeOfQ W q v₀).2.1 + (typeOfQ W q v₁).2.1
      + (typeOfQ W q v₂).2.1 = W / q
    have e0 : (typeOfQ W q v₀).2.1 = (Bset5 (W / q) v₀).card := rfl
    have e1 : (typeOfQ W q v₁).2.1 = (Bset5 (W / q) v₁).card := rfl
    have e2 : (typeOfQ W q v₂).2.1 = (Bset5 (W / q) v₂).card := rfl
    omega
  · show Nat.gcd W (Nat.gcd (typeOfQ W q v₀).2.2
      (Nat.gcd (typeOfQ W q v₁).2.2 (typeOfQ W q v₂).2.2)) = 1
    have e0 : (typeOfQ W q v₀).2.2 = Nat.gcd v₀ W := rfl
    have e1 : (typeOfQ W q v₁).2.2 = Nat.gcd v₁ W := rfl
    have e2 : (typeOfQ W q v₂).2.2 = Nat.gcd v₂ W := rfl
    rw [e0, e1, e2, ← gcd_gcd_subst]
    exact hprim

end LonelyRunner
