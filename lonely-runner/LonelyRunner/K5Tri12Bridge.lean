/-
# Lonely Runner — k=5 B3（W=12）有限核查：Bool 桥与类型完备性（里程碑 50）

对应进展-50.md §3：`K5Tri12Def.lean` 的 Bool 谓词与 Finset 命题
之间的桥，及核查的装配构件：

- `badRep12_eq_true_iff`：Bool 坏性 ⟺ `BadF6 12` 成员；
- `cntB12_eq_ind`：覆盖次数 = 成员指示和；
- `one_le_cntB12_iff` / `three_le_cntB12_iff` / `cntB12_eq_four_iff`：
  逐点计数与并/三重交/四重交成员的等价；
- `covB12_eq_true_iff` / `triB12_eq_true_iff` / `quadB12_eq_true_iff`：
  三个 Bool 谓词与覆盖 / `tripSum6` / `quadCard6` 的等价；
- `typeCover12_eq`（内核核查）+ `exists_rep_of_calib12`：
  每个口径剩余类与某个类型代表元同型；
- `calib12_of_maximal`：正性 + 锚极大性 ⟹ 剩余类满足口径；
- `badF6_twelve_mod72` / `badG6_twelve_mod72`：坏集只依赖速度 mod 72。
-/

import LonelyRunner.K5Tri12Def
import LonelyRunner.K5PinD

namespace LonelyRunner

open Finset

/-! ## Bool 坏性桥与逐点计数 -/

/-- Bool 坏性 ⟺ `BadF6 12` 成员资格（`badRep6_eq_true_iff` 的 W=12 版）。 -/
theorem badRep12_eq_true_iff {v m : ℕ} (hm : m < 12) :
    badRep12 v m = true ↔ m ∈ BadF6 12 v := by
  rw [mem_badF6]
  constructor
  · intro h
    have h' : badCond6 (2 * 12) (((2 * m + 1) * v) % (2 * 12)) := by
      simpa [badRep12] using h
    exact ⟨hm, h'⟩
  · intro h
    have h' : badCond6 (2 * 12) (((2 * m + 1) * v) % (2 * 12)) := h.2
    simpa [badRep12] using h'

private theorem ind12_eq {x m : ℕ} (hm : m < 12) :
    (if badRep12 x m then 1 else 0)
      = (if m ∈ BadF6 12 x then 1 else 0) := by
  by_cases h : m ∈ BadF6 12 x
  · rw [if_pos h, if_pos ((badRep12_eq_true_iff hm).mpr h)]
  · rw [if_neg h, if_neg (fun hb => h ((badRep12_eq_true_iff hm).mp hb))]

private theorem ind12_le_one {x m : ℕ} :
    (if m ∈ BadF6 12 x then (1 : ℕ) else 0) ≤ 1 := by
  by_cases h : m ∈ BadF6 12 x
  · rw [if_pos h]
  · rw [if_neg h]; exact Nat.zero_le 1

/-- 覆盖次数 = 四名杀手的成员指示之和。 -/
theorem cntB12_eq_ind {a b c d m : ℕ} (hm : m < 12) :
    cntB12 a b c d m = (if m ∈ BadF6 12 a then 1 else 0)
      + (if m ∈ BadF6 12 b then 1 else 0)
      + (if m ∈ BadF6 12 c then 1 else 0)
      + (if m ∈ BadF6 12 d then 1 else 0) := by
  unfold cntB12
  rw [ind12_eq hm, ind12_eq hm, ind12_eq hm, ind12_eq hm]

/-- 逐点：被 ≥1 名杀手覆盖 ⟺ 在四坏集并集内。 -/
theorem one_le_cntB12_iff {a b c d m : ℕ} (hm : m < 12) :
    1 ≤ cntB12 a b c d m ↔
      m ∈ BadF6 12 a ∪ BadF6 12 b ∪ BadF6 12 c ∪ BadF6 12 d := by
  rw [cntB12_eq_ind hm]
  simp only [Finset.mem_union]
  constructor
  · intro h
    by_cases hA : m ∈ BadF6 12 a <;> by_cases hB : m ∈ BadF6 12 b <;>
      by_cases hC : m ∈ BadF6 12 c <;> by_cases hD : m ∈ BadF6 12 d <;>
      simp only [hA, hB, hC, hD, if_true, if_false] at h ⊢ <;>
      first | tauto | omega
  · intro h
    rcases h with ((hA | hB) | hC) | hD
    · rw [if_pos hA]; omega
    · rw [if_pos hB]; omega
    · rw [if_pos hC]; omega
    · rw [if_pos hD]; omega

/-- 逐点：被 ≥3 名杀手覆盖 ⟺ 在某个三重交内。 -/
theorem three_le_cntB12_iff {a b c d m : ℕ} (hm : m < 12) :
    3 ≤ cntB12 a b c d m ↔
      m ∈ BadF6 12 a ∩ BadF6 12 b ∩ BadF6 12 c
      ∨ m ∈ BadF6 12 a ∩ BadF6 12 b ∩ BadF6 12 d
      ∨ m ∈ BadF6 12 a ∩ BadF6 12 c ∩ BadF6 12 d
      ∨ m ∈ BadF6 12 b ∩ BadF6 12 c ∩ BadF6 12 d := by
  rw [cntB12_eq_ind hm]
  simp only [Finset.mem_inter]
  constructor
  · intro h
    by_cases hA : m ∈ BadF6 12 a <;> by_cases hB : m ∈ BadF6 12 b <;>
      by_cases hC : m ∈ BadF6 12 c <;> by_cases hD : m ∈ BadF6 12 d <;>
      simp only [hA, hB, hC, hD, if_true, if_false] at h ⊢ <;>
      first | tauto | omega
  · intro h
    have b1 := ind12_le_one (x := a) (m := m)
    have b2 := ind12_le_one (x := b) (m := m)
    have b3 := ind12_le_one (x := c) (m := m)
    have b4 := ind12_le_one (x := d) (m := m)
    rcases h with hA | hB | hC | hD
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hA
      rw [if_pos h1, if_pos h2, if_pos h3]; omega
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hB
      rw [if_pos h1, if_pos h2, if_pos h3]; omega
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hC
      rw [if_pos h1, if_pos h2, if_pos h3]; omega
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hD
      rw [if_pos h1, if_pos h2, if_pos h3]; omega

/-- 逐点：被 4 名杀手覆盖 ⟺ 在四重交内。 -/
theorem cntB12_eq_four_iff {a b c d m : ℕ} (hm : m < 12) :
    cntB12 a b c d m = 4 ↔
      m ∈ BadF6 12 a ∩ BadF6 12 b ∩ BadF6 12 c ∩ BadF6 12 d := by
  rw [cntB12_eq_ind hm]
  simp only [Finset.mem_inter]
  constructor
  · intro h
    by_cases hA : m ∈ BadF6 12 a <;> by_cases hB : m ∈ BadF6 12 b <;>
      by_cases hC : m ∈ BadF6 12 c <;> by_cases hD : m ∈ BadF6 12 d <;>
      simp only [hA, hB, hC, hD, if_true, if_false] at h ⊢ <;>
      first | tauto | omega
  · intro h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4]

/-! ## 三个 Bool 谓词的桥 -/

/-- Bool 覆盖 ⟺ 四坏集并集 = `range 12`（`cover6B_eq_true_iff` 的 W=12 版）。 -/
theorem covB12_eq_true_iff {a b c d : ℕ} :
    covB12 a b c d = true ↔
      BadF6 12 a ∪ BadF6 12 b ∪ BadF6 12 c ∪ BadF6 12 d = Finset.range 12 := by
  constructor
  · intro h
    have hall : ∀ m < 12, 1 ≤ cntB12 a b c d m := by
      intro m hm
      have h' : (List.range 12).all (fun m => 1 ≤ cntB12 a b c d m) = true := h
      exact of_decide_eq_true (List.all_eq_true.mp h' m (List.mem_range.mpr hm))
    ext m
    simp only [Finset.mem_range]
    constructor
    · intro hm
      rcases Finset.mem_union.mp hm with h1 | h1
      · rcases Finset.mem_union.mp h1 with h2 | h2
        · rcases Finset.mem_union.mp h2 with h3 | h3
          · exact (mem_badF6.mp h3).1
          · exact (mem_badF6.mp h3).1
        · exact (mem_badF6.mp h2).1
      · exact (mem_badF6.mp h1).1
    · intro hm
      exact (one_le_cntB12_iff hm).mp (hall m hm)
  · intro h
    have h' : (List.range 12).all (fun m => 1 ≤ cntB12 a b c d m) = true := by
      rw [List.all_eq_true]
      intro m hm
      rw [List.mem_range] at hm
      have hmem : m ∈ Finset.range 12 := Finset.mem_range.mpr hm
      rw [← h] at hmem
      simpa using (one_le_cntB12_iff hm).mpr hmem
    exact h'

/-- Bool 三重 ⟺ `1 ≤ tripSum6`。 -/
theorem triB12_eq_true_iff {a b c d : ℕ} :
    triB12 a b c d = true ↔ 1 ≤ tripSum6 12 a b c d := by
  constructor
  · intro h
    have h' : (List.range 12).any (fun m => 3 ≤ cntB12 a b c d m) = true := h
    obtain ⟨m, hm12, hmc⟩ := List.any_eq_true.mp h'
    rw [List.mem_range] at hm12
    have htri := (three_le_cntB12_iff hm12).mp (of_decide_eq_true hmc)
    unfold tripSum6
    rcases htri with h1 | h1 | h1 | h1
    · have := Finset.card_pos.mpr ⟨m, h1⟩; omega
    · have := Finset.card_pos.mpr ⟨m, h1⟩; omega
    · have := Finset.card_pos.mpr ⟨m, h1⟩; omega
    · have := Finset.card_pos.mpr ⟨m, h1⟩; omega
  · intro h
    have h' : (List.range 12).any (fun m => 3 ≤ cntB12 a b c d m) = true := by
      rw [List.any_eq_true]
      unfold tripSum6 at h
      have hge : 1 ≤ (BadF6 12 a ∩ BadF6 12 b ∩ BadF6 12 c).card
          ∨ 1 ≤ (BadF6 12 a ∩ BadF6 12 b ∩ BadF6 12 d).card
          ∨ 1 ≤ (BadF6 12 a ∩ BadF6 12 c ∩ BadF6 12 d).card
          ∨ 1 ≤ (BadF6 12 b ∩ BadF6 12 c ∩ BadF6 12 d).card := by omega
      rcases hge with h1 | h1 | h1 | h1
      · obtain ⟨m, hm⟩ := Finset.card_pos.mp h1
        exact ⟨m, List.mem_range.mpr (mem_badF6.mp
          (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1,
          (by simpa using (three_le_cntB12_iff (mem_badF6.mp
            (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1).mpr (Or.inl hm))⟩
      · obtain ⟨m, hm⟩ := Finset.card_pos.mp h1
        exact ⟨m, List.mem_range.mpr (mem_badF6.mp
          (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1,
          (by simpa using (three_le_cntB12_iff (mem_badF6.mp
            (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1).mpr (Or.inr (Or.inl hm)))⟩
      · obtain ⟨m, hm⟩ := Finset.card_pos.mp h1
        exact ⟨m, List.mem_range.mpr (mem_badF6.mp
          (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1,
          (by simpa using (three_le_cntB12_iff (mem_badF6.mp
            (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1).mpr (Or.inr (Or.inr (Or.inl hm))))⟩
      · obtain ⟨m, hm⟩ := Finset.card_pos.mp h1
        exact ⟨m, List.mem_range.mpr (mem_badF6.mp
          (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1,
          (by simpa using (three_le_cntB12_iff (mem_badF6.mp
            (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1).mpr (Or.inr (Or.inr (Or.inr hm))))⟩
    exact h'

/-- Bool 四重 ⟺ `1 ≤ quadCard6`。 -/
theorem quadB12_eq_true_iff {a b c d : ℕ} :
    quadB12 a b c d = true ↔ 1 ≤ quadCard6 12 a b c d := by
  constructor
  · intro h
    have h' : (List.range 12).any (fun m => cntB12 a b c d m = 4) = true := h
    obtain ⟨m, hm12, hmc⟩ := List.any_eq_true.mp h'
    rw [List.mem_range] at hm12
    have hq := (cntB12_eq_four_iff hm12).mp (of_decide_eq_true hmc)
    unfold quadCard6
    have := Finset.card_pos.mpr ⟨m, hq⟩
    omega
  · intro h
    have h' : (List.range 12).any (fun m => cntB12 a b c d m = 4) = true := by
      rw [List.any_eq_true]
      unfold quadCard6 at h
      obtain ⟨m, hm⟩ := Finset.card_pos.mp h
      exact ⟨m, List.mem_range.mpr (mem_badF6.mp
        (Finset.mem_inter.mp (Finset.mem_inter.mp
          (Finset.mem_inter.mp hm).1).1).1).1,
        (by simpa using (cntB12_eq_four_iff (mem_badF6.mp
          (Finset.mem_inter.mp (Finset.mem_inter.mp
            (Finset.mem_inter.mp hm).1).1).1).1).mpr hm)⟩
    exact h'

/-! ## 类型完备性与口径 -/

/- **类型完备性核查**：每个口径剩余类与某个代表元同型（内核判定；
探针 `probe_m50` Part B：口径剩余类 61 个、类型恰 31 种）。 -/
set_option maxHeartbeats 0 in
theorem typeCover12_eq : typeCover12 = true := by decide

/-- 口径剩余类的同型代表元存在性（`typeCover12_eq` 的展开）。 -/
theorem exists_rep_of_calib12 {r : ℕ} (hr : r < 72) (hc : calib12 r = true) :
    ∃ r' ∈ repTri12, BadF6 12 r' = BadF6 12 r ∧ badG6 12 r' = badG6 12 r := by
  have h : (List.range 72).all (fun r => !calib12 r || repTri12.any (fun r' =>
      decide (BadF6 12 r' = BadF6 12 r ∧ badG6 12 r' = badG6 12 r))) = true :=
    typeCover12_eq
  have h1 := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  simp only [hc, Bool.not_true, Bool.false_or] at h1
  obtain ⟨r', hr'mem, hr'dec⟩ := List.any_eq_true.mp h1
  exact ⟨r', hr'mem, of_decide_eq_true hr'dec⟩

/-- 正性 + 锚极大性 ⟹ 剩余类满足核查口径 `calib12`
（`calib6_of_maximal` 的 W=12 版；极大性取严格形 `x < 12`）。 -/
theorem calib12_of_maximal {x : ℕ} (hx : 0 < x) (hmax : 6 ∣ x → x < 12) :
    calib12 (x % 72) = true := by
  have hmod6 : (x % 72) % 6 = x % 6 := Nat.mod_mod_of_dvd x (by norm_num)
  unfold calib12
  rw [decide_eq_true_eq]
  by_cases h6 : 6 ∣ x
  · right
    have hx6 : x = 6 := by
      have hlt := hmax h6
      omega
    rw [hx6]
  · left
    rw [hmod6]
    exact fun h => h6 (Nat.dvd_of_mod_eq_zero h)

/-! ## mod 72 不变性 -/

/-- **`BadF6 12` 的 mod 72 不变性**：`BadF6 12 (v % 72) = BadF6 12 v`
（经 mod 24：坏性模数 `2·12 = 24 ∣ 72`；`K5PinD` 的 `hBad` 同款）。 -/
theorem badF6_twelve_mod72 {v : ℕ} : BadF6 12 (v % 72) = BadF6 12 v := by
  have e1 : BadF6 12 ((v % 72) % (2 * 12)) = BadF6 12 (v % 72) := badF6_mod
  have e2 : BadF6 12 (v % (2 * 12)) = BadF6 12 v := badF6_mod
  have hmod : (v % 72) % (2 * 12) = v % (2 * 12) :=
    Nat.mod_mod_of_dvd v (by norm_num)
  rw [hmod] at e1
  exact e1.symm.trans e2

/-- **`badG6 12` 的 mod 72 不变性**：`badG6 12 (v % 72) = badG6 12 v`
（`badG6_mod` 在 `6·12 = 72` 的实例）。 -/
theorem badG6_twelve_mod72 {v : ℕ} : badG6 12 (v % 72) = badG6 12 v := by
  have h72 : (72 : ℕ) = 6 * 12 := rfl
  rw [h72]
  exact badG6_mod

end LonelyRunner
