/-
# Lonely Runner — k=4 反射奇偶性层（里程碑 9，K4-1 的 W 偶间隙）

对应进展-09.md：探针（`notes/probe_m9.py`，`w₃ ≤ 45` 全量 81,653 例）
发现失败方程在 `W` 偶支有 mod 10 间隙——`W` 偶时反射
`m ↦ W − 1 − m` 无不动点，每个两两/三重重叠基数皆为偶数
（自检 S2：0 违例），故对径失败迫使 `10 ∣ (W + Σᵢ gᵢ·e5Ofᵢ)`。
本文件把 k=3 的 F5 机制（`Counting.badF_reflect_mem` /
`bad_overlap_even`）移植到 N=5：反射保持 `BadF5` 成员资格、
反射封闭有限集在 `W` 偶时基数为偶（通用配对引理）、
两两与三重重叠的偶性、以及失败方程的 mod 10 必要条件。
`W` 奇支反射有不动点 `(W−1)/2`，本机制在此断开（进展-09 §3）。
-/

import LonelyRunner.K4Main

namespace LonelyRunner

open Finset

/-- 反射 `s ↦ M − s`（模 `M`）保持 `badCond5`（`Counting.badCond_sub_mod`
的 N=5 版，逐字同构）。 -/
theorem badCond5_sub_mod {M s : ℕ} (hs : s ≤ M) (hM : 0 < M) :
    badCond5 M ((M - s) % M) ↔ badCond5 M s := by
  by_cases hs0 : s = 0
  · subst hs0
    simp only [Nat.sub_zero, Nat.mod_self]
  · have h1 : (M - s) % M = M - s := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    show (5 * min (M - s) (M - (M - s)) < M) ↔ (5 * min s (M - s) < M)
    rw [Nat.sub_sub_self hs, min_comm]

/-- 反射 `m ↦ W − 1 − m` 保持 `BadF5` 成员资格
（`Counting.badF_reflect_mem` 的 N=5 版）。 -/
theorem badF5_reflect_mem {W v m : ℕ} (hW : 0 < W) (hm : m < W) :
    (W - 1 - m ∈ BadF5 W v) ↔ (m ∈ BadF5 W v) := by
  have hu : 2 * (W - 1 - m) + 1 = 2 * W - (2 * m + 1) := by omega
  rw [mem_badF5, mem_badF5]
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨hm, ?_⟩
    rw [hu, hmod_reflect (by omega : 2 * m + 1 < 2 * W)] at hb
    exact (badCond5_sub_mod (le_of_lt (Nat.mod_lt _ (by omega : 0 < 2 * W)))
      (by omega : 0 < 2 * W)).mp hb
  · rintro ⟨-, hb⟩
    refine ⟨by omega, ?_⟩
    rw [hu, hmod_reflect (by omega : 2 * m + 1 < 2 * W)]
    exact (badCond5_sub_mod (le_of_lt (Nat.mod_lt _ (by omega : 0 < 2 * W)))
      (by omega : 0 < 2 * W)).mpr hb

/-- **反射配对引理（通用）**：`W` 偶时，`Finset.range W` 内的反射封闭
有限集基数为偶——纤维 `min m (W−1−m)` 的每个纤维恰为无不动点对
`{m, W−1−m}`（`Counting.bad_overlap_even` 的机制抽象）。 -/
theorem card_even_of_reflect_closed {W : ℕ} (hW : Even W) (hWpos : 0 < W)
    (A : Finset ℕ) (hsub : ∀ m ∈ A, m < W) (hrefl : ∀ m ∈ A, W - 1 - m ∈ A) :
    Even A.card := by
  classical
  set f : ℕ → ℕ := fun m => min m (W - 1 - m) with hf
  have hmaps : Set.MapsTo f ↑A ↑(A.image f) := by
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
  have hfiber : ∀ x ∈ A.image f, (A.filter (fun m => f m = x)).card = 2 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨m, hmA, rfl⟩ := hx
    have hmW : m < W := hsub m hmA
    have hne : m ≠ W - 1 - m := by
      obtain ⟨k, hk⟩ := hW
      intro hcon
      omega
    have hfiber_set : A.filter (fun y => f y = f m) = {m, W - 1 - m} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hyA, hyf⟩
        have hyW : y < W := hsub y hyA
        have hyf' : min y (W - 1 - y) = min m (W - 1 - m) := hyf
        have e1 := min_choice y (W - 1 - y)
        have e2 := min_choice m (W - 1 - m)
        omega
      · rintro (rfl | rfl)
        · exact ⟨hmA, rfl⟩
        · refine ⟨hrefl m hmA, ?_⟩
          show min (W - 1 - m) (W - 1 - (W - 1 - m)) = min m (W - 1 - m)
          rw [Nat.sub_sub_self (by omega : m ≤ W - 1), min_comm]
    rw [hfiber_set, Finset.card_pair hne]
  refine ⟨(A.image f).card, ?_⟩
  calc A.card = ∑ x ∈ A.image f, (A.filter (fun m => f m = x)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _x ∈ A.image f, 2 := Finset.sum_congr rfl hfiber
    _ = (A.image f).card + (A.image f).card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]; ring

/-- **F5 的 N=5 版（两两）**：`W` 偶时两两重叠 `Ωᵢⱼ` 为偶数
（反射无不动点）。探针自检 S2：`w₃ ≤ 45` 全量 0 违例。 -/
theorem overlap5_even_of_even {W v₀ v₁ : ℕ} (hW : Even W) :
    Even ((BadF5 W v₀ ∩ BadF5 W v₁).card) := by
  by_cases hW0 : W = 0
  · subst hW0
    exact ⟨0, by simp [BadF5]⟩
  · have hWpos : 0 < W := Nat.pos_of_ne_zero hW0
    refine card_even_of_reflect_closed hW hWpos _ ?_ ?_
    · intro m hm
      rw [Finset.mem_inter, mem_badF5] at hm
      exact hm.1.1
    · intro m hm
      rw [Finset.mem_inter] at hm
      have hmW : m < W := (mem_badF5.mp hm.1).1
      rw [Finset.mem_inter]
      exact ⟨(badF5_reflect_mem hWpos hmW).mpr hm.1,
        (badF5_reflect_mem hWpos hmW).mpr hm.2⟩

/-- **F5 的 N=5 版（三重）**：`W` 偶时三重重叠 `Ω₀₁₂` 为偶数。 -/
theorem overlap5_triple_even_of_even {W v₀ v₁ v₂ : ℕ} (hW : Even W) :
    Even ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card) := by
  by_cases hW0 : W = 0
  · subst hW0
    exact ⟨0, by simp [BadF5]⟩
  · have hWpos : 0 < W := Nat.pos_of_ne_zero hW0
    refine card_even_of_reflect_closed hW hWpos _ ?_ ?_
    · intro m hm
      rw [Finset.mem_inter, Finset.mem_inter, mem_badF5] at hm
      exact hm.1.1.1
    · intro m hm
      rw [Finset.mem_inter, Finset.mem_inter] at hm
      have hmW : m < W := (mem_badF5.mp hm.1.1).1
      rw [Finset.mem_inter, Finset.mem_inter]
      exact ⟨⟨(badF5_reflect_mem hWpos hmW).mpr hm.1.1,
          (badF5_reflect_mem hWpos hmW).mpr hm.1.2⟩,
        (badF5_reflect_mem hWpos hmW).mpr hm.2⟩

/-- **K4-1 的 W 偶间隙（失败方程的 mod 10 必要条件）**：`W` 偶且对径
失败（`K4FailEq`）时 `10 ∣ (W + Σᵢ gᵢ·e5Ofᵢ)`——失败方程左端
`5·(ΣΩᵢⱼ − Ω₀₁₂)` 中每个重叠皆为偶数。等价地：`W` 偶且
`W + Σᵢ gᵢ·e5Ofᵢ ≢ 0 (mod 10)` 的构型上对径族不失败。
探针核对：`w₃ ≤ 45` 的 W 偶失败例 664 例 `ΣgE5 mod 10` 全为 0。 -/
theorem fail_ten_dvd_of_even {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (hEven : Even W)
    (hEq : K4FailEq W v₀ v₁ v₂) :
    (10 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
      + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂ := by
  obtain ⟨a, ha⟩ := overlap5_even_of_even (v₀ := v₀) (v₁ := v₁) hEven
  obtain ⟨b, hb⟩ := overlap5_even_of_even (v₀ := v₀) (v₁ := v₂) hEven
  obtain ⟨c, hc⟩ := overlap5_even_of_even (v₀ := v₁) (v₁ := v₂) hEven
  obtain ⟨d, hd⟩ := overlap5_triple_even_of_even (v₀ := v₀) (v₁ := v₁)
    (v₂ := v₂) hEven
  have ha' : ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ) = a + a := by exact_mod_cast ha
  have hb' : ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ) = b + b := by exact_mod_cast hb
  have hc' : ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) = c + c := by exact_mod_cast hc
  have hd' : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ) = d + d := by
    exact_mod_cast hd
  unfold K4FailEq at hEq
  omega

end LonelyRunner
