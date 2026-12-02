/-
# Lonely Runner — k=4 半程平移与 V4 配对（里程碑 11，K4-1d 的可形式化部分）

对应进展-11.md §1：里程碑 10 观察 O2（`W` 偶带重叠失败 `4 ∣ R`）
的机制分析。逐项层面，本文件落**两偶杀手对**的完整 mod 4 公式：
偶杀手的坏集在半程平移 `m ↦ (m + W/2) % W` 下不变（`W·v ≡ 0
(mod 2W)`），与反射 `ρ` 合成 Klein 四元群 V4；先按 `ρ` 轨道折半
（`|A| = 2|B|`），再在轨道集 `B ⊆ range (W/2)` 上用 `W/2` 层反射
（里程碑 9/10 的配对引理）数 `τ̄` 不动点——`W ≡ 2 (mod 4)` 时唯一
候选不动点 `m₀ = (W/2−1)/2` 被偶杀手 `v` 杀 ⟺ `4 ∣ v`，`4 ∣ W`
时无不动点。探针 `notes/probe_m11.py` A2：6,566 个两偶对全量
核对，公式违例 0。含奇杀手的对与三重项的 mod 4 位不在本机制
射程内（卡点 K4-1d-L，进展-11 §1.3）。
-/

import LonelyRunner.K4Odd

namespace LonelyRunner

open Finset

/-- **半程平移不变性**：`W` 偶、`v` 偶时 `BadF5 W v` 在
`m ↦ (m + W/2) % W` 下不变（平移使 `(2m+1)·v` 的剩余增加
`W·v = (v/2)·(2W) ≡ 0 (mod 2W)`）。 -/
theorem badF5_half_add_mem {W v m : ℕ} (hW : 0 < W) (hWe : Even W) (hv : Even v)
    (hm : m < W) : ((m + W / 2) % W ∈ BadF5 W v) ↔ (m ∈ BadF5 W v) := by
  obtain ⟨n, hn⟩ := hWe
  obtain ⟨u, hu⟩ := hv
  have hW2 : W = 2 * n := by omega
  have hdiv : W / 2 = n := by omega
  have hv2 : v = 2 * u := by omega
  have htau : (m + W / 2) % W = if m < n then m + n else m - n := by
    rw [hdiv, hW2]
    by_cases hmn : m < n
    · rw [if_pos hmn, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hmn]
      have e : m + n = (m - n) + 1 * (2 * n) := by omega
      rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [htau, mem_badF5, mem_badF5]
  by_cases hmn : m < n
  · rw [if_pos hmn]
    have hres : ((2 * (m + n) + 1) * v) % (2 * W) = ((2 * m + 1) * v) % (2 * W) := by
      have e : (2 * (m + n) + 1) * v = (2 * m + 1) * v + u * (2 * W) := by
        rw [hv2, hW2]; ring
      rw [e, Nat.add_mul_mod_self_right]
    rw [hres]
    constructor
    · rintro ⟨-, hb⟩; exact ⟨hm, hb⟩
    · rintro ⟨-, hb⟩; exact ⟨by omega, hb⟩
  · rw [if_neg hmn]
    have hres : ((2 * (m - n) + 1) * v) % (2 * W) = ((2 * m + 1) * v) % (2 * W) := by
      have hsub : 2 * (m - n) + 1 = (2 * m + 1) - 2 * n := by omega
      have e : (2 * m + 1) * v = (2 * (m - n) + 1) * v + u * (2 * W) := by
        rw [hsub, Nat.sub_mul]
        have h1 : 2 * n * v = u * (2 * W) := by rw [hv2, hW2]; ring
        have h2 : 2 * n * v ≤ (2 * m + 1) * v :=
          Nat.mul_le_mul_right v (by omega)
        omega
      rw [e, Nat.add_mul_mod_self_right]
    rw [hres]
    constructor
    · rintro ⟨-, hb⟩; exact ⟨hm, hb⟩
    · rintro ⟨-, hb⟩; exact ⟨by omega, hb⟩

/-- **半程点判据**：`W` 偶、`W/2` 奇（即 `W ≡ 2 (mod 4)`）时，
`ρτ` 不动点 `m₀ = (W/2−1)/2`（`2m₀+1 = W/2`）被偶杀手 `v` 杀
⟺ `4 ∣ v`（剩余 `(W/2)·v % (2W) = W·(v/2) % (2W)` 在 `v/2` 偶时
为 0、奇时为 `W`，后者 `5W < 2W` 不成立）。探针 A2 全量核对。 -/
theorem half_mem_badF5_iff {W v : ℕ} (hWpos : 0 < W) (hWe : Even W)
    (hW2 : Odd (W / 2)) (hv : Even v) :
    ((W / 2 - 1) / 2 ∈ BadF5 W v) ↔ 4 ∣ v := by
  obtain ⟨n, hn⟩ := hWe
  obtain ⟨t, ht⟩ := hW2
  obtain ⟨u, hu⟩ := hv
  have hdiv : W / 2 = n := by omega
  rw [hdiv] at ht
  have hm0 : (W / 2 - 1) / 2 = t := by omega
  have hv2 : v = 2 * u := by omega
  have hW2' : W = 2 * n := by omega
  have hmod : ∀ u : ℕ, (W * u) % (2 * W) = if u % 2 = 0 then 0 else W := by
    intro u
    rcases Nat.even_or_odd u with hev | hodd
    · obtain ⟨q, hq⟩ := hev
      rw [if_pos (by omega : u % 2 = 0)]
      have h1 : W * u = (2 * W) * q := by rw [hq]; ring
      rw [h1, Nat.mul_mod_right]
    · obtain ⟨q, hq⟩ := hodd
      rw [if_neg (by omega : ¬ u % 2 = 0)]
      have h1 : W * u = W + (2 * W) * q := by rw [hq]; ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : W < 2 * W)]
  have hres : ((2 * t + 1) * v) % (2 * W) = if u % 2 = 0 then 0 else W := by
    have e : (2 * t + 1) * v = W * u := by
      have h2m : 2 * t + 1 = n := by omega
      rw [h2m, hv2, hW2']; ring
    rw [e]; exact hmod u
  rw [hm0, mem_badF5, hres]
  constructor
  · rintro ⟨-, hb⟩
    by_cases hu2 : u % 2 = 0
    · exact ⟨u / 2, by omega⟩
    · exfalso
      rw [if_neg hu2] at hb
      unfold badCond5 at hb
      have hmin : min W (2 * W - W) = W := by
        have h1 : 2 * W - W = W := by omega
        rw [h1, min_self]
      rw [hmin] at hb; omega
  · intro h4
    obtain ⟨c, hc⟩ := h4
    have hu2 : u % 2 = 0 := by omega
    rw [if_pos hu2]
    refine ⟨by omega, ?_⟩
    unfold badCond5
    rw [Nat.sub_zero, min_eq_left (Nat.zero_le _)]
    omega

/-- **反射轨道折半（等式形）**：`W` 偶时反射封闭集 `A` 的基数恰为
其反射轨道集 `A.image (min · (W−1−·))` 基数的 2 倍
（`card_even_of_reflect_closed` 的等式版，纤维恒为 2 元对）。 -/
theorem card_eq_two_mul_image_reflect {W : ℕ} (hW : Even W) (hWpos : 0 < W)
    (A : Finset ℕ) (hsub : ∀ m ∈ A, m < W) (hrefl : ∀ m ∈ A, W - 1 - m ∈ A) :
    A.card = 2 * (A.image (fun m => min m (W - 1 - m))).card := by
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
  calc A.card = ∑ x ∈ A.image f, (A.filter (fun m => f m = x)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _x ∈ A.image f, 2 := Finset.sum_congr rfl hfiber
    _ = 2 * (A.image f).card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]; ring

/-- **两偶杀手对的 mod 4 公式（K4-1d 的 V4 层）**：`W` 偶、
`v₀, v₁` 皆偶时两两重叠 `Ω₀₁ % 4 = 2` ⟺ `W ≡ 2 (mod 4)` 且
`4 ∣ v₀, v₁`，否则 `Ω₀₁ % 4 = 0`。机制：交集 `A` 在反射 `ρ` 与
半程平移 `τ` 下不变（V4）；`ρ` 轨道集 `B ⊆ range (W/2)` 在
`x ↦ W/2−1−x` 下封闭，其基数奇偶由 `τ̄` 不动点 `m₀` 决定
（里程碑 9/10 配对引理在 `W/2` 层的复用）。探针 A2：6,566 对
全量核对，违例 0。 -/
theorem overlap5_mod_four_of_even_even {W v₀ v₁ : ℕ} (hWpos : 0 < W)
    (hWe : Even W) (hv₀ : Even v₀) (hv₁ : Even v₁) :
    ((BadF5 W v₀ ∩ BadF5 W v₁).card) % 4
      = if (W % 4 = 2 ∧ 4 ∣ v₀ ∧ 4 ∣ v₁) then 2 else 0 := by
  classical
  set A := BadF5 W v₀ ∩ BadF5 W v₁ with hA
  set f : ℕ → ℕ := fun m => min m (W - 1 - m) with hf
  set B := A.image f with hB
  have hAsub : ∀ m ∈ A, m < W := by
    intro m hm
    rw [hA, Finset.mem_inter, mem_badF5] at hm
    exact hm.1.1
  have hArefl : ∀ m ∈ A, W - 1 - m ∈ A := by
    intro m hm
    rw [hA, Finset.mem_inter] at hm
    have hmW : m < W := (mem_badF5.mp hm.1).1
    rw [hA, Finset.mem_inter]
    exact ⟨(badF5_reflect_mem hWpos hmW).mpr hm.1,
      (badF5_reflect_mem hWpos hmW).mpr hm.2⟩
  have hcardA : A.card = 2 * B.card :=
    card_eq_two_mul_image_reflect hWe hWpos A hAsub hArefl
  have hBmem : ∀ x ∈ B, x ∈ A ∧ x < W / 2 := by
    intro x hx
    rw [hB, Finset.mem_image] at hx
    obtain ⟨m, hmA, rfl⟩ := hx
    have hmW : m < W := hAsub m hmA
    have h1 : min m (W - 1 - m) ∈ A := by
      rcases min_choice m (W - 1 - m) with h | h
      · rw [h]; exact hmA
      · rw [h]; exact hArefl m hmA
    have h2 : min m (W - 1 - m) < W / 2 := by
      obtain ⟨n, hn⟩ := hWe
      have hdiv : W / 2 = n := by omega
      have hle1 : min m (W - 1 - m) ≤ m := min_le_left _ _
      have hle2 : min m (W - 1 - m) ≤ W - 1 - m := min_le_right _ _
      omega
    exact ⟨h1, h2⟩
  have hBsub : ∀ x ∈ B, x < W / 2 := fun x hx => (hBmem x hx).2
  have hBrefl : ∀ x ∈ B, W / 2 - 1 - x ∈ B := by
    intro x hx
    obtain ⟨hxA, hxlt⟩ := hBmem x hx
    have hxW : x < W := hAsub x hxA
    have htau_mem : ∀ (v : ℕ), Even v → x ∈ BadF5 W v → x + W / 2 ∈ BadF5 W v := by
      intro v hv hxB
      have hlt : x + W / 2 < W := by
        obtain ⟨n, hn⟩ := hWe
        have hdiv : W / 2 = n := by omega
        omega
      have h := (badF5_half_add_mem hWpos hWe hv hxW).mpr hxB
      rwa [Nat.mod_eq_of_lt hlt] at h
    have hx2A : x + W / 2 ∈ A := by
      rw [hA, Finset.mem_inter] at hxA
      rw [hA, Finset.mem_inter]
      exact ⟨htau_mem v₀ hv₀ hxA.1, htau_mem v₁ hv₁ hxA.2⟩
    have hfx2 : f (x + W / 2) = W / 2 - 1 - x := by
      show min (x + W / 2) (W - 1 - (x + W / 2)) = W / 2 - 1 - x
      obtain ⟨n, hn⟩ := hWe
      have hdiv : W / 2 = n := by omega
      have e : W - 1 - (x + W / 2) = W / 2 - 1 - x := by omega
      rw [e]
      exact min_eq_right (by omega)
    rw [hB, Finset.mem_image]
    exact ⟨x + W / 2, hx2A, hfx2⟩
  have hWe' : Even W := hWe
  obtain ⟨n, hn⟩ := hWe
  have hdiv : W / 2 = n := by omega
  rcases Nat.even_or_odd n with hnE | hnO
  · -- `4 ∣ W`：`B` 在 `W/2` 层反射下无不动点，`|B|` 为偶，`|A| ≡ 0 (mod 4)`
    have hBeven : Even B.card := by
      by_cases hn0 : n = 0
      · exfalso; omega
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        refine card_even_of_reflect_closed hnE hnpos B ?_ ?_
        · intro x hx
          have h1 := hBsub x hx
          omega
        · intro x hx
          have h1 := hBrefl x hx
          rwa [hdiv] at h1
    obtain ⟨k, hk⟩ := hBeven
    have hW4 : W % 4 = 0 := by
      obtain ⟨k2, hk2⟩ := hnE
      omega
    rw [if_neg (by rintro ⟨h, -, -⟩; omega)]
    omega
  · -- `W ≡ 2 (mod 4)`：`|B| % 2` 由不动点 `m₀ = (n−1)/2` 的成员资格决定
    have hBmod : B.card % 2 = if (n - 1) / 2 ∈ B then 1 else 0 := by
      refine card_mod_two_of_reflect_closed_odd hnO B ?_ ?_
      · intro x hx
        have h1 := hBsub x hx
        omega
      · intro x hx
        have h1 := hBrefl x hx
        rwa [hdiv] at h1
    have hm0B : (n - 1) / 2 ∈ B ↔ (n - 1) / 2 ∈ A := by
      constructor
      · intro h; exact (hBmem _ h).1
      · intro h
        rw [hB, Finset.mem_image]
        refine ⟨(n - 1) / 2, h, ?_⟩
        show min ((n - 1) / 2) (W - 1 - (n - 1) / 2) = (n - 1) / 2
        obtain ⟨k, hk⟩ := hnO
        have h1 : W - 1 - (n - 1) / 2 = (n - 1) / 2 + n := by omega
        rw [h1]
        exact min_eq_left (by omega)
    have hpt : (W / 2 - 1) / 2 = (n - 1) / 2 := by rw [hdiv]
    have hodd : Odd (W / 2) := by rwa [hdiv]
    have hm0A : (n - 1) / 2 ∈ A ↔ (4 ∣ v₀ ∧ 4 ∣ v₁) := by
      rw [hA, Finset.mem_inter]
      constructor
      · intro h
        exact ⟨(half_mem_badF5_iff hWpos hWe' hodd hv₀).mp (by rw [hpt]; exact h.1),
          (half_mem_badF5_iff hWpos hWe' hodd hv₁).mp (by rw [hpt]; exact h.2)⟩
      · intro h
        exact ⟨(by rw [← hpt]; exact (half_mem_badF5_iff hWpos hWe' hodd hv₀).mpr h.1),
          (by rw [← hpt]; exact (half_mem_badF5_iff hWpos hWe' hodd hv₁).mpr h.2)⟩
    have hW4 : W % 4 = 2 := by
      obtain ⟨k, hk⟩ := hnO
      omega
    by_cases h4 : 4 ∣ v₀ ∧ 4 ∣ v₁
    · rw [if_pos ⟨hW4, h4⟩]
      have h1 : B.card % 2 = 1 := by
        rw [hBmod, if_pos (hm0B.mpr (hm0A.mpr h4))]
      omega
    · rw [if_neg (fun h => h4 h.2)]
      have h1 : B.card % 2 = 0 := by
        rw [hBmod, if_neg (fun hmem => h4 (hm0A.mp (hm0B.mp hmem)))]
      omega

end LonelyRunner
