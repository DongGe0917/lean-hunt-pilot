/-
# Lonely Runner — k=4 支 (i) 二阶层（W 奇反射劈分与二阶间隙，里程碑 18）

对应进展-18.md。里程碑 10 的 W 奇间隙 `fail_odd_gap` 把支 (i)
钉在 `10 ∣ (W + ΣgE5) − 5f`（`f = pairParity5`）。本文件给出
二阶结构：反射 `m ↦ W−1−m` 把每个反射封闭集劈成「半线部分
的两倍 + 不动点贡献」（`card_split_of_reflect_closed`），覆盖
在半线上的容斥给出精确恒等式
`Σᵢ HBᵢ − (W−1)/2 = ΣPᵢⱼ − P₀₁₂`
（`half_line_inclusion_exclusion`，HB 为半线坏点数、P 为半线
重叠数），与失败方程联立得**二阶恒等式**
`W + ΣgE5 − 5f = 10·(Σᵢ HBᵢ − (W−1)/2)`
（`fail_odd_second_order`）；其 mod 20 推论
（`fail_odd_twenty_dvd`）把支 (i) 的第二比特钉死为单杀手
数据 `oddPsi5`——第二比特不存在与杀手奇偶/类型数据无关的
自由度。半线坏点数另有闭式 `halfBad5_eq`
（`2·HB + killPar = g·|Bpat5|`，与 `bpat5_card_closed` 联立
即由 `(W', v' % 2, g)` 决定）。探针 `notes/probe_m18.py`
（w₃ ≤ 65，本地与 dgnew 双跑 md5 一致）逐例核对：恒等式
违例 0；支 (i) 全量 735 例的 e 型分类见进展-18。
-/

import LonelyRunner.K4Odd

namespace LonelyRunner

open Finset

/-- 半线坏点数：不动点 `(W−1)/2` 以下（`m < (W−1)/2`）的
坏点个数。反射劈分给出 `|BadF5 W v| = 2·HB + [v 偶]`。 -/
def halfBad5 (W v : ℕ) : ℕ :=
  (BadF5 W v ∩ Finset.range ((W - 1) / 2)).card

/-- 支 (i) 的二阶比特：`Q % 2`，其中
`Q = Σᵢ HBᵢ − (W−1)/2` 只依赖单杀手数据（半线坏点数）。 -/
def oddPsi5 (W v₀ v₁ v₂ : ℕ) : ℤ :=
  (((halfBad5 W v₀ : ℤ) + (halfBad5 W v₁ : ℤ) + (halfBad5 W v₂ : ℤ))
    - (((W - 1) / 2 : ℕ) : ℤ)) % 2

/-- **反射劈分引理**：`W` 奇时，`range W` 内的反射封闭集
`A` 的基数 = 半线部分（`m < (W−1)/2`）基数的两倍 + 不动点
`(W−1)/2` 的成员指标。下半部分与其反射像不交且同基数，
不动点单独计数——里程碑 10 奇偶劈分（基数 mod 2）的精确版。 -/
theorem card_split_of_reflect_closed {W : ℕ} (hW : Odd W)
    (A : Finset ℕ) (hsub : ∀ m ∈ A, m < W)
    (hrefl : ∀ m ∈ A, W - 1 - m ∈ A) :
    A.card = 2 * (A ∩ Finset.range ((W - 1) / 2)).card
      + (if (W - 1) / 2 ∈ A then 1 else 0) := by
  obtain ⟨k, hk⟩ := hW
  have hWpos : 0 < W := by omega
  have hfix : W - 1 - (W - 1) / 2 = (W - 1) / 2 := by omega
  set L := A ∩ Finset.range ((W - 1) / 2) with hL
  set U := L.image (fun m => W - 1 - m) with hU
  set F := A ∩ {(W - 1) / 2} with hF
  have hUcard : U.card = L.card := by
    rw [hU, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have hab' : W - 1 - a = W - 1 - b := hab
    have haW : a < W := hsub a (Finset.mem_inter.mp (hL ▸ ha)).1
    have hbW : b < W := hsub b (Finset.mem_inter.mp (hL ▸ hb)).1
    omega
  have hFcard : F.card = (if (W - 1) / 2 ∈ A then 1 else 0) := by
    by_cases h : (W - 1) / 2 ∈ A
    · rw [if_pos h]
      have hFeq : F = {(W - 1) / 2} := by
        ext x
        simp only [hF, Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hx⟩
          exact hx
        · intro hx
          refine ⟨?_, hx⟩
          rw [hx]
          exact h
      rw [hFeq, Finset.card_singleton]
    · rw [if_neg h]
      have hFeq : F = ∅ := by
        ext x
        simp only [hF, Finset.mem_inter, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨hxA, rfl⟩
        exact h hxA
      rw [hFeq, Finset.card_empty]
  have hdisjLU : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro a haL haU
    have ha1 : a < (W - 1) / 2 :=
      Finset.mem_range.mp (Finset.mem_inter.mp (hL ▸ haL)).2
    rw [hU, Finset.mem_image] at haU
    obtain ⟨b, hbL, hb⟩ := haU
    have hb' : W - 1 - b = a := hb
    have hb1 : b < (W - 1) / 2 :=
      Finset.mem_range.mp (Finset.mem_inter.mp (hL ▸ hbL)).2
    have hbW : b < W := hsub b (Finset.mem_inter.mp (hL ▸ hbL)).1
    omega
  have hdisjLF : Disjoint (L ∪ U) F := by
    rw [Finset.disjoint_left]
    intro a ha haF
    have haF' : a ∈ A ∧ a = (W - 1) / 2 := by
      have h1 := (hF ▸ haF)
      exact ⟨(Finset.mem_inter.mp h1).1,
        Finset.mem_singleton.mp (Finset.mem_inter.mp h1).2⟩
    obtain ⟨-, rfl⟩ := haF'
    rw [Finset.mem_union] at ha
    rcases ha with haL | haU
    · have ha1 : (W - 1) / 2 < (W - 1) / 2 :=
        Finset.mem_range.mp (Finset.mem_inter.mp (hL ▸ haL)).2
      omega
    · rw [hU, Finset.mem_image] at haU
      obtain ⟨b, hbL, hb⟩ := haU
      have hb' : W - 1 - b = (W - 1) / 2 := hb
      have hb1 : b < (W - 1) / 2 :=
        Finset.mem_range.mp (Finset.mem_inter.mp (hL ▸ hbL)).2
      have hbW : b < W := hsub b (Finset.mem_inter.mp (hL ▸ hbL)).1
      omega
  have hunion : L ∪ U ∪ F = A := by
    apply Finset.Subset.antisymm
    · intro m hm
      rw [Finset.mem_union, Finset.mem_union] at hm
      rcases hm with (hm | hm) | hm
      · exact (Finset.mem_inter.mp (hL ▸ hm)).1
      · rw [hU, Finset.mem_image] at hm
        obtain ⟨b, hb, rfl⟩ := hm
        exact hrefl b (Finset.mem_inter.mp (hL ▸ hb)).1
      · exact (Finset.mem_inter.mp (hF ▸ hm)).1
    · intro m hmA
      have hmW : m < W := hsub m hmA
      rw [Finset.mem_union, Finset.mem_union]
      rcases lt_trichotomy m ((W - 1) / 2) with h | h | h
      · exact Or.inl (Or.inl (Finset.mem_inter.mpr
          ⟨hmA, Finset.mem_range.mpr h⟩))
      · exact Or.inr (Finset.mem_inter.mpr
          ⟨hmA, Finset.mem_singleton.mpr h⟩)
      · refine Or.inl (Or.inr ?_)
        rw [hU, Finset.mem_image]
        refine ⟨W - 1 - m, Finset.mem_inter.mpr
          ⟨hrefl m hmA, Finset.mem_range.mpr (by omega)⟩, ?_⟩
        show W - 1 - (W - 1 - m) = m
        omega
  have hcard : (L ∪ U ∪ F).card = L.card + U.card + F.card := by
    rw [Finset.card_union_of_disjoint hdisjLF,
      Finset.card_union_of_disjoint hdisjLU]
  rw [hunion] at hcard
  omega

/-- **坏集的反射劈分**：`|BadF5 W v| = 2·HB + [v 偶]`
（不动点被杀 ⟺ `v` 偶，里程碑 10 `fixed_mem_badF5_iff`）。 -/
theorem badF5_card_split {W v : ℕ} (hW : Odd W) :
    (BadF5 W v).card = 2 * halfBad5 W v + killPar v := by
  obtain ⟨k, hk⟩ := hW
  have hWpos : 0 < W := by omega
  have hgen := card_split_of_reflect_closed ⟨k, hk⟩ (BadF5 W v)
    (fun m hm => (mem_badF5.mp hm).1)
    (fun m hm => (badF5_reflect_mem hWpos (mem_badF5.mp hm).1).mpr hm)
  have hif : (if (W - 1) / 2 ∈ BadF5 W v then 1 else 0) = killPar v := by
    by_cases hev : Even v
    · rw [if_pos ((fixed_mem_badF5_iff ⟨k, hk⟩).mpr hev),
        killPar_eq_one_iff.mpr hev]
    · rw [if_neg (fun h => hev ((fixed_mem_badF5_iff ⟨k, hk⟩).mp h))]
      unfold killPar
      rw [if_neg (fun h => hev (Nat.even_iff.mpr h))]
  unfold halfBad5
  omega

/-- **半线坏点数的闭式**：`2·HB + [v 偶] = g·|Bpat5 W' v'|`
（`badF5_card_split` 与 `badF5_card_eq` 联立）；与
`bpat5_card_closed` 合用，HB 由 `(W', v' % 2, g)` 决定。 -/
theorem halfBad5_eq {W v : ℕ} (hW : 0 < W) (hOdd : Odd W) :
    2 * halfBad5 W v + killPar v
      = v.gcd W * (Bpat5 (W / v.gcd W) (v / v.gcd W)).card := by
  have h1 := badF5_card_split hOdd (v := v)
  have h2 := badF5_card_eq W v hW
  rw [← bpat5_card_eq] at h2
  omega

/-- **两两重叠的反射劈分**：`Ωᵢⱼ = 2·Pᵢⱼ + [vᵢ 偶][vⱼ 偶]`
（P 为半线重叠数）。 -/
theorem overlap5_card_split {W v₀ v₁ : ℕ} (hW : Odd W) :
    (BadF5 W v₀ ∩ BadF5 W v₁).card
      = 2 * ((BadF5 W v₀ ∩ BadF5 W v₁) ∩ Finset.range ((W - 1) / 2)).card
        + killPar v₀ * killPar v₁ := by
  obtain ⟨k, hk⟩ := hW
  have hWpos : 0 < W := by omega
  have hgen := card_split_of_reflect_closed ⟨k, hk⟩ (BadF5 W v₀ ∩ BadF5 W v₁)
    (fun m hm => (mem_badF5.mp (Finset.mem_inter.mp hm).1).1)
    (fun m hm => Finset.mem_inter.mpr
      ⟨(badF5_reflect_mem hWpos
          (mem_badF5.mp (Finset.mem_inter.mp hm).1).1).mpr
        (Finset.mem_inter.mp hm).1,
      (badF5_reflect_mem hWpos
          (mem_badF5.mp (Finset.mem_inter.mp hm).2).1).mpr
        (Finset.mem_inter.mp hm).2⟩)
  have hif : (if (W - 1) / 2 ∈ BadF5 W v₀ ∩ BadF5 W v₁ then 1 else 0)
      = killPar v₀ * killPar v₁ := by
    by_cases h : Even v₀ ∧ Even v₁
    · rw [if_pos (Finset.mem_inter.mpr
          ⟨(fixed_mem_badF5_iff ⟨k, hk⟩).mpr h.1,
            (fixed_mem_badF5_iff ⟨k, hk⟩).mpr h.2⟩),
        killPar_eq_one_iff.mpr h.1, killPar_eq_one_iff.mpr h.2]
    · rw [if_neg (fun hm => h
          ⟨(fixed_mem_badF5_iff ⟨k, hk⟩).mp (Finset.mem_inter.mp hm).1,
            (fixed_mem_badF5_iff ⟨k, hk⟩).mp (Finset.mem_inter.mp hm).2⟩)]
      rcases not_and_or.mp h with h0 | h1
      · have hz : killPar v₀ = 0 := by
          unfold killPar
          rw [if_neg (fun hh => h0 (Nat.even_iff.mpr hh))]
        rw [hz, Nat.zero_mul]
      · have hz : killPar v₁ = 0 := by
          unfold killPar
          rw [if_neg (fun hh => h1 (Nat.even_iff.mpr hh))]
        rw [hz, Nat.mul_zero]
  omega

/-- **三重重叠的反射劈分**：`Ω₀₁₂ = 2·P₀₁₂ + [v₀ 偶][v₁ 偶][v₂ 偶]`。 -/
theorem overlap5_triple_card_split {W v₀ v₁ v₂ : ℕ} (hW : Odd W) :
    (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card
      = 2 * ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
          ∩ Finset.range ((W - 1) / 2)).card
        + killPar v₀ * killPar v₁ * killPar v₂ := by
  obtain ⟨k, hk⟩ := hW
  have hWpos : 0 < W := by omega
  have hgen := card_split_of_reflect_closed ⟨k, hk⟩
    (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
    (fun m hm => (mem_badF5.mp
      (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1)
    (fun m hm => Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr
        ⟨(badF5_reflect_mem hWpos
            (mem_badF5.mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1).mpr
          (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1,
        (badF5_reflect_mem hWpos
            (mem_badF5.mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).2).1).mpr
          (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).2⟩,
      (badF5_reflect_mem hWpos
          (mem_badF5.mp (Finset.mem_inter.mp hm).2).1).mpr
        (Finset.mem_inter.mp hm).2⟩)
  have hif : (if (W - 1) / 2 ∈ BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂
        then 1 else 0)
      = killPar v₀ * killPar v₁ * killPar v₂ := by
    by_cases h : Even v₀ ∧ Even v₁ ∧ Even v₂
    · obtain ⟨h0, h1, h2⟩ := h
      rw [if_pos (Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨(fixed_mem_badF5_iff ⟨k, hk⟩).mpr h0,
            (fixed_mem_badF5_iff ⟨k, hk⟩).mpr h1⟩,
            (fixed_mem_badF5_iff ⟨k, hk⟩).mpr h2⟩),
        killPar_eq_one_iff.mpr h0, killPar_eq_one_iff.mpr h1,
        killPar_eq_one_iff.mpr h2]
    · rw [if_neg (fun hm => h
          ⟨(fixed_mem_badF5_iff ⟨k, hk⟩).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1,
            (fixed_mem_badF5_iff ⟨k, hk⟩).mp
              (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).2,
            (fixed_mem_badF5_iff ⟨k, hk⟩).mp (Finset.mem_inter.mp hm).2⟩)]
      have hz : killPar v₀ = 0 ∨ killPar v₁ = 0 ∨ killPar v₂ = 0 := by
        by_contra hcon
        push_neg at hcon
        obtain ⟨h0', h1', h2'⟩ := hcon
        have e0 : killPar v₀ = 1 := by
          have hle := killPar_le v₀; omega
        have e1 : killPar v₁ = 1 := by
          have hle := killPar_le v₁; omega
        have e2 : killPar v₂ = 1 := by
          have hle := killPar_le v₂; omega
        exact h ⟨killPar_eq_one_iff.mp e0, killPar_eq_one_iff.mp e1,
          killPar_eq_one_iff.mp e2⟩
      rcases hz with hz | hz | hz <;> rw [hz] <;> simp
  omega

/-- **半线容斥恒等式**：全覆盖时半线上的容斥给出
`Σᵢ HBᵢ + P₀₁₂ = (W−1)/2 + ΣPᵢⱼ`，即二阶量
`Q := Σᵢ HBᵢ − (W−1)/2` 等于半线重叠组合 `ΣPᵢⱼ − P₀₁₂`
——单杀手数据与重叠数据的同一量的两种读法。 -/
theorem half_line_inclusion_exclusion {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hOdd : Odd W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    halfBad5 W v₀ + halfBad5 W v₁ + halfBad5 W v₂
      + ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
          ∩ Finset.range ((W - 1) / 2)).card
    = (W - 1) / 2
      + (((BadF5 W v₀ ∩ BadF5 W v₁) ∩ Finset.range ((W - 1) / 2)).card
        + ((BadF5 W v₀ ∩ BadF5 W v₂) ∩ Finset.range ((W - 1) / 2)).card
        + ((BadF5 W v₁ ∩ BadF5 W v₂) ∩ Finset.range ((W - 1) / 2)).card) := by
  obtain ⟨k, hk⟩ := hOdd
  have hunion : (BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
        ∪ (BadF5 W v₁ ∩ Finset.range ((W - 1) / 2))
        ∪ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2))
      = Finset.range ((W - 1) / 2) := by
    apply Finset.Subset.antisymm
    · intro m hm
      rw [Finset.mem_union, Finset.mem_union] at hm
      rcases hm with (hm | hm) | hm
      · exact (Finset.mem_inter.mp hm).2
      · exact (Finset.mem_inter.mp hm).2
      · exact (Finset.mem_inter.mp hm).2
    · intro m hm
      have hlt : m < (W - 1) / 2 := Finset.mem_range.mp hm
      have hmem : m ∈ BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ := by
        rw [hcov]
        exact Finset.mem_range.mpr (by omega)
      rw [Finset.mem_union, Finset.mem_union] at hmem
      rw [Finset.mem_union, Finset.mem_union]
      rcases hmem with (h | h) | h
      · exact Or.inl (Or.inl (Finset.mem_inter.mpr ⟨h, hm⟩))
      · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨h, hm⟩))
      · exact Or.inr (Finset.mem_inter.mpr ⟨h, hm⟩)
  have hU : (((BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
        ∪ (BadF5 W v₁ ∩ Finset.range ((W - 1) / 2))
        ∪ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2))).card : ℤ)
      = ((halfBad5 W v₀ : ℤ) + (halfBad5 W v₁ : ℤ) + (halfBad5 W v₂ : ℤ))
        - ((((BadF5 W v₀ ∩ BadF5 W v₁)
              ∩ Finset.range ((W - 1) / 2)).card : ℤ)
          + (((BadF5 W v₀ ∩ BadF5 W v₂)
              ∩ Finset.range ((W - 1) / 2)).card : ℤ)
          + (((BadF5 W v₁ ∩ BadF5 W v₂)
              ∩ Finset.range ((W - 1) / 2)).card : ℤ))
        + (((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
            ∩ Finset.range ((W - 1) / 2)).card : ℤ) := by
    have c1 := Finset.card_union_add_card_inter
      ((BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
        ∪ (BadF5 W v₁ ∩ Finset.range ((W - 1) / 2)))
      (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2))
    have c2 := Finset.card_union_add_card_inter
      (BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
      (BadF5 W v₁ ∩ Finset.range ((W - 1) / 2))
    have c3 := Finset.card_union_add_card_inter
      ((BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
        ∩ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2)))
      ((BadF5 W v₁ ∩ Finset.range ((W - 1) / 2))
        ∩ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2)))
    have e1 : ((BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
          ∪ (BadF5 W v₁ ∩ Finset.range ((W - 1) / 2)))
        ∩ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2))
        = ((BadF5 W v₀ ∩ BadF5 W v₂) ∩ Finset.range ((W - 1) / 2))
          ∪ ((BadF5 W v₁ ∩ BadF5 W v₂) ∩ Finset.range ((W - 1) / 2)) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    have e2 : ((BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
          ∩ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2)))
        ∩ ((BadF5 W v₁ ∩ Finset.range ((W - 1) / 2))
          ∩ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2)))
        = (BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
          ∩ Finset.range ((W - 1) / 2) := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    have e0 : (BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
        ∩ (BadF5 W v₁ ∩ Finset.range ((W - 1) / 2))
        = (BadF5 W v₀ ∩ BadF5 W v₁) ∩ Finset.range ((W - 1) / 2) := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    have e0' : (BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
        ∩ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2))
        = (BadF5 W v₀ ∩ BadF5 W v₂) ∩ Finset.range ((W - 1) / 2) := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    have e0'' : (BadF5 W v₁ ∩ Finset.range ((W - 1) / 2))
        ∩ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2))
        = (BadF5 W v₁ ∩ BadF5 W v₂) ∩ Finset.range ((W - 1) / 2) := by
      ext x
      simp only [Finset.mem_inter]
      tauto
    rw [e1] at c1
    rw [e2] at c3
    rw [e0] at c2
    rw [e0'] at c3
    rw [e0''] at c3
    unfold halfBad5
    omega
  have hcard : (((BadF5 W v₀ ∩ Finset.range ((W - 1) / 2))
        ∪ (BadF5 W v₁ ∩ Finset.range ((W - 1) / 2))
        ∪ (BadF5 W v₂ ∩ Finset.range ((W - 1) / 2))).card : ℤ)
      = (((W - 1) / 2 : ℕ) : ℤ) := by
    rw [hunion, Finset.card_range]
  have hcast : ((halfBad5 W v₀ + halfBad5 W v₁ + halfBad5 W v₂
      + ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
          ∩ Finset.range ((W - 1) / 2)).card : ℕ) : ℤ)
    = (((W - 1) / 2
      + (((BadF5 W v₀ ∩ BadF5 W v₁) ∩ Finset.range ((W - 1) / 2)).card
        + ((BadF5 W v₀ ∩ BadF5 W v₂) ∩ Finset.range ((W - 1) / 2)).card
        + ((BadF5 W v₁ ∩ BadF5 W v₂)
            ∩ Finset.range ((W - 1) / 2)).card) : ℕ) : ℤ) := by
    push_cast
    omega
  exact_mod_cast hcast

/-- **支 (i) 的二阶恒等式**：`W` 奇且对径失败时
`W + Σᵢ gᵢ·e5Ofᵢ − 5f = 10·(Σᵢ HBᵢ − (W−1)/2)`——里程碑 10
奇间隙的精确版：间隙量 `(W + ΣgE5 − 5f)/10` 不是只被钉住
奇偶，而是等于半线单杀手数据的显式组合。探针
`notes/probe_m18.py` 全量核对（w₃ ≤ 65，违例 0）。 -/
theorem fail_odd_second_order {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hOdd : Odd W) (hEq : K4FailEq W v₀ v₁ v₂) :
    (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
      + (v₂.gcd W : ℤ) * e5Of W v₂ - 5 * pairParity5 v₀ v₁ v₂
    = 10 * (((halfBad5 W v₀ : ℤ) + (halfBad5 W v₁ : ℤ)
        + (halfBad5 W v₂ : ℤ)) - (((W - 1) / 2 : ℕ) : ℤ)) := by
  have hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W :=
    (antipodal5_fail_iff hW).mpr hEq
  have hie := half_line_inclusion_exclusion hW hOdd hcov
  have hb01 : ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ)
      = 2 * (((BadF5 W v₀ ∩ BadF5 W v₁)
            ∩ Finset.range ((W - 1) / 2)).card : ℤ)
        + (killPar v₀ : ℤ) * (killPar v₁ : ℤ) := by
    have h := overlap5_card_split hOdd (v₀ := v₀) (v₁ := v₁)
    have h' : ((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ)
        = ((2 * ((BadF5 W v₀ ∩ BadF5 W v₁)
              ∩ Finset.range ((W - 1) / 2)).card
            + killPar v₀ * killPar v₁ : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hb02 : ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ)
      = 2 * (((BadF5 W v₀ ∩ BadF5 W v₂)
            ∩ Finset.range ((W - 1) / 2)).card : ℤ)
        + (killPar v₀ : ℤ) * (killPar v₂ : ℤ) := by
    have h := overlap5_card_split hOdd (v₀ := v₀) (v₁ := v₂)
    have h' : ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ)
        = ((2 * ((BadF5 W v₀ ∩ BadF5 W v₂)
              ∩ Finset.range ((W - 1) / 2)).card
            + killPar v₀ * killPar v₂ : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hb12 : ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
      = 2 * (((BadF5 W v₁ ∩ BadF5 W v₂)
            ∩ Finset.range ((W - 1) / 2)).card : ℤ)
        + (killPar v₁ : ℤ) * (killPar v₂ : ℤ) := by
    have h := overlap5_card_split hOdd (v₀ := v₁) (v₁ := v₂)
    have h' : ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
        = ((2 * ((BadF5 W v₁ ∩ BadF5 W v₂)
              ∩ Finset.range ((W - 1) / 2)).card
            + killPar v₁ * killPar v₂ : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hb012 : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
      = 2 * (((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
            ∩ Finset.range ((W - 1) / 2)).card : ℤ)
        + (killPar v₀ : ℤ) * (killPar v₁ : ℤ) * (killPar v₂ : ℤ) := by
    have h := overlap5_triple_card_split hOdd (v₀ := v₀) (v₁ := v₁)
      (v₂ := v₂)
    have h' : ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
        = ((2 * ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂)
              ∩ Finset.range ((W - 1) / 2)).card
            + killPar v₀ * killPar v₁ * killPar v₂ : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  unfold K4FailEq at hEq
  unfold pairParity5
  omega

/-- **支 (i) 的二阶间隙（mod 20 形）**：`W` 奇且对径失败时
`20 ∣ (W + ΣgE5) − 5f − 10·ψ`，其中 `ψ = oddPsi5` 是二阶量
`Q = Σᵢ HBᵢ − (W−1)/2` 的奇偶，完全由单杀手数据决定。
这是 `fail_odd_gap`（mod 10）在二阶层的收窄：支 (i) 残余
由此被钉在显式同余类上（主定理 v9 的奇支）。 -/
theorem fail_odd_twenty_dvd {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hOdd : Odd W) (hEq : K4FailEq W v₀ v₁ v₂) :
    (20 : ℤ) ∣ (W : ℤ) + (v₀.gcd W : ℤ) * e5Of W v₀
      + (v₁.gcd W : ℤ) * e5Of W v₁ + (v₂.gcd W : ℤ) * e5Of W v₂
      - 5 * pairParity5 v₀ v₁ v₂ - 10 * oddPsi5 W v₀ v₁ v₂ := by
  have hX := fail_odd_second_order hW hOdd hEq
  have hmod : ∀ q : ℤ, q % 2 + 2 * (q / 2) = q := by
    intro q
    omega
  refine ⟨(((halfBad5 W v₀ : ℤ) + (halfBad5 W v₁ : ℤ)
      + (halfBad5 W v₂ : ℤ)) - (((W - 1) / 2 : ℕ) : ℤ)) / 2, ?_⟩
  unfold oddPsi5
  have hm := hmod (((halfBad5 W v₀ : ℤ) + (halfBad5 W v₁ : ℤ)
    + (halfBad5 W v₂ : ℤ)) - (((W - 1) / 2 : ℕ) : ℤ))
  omega

end LonelyRunner
