/-
# Lonely Runner — k=5 交叠残差的图样周期 / 缩放工具箱（里程碑 52）

对应进展-52.md。承接进展-50 §4 / 进展-51 §4 逐字登记的形式化
缺口：三条 W≥18 残差（`K5OvTriResid` / `K5OvQuadResid` /
`K5OvPairCarrResid`）的缩放约化路线所缺的「图样周期引理与
`tripSum6`/`quadCard6` 缩放等式」。本文件：

- **图样周期**（逐点）：`mem_badF6_mul`——`m < kW` 时
  `m ∈ BadF6 (kW) (kv) ⟺ m % W ∈ BadF6 W v`（机制：
  `((2m+1)·kv) % (2kW) = k·(((2m+1)v) % (2W))`，且右端只依赖
  `m % W`；探针 probe_m52 Part A 逐点核验 0 违例）；
- **基数缩放**：预像基数主引理 `card_eq_mul_of_mem_iff`
  （复用 M47 的 `card_filter_preimage_mod`）⟹ 单集 / 成对交 /
  三重交 / 四重交 / 并集的基数在提升下恰乘 `k`，进而
  `pairSum6` / `tripSum6` / `quadCard6` / `ovX6` 的缩放等式；
- **转移**：覆盖 ⟺ 、`K5UnionBound` ⟺（经 M47 的
  `badG6_union_card_mul`）、三分支 `K5OvTri` / `K5OvQuad` /
  `K5OvPairCarr` ⟺（载体经 `carrier_iff_badF6_empty` 化约到
  坏集为空、再经基数缩放）；
- **W=6 并集界抽出**：`union_bound_six_of_cover`——M49 的 B1
  核查（`exists_good_of_checkB1`）给出的网格孤独点即并集真
  子集于环境集 `{u < 36 : 6∤u}`（基数 30），故装配口径下
  W=6 的任意覆盖构型满足 `K5UnionBound`（与分支无关）；
- **约化装配**：`core_gcd_eq_one`（除以总 gcd 后的核心本原）
  + 约化主引理 `resid_of_prim_core`（核心按 `W' = 6 / 12 /
  6∣W'∧18≤W' / 其余` 四分，前两格由已证层放电、第三格归
  本原残差、第四格归核心残差）⟹ 三支约化定理
  `K5Ov{Tri,Quad,PairCarr}Resid_of_prim_core`：每条原残差
  （原文未动）由其本原残差与核心残差合取推出。新残差
  `K5Ov{Tri,Quad,PairCarr}ResidPrim` / `...ResidCore` 在本
  文件逐字登记（未证），与原残差的关系见进展-52 §4。
-/

import LonelyRunner.K5Ov12
import LonelyRunner.K5B1
import LonelyRunner.K5PinD

namespace LonelyRunner

open Finset

/-! ## 图样周期（逐点） -/

/-- **图样周期引理（逐点版）**：提升 `(W, v) ↦ (kW, kv)` 后，
指标 `m < kW` 的坏性只依赖图样 `m % W`：
`m ∈ BadF6 (kW) (kv) ⟺ m % W ∈ BadF6 W v`。 -/
theorem mem_badF6_mul {k W v m : ℕ} (hk : 0 < k) (hW : 0 < W) (hm : m < k * W) :
    m ∈ BadF6 (k * W) (k * v) ↔ m % W ∈ BadF6 W v := by
  rw [mem_badF6, mem_badF6]
  have h2W : 0 < 2 * W := by omega
  have hres : ((2 * m + 1) * (k * v)) % (2 * (k * W))
      = k * (((2 * m + 1) * v) % (2 * W)) := by
    have e1 : (2 * m + 1) * (k * v) = k * ((2 * m + 1) * v) := by ring
    have e2 : 2 * (k * W) = k * (2 * W) := by ring
    rw [e1, e2, Nat.mul_mod_mul_left]
  have hcong : ((2 * (m % W) + 1) * v) % (2 * W)
      = ((2 * m + 1) * v) % (2 * W) := by
    have e1 : (2 * m + 1) * v
        = (2 * (m % W) + 1) * v + (2 * W) * ((m / W) * v) := by
      have hdm := Nat.div_add_mod m W
      have e2 : 2 * m + 1 = (2 * (m % W) + 1) + (2 * W) * (m / W) := by
        have e3 : (2 * W) * (m / W) = 2 * (W * (m / W)) := by ring
        omega
      calc (2 * m + 1) * v = ((2 * (m % W) + 1) + (2 * W) * (m / W)) * v := by
            rw [e2]
        _ = (2 * (m % W) + 1) * v + (2 * W) * ((m / W) * v) := by ring
    rw [e1, Nat.add_mul_mod_self_left]
  have hrlt : ((2 * m + 1) * v) % (2 * W) ≤ 2 * W :=
    le_of_lt (Nat.mod_lt _ h2W)
  have e2 : 2 * (k * W) = k * (2 * W) := by ring
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨Nat.mod_lt m hW, ?_⟩
    rw [hcong]
    rw [hres, e2] at hb
    exact (mul_badCond6_iff hk hrlt).mp hb
  · rintro ⟨-, hb⟩
    refine ⟨hm, ?_⟩
    rw [hcong] at hb
    rw [hres, e2]
    exact (mul_badCond6_iff hk hrlt).mpr hb

/-! ## 预像基数主引理与各基数缩放 -/

/-- **预像基数主引理**：若 `t` 的成员资格在 `m < kW` 上只依赖
`m % W`（经 `s ⊆ [0, W)` 判定），则 `|t| = k · |s|`。 -/
theorem card_eq_mul_of_mem_iff {k W : ℕ} (hk : 0 < k) (hW : 0 < W)
    {s t : Finset ℕ} (hs : ∀ x ∈ s, x < W)
    (hsub : ∀ m ∈ t, m < k * W)
    (hmem : ∀ m, m < k * W → (m ∈ t ↔ m % W ∈ s)) :
    t.card = k * s.card := by
  have hset : t = (Finset.range (k * W)).filter (fun m => m % W ∈ s) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hm
      exact ⟨hsub m hm, (hmem m (hsub m hm)).mp hm⟩
    · rintro ⟨hmk, hm⟩
      exact (hmem m hmk).mpr hm
  rw [hset]
  exact card_filter_preimage_mod s hW hs

/-- **单集基数缩放**：`|BadF6 (kW) (kv)| = k · |BadF6 W v|`。 -/
theorem badF6_card_mul {k W v : ℕ} (hk : 0 < k) (hW : 0 < W) :
    (BadF6 (k * W) (k * v)).card = k * (BadF6 W v).card := by
  apply card_eq_mul_of_mem_iff hk hW
  · intro x hx
    exact (mem_badF6.mp hx).1
  · intro m hm
    exact (mem_badF6.mp hm).1
  · intro m hm
    exact mem_badF6_mul hk hW hm

/-- **成对交基数缩放**。 -/
theorem badF6_inter_card_mul {k W a b : ℕ} (hk : 0 < k) (hW : 0 < W) :
    (BadF6 (k * W) (k * a) ∩ BadF6 (k * W) (k * b)).card
      = k * (BadF6 W a ∩ BadF6 W b).card := by
  apply card_eq_mul_of_mem_iff hk hW
  · intro x hx
    exact (mem_badF6.mp (Finset.mem_inter.mp hx).1).1
  · intro m hm
    exact (mem_badF6.mp (Finset.mem_inter.mp hm).1).1
  · intro m hm
    rw [Finset.mem_inter, Finset.mem_inter]
    exact ⟨fun h => ⟨(mem_badF6_mul hk hW hm).mp h.1,
      (mem_badF6_mul hk hW hm).mp h.2⟩,
      fun h => ⟨(mem_badF6_mul hk hW hm).mpr h.1,
      (mem_badF6_mul hk hW hm).mpr h.2⟩⟩

/-- **三重交基数缩放**。 -/
theorem badF6_triple_inter_card_mul {k W a b c : ℕ} (hk : 0 < k) (hW : 0 < W) :
    (BadF6 (k * W) (k * a) ∩ BadF6 (k * W) (k * b) ∩ BadF6 (k * W) (k * c)).card
      = k * (BadF6 W a ∩ BadF6 W b ∩ BadF6 W c).card := by
  apply card_eq_mul_of_mem_iff hk hW
  · intro x hx
    exact (mem_badF6.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1).1
  · intro m hm
    exact (mem_badF6.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1).1
  · intro m hm
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter, Finset.mem_inter]
    exact ⟨fun h => ⟨⟨(mem_badF6_mul hk hW hm).mp h.1.1,
      (mem_badF6_mul hk hW hm).mp h.1.2⟩, (mem_badF6_mul hk hW hm).mp h.2⟩,
      fun h => ⟨⟨(mem_badF6_mul hk hW hm).mpr h.1.1,
      (mem_badF6_mul hk hW hm).mpr h.1.2⟩, (mem_badF6_mul hk hW hm).mpr h.2⟩⟩

/-- **四重交基数缩放**。 -/
theorem badF6_quad_inter_card_mul {k W a b c d : ℕ} (hk : 0 < k) (hW : 0 < W) :
    (BadF6 (k * W) (k * a) ∩ BadF6 (k * W) (k * b) ∩ BadF6 (k * W) (k * c)
      ∩ BadF6 (k * W) (k * d)).card
      = k * (BadF6 W a ∩ BadF6 W b ∩ BadF6 W c ∩ BadF6 W d).card := by
  apply card_eq_mul_of_mem_iff hk hW
  · intro x hx
    exact (mem_badF6.mp (Finset.mem_inter.mp (Finset.mem_inter.mp
      (Finset.mem_inter.mp hx).1).1).1).1
  · intro m hm
    exact (mem_badF6.mp (Finset.mem_inter.mp (Finset.mem_inter.mp
      (Finset.mem_inter.mp hm).1).1).1).1
  · intro m hm
    rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter,
      Finset.mem_inter, Finset.mem_inter, Finset.mem_inter]
    exact ⟨fun h => ⟨⟨⟨(mem_badF6_mul hk hW hm).mp h.1.1.1,
      (mem_badF6_mul hk hW hm).mp h.1.1.2⟩, (mem_badF6_mul hk hW hm).mp h.1.2⟩,
      (mem_badF6_mul hk hW hm).mp h.2⟩,
      fun h => ⟨⟨⟨(mem_badF6_mul hk hW hm).mpr h.1.1.1,
      (mem_badF6_mul hk hW hm).mpr h.1.1.2⟩, (mem_badF6_mul hk hW hm).mpr h.1.2⟩,
      (mem_badF6_mul hk hW hm).mpr h.2⟩⟩

/-- **四杀手并集基数缩放**（BadF6 层）。 -/
theorem badF6_union_card_mul {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    (BadF6 (k * W) (k * v₀) ∪ BadF6 (k * W) (k * v₁) ∪ BadF6 (k * W) (k * v₂)
      ∪ BadF6 (k * W) (k * v₃)).card
      = k * (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃).card := by
  apply card_eq_mul_of_mem_iff hk hW
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (mem_badF6.mp h).1
        · exact (mem_badF6.mp h).1
      · exact (mem_badF6.mp h).1
    · exact (mem_badF6.mp h).1
  · intro m hm
    rcases Finset.mem_union.mp hm with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (mem_badF6.mp h).1
        · exact (mem_badF6.mp h).1
      · exact (mem_badF6.mp h).1
    · exact (mem_badF6.mp h).1
  · intro m hm
    simp only [Finset.mem_union]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl ((mem_badF6_mul hk hW hm).mp h)))
      · exact Or.inl (Or.inl (Or.inr ((mem_badF6_mul hk hW hm).mp h)))
      · exact Or.inl (Or.inr ((mem_badF6_mul hk hW hm).mp h))
      · exact Or.inr ((mem_badF6_mul hk hW hm).mp h)
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl ((mem_badF6_mul hk hW hm).mpr h)))
      · exact Or.inl (Or.inl (Or.inr ((mem_badF6_mul hk hW hm).mpr h)))
      · exact Or.inl (Or.inr ((mem_badF6_mul hk hW hm).mpr h))
      · exact Or.inr ((mem_badF6_mul hk hW hm).mpr h)

/-- **`pairSum6` 缩放等式**：提升下恰乘 `k`。 -/
theorem pairSum6_mul {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    pairSum6 (k * W) (k * v₀) (k * v₁) (k * v₂) (k * v₃)
      = k * pairSum6 W v₀ v₁ v₂ v₃ := by
  unfold pairSum6
  simp only [badF6_inter_card_mul hk hW]
  ring

/-- **`tripSum6` 缩放等式**：提升下恰乘 `k`（进展-50 §4 登记缺口之一）。 -/
theorem tripSum6_mul {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    tripSum6 (k * W) (k * v₀) (k * v₁) (k * v₂) (k * v₃)
      = k * tripSum6 W v₀ v₁ v₂ v₃ := by
  unfold tripSum6
  simp only [badF6_triple_inter_card_mul hk hW]
  ring

/-- **`quadCard6` 缩放等式**：提升下恰乘 `k`（进展-50 §4 登记缺口之一）。 -/
theorem quadCard6_mul {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    quadCard6 (k * W) (k * v₀) (k * v₁) (k * v₂) (k * v₃)
      = k * quadCard6 W v₀ v₁ v₂ v₃ := by
  unfold quadCard6
  rw [badF6_quad_inter_card_mul hk hW]

/-- **`ovX6` 缩放等式**：提升下恰乘 `k`（ℤ）。 -/
theorem ovX6_mul {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    ovX6 (k * W) (k * v₀) (k * v₁) (k * v₂) (k * v₃)
      = (k : ℤ) * ovX6 W v₀ v₁ v₂ v₃ := by
  rw [ovX6_eq, ovX6_eq, pairSum6_mul hk hW, tripSum6_mul hk hW,
    quadCard6_mul hk hW]
  push_cast
  ring

/-! ## 覆盖 / 并集界 / 分支的提升转移 -/

/-- 四杀手并集的逐点提升刻画。 -/
theorem mem_badF6_union_mul {k W v₀ v₁ v₂ v₃ m : ℕ} (hk : 0 < k) (hW : 0 < W)
    (hm : m < k * W) :
    (m ∈ BadF6 (k * W) (k * v₀) ∪ BadF6 (k * W) (k * v₁)
        ∪ BadF6 (k * W) (k * v₂) ∪ BadF6 (k * W) (k * v₃))
      ↔ (m % W ∈ BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃) := by
  simp only [Finset.mem_union]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl ((mem_badF6_mul hk hW hm).mp h)))
    · exact Or.inl (Or.inl (Or.inr ((mem_badF6_mul hk hW hm).mp h)))
    · exact Or.inl (Or.inr ((mem_badF6_mul hk hW hm).mp h))
    · exact Or.inr ((mem_badF6_mul hk hW hm).mp h)
  · rintro (((h | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl ((mem_badF6_mul hk hW hm).mpr h)))
    · exact Or.inl (Or.inl (Or.inr ((mem_badF6_mul hk hW hm).mpr h)))
    · exact Or.inl (Or.inr ((mem_badF6_mul hk hW hm).mpr h))
    · exact Or.inr ((mem_badF6_mul hk hW hm).mpr h)

/-- **覆盖的提升转移**：提升构型覆盖 ⟺ 基构型覆盖。 -/
theorem badF6_union_eq_range_mul_iff {k W v₀ v₁ v₂ v₃ : ℕ}
    (hk : 0 < k) (hW : 0 < W) :
    (BadF6 (k * W) (k * v₀) ∪ BadF6 (k * W) (k * v₁) ∪ BadF6 (k * W) (k * v₂)
        ∪ BadF6 (k * W) (k * v₃) = Finset.range (k * W))
      ↔ (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
        = Finset.range W) := by
  constructor
  · intro h
    ext m
    simp only [Finset.mem_union, Finset.mem_range]
    constructor
    · rintro (((h' | h') | h') | h') <;> exact (mem_badF6.mp h').1
    · intro hm
      have hmk : m < k * W := lt_of_lt_of_le hm (Nat.le_mul_of_pos_left W hk)
      have hmem : m ∈ BadF6 (k * W) (k * v₀) ∪ BadF6 (k * W) (k * v₁)
          ∪ BadF6 (k * W) (k * v₂) ∪ BadF6 (k * W) (k * v₃) := by
        rw [h]
        exact Finset.mem_range.mpr hmk
      have h2 := (mem_badF6_union_mul hk hW hmk).mp hmem
      rw [Nat.mod_eq_of_lt hm] at h2
      simpa only [Finset.mem_union] using h2
  · intro h
    ext m
    simp only [Finset.mem_union, Finset.mem_range]
    constructor
    · rintro (((h' | h') | h') | h') <;> exact (mem_badF6.mp h').1
    · intro hmk
      have hmem : m % W ∈ BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂
          ∪ BadF6 W v₃ := by
        rw [h]
        exact Finset.mem_range.mpr (Nat.mod_lt m hW)
      simpa only [Finset.mem_union] using
        (mem_badF6_union_mul hk hW hmk).mpr hmem

/-- **`K5UnionBound` 的提升转移**（经 M47 的 `badG6_union_card_mul`）。 -/
theorem k5UnionBound_mul_iff {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    K5UnionBound (k * W) (k * v₀) (k * v₁) (k * v₂) (k * v₃)
      ↔ K5UnionBound W v₀ v₁ v₂ v₃ := by
  unfold K5UnionBound
  rw [badG6_union_card_mul hk hW]
  have e : 5 * (k * W) = k * (5 * W) := by ring
  rw [e]
  exact Nat.mul_lt_mul_left hk

/-- **载体乘积条件的提升转移**（单杀手）：经
`carrier_iff_badF6_empty` 化约到坏集为空、再经基数缩放。 -/
theorem carrier_prod_mul_iff {k W v : ℕ} (hk : 0 < k) (hW : 0 < W) :
    ((k * v).gcd (k * W) : ℤ) * e6Of (k * W) (k * v) = -2 * ((k * W : ℕ) : ℤ)
      ↔ (v.gcd W : ℤ) * e6Of W v = -2 * (W : ℤ) := by
  rw [carrier_iff_badF6_empty (Nat.mul_pos hk hW), carrier_iff_badF6_empty hW]
  constructor
  · intro h
    have hc : (BadF6 (k * W) (k * v)).card = 0 := by
      rw [h]
      exact Finset.card_empty
    rw [badF6_card_mul hk hW] at hc
    have hc0 : (BadF6 W v).card = 0 := by
      rcases Nat.mul_eq_zero.mp hc with h1 | h1
      · exact absurd h1 (ne_of_gt hk)
      · exact h1
    exact Finset.card_eq_zero.mp hc0
  · intro h
    have hc : (BadF6 W v).card = 0 := by
      rw [h]
      exact Finset.card_empty
    have hc2 : (BadF6 (k * W) (k * v)).card = 0 := by
      rw [badF6_card_mul hk hW, hc, Nat.mul_zero]
    exact Finset.card_eq_zero.mp hc2

/-- **载体谓词的提升转移**。 -/
theorem k5OvCarrier_mul_iff {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    K5OvCarrier (k * W) (k * v₀) (k * v₁) (k * v₂) (k * v₃)
      ↔ K5OvCarrier W v₀ v₁ v₂ v₃ := by
  unfold K5OvCarrier
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl ((carrier_prod_mul_iff hk hW).mp h)
    · exact Or.inr (Or.inl ((carrier_prod_mul_iff hk hW).mp h))
    · exact Or.inr (Or.inr (Or.inl ((carrier_prod_mul_iff hk hW).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((carrier_prod_mul_iff hk hW).mp h)))
  · rintro (h | h | h | h)
    · exact Or.inl ((carrier_prod_mul_iff hk hW).mpr h)
    · exact Or.inr (Or.inl ((carrier_prod_mul_iff hk hW).mpr h))
    · exact Or.inr (Or.inr (Or.inl ((carrier_prod_mul_iff hk hW).mpr h)))
    · exact Or.inr (Or.inr (Or.inr ((carrier_prod_mul_iff hk hW).mpr h)))

/-- **B3 分支条件的提升转移**。 -/
theorem k5OvTri_mul_iff {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    K5OvTri (k * W) (k * v₀) (k * v₁) (k * v₂) (k * v₃)
      ↔ K5OvTri W v₀ v₁ v₂ v₃ := by
  unfold K5OvTri
  rw [quadCard6_mul hk hW, tripSum6_mul hk hW]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rcases Nat.mul_eq_zero.mp h1 with h | h
      · exact absurd h (ne_of_gt hk)
      · exact h
    · by_contra hc
      push_neg at hc
      have hz : tripSum6 W v₀ v₁ v₂ v₃ = 0 := by omega
      rw [hz, Nat.mul_zero] at h2
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1, Nat.mul_zero], ?_⟩
    calc 1 ≤ tripSum6 W v₀ v₁ v₂ v₃ := h2
      _ ≤ k * tripSum6 W v₀ v₁ v₂ v₃ := Nat.le_mul_of_pos_left _ hk

/-- **B2 分支条件的提升转移**。 -/
theorem k5OvQuad_mul_iff {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    K5OvQuad (k * W) (k * v₀) (k * v₁) (k * v₂) (k * v₃)
      ↔ K5OvQuad W v₀ v₁ v₂ v₃ := by
  unfold K5OvQuad
  rw [quadCard6_mul hk hW]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hz : quadCard6 W v₀ v₁ v₂ v₃ = 0 := by omega
    rw [hz, Nat.mul_zero] at h
    omega
  · intro h
    calc 1 ≤ quadCard6 W v₀ v₁ v₂ v₃ := h
      _ ≤ k * quadCard6 W v₀ v₁ v₂ v₃ := Nat.le_mul_of_pos_left _ hk

/-- **B4 分支条件的提升转移**。 -/
theorem k5OvPairCarr_mul_iff {k W v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW : 0 < W) :
    K5OvPairCarr (k * W) (k * v₀) (k * v₁) (k * v₂) (k * v₃)
      ↔ K5OvPairCarr W v₀ v₁ v₂ v₃ := by
  unfold K5OvPairCarr
  rw [tripSum6_mul hk hW]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, (k5OvCarrier_mul_iff hk hW).mp h2⟩
    rcases Nat.mul_eq_zero.mp h1 with h | h
    · exact absurd h (ne_of_gt hk)
    · exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, Nat.mul_zero], (k5OvCarrier_mul_iff hk hW).mpr h2⟩

/-! ## W=6 并集界（自 M49 核查抽出） -/

/-- 残差转移（本文件副本）：`(u·v) % 36` 只依赖 `v % 36`。 -/
theorem mul_mod36_of_mod36_aux (u v : ℕ) :
    (u * v) % 36 = (u * (v % 36)) % 36 := by
  have h1 : (u * (v % 36)) % 36 = ((u % 36) * (v % 36)) % 36 := by
    rw [Nat.mul_mod, Nat.mod_mod]
  rw [h1]
  exact Nat.mul_mod u v 36

/-- **W=6 并集界**：装配口径（正性 + 锚极大性 `6 ∣ v → v ≤ 6`）
下任意覆盖构型满足 `K5UnionBound 6`——M49 的 B1 核查给出的
网格孤独点 `u` 使 badG6 并集成为环境集 `{u < 36 : 6∤u}`
（基数 30 = 5·6）的真子集。与分支无关，四支共用。 -/
theorem union_bound_six_of_cover {v₀ v₁ v₂ v₃ : ℕ}
    (h0 : 0 < v₀) (h1 : 0 < v₁) (h2 : 0 < v₂) (h3 : 0 < v₃)
    (hm0 : 6 ∣ v₀ → v₀ ≤ 6) (hm1 : 6 ∣ v₁ → v₁ ≤ 6)
    (hm2 : 6 ∣ v₂ → v₂ ≤ 6) (hm3 : 6 ∣ v₃ → v₃ ≤ 6)
    (hcover : BadF6 6 v₀ ∪ BadF6 6 v₁ ∪ BadF6 6 v₂ ∪ BadF6 6 v₃
      = Finset.range 6) :
    K5UnionBound 6 v₀ v₁ v₂ v₃ := by
  have hcovB : cover6B (v₀ % 36) (v₁ % 36) (v₂ % 36) (v₃ % 36) = true := by
    rw [cover6B_eq_true_iff, badF6_six_mod36, badF6_six_mod36,
      badF6_six_mod36, badF6_six_mod36]
    exact hcover
  obtain ⟨u, humem, hgood⟩ := exists_good_of_checkB1
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
    (calib6_of_maximal h0 hm0) (calib6_of_maximal h1 hm1)
    (calib6_of_maximal h2 hm2) (calib6_of_maximal h3 hm3) hcovB
  rw [List.mem_range] at humem
  obtain ⟨hu6, hg0, hg1, hg2, hg3⟩ := g6Good_iff hgood
  have hnot : ∀ v : ℕ, 6 ≤ min ((u * (v % 36)) % 36) (36 - (u * (v % 36)) % 36)
      → u ∉ badG6 6 v := by
    intro v hv hmem
    rw [mem_badG6] at hmem
    obtain ⟨-, -, hlt⟩ := hmem
    rw [mul_mod36_of_mod36_aux] at hlt
    omega
  have hn0 := hnot v₀ hg0
  have hn1 := hnot v₁ hg1
  have hn2 := hnot v₂ hg2
  have hn3 := hnot v₃ hg3
  have hsub : badG6 6 v₀ ∪ badG6 6 v₁ ∪ badG6 6 v₂ ∪ badG6 6 v₃
      ⊆ (Finset.range 36).filter (fun u => ¬ 6 ∣ u) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact ⟨(mem_badG6.mp h).1, (mem_badG6.mp h).2.1⟩
        · exact ⟨(mem_badG6.mp h).1, (mem_badG6.mp h).2.1⟩
      · exact ⟨(mem_badG6.mp h).1, (mem_badG6.mp h).2.1⟩
    · exact ⟨(mem_badG6.mp h).1, (mem_badG6.mp h).2.1⟩
  have huA : u ∈ (Finset.range 36).filter (fun u => ¬ 6 ∣ u) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨humem, hu6⟩
  have huNot : u ∉ badG6 6 v₀ ∪ badG6 6 v₁ ∪ badG6 6 v₂ ∪ badG6 6 v₃ := by
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨⟨hn0, hn1⟩, hn2⟩, hn3⟩
  have hcard : ((Finset.range 36).filter (fun u => ¬ 6 ∣ u)).card = 30 := by
    decide
  have hne : badG6 6 v₀ ∪ badG6 6 v₁ ∪ badG6 6 v₂ ∪ badG6 6 v₃
      ≠ (Finset.range 36).filter (fun u => ¬ 6 ∣ u) := by
    rintro h
    exact huNot (h.symm ▸ huA)
  have hlt : (badG6 6 v₀ ∪ badG6 6 v₁ ∪ badG6 6 v₂ ∪ badG6 6 v₃).card
      < ((Finset.range 36).filter (fun u => ¬ 6 ∣ u)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  rw [hcard] at hlt
  exact hlt

/-! ## gcd 核心的本原性 -/

/-- **核心本原性**：五元组除以总 gcd
`g = gcd W (gcd v₀ (gcd v₁ (gcd v₂ v₃)))` 后，核心五元组的
总 gcd 恰为 1（`g` 的任一额外公因子都是五元组的公因子、
故整除 `g` 本身）。 -/
theorem core_gcd_eq_one {W v₀ v₁ v₂ v₃ g : ℕ} (hW : 0 < W)
    (hg : g = Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃)))) :
    Nat.gcd (W / g) (Nat.gcd (v₀ / g) (Nat.gcd (v₁ / g)
      (Nat.gcd (v₂ / g) (v₃ / g)))) = 1 := by
  have hgW : g ∣ W := by
    rw [hg]
    exact Nat.gcd_dvd_left _ _
  have hgR : g ∣ Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃)) := by
    rw [hg]
    exact Nat.gcd_dvd_right _ _
  have hg0 : g ∣ v₀ := dvd_trans hgR (Nat.gcd_dvd_left _ _)
  have hg1 : g ∣ v₁ :=
    dvd_trans hgR (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hg2 : g ∣ v₂ :=
    dvd_trans hgR (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have hg3 : g ∣ v₃ :=
    dvd_trans hgR (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · exfalso
      rw [h] at hgW
      exact hW.ne' (zero_dvd_iff.mp hgW)
    · exact h
  set E := Nat.gcd (W / g) (Nat.gcd (v₀ / g) (Nat.gcd (v₁ / g)
    (Nat.gcd (v₂ / g) (v₃ / g)))) with hEdef
  have hEW : E ∣ W / g := Nat.gcd_dvd_left _ _
  have hER : E ∣ Nat.gcd (v₀ / g) (Nat.gcd (v₁ / g)
      (Nat.gcd (v₂ / g) (v₃ / g))) := Nat.gcd_dvd_right _ _
  have hE0 : E ∣ v₀ / g := dvd_trans hER (Nat.gcd_dvd_left _ _)
  have hE1 : E ∣ v₁ / g :=
    dvd_trans hER (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hE2 : E ∣ v₂ / g :=
    dvd_trans hER (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have hE3 : E ∣ v₃ / g :=
    dvd_trans hER (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  have key : ∀ {x : ℕ}, g ∣ x → E ∣ x / g → g * E ∣ x := by
    intro x hgx hEx
    obtain ⟨t, ht⟩ := hEx
    exact ⟨t, by rw [← Nat.mul_div_cancel' hgx, ht]; ring⟩
  have h1 : g * E ∣ W := key hgW hEW
  have h2 : g * E ∣ v₀ := key hg0 hE0
  have h3 : g * E ∣ v₁ := key hg1 hE1
  have h4 : g * E ∣ v₂ := key hg2 hE2
  have h5 : g * E ∣ v₃ := key hg3 hE3
  have hgEdvdg : g * E ∣ g := by
    have h := Nat.dvd_gcd h1 (Nat.dvd_gcd h2 (Nat.dvd_gcd h3 (Nat.dvd_gcd h4 h5)))
    rwa [← hg] at h
  obtain ⟨c, hc⟩ := hgEdvdg
  have hEc : E * c = 1 := by
    have hmul : g * (E * c) = g * 1 := by
      rw [Nat.mul_one]
      calc g * (E * c) = (g * E) * c := by ring
        _ = g := hc.symm
    exact Nat.mul_left_cancel hgpos hmul
  exact Nat.dvd_one.mp ⟨c, hEc.symm⟩

/-! ## 约化主引理 -/

/-- **约化主引理**（分支无关骨架）：设分支谓词 `B` 在提升下
不变（`hB`）、其 W=12 层已放电（`hdis12`），并设本原残差
`hP` 与核心残差 `hC`。则装配口径下 `W ≥ 18` 的任意 `B`
覆盖构型满足并集界。证明：除以总 gcd 得本原核心
`(W', v')`；核心假设（正性/极大性/覆盖/分支）经转移引理
自顶层假设下降；再按 `W' = 6`（`union_bound_six_of_cover`）/
`W' = 12`（`hdis12`）/ `6 ∣ W' ∧ 18 ≤ W'`（`hP`）/ 其余
（`hC`）四分，所得核心并集界经 `k5UnionBound_mul_iff`
乘回顶层。 -/
theorem resid_of_prim_core {B : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (hB : ∀ {k W a₀ a₁ a₂ a₃ : ℕ}, 0 < k → 0 < W →
      (B (k * W) (k * a₀) (k * a₁) (k * a₂) (k * a₃) ↔ B W a₀ a₁ a₂ a₃))
    (hdis12 : ∀ {a₀ a₁ a₂ a₃ : ℕ}, 0 < a₀ → 0 < a₁ → 0 < a₂ → 0 < a₃ →
      (6 ∣ a₀ → a₀ < 12) → (6 ∣ a₁ → a₁ < 12) →
      (6 ∣ a₂ → a₂ < 12) → (6 ∣ a₃ → a₃ < 12) →
      BadF6 12 a₀ ∪ BadF6 12 a₁ ∪ BadF6 12 a₂ ∪ BadF6 12 a₃
        = Finset.range 12 →
      B 12 a₀ a₁ a₂ a₃ → K5UnionBound 12 a₀ a₁ a₂ a₃)
    (hP : ∀ {W a₀ a₁ a₂ a₃ : ℕ}, 0 < W → 6 ∣ W → 18 ≤ W →
      Nat.gcd W (Nat.gcd a₀ (Nat.gcd a₁ (Nat.gcd a₂ a₃))) = 1 →
      0 < a₀ → 0 < a₁ → 0 < a₂ → 0 < a₃ →
      (6 ∣ a₀ → a₀ < W) → (6 ∣ a₁ → a₁ < W) →
      (6 ∣ a₂ → a₂ < W) → (6 ∣ a₃ → a₃ < W) →
      BadF6 W a₀ ∪ BadF6 W a₁ ∪ BadF6 W a₂ ∪ BadF6 W a₃ = Finset.range W →
      B W a₀ a₁ a₂ a₃ → K5UnionBound W a₀ a₁ a₂ a₃)
    (hC : ∀ {W a₀ a₁ a₂ a₃ : ℕ}, 0 < W →
      Nat.gcd W (Nat.gcd a₀ (Nat.gcd a₁ (Nat.gcd a₂ a₃))) = 1 →
      (W < 18 ∨ ¬ 6 ∣ W) → W ≠ 6 → W ≠ 12 →
      0 < a₀ → 0 < a₁ → 0 < a₂ → 0 < a₃ →
      (6 ∣ a₀ → a₀ < W) → (6 ∣ a₁ → a₁ < W) →
      (6 ∣ a₂ → a₂ < W) → (6 ∣ a₃ → a₃ < W) →
      BadF6 W a₀ ∪ BadF6 W a₁ ∪ BadF6 W a₂ ∪ BadF6 W a₃ = Finset.range W →
      B W a₀ a₁ a₂ a₃ → K5UnionBound W a₀ a₁ a₂ a₃)
    {W v₀ v₁ v₂ v₃ : ℕ} (hWpos : 0 < W) (h6W : 6 ∣ W) (h18 : 18 ≤ W)
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hm0 : 6 ∣ v₀ → v₀ < W) (hm1 : 6 ∣ v₁ → v₁ < W)
    (hm2 : 6 ∣ v₂ → v₂ < W) (hm3 : 6 ∣ v₃ → v₃ < W)
    (hcover : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      = Finset.range W)
    (hbr : B W v₀ v₁ v₂ v₃) :
    K5UnionBound W v₀ v₁ v₂ v₃ := by
  set g := Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃))) with hgdef
  have hgW : g ∣ W := by
    rw [hgdef]
    exact Nat.gcd_dvd_left _ _
  have hgR : g ∣ Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃)) := by
    rw [hgdef]
    exact Nat.gcd_dvd_right _ _
  have hg0 : g ∣ v₀ := dvd_trans hgR (Nat.gcd_dvd_left _ _)
  have hg1 : g ∣ v₁ :=
    dvd_trans hgR (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hg2 : g ∣ v₂ :=
    dvd_trans hgR (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
  have hg3 : g ∣ v₃ :=
    dvd_trans hgR (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · exfalso
      rw [h] at hgW
      exact hWpos.ne' (zero_dvd_iff.mp hgW)
    · exact h
  have hWeq : W = g * (W / g) := (Nat.mul_div_cancel' hgW).symm
  have e0 : v₀ = g * (v₀ / g) := (Nat.mul_div_cancel' hg0).symm
  have e1 : v₁ = g * (v₁ / g) := (Nat.mul_div_cancel' hg1).symm
  have e2 : v₂ = g * (v₂ / g) := (Nat.mul_div_cancel' hg2).symm
  have e3 : v₃ = g * (v₃ / g) := (Nat.mul_div_cancel' hg3).symm
  have hW'pos : 0 < W / g := Nat.div_pos (Nat.le_of_dvd hWpos hgW) hgpos
  have hprimcore : Nat.gcd (W / g) (Nat.gcd (v₀ / g) (Nat.gcd (v₁ / g)
      (Nat.gcd (v₂ / g) (v₃ / g)))) = 1 :=
    core_gcd_eq_one hWpos hgdef
  have hcpos : ∀ {x : ℕ}, 0 < x → x = g * (x / g) → 0 < x / g := by
    intro x hx hxeq
    rcases Nat.eq_zero_or_pos (x / g) with h | h
    · rw [h, Nat.mul_zero] at hxeq
      omega
    · exact h
  have hcpos0 : 0 < v₀ / g := hcpos hv0 e0
  have hcpos1 : 0 < v₁ / g := hcpos hv1 e1
  have hcpos2 : 0 < v₂ / g := hcpos hv2 e2
  have hcpos3 : 0 < v₃ / g := hcpos hv3 e3
  have hcmax : ∀ {x : ℕ}, (6 ∣ x → x < W) → x = g * (x / g) →
      (6 ∣ x / g → x / g < W / g) := by
    intro x hmx hxeq h6'
    have h6x : 6 ∣ x := dvd_trans h6' ⟨g, by
      calc x = g * (x / g) := hxeq
        _ = (x / g) * g := by ring⟩
    have hlt := hmx h6x
    rw [hxeq, hWeq] at hlt
    exact (Nat.mul_lt_mul_left hgpos).mp hlt
  have hcmax0 : 6 ∣ v₀ / g → v₀ / g < W / g := hcmax hm0 e0
  have hcmax1 : 6 ∣ v₁ / g → v₁ / g < W / g := hcmax hm1 e1
  have hcmax2 : 6 ∣ v₂ / g → v₂ / g < W / g := hcmax hm2 e2
  have hcmax3 : 6 ∣ v₃ / g → v₃ / g < W / g := hcmax hm3 e3
  have hccover : BadF6 (W / g) (v₀ / g) ∪ BadF6 (W / g) (v₁ / g)
      ∪ BadF6 (W / g) (v₂ / g) ∪ BadF6 (W / g) (v₃ / g)
      = Finset.range (W / g) := by
    apply (badF6_union_eq_range_mul_iff hgpos hW'pos).mp
    rw [← hWeq, ← e0, ← e1, ← e2, ← e3]
    exact hcover
  have hcbr : B (W / g) (v₀ / g) (v₁ / g) (v₂ / g) (v₃ / g) := by
    apply (hB hgpos hW'pos).mp
    rw [← hWeq, ← e0, ← e1, ← e2, ← e3]
    exact hbr
  have hcoreUB : K5UnionBound (W / g) (v₀ / g) (v₁ / g) (v₂ / g) (v₃ / g) := by
    by_cases h6 : W / g = 6
    · have hUB : K5UnionBound (W / g) (v₀ / g) (v₁ / g) (v₂ / g) (v₃ / g) := by
        rw [h6] at hccover hcmax0 hcmax1 hcmax2 hcmax3 ⊢
        exact union_bound_six_of_cover hcpos0 hcpos1 hcpos2 hcpos3
          (fun h => le_of_lt (hcmax0 h)) (fun h => le_of_lt (hcmax1 h))
          (fun h => le_of_lt (hcmax2 h)) (fun h => le_of_lt (hcmax3 h))
          hccover
      exact hUB
    by_cases h12 : W / g = 12
    · have hUB : K5UnionBound (W / g) (v₀ / g) (v₁ / g) (v₂ / g) (v₃ / g) := by
        rw [h12] at hccover hcmax0 hcmax1 hcmax2 hcmax3 hcbr ⊢
        exact hdis12 hcpos0 hcpos1 hcpos2 hcpos3
          hcmax0 hcmax1 hcmax2 hcmax3 hccover hcbr
      exact hUB
    by_cases hpr : 6 ∣ W / g ∧ 18 ≤ W / g
    · exact hP hW'pos hpr.1 hpr.2 hprimcore hcpos0 hcpos1 hcpos2 hcpos3
        hcmax0 hcmax1 hcmax2 hcmax3 hccover hcbr
    · have hside : W / g < 18 ∨ ¬ 6 ∣ W / g := by
        rcases Nat.lt_or_ge (W / g) 18 with h | h
        · exact Or.inl h
        · exact Or.inr (fun hd => hpr ⟨hd, h⟩)
      exact hC hW'pos hprimcore hside h6 h12 hcpos0 hcpos1 hcpos2 hcpos3
        hcmax0 hcmax1 hcmax2 hcmax3 hccover hcbr
  have hiff : K5UnionBound (g * (W / g)) (g * (v₀ / g)) (g * (v₁ / g))
      (g * (v₂ / g)) (g * (v₃ / g))
      ↔ K5UnionBound (W / g) (v₀ / g) (v₁ / g) (v₂ / g) (v₃ / g) :=
    k5UnionBound_mul_iff hgpos hW'pos
  rw [← hWeq, ← e0, ← e1, ← e2, ← e3] at hiff
  exact hiff.mpr hcoreUB

/-! ## 已约化残差登记（逐字，未证）与三支约化定理

与原残差的关系（进展-52 §4）：原残差 `K5OvTriResid` /
`K5OvQuadResid` / `K5OvPairCarrResid` 的陈述一字未动；
下面的约化定理证明：原残差 ⟸ 本原残差 ∧ 核心残差。
其中本原残差 = 原残差假设面 + 总 gcd = 1；核心残差 =
本原核心在扩展口径（无 `6 ∣ W`、无 `18 ≤ W`）下的并集界，
但排除已被约化链直接放电的两格 `W = 6`（M49 机器抽出）
与 `W = 12`（M50/M51 已证层）及本原残差覆盖的
`6 ∣ W ∧ 18 ≤ W` 格。 -/

/-- **B3 本原残差（逐字登记，未证）**：`K5OvTriResid` 的假设面
+ 本原性（总 gcd = 1）。 -/
def K5OvTriResidPrim : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W → 6 ∣ W → 18 ≤ W →
    Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃))) = 1 →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    K5OvTri W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **B3 核心残差（逐字登记，未证）**：本原核心在扩展口径
（正性 + 锚极大性 + 覆盖 + B3 分支，无 `6 ∣ W` / `18 ≤ W`）
下的并集界，排除 `W = 6`、`W = 12` 两格（约化链已放电）
与 `6 ∣ W ∧ 18 ≤ W` 格（本原残差覆盖）。 -/
def K5OvTriResidCore : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W →
    Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃))) = 1 →
    (W < 18 ∨ ¬ 6 ∣ W) → W ≠ 6 → W ≠ 12 →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    K5OvTri W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **B3 约化定理**：原残差 `K5OvTriResid`（原文未动）由本原
残差与核心残差合取推出。 -/
theorem K5OvTriResid_of_prim_core (hP : K5OvTriResidPrim)
    (hC : K5OvTriResidCore) : K5OvTriResid := by
  intro W v₀ v₁ v₂ v₃ hWpos h6W h18 hv0 hv1 hv2 hv3 hm0 hm1 hm2 hm3
    hcover htri
  exact resid_of_prim_core (B := K5OvTri) k5OvTri_mul_iff
    tri12_union_bound hP hC
    hWpos h6W h18 hv0 hv1 hv2 hv3 hm0 hm1 hm2 hm3 hcover htri

/-- **B2 本原残差（逐字登记，未证）**：`K5OvQuadResid` 的假设面
+ 本原性（总 gcd = 1）。 -/
def K5OvQuadResidPrim : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W → 6 ∣ W → 18 ≤ W →
    Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃))) = 1 →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    K5OvQuad W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **B2 核心残差（逐字登记，未证）**：同 B3 核心残差的形状，
分支条件换 `K5OvQuad`。 -/
def K5OvQuadResidCore : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W →
    Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃))) = 1 →
    (W < 18 ∨ ¬ 6 ∣ W) → W ≠ 6 → W ≠ 12 →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    K5OvQuad W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **B2 约化定理**：原残差 `K5OvQuadResid`（原文未动）由本原
残差与核心残差合取推出。 -/
theorem K5OvQuadResid_of_prim_core (hP : K5OvQuadResidPrim)
    (hC : K5OvQuadResidCore) : K5OvQuadResid := by
  intro W v₀ v₁ v₂ v₃ hWpos h6W h18 hv0 hv1 hv2 hv3 hm0 hm1 hm2 hm3
    hcover hquad
  exact resid_of_prim_core (B := K5OvQuad) k5OvQuad_mul_iff
    quad12_union_bound hP hC
    hWpos h6W h18 hv0 hv1 hv2 hv3 hm0 hm1 hm2 hm3 hcover hquad

/-- **B4 本原残差（逐字登记，未证）**：`K5OvPairCarrResid` 的
假设面 + 本原性（总 gcd = 1）。 -/
def K5OvPairCarrResidPrim : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W → 6 ∣ W → 18 ≤ W →
    Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃))) = 1 →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    K5OvPairCarr W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **B4 核心残差（逐字登记，未证）**：同 B3 核心残差的形状，
分支条件换 `K5OvPairCarr`。 -/
def K5OvPairCarrResidCore : Prop :=
  ∀ {W v₀ v₁ v₂ v₃ : ℕ}, 0 < W →
    Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ (Nat.gcd v₂ v₃))) = 1 →
    (W < 18 ∨ ¬ 6 ∣ W) → W ≠ 6 → W ≠ 12 →
    0 < v₀ → 0 < v₁ → 0 < v₂ → 0 < v₃ →
    (6 ∣ v₀ → v₀ < W) → (6 ∣ v₁ → v₁ < W) →
    (6 ∣ v₂ → v₂ < W) → (6 ∣ v₃ → v₃ < W) →
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W →
    K5OvPairCarr W v₀ v₁ v₂ v₃ →
    K5UnionBound W v₀ v₁ v₂ v₃

/-- **B4 约化定理**：原残差 `K5OvPairCarrResid`（原文未动）由
本原残差与核心残差合取推出。 -/
theorem K5OvPairCarrResid_of_prim_core (hP : K5OvPairCarrResidPrim)
    (hC : K5OvPairCarrResidCore) : K5OvPairCarrResid := by
  intro W v₀ v₁ v₂ v₃ hWpos h6W h18 hv0 hv1 hv2 hv3 hm0 hm1 hm2 hm3
    hcover hpc
  exact resid_of_prim_core (B := K5OvPairCarr) k5OvPairCarr_mul_iff
    paircarr12_union_bound hP hC
    hWpos h6W h18 hv0 hv1 hv2 hv3 hm0 hm1 hm2 hm3 hcover hpc

end LonelyRunner
