/-
# Lonely Runner — k=5 截面-3 机制层（里程碑 49）

对应进展-49.md：把里程碑 48 探针定版的 p=3 截面恒等式形式化
（K4Sect 的 classP 机器在 N=6 的对应物；探针 `notes/probe_m48.py`
Part S + `notes/probe_m49.py` Part S：对 `3 ∣ W`、`W ≤ 120`、
全部 `v` 共 4,800 对 0 违例，本地 + insta-dgnew 双跑一致）：

- `badCond6_p_mul`：坏性缩放的一般 p 版（`badCond5_p_mul` 的
  N=6 移植，常数 5→6 逐字核对）；
- `mem_badF6_section_three`：逐点截面等价——`3k+1` 在 `W` 层坏
  ⟺ `k` 在 `W/3` 层坏（纸面机制：`2(3k+1)+1 = 3(2k+1)`，模
  `2W = 3·(2(W/3))` 下坏条件整除约化）；
- `badF6_inter_classP_three_card`：**截面-3 恒等式**
  `|BadF6 W v ∩ classP 3 W| = |BadF6 (W/3) v|`（逐字对齐探针
  口径：`classP 3 W = {m < W : m ≡ 1 (mod 3)}`）；
- 下降推论：成对交的截面恒等式、四杀手并集的截面恒等式、以及
  重叠组合的截面分解 `ovX6_section_three`（截面-3 上的
  `Σ|BadF6| − |并|` 恰等于约化层 `W/3` 的 `ovX6` 全量）——为
  B5 平衡子族的下降约化铺路（进展-48 §4）。
-/

import LonelyRunner.K4Sect
import LonelyRunner.K5Ov
import LonelyRunner.K5G6

namespace LonelyRunner

open Finset

/-- 坏性缩放（一般 p 版，N=6）：`σ = p·s` 处的坏性 ⟺ `s` 在约化层
`2(W/p)` 处的坏性（`r` 与 `min` 同步缩放）。`badCond5_p_mul` 的
逐字移植，唯一差别是坏常数 5→6（末步 `ring` 恒等式与
`Nat.mul_lt_mul_left` 同步换常数）。 -/
theorem badCond6_p_mul {p W s v : ℕ} (hp : 0 < p) (hW : 0 < W) (hpW : p ∣ W) :
    badCond6 (2 * W) (((p * s) * v) % (2 * W))
      ↔ badCond6 (2 * (W / p)) ((s * v) % (2 * (W / p))) := by
  obtain ⟨q, hq⟩ : ∃ q, W = p * q := ⟨W / p, (Nat.mul_div_cancel' hpW).symm⟩
  have hWp : W / p = q := by rw [hq]; exact Nat.mul_div_cancel_left q hp
  rw [hWp]
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · exfalso; rw [h, Nat.mul_zero] at hq; omega
    · exact h
  have h2W : 2 * W = p * (2 * q) := by rw [hq]; ring
  have hmod : ((p * s) * v) % (2 * W) = p * ((s * v) % (2 * q)) := by
    have e1 : (p * s) * v = p * (s * v) := by ring
    rw [e1, h2W, Nat.mul_mod_mul_left]
  rw [hmod]
  have hx : (s * v) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
  have hmin : min (p * ((s * v) % (2 * q))) (2 * W - p * ((s * v) % (2 * q)))
      = p * min ((s * v) % (2 * q)) (2 * q - (s * v) % (2 * q)) := by
    have e3 : 2 * W - p * ((s * v) % (2 * q))
        = p * (2 * q - (s * v) % (2 * q)) := by
      rw [h2W, Nat.mul_sub_left_distrib]
    rw [e3, ← mul_min]
  unfold badCond6
  rw [hmin, h2W,
    show 6 * (p * min ((s * v) % (2 * q)) (2 * q - (s * v) % (2 * q)))
      = p * (6 * min ((s * v) % (2 * q)) (2 * q - (s * v) % (2 * q))) from by ring]
  exact Nat.mul_lt_mul_left hp

/-- **逐点截面等价**：`3 ∣ W` 时，`m = 3k+1` 在 `W` 层对杀手 `v`
坏 ⟺ `k` 在约化层 `W/3` 对同一杀手坏。机制：`2m+1 = 3(2k+1)`，
坏性经 `badCond6_p_mul`（p = 3）整除约化。 -/
theorem mem_badF6_section_three {W v k : ℕ} (hW : 0 < W) (h3 : 3 ∣ W) :
    (3 * k + 1 ∈ BadF6 W v) ↔ k ∈ BadF6 (W / 3) v := by
  have hW3 : W = 3 * (W / 3) := (Nat.mul_div_cancel' h3).symm
  rw [mem_badF6, mem_badF6]
  constructor
  · rintro ⟨hm, hbad⟩
    have e : (2 * (3 * k + 1) + 1) * v = (3 * (2 * k + 1)) * v := by ring
    rw [e] at hbad
    exact ⟨by omega, (badCond6_p_mul (show 0 < 3 by norm_num) hW h3).mp hbad⟩
  · rintro ⟨hk, hbad⟩
    have e : (2 * (3 * k + 1) + 1) * v = (3 * (2 * k + 1)) * v := by ring
    refine ⟨by omega, ?_⟩
    rw [e]
    exact (badCond6_p_mul (show 0 < 3 by norm_num) hW h3).mpr hbad

/-- **截面-3 恒等式**（里程碑 48 探针定版的形式化）：`3 ∣ W` 时
坏集在 `m ≡ 1 (mod 3)` 截面类上的点数等于约化层坏计数
`|BadF6 (W/3) v|`（双射 `k ↦ 3k+1`，逆 `m ↦ (m−1)/3`）。 -/
theorem badF6_inter_classP_three_card {W v : ℕ} (hW : 0 < W) (h3 : 3 ∣ W) :
    (BadF6 W v ∩ classP 3 W).card = (BadF6 (W / 3) v).card := by
  classical
  have hW3 : W = 3 * (W / 3) := (Nat.mul_div_cancel' h3).symm
  refine Finset.card_bij' (i := fun m _ => (m - 1) / 3)
    (j := fun k _ => 3 * k + 1) (hi := ?_) (hj := ?_)
    (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [Finset.mem_inter, mem_classP] at hm
    obtain ⟨hmBad, -, hm0⟩ := hm
    have hm3 : m % 3 = 1 := by omega
    have hmeq : 3 * ((m - 1) / 3) + 1 = m := by omega
    have hmem : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W v := by
      rw [hmeq]; exact hmBad
    exact (mem_badF6_section_three hW h3).mp hmem
  · intro k hk
    rw [Finset.mem_inter, mem_classP]
    have hklt : k < W / 3 := (mem_badF6.mp hk).1
    exact ⟨(mem_badF6_section_three hW h3).mpr hk, by omega, by omega⟩
  · intro m hm
    rw [Finset.mem_inter, mem_classP] at hm
    have hm3 : m % 3 = 1 := by omega
    show 3 * ((m - 1) / 3) + 1 = m
    omega
  · intro k _
    show ((3 * k + 1) - 1) / 3 = k
    omega

/-- **成对交的截面恒等式**（下降推论 1）：两杀手交集在截面-3 上的
点数等于约化层交集的点数——同一双射逐点同时保持两杀手的坏性。 -/
theorem badF6_pair_inter_classP_three_card {W v u : ℕ} (hW : 0 < W) (h3 : 3 ∣ W) :
    ((BadF6 W v ∩ BadF6 W u) ∩ classP 3 W).card
      = (BadF6 (W / 3) v ∩ BadF6 (W / 3) u).card := by
  classical
  have hW3 : W = 3 * (W / 3) := (Nat.mul_div_cancel' h3).symm
  refine Finset.card_bij' (i := fun m _ => (m - 1) / 3)
    (j := fun k _ => 3 * k + 1) (hi := ?_) (hj := ?_)
    (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [Finset.mem_inter, Finset.mem_inter, mem_classP] at hm
    obtain ⟨⟨hmv, hmu⟩, -, hm0⟩ := hm
    have hm3 : m % 3 = 1 := by omega
    have hmeq : 3 * ((m - 1) / 3) + 1 = m := by omega
    have hmemv : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W v := by
      rw [hmeq]; exact hmv
    have hmemu : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W u := by
      rw [hmeq]; exact hmu
    exact Finset.mem_inter.mpr
      ⟨(mem_badF6_section_three hW h3).mp hmemv,
       (mem_badF6_section_three hW h3).mp hmemu⟩
  · intro k hk
    rw [Finset.mem_inter] at hk
    have hklt : k < W / 3 := (mem_badF6.mp hk.1).1
    rw [Finset.mem_inter, Finset.mem_inter, mem_classP]
    exact ⟨⟨(mem_badF6_section_three hW h3).mpr hk.1,
      (mem_badF6_section_three hW h3).mpr hk.2⟩, by omega, by omega⟩
  · intro m hm
    rw [Finset.mem_inter, mem_classP] at hm
    have hm3 : m % 3 = 1 := by omega
    show 3 * ((m - 1) / 3) + 1 = m
    omega
  · intro k _
    show ((3 * k + 1) - 1) / 3 = k
    omega

/-- **并集的截面恒等式**（下降推论 2）：四杀手并集在截面-3 上的
点数等于约化层并集的点数。 -/
theorem badF6_union_inter_classP_three_card {W v₀ v₁ v₂ v₃ : ℕ}
    (hW : 0 < W) (h3 : 3 ∣ W) :
    ((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃) ∩ classP 3 W).card
      = (BadF6 (W / 3) v₀ ∪ BadF6 (W / 3) v₁ ∪ BadF6 (W / 3) v₂
        ∪ BadF6 (W / 3) v₃).card := by
  classical
  have hW3 : W = 3 * (W / 3) := (Nat.mul_div_cancel' h3).symm
  refine Finset.card_bij' (i := fun m _ => (m - 1) / 3)
    (j := fun k _ => 3 * k + 1) (hi := ?_) (hj := ?_)
    (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [Finset.mem_inter, mem_classP] at hm
    obtain ⟨hmU, -, hm0⟩ := hm
    have hm3 : m % 3 = 1 := by omega
    have hmeq : 3 * ((m - 1) / 3) + 1 = m := by omega
    have key : ∀ {x : ℕ}, m ∈ BadF6 W x → (m - 1) / 3 ∈ BadF6 (W / 3) x := by
      intro x hx
      have hmem : (3 * ((m - 1) / 3) + 1) ∈ BadF6 W x := by
        rw [hmeq]; exact hx
      exact (mem_badF6_section_three hW h3).mp hmem
    rcases Finset.mem_union.mp hmU with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inl (key h))))))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inr (key h))))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (key h))))
    · exact Finset.mem_union.mpr (Or.inr (key h))
  · intro k hk
    have hklt : k < W / 3 := by
      rcases Finset.mem_union.mp hk with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact (mem_badF6.mp h).1
          · exact (mem_badF6.mp h).1
        · exact (mem_badF6.mp h).1
      · exact (mem_badF6.mp h).1
    rw [Finset.mem_inter, mem_classP]
    refine ⟨?_, by omega, by omega⟩
    rcases Finset.mem_union.mp hk with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr
              (Or.inl ((mem_badF6_section_three hW h3).mpr h))))))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr
              (Or.inr ((mem_badF6_section_three hW h3).mpr h))))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr ((mem_badF6_section_three hW h3).mpr h))))
    · exact Finset.mem_union.mpr (Or.inr ((mem_badF6_section_three hW h3).mpr h))
  · intro m hm
    rw [Finset.mem_inter, mem_classP] at hm
    have hm3 : m % 3 = 1 := by omega
    show 3 * ((m - 1) / 3) + 1 = m
    omega
  · intro k _
    show ((3 * k + 1) - 1) / 3 = k
    omega

/-- **重叠组合的截面分解**（下降推论 3）：截面-3 上的
`Σᵢ|BadF6 W vᵢ| − |∪ᵢ BadF6 W vᵢ|`（截面基数版）恰等于约化层
`W/3` 的重叠组合 `ovX6` 全量。由单杀手截面恒等式 + 并集截面
恒等式 + `ovX6_eq_sum_sub_union` 在 `W/3` 层展开合成。 -/
theorem ovX6_section_three {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h3 : 3 ∣ W) :
    ((((BadF6 W v₀ ∩ classP 3 W).card : ℤ)
        + ((BadF6 W v₁ ∩ classP 3 W).card : ℤ)
        + ((BadF6 W v₂ ∩ classP 3 W).card : ℤ)
        + ((BadF6 W v₃ ∩ classP 3 W).card : ℤ))
      - (((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃)
          ∩ classP 3 W).card : ℤ))
    = ovX6 (W / 3) v₀ v₁ v₂ v₃ := by
  rw [ovX6_eq_sum_sub_union,
    badF6_inter_classP_three_card hW h3, badF6_inter_classP_three_card hW h3,
    badF6_inter_classP_three_card hW h3, badF6_inter_classP_three_card hW h3,
    badF6_union_inter_classP_three_card hW h3]

end LonelyRunner
