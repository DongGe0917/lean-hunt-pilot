/-
# Lonely Runner — k=4 图样型层（里程碑 12，K4-1d-L / K4-1b′-L 的收窄）

对应进展-12.md。本文件把两个残差卡点各推进一步：

* **K4-1d-L（(★)）的约化**：失败方程与 `five_mul_badF5_card` 联立给出
  纯图样恒等式 `Σᵢ gᵢ·B5(W'ᵢ, v'ᵢ) = W + R`（`fail_pattern_sum_eq`），
  故 `(★)`（即 `4 ∣ R`）等价于图样层同余 `Σᵢ gᵢ·B5ᵢ ≡ W (mod 4)`。
  图样基数的 mod 2 闭式已落：`B5 % 2 = [W' 奇 ∧ v' 偶]`
  （`bpat5_card_mod_two`，反射配对 + 不动点判据，与里程碑 10 的
  `fixed_mem_badF5_iff` 同机制在图样层复用）。`B5 % 4` 的闭式经探针
  确认为 `(W' % 20, v' % 20)` 的 288 格型表（`notes/b5_mod4_table.txt`，
  `W' ≤ 240` 全量决定性成立），其一般证明属互反律层，仍为卡点。
* **K4-1b′-L 的类层结构**：非均匀同伴（`5 ∣ W'`）的类计数恰为图样
  类计数的 `g` 倍（`class_count_eq_mul_pattern_of_dvd_five`，CRT 混合
  只发生在 `5 ∤ W'` 的均匀侧）；深缺陷 + 覆盖给出逐类平铺方程
  `cnt₁(c) + cnt₂(c) = W/5 + Ω₁₂(c)`（`c ≠ 2`，`deep_class_tiling`），
  与深重叠的图样形 `Ω(深,u) = g_u·cnt'_u(2)`
  （`deep_overlap_eq_mul_pattern_class`）合成同时性约束的精确陈述。
  探针侧：类密度必要条件 + gcd 缩放把双非均匀同伴对压到
  `(5,1)+(5,3)`（W=5 不交刚性）与 `(10,·)`（W=10 不交刚性）两族，
  带重叠实现不存在（`notes/probe_m12c.py`，以类计数带界为未证输入）。
-/

import LonelyRunner.K4Class
import LonelyRunner.K4Half

namespace LonelyRunner

open Finset

/-- **图样反射**：`r ↦ W' − 1 − r` 保持 `Bpat5 W' v'` 成员资格
（`badF5_reflect_mem` 的图样层版，同一 `badCond5_sub_mod` 机制）。 -/
theorem bpat5_reflect_mem {W' v' r : ℕ} (hr : r < W') :
    (W' - 1 - r ∈ Bpat5 W' v') ↔ (r ∈ Bpat5 W' v') := by
  have hu : 2 * (W' - 1 - r) + 1 = 2 * W' - (2 * r + 1) := by omega
  rw [mem_Bpat5, mem_Bpat5]
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨hr, ?_⟩
    rw [hu, hmod_reflect (by omega : 2 * r + 1 < 2 * W')] at hb
    exact (badCond5_sub_mod (le_of_lt (Nat.mod_lt _ (by omega : 0 < 2 * W')))
      (by omega : 0 < 2 * W')).mp hb
  · rintro ⟨-, hb⟩
    refine ⟨by omega, ?_⟩
    rw [hu, hmod_reflect (by omega : 2 * r + 1 < 2 * W')]
    exact (badCond5_sub_mod (le_of_lt (Nat.mod_lt _ (by omega : 0 < 2 * W')))
      (by omega : 0 < 2 * W')).mpr hb

/-- **图样不动点判据**：`W'` 奇时反射不动点 `(W'−1)/2` 在图样坏集
中 ⟺ `v'` 偶（剩余 `(W'·v') % (2W')` 在 `v'` 偶时为 `0`、奇时为
`W'`，后者 `5W' < 2W'` 不成立）。 -/
theorem bpat5_fixed_mem_iff {W' v' : ℕ} (hW' : Odd W') (hpos : 0 < W') :
    ((W' - 1) / 2 ∈ Bpat5 W' v') ↔ Even v' := by
  obtain ⟨k, hk⟩ := hW'
  have hm : 2 * ((W' - 1) / 2) + 1 = W' := by omega
  have hlt : (W' - 1) / 2 < W' := by omega
  rw [mem_Bpat5]
  have e2 : (2 * ((W' - 1) / 2) + 1) * v' = W' * v' := by rw [hm]
  rw [e2]
  rcases Nat.even_or_odd v' with hev | hodd
  · obtain ⟨q, hq⟩ := hev
    have hres : (W' * v') % (2 * W') = 0 := by
      have e : W' * v' = q * (2 * W') := by rw [hq]; ring
      rw [e, Nat.mul_comm q (2 * W'), Nat.mul_mod_right]
    rw [hres]
    constructor
    · intro _; exact ⟨q, hq⟩
    · intro _
      refine ⟨hlt, ?_⟩
      show 5 * min 0 (2 * W' - 0) < 2 * W'
      rw [min_eq_left (Nat.zero_le _)]
      omega
  · obtain ⟨q, hq⟩ := hodd
    have hres : (W' * v') % (2 * W') = W' := by
      have e : W' * v' = W' + q * (2 * W') := by rw [hq]; ring
      rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : W' < 2 * W')]
    rw [hres]
    constructor
    · rintro ⟨-, hb⟩
      exfalso
      have hb2 : 5 * min W' (2 * W' - W') < 2 * W' := hb
      have h1 : 2 * W' - W' = W' := by omega
      rw [h1, min_self] at hb2
      omega
    · intro hcon
      exact False.elim ((Nat.not_even_iff_odd.mpr ⟨q, hq⟩) hcon)

/-- **图样基数奇偶闭式**：`(Bpat5 W' v').card % 2 = 1` ⟺ `W'` 奇且
`v'` 偶（反射配对：`W'` 偶时无不动点、基数为偶；`W'` 奇时基数奇偶
由唯一不动点是否在坏集内决定，经 `bpat5_fixed_mem_iff` 判读）。
探针 `notes/probe_m12b.py` T2：`W' ≤ 200` 全量 12,231 对违例 0。 -/
theorem bpat5_card_mod_two {W' v' : ℕ} (hpos : 0 < W') :
    (Bpat5 W' v').card % 2 = if (Odd W' ∧ Even v') then 1 else 0 := by
  have hsub : ∀ r ∈ Bpat5 W' v', r < W' := fun r hr => (mem_Bpat5.mp hr).1
  have hrefl : ∀ r ∈ Bpat5 W' v', W' - 1 - r ∈ Bpat5 W' v' :=
    fun r hr => (bpat5_reflect_mem (hsub r hr)).mpr hr
  rcases Nat.even_or_odd W' with hev | hodd
  · have hcard := card_even_of_reflect_closed hev hpos (Bpat5 W' v') hsub hrefl
    obtain ⟨t, ht⟩ := hcard
    have hne : ¬ (Odd W' ∧ Even v') := by
      rintro ⟨ho, -⟩
      obtain ⟨k, hk⟩ := hev
      obtain ⟨k2, hk2⟩ := ho
      omega
    rw [if_neg hne]
    omega
  · rw [card_mod_two_of_reflect_closed_odd hodd (Bpat5 W' v') hsub hrefl]
    by_cases hmem : (W' - 1) / 2 ∈ Bpat5 W' v'
    · rw [if_pos hmem, if_pos ⟨hodd, (bpat5_fixed_mem_iff hodd hpos).mp hmem⟩]
    · rw [if_neg hmem, if_neg]
      rintro ⟨-, hev2⟩
      exact hmem ((bpat5_fixed_mem_iff hodd hpos).mpr hev2)

/-- **(★) 的图样约化恒等式**：`K4FailEq` 下
`Σᵢ gᵢ·B5(W'ᵢ, v'ᵢ) = W + (Ω₀₁ + Ω₀₂ + Ω₁₂ − Ω₀₁₂)`（ℤ）。
由三份 `five_mul_badF5_card`（`5|Badᵢ| = 2W + gᵢeᵢ`）与
`|Badᵢ| = gᵢ·B5ᵢ`（`badF5_card_eq` + `bpat5_card_eq`）联立读出：
重叠总量 `R` 的 mod 4 位完全由图样基数 `B5` 在模 4 的取值决定，
即 `(★) ⟺ Σᵢ gᵢ·B5ᵢ ≡ W (mod 4)`。 -/
theorem fail_pattern_sum_eq {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hEq : K4FailEq W v₀ v₁ v₂) :
    (v₀.gcd W : ℤ) * ((Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W)).card : ℤ)
      + (v₁.gcd W : ℤ) * ((Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W)).card : ℤ)
      + (v₂.gcd W : ℤ) * ((Bpat5 (W / v₂.gcd W) (v₂ / v₂.gcd W)).card : ℤ)
    = (W : ℤ) + (((BadF5 W v₀ ∩ BadF5 W v₁).card : ℤ)
        + ((BadF5 W v₀ ∩ BadF5 W v₂).card : ℤ)
        + ((BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)
        - ((BadF5 W v₀ ∩ BadF5 W v₁ ∩ BadF5 W v₂).card : ℤ)) := by
  have hA := five_mul_badF5_card (v := v₀) hW
  have hB := five_mul_badF5_card (v := v₁) hW
  have hC := five_mul_badF5_card (v := v₂) hW
  have hA' : (BadF5 W v₀).card
      = v₀.gcd W * (Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W)).card := by
    rw [badF5_card_eq W v₀ hW, bpat5_card_eq]
  have hB' : (BadF5 W v₁).card
      = v₁.gcd W * (Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W)).card := by
    rw [badF5_card_eq W v₁ hW, bpat5_card_eq]
  have hC' : (BadF5 W v₂).card
      = v₂.gcd W * (Bpat5 (W / v₂.gcd W) (v₂ / v₂.gcd W)).card := by
    rw [badF5_card_eq W v₂ hW, bpat5_card_eq]
  rw [hA'] at hA
  rw [hB'] at hB
  rw [hC'] at hC
  unfold K4FailEq at hEq
  have hA'' : (5 : ℤ) * ((v₀.gcd W : ℤ)
      * ((Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W)).card : ℤ))
      = 2 * W + (v₀.gcd W : ℤ) * e5Of W v₀ := by exact_mod_cast hA
  have hB'' : (5 : ℤ) * ((v₁.gcd W : ℤ)
      * ((Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W)).card : ℤ))
      = 2 * W + (v₁.gcd W : ℤ) * e5Of W v₁ := by exact_mod_cast hB
  have hC'' : (5 : ℤ) * ((v₂.gcd W : ℤ)
      * ((Bpat5 (W / v₂.gcd W) (v₂ / v₂.gcd W)).card : ℤ))
      = 2 * W + (v₂.gcd W : ℤ) * e5Of W v₂ := by exact_mod_cast hC
  omega

/-- **非均匀同伴的类计数 = 图样类计数的 g 倍**：`5 ∣ W'` 时 mod 5 类
由图样坐标 `m % W'` 决定（`5 ∣ W'` 使 `m % 5 = (m % W') % 5`），
坏集的逐类计数恰是图样逐类计数的 `g` 倍（纤维计数
`card_filter_mod_fiber_gen`）——非均匀侧没有 CRT 混合，类层同时性
约束因此可逐字写在图样类向量上。 -/
theorem class_count_eq_mul_pattern_of_dvd_five {W v : ℕ} (hW : 0 < W)
    (h5 : 5 ∣ (W / v.gcd W)) (c : ℕ) :
    ((BadF5 W v).filter (fun m => m % 5 = c)).card
      = (v.gcd W) * ((Bpat5 (W / v.gcd W) (v / v.gcd W)).filter
          (fun x => x % 5 = c)).card := by
  classical
  set g := v.gcd W with hg
  set W' := W / g with hW'def
  set v' := v / g with hv'def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v W)) hgpos
  have hset : BadF5 W v = (Finset.range W).filter
      (fun m => m % W' ∈ Bpat5 W' v') := by
    ext m
    have e1 : (m ∈ BadF5 W v) ↔ (m < W ∧ m % W' ∈ Bpat5 W' v') :=
      mem_badF5_mod hW
    rw [e1]
    simp only [Finset.mem_filter, Finset.mem_range]
  have hW_eq : W = g * W' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hQ : ∀ m : ℕ, (m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)
      ↔ ((fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c) (m % W')) := by
    intro m
    show (m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)
      ↔ (m % W' ∈ Bpat5 W' v' ∧ (m % W') % 5 = c)
    rw [Nat.mod_mod_of_dvd m h5]
  have hset3 : (Finset.range W).filter (fun m => m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)
      = (Finset.range W).filter (fun m => (fun x => x ∈ Bpat5 W' v'
          ∧ x % 5 = c) (m % W')) := by
    apply Finset.filter_congr
    intro m _
    exact hQ m
  have hstep : ((Finset.range (g * W')).filter
      (fun m => (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c) (m % W'))).card
      = g * ((Finset.range W').filter
          (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c)).card :=
    card_filter_mod_fiber_gen (P := fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c)
      (n := W') hW'pos g
  have hfil : (Finset.range W').filter (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c)
      = (Bpat5 W' v').filter (fun x => x % 5 = c) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, hx, hc⟩
      exact ⟨hx, hc⟩
    · rintro ⟨hx, hc⟩
      exact ⟨(mem_Bpat5.mp hx).1, hx, hc⟩
  calc ((BadF5 W v).filter (fun m => m % 5 = c)).card
      = ((Finset.range W).filter
          (fun m => m % W' ∈ Bpat5 W' v' ∧ m % 5 = c)).card := by
        rw [hset, Finset.filter_filter]
    _ = ((Finset.range (g * W')).filter
          (fun m => (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c) (m % W'))).card := by
        rw [hset3, hW_eq]
    _ = g * ((Finset.range W').filter
          (fun x => x ∈ Bpat5 W' v' ∧ x % 5 = c)).card := hstep
    _ = g * ((Bpat5 W' v').filter (fun x => x % 5 = c)).card := by rw [hfil]

/-- **深重叠的图样形**：深缺陷杀手与非均匀同伴 `u`（`5 ∣ W'_u`）的
重叠恰为 `g_u · cnt'_u(2)`（深坏集 = 类 2 的
`deep_overlap_eq_class_count` 与非均匀类计数恒等式合成）。 -/
theorem deep_overlap_eq_mul_pattern_class {W v u : ℕ} (hW : 0 < W)
    (hWp : W / v.gcd W = 5) (he : e5Of W v = -5) (h5u : 5 ∣ (W / u.gcd W)) :
    (BadF5 W v ∩ BadF5 W u).card
      = (u.gcd W) * ((Bpat5 (W / u.gcd W) (u / u.gcd W)).filter
          (fun x => x % 5 = 2)).card := by
  rw [deep_overlap_eq_class_count hW hWp he,
    class_count_eq_mul_pattern_of_dvd_five hW h5u 2]

/-- **逐类平铺方程**：深缺陷 + 全覆盖时，每个非 2 类上两同伴的类
计数恰好平铺该类：`cnt₁(c) + cnt₂(c) = W/5 + Ω₁₂(c)`（类点数
`W/5` 经纤维计数、深杀手在 `c ≠ 2` 类上无点、覆盖迫使同伴并集
占满该类，容斥读出重叠）。这是 K4-1b′-L 同时性约束的精确形式：
类密度必要条件 `cnt₁(c)/W + cnt₂(c)/W ≥ 1/5` 由此直接读出。 -/
theorem deep_class_tiling {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hfail : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (c : ℕ) (hc : c < 5) (hc2 : c ≠ 2) :
    ((BadF5 W v₁).filter (fun m => m % 5 = c)).card
      + ((BadF5 W v₂).filter (fun m => m % 5 = c)).card
      = W / 5 + ((BadF5 W v₁ ∩ BadF5 W v₂).filter
          (fun m => m % 5 = c)).card := by
  classical
  have hdeep := deep_badF5_eq_class_two hW hWp he
  have hfil : (BadF5 W v₁ ∪ BadF5 W v₂).filter (fun m => m % 5 = c)
      = (Finset.range W).filter (fun m => m % 5 = c) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range]
    constructor
    · rintro ⟨h1 | h2, hc5⟩
      · exact ⟨(mem_badF5.mp h1).1, hc5⟩
      · exact ⟨(mem_badF5.mp h2).1, hc5⟩
    · rintro ⟨hmW, hc5⟩
      have hmem : m ∈ BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ := by
        rw [hfail]
        exact Finset.mem_range.mpr hmW
      rcases Finset.mem_union.mp hmem with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exfalso
          rw [hdeep] at h0
          obtain ⟨-, h02⟩ := Finset.mem_filter.mp h0
          exact hc2 (by omega)
        · exact ⟨Or.inl h1, hc5⟩
      · exact ⟨Or.inr h2, hc5⟩
  have hcard : ((Finset.range W).filter (fun m => m % 5 = c)).card = W / 5 := by
    obtain ⟨k, hk⟩ := h5W
    have hone : (Finset.filter (fun x => x = c) (Finset.range 5)).card = 1 := by
      have hset : Finset.filter (fun x => x = c) (Finset.range 5) = {c} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨-, rfl⟩; rfl
        · intro hx; rw [hx]; exact ⟨hc, rfl⟩
      rw [hset, Finset.card_singleton]
    have hstep := card_filter_mod_fiber_gen (P := fun x => x = c) (n := 5)
      (by norm_num) k
    rw [hone, Nat.mul_one] at hstep
    have hWk : W = k * 5 := by rw [hk]; ring
    rw [hWk, Nat.mul_div_cancel k (by norm_num : 0 < 5)]
    exact hstep
  have hinter : ((BadF5 W v₁).filter (fun m => m % 5 = c))
        ∩ ((BadF5 W v₂).filter (fun m => m % 5 = c))
      = ((BadF5 W v₁ ∩ BadF5 W v₂).filter (fun m => m % 5 = c)) := by
    ext m
    simp only [Finset.mem_inter, Finset.mem_filter]
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩⟩
  have hunion : ((BadF5 W v₁).filter (fun m => m % 5 = c))
        ∪ ((BadF5 W v₂).filter (fun m => m % 5 = c))
      = ((Finset.range W).filter (fun m => m % 5 = c)) := by
    rw [← Finset.filter_union, hfil]
  have hcu := Finset.card_union_add_card_inter
    ((BadF5 W v₁).filter (fun m => m % 5 = c))
    ((BadF5 W v₂).filter (fun m => m % 5 = c))
  rw [hunion, hinter, hcard] at hcu
  omega

end LonelyRunner
