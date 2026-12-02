/-
# Lonely Runner k=4：K4-2a 一般纤维闭式与 K4-2b 恒等式层（里程碑 36）

对应 `进展-36.md`。两件事：

1. **K4-2a 一般闭式**（`badG5_card_general`）：对一切 `W ≥ 1` 与一切 `v`，
   `|badG5 W v| = gcd(v,5W)·(2·((W−1)/gcd(v,5W)) + 1)
     − gcd(v,W)·(2·(((W−1)/5)/gcd(v,W)) + 1)`。
   机器：缩放计数引理 `card_scaled_min_le`（模 `M₀`、阈值 `Q` 的坏计数在
   `d = gcd v M₀` 缩放下化约为区间计数 `card_filter_min_le`），两个实例
   （全指标集与 `5 ∣ u` 纤维）的界 `bound_main` / `bound_fiber` 分别验明
   区间不交条件 `2q + 1 ≤ M`。探针 5,490 对参数全量拟合 0 违例
   （进展-36 §2）；`d = d₂ = 1` 时退化为 M35 的单位纤维闭式。
2. **K4-2b 恒等式层**：`sum_pairs_sub_triple`（成对交集和减三重交集
   = 单集和减并集，`card_union_three` 的等价重述）；
   `a_class_hinter_iff_union_le`（A 班数据面下 M35 的交集下界条件
   `hinter` ⟺ 并集基数界 `≤ 4W − 1`，即 K4-2b 在 A 班的全部内容就是
   并集界本身、无计数捷径）；`g5_rescue_of_pairs_ge`（一般条件救援：
   交集和达到显式阈值 ⟹ 孤独点，与 `badG5_card_general` 合用把 D9
   各班的放电归约到一条成对交集下界）。
-/

import LonelyRunner.K4G5

namespace LonelyRunner

open Finset

/-- 区间计数：`min r (M − r) ≤ q`（`r < M`）在 `2q + 1 ≤ M` 时恰
`2q + 1` 个（两端区间 `[0, q]` 与 `[M − q, M)` 不交）。 -/
theorem card_filter_min_le (M q : ℕ) (hM : 0 < M) (hq : 2 * q + 1 ≤ M) :
    ((Finset.range M).filter (fun r => min r (M - r) ≤ q)).card
      = 2 * q + 1 := by
  have hset : (Finset.range M).filter (fun r => min r (M - r) ≤ q)
      = Finset.range (q + 1) ∪ Finset.Ico (M - q) M := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ico]
    omega
  rw [hset, Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2
    omega

/-- 缩放计数引理：模 `M₀`、阈值 `Q` 的坏计数。记 `d = gcd v M₀`、
`M₁ = M₀ / d`、`v₁ = v / d`（与 `M₁` 互素）：坏性经缩放
`(u·v) % M₀ = d · ((u·v₁) % M₁)` 化约为 `M₁` 上的阈值 `Q / d`，
`u ↦ (u % M₁, u / M₁)` 给出 `d` 倍乘积计数。 -/
theorem card_scaled_min_le (M₀ v Q : ℕ) (hM₀ : 0 < M₀)
    (hbound : 2 * (Q / Nat.gcd v M₀) + 1 ≤ M₀ / Nat.gcd v M₀) :
    ((Finset.range M₀).filter
      (fun u => min ((u * v) % M₀) (M₀ - (u * v) % M₀) ≤ Q)).card
      = Nat.gcd v M₀ * (2 * (Q / Nat.gcd v M₀) + 1) := by
  classical
  set d := Nat.gcd v M₀ with hd_def
  set M₁ := M₀ / d with hM₁_def
  set v₁ := v / d with hv₁_def
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right v hM₀
  have hdM : d * M₁ = M₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right v M₀)
  have hdv : d * v₁ = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left v M₀)
  have hcop : Nat.Coprime v₁ M₁ := Nat.coprime_div_gcd_div_gcd hdpos
  have hM₁pos : 0 < M₁ := by
    rcases Nat.eq_zero_or_pos M₁ with h | h
    · rw [h, Nat.mul_zero] at hdM
      omega
    · exact h
  have hPred : ∀ u : ℕ, min ((u * v) % M₀) (M₀ - (u * v) % M₀) ≤ Q ↔
      min ((u * v₁) % M₁) (M₁ - (u * v₁) % M₁) ≤ Q / d := by
    intro u
    have hmod : (u * v) % M₀ = d * ((u * v₁) % M₁) := by
      have e1 : u * v = d * (u * v₁) := by
        have hrw : d * (u * v₁) = u * (d * v₁) := by ring
        rw [hdv] at hrw
        exact hrw.symm
      rw [e1, ← hdM, Nat.mul_mod_mul_left]
    have hmin : min ((u * v) % M₀) (M₀ - (u * v) % M₀)
        = d * min ((u * v₁) % M₁) (M₁ - (u * v₁) % M₁) := by
      rw [hmod, ← hdM, ← Nat.mul_sub_left_distrib, Nat.mul_min_mul_left]
    rw [hmin]
    constructor
    · intro h
      apply (Nat.le_div_iff_mul_le hdpos).mpr
      rwa [Nat.mul_comm] at h
    · intro h
      have h2 := (Nat.le_div_iff_mul_le hdpos).mp h
      rwa [Nat.mul_comm] at h2
  have hcard1 : ((Finset.range M₀).filter
      (fun u => min ((u * v) % M₀) (M₀ - (u * v) % M₀) ≤ Q)).card
      = (((Finset.range M₁).filter
          (fun a => min ((a * v₁) % M₁) (M₁ - (a * v₁) % M₁) ≤ Q / d))
        ×ˢ Finset.range d).card := by
    apply Finset.card_bij' (fun u _ => (u % M₁, u / M₁))
      (fun p _ => p.2 * M₁ + p.1)
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt _ hM₁pos, ?_⟩, ?_⟩
      · have hcong : ((u % M₁) * v₁) % M₁ = (u * v₁) % M₁ := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [hcong]
        exact (hPred u).mp hu.2
      · apply (Nat.div_lt_iff_lt_mul hM₁pos).mpr
        rw [hdM]
        exact hu.1
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        at hp
      simp only [Finset.mem_filter, Finset.mem_range]
      obtain ⟨⟨ha1, ha2⟩, hj⟩ := hp
      refine ⟨?_, ?_⟩
      · calc p.2 * M₁ + p.1 < p.2 * M₁ + M₁ :=
            Nat.add_lt_add_left ha1 _
          _ = (p.2 + 1) * M₁ := by ring
          _ ≤ d * M₁ := Nat.mul_le_mul (Nat.succ_le_of_lt hj) (le_refl M₁)
          _ = M₀ := hdM
      · apply (hPred _).mpr
        have hcong : ((p.2 * M₁ + p.1) * v₁) % M₁ = (p.1 * v₁) % M₁ := by
          have e : (p.2 * M₁ + p.1) * v₁
              = p.1 * v₁ + M₁ * (p.2 * v₁) := by ring
          rw [e, Nat.add_mul_mod_self_left]
        rw [hcong]
        exact ha2
    · intro u _
      have h := Nat.div_add_mod u M₁
      rwa [Nat.mul_comm M₁ (u / M₁)] at h
    · intro p hp
      obtain ⟨a, b⟩ := p
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        at hp
      obtain ⟨⟨ha1, -⟩, -⟩ := hp
      have hmod : (b * M₁ + a) % M₁ = a := by
        rw [Nat.add_comm (b * M₁) a, Nat.mul_comm b M₁,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha1]
      have hdiv : (b * M₁ + a) / M₁ = b := by
        rw [Nat.add_comm (b * M₁) a, Nat.mul_comm b M₁,
          Nat.add_mul_div_left _ _ hM₁pos, Nat.div_eq_of_lt ha1, zero_add]
      show ((b * M₁ + a) % M₁, (b * M₁ + a) / M₁) = (a, b)
      exact Prod.ext hmod hdiv
  rw [hcard1, Finset.card_product, Finset.card_range]
  have hcard2 : ((Finset.range M₁).filter
      (fun a => min ((a * v₁) % M₁) (M₁ - (a * v₁) % M₁) ≤ Q / d)).card
      = 2 * (Q / d) + 1 := by
    have h := card_filter_comp_mul_mod M₁ v₁ hM₁pos hcop
      (fun r => min r (M₁ - r) ≤ Q / d)
    have h2 : ((Finset.range M₁).filter
        (fun a => min ((a * v₁) % M₁) (M₁ - (a * v₁) % M₁) ≤ Q / d)).card
        = ((Finset.range M₁).filter
          (fun r => min r (M₁ - r) ≤ Q / d)).card := h
    rw [h2]
    exact card_filter_min_le M₁ (Q / d) hM₁pos hbound
  rw [hcard2, Nat.mul_comm (2 * (Q / d) + 1) d]

/-- 界 1：`2·((W−1)/d) + 1 ≤ 5W/d`，其中 `d = gcd v (5W)`。
`q = (W−1)/d ≥ 1` 时 `d ≤ W−1`，`d·(2q+1) ≤ 3(W−1) ≤ 5W`；
`q = 0` 时左端为 1。 -/
theorem bound_main (W v : ℕ) (hW : 0 < W) :
    2 * ((W - 1) / Nat.gcd v (5 * W)) + 1 ≤ 5 * W / Nat.gcd v (5 * W) := by
  set d := Nat.gcd v (5 * W) with hd_def
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right v (by omega)
  have hdM : d * (5 * W / d) = 5 * W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v (5 * W))
  have hq : d * ((W - 1) / d) ≤ W - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  by_cases hcase : (W - 1) / d = 0
  · rw [hcase]
    have hpos : 0 < 5 * W / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right v (5 * W)))
        hdpos
    omega
  · have hqpos : 1 ≤ (W - 1) / d := Nat.pos_of_ne_zero hcase
    have hdle : d ≤ W - 1 := by
      have h2 := mul_le_mul (le_refl d) hqpos (Nat.zero_le 1) (Nat.zero_le d)
      rw [Nat.mul_one] at h2
      exact le_trans h2 hq
    have key : d * (2 * ((W - 1) / d) + 1) ≤ d * (5 * W / d) := by
      rw [hdM]
      have e : d * (2 * ((W - 1) / d) + 1)
          = 2 * (d * ((W - 1) / d)) + d := by ring
      rw [e]
      omega
    exact Nat.le_of_mul_le_mul_left key hdpos

/-- 界 2：`2·(((W−1)/5)/d₂) + 1 ≤ W/d₂`，其中 `d₂ = gcd v W`。
`q₂ = ((W−1)/5)/d₂ ≥ 1` 时 `d₂ ≤ (W−1)/5`，
`d₂·(2q₂+1) ≤ 3·((W−1)/5) ≤ W`；`q₂ = 0` 时左端为 1。 -/
theorem bound_fiber (W v : ℕ) (hW : 0 < W) :
    2 * (((W - 1) / 5) / Nat.gcd v W) + 1 ≤ W / Nat.gcd v W := by
  set d₂ := Nat.gcd v W with hd₂_def
  set Q := (W - 1) / 5 with hQ_def
  have hdpos : 0 < d₂ := Nat.gcd_pos_of_pos_right v hW
  have hdM : d₂ * (W / d₂) = W := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
  have hq : d₂ * (Q / d₂) ≤ Q := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hQ : Q * 5 ≤ W - 1 := Nat.div_mul_le_self _ _
  by_cases hcase : Q / d₂ = 0
  · rw [hcase]
    have hpos : 0 < W / d₂ :=
      Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v W)) hdpos
    omega
  · have hqpos : 1 ≤ Q / d₂ := Nat.pos_of_ne_zero hcase
    have hdle : d₂ ≤ Q := by
      have h2 := mul_le_mul (le_refl d₂) hqpos (Nat.zero_le 1) (Nat.zero_le d₂)
      rw [Nat.mul_one] at h2
      exact le_trans h2 hq
    have key : d₂ * (2 * (Q / d₂) + 1) ≤ d₂ * (W / d₂) := by
      rw [hdM]
      have e : d₂ * (2 * (Q / d₂) + 1) = 2 * (d₂ * (Q / d₂)) + d₂ := by ring
      rw [e]
      omega
    exact Nat.le_of_mul_le_mul_left key hdpos

/-- **K4-2a 之一**：全指标坏集的一般闭式（`gcd` 任意）。 -/
theorem card_badAll5_general (W v : ℕ) (hW : 0 < W) :
    (badAll5 W v).card
      = Nat.gcd v (5 * W) * (2 * ((W - 1) / Nat.gcd v (5 * W)) + 1) := by
  classical
  have h := card_scaled_min_le (5 * W) v (W - 1) (by omega)
    (bound_main W v hW)
  have hset : badAll5 W v = (Finset.range (5 * W)).filter
      (fun u => min ((u * v) % (5 * W)) (5 * W - (u * v) % (5 * W))
        ≤ W - 1) := by
    ext u
    simp only [mem_badAll5, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hset]
  exact h

/-- **K4-2a 之二**：`5 ∣ u` 纤维的一般闭式（`gcd` 任意）。
纤维经 `u = 5u'` 化约为模 `W`、阈值 `(W−1)/5` 的缩放计数。 -/
theorem card_badAll5_filter_dvd_general (W v : ℕ) (hW : 0 < W) :
    ((badAll5 W v).filter (fun u => 5 ∣ u)).card
      = Nat.gcd v W * (2 * (((W - 1) / 5) / Nat.gcd v W) + 1) := by
  classical
  have hstep : ((badAll5 W v).filter (fun u => 5 ∣ u)).card
      = ((Finset.range W).filter
          (fun u' => min ((u' * v) % W) (W - (u' * v) % W)
            ≤ (W - 1) / 5)).card := by
    have hmin : ∀ y : ℕ, y ≤ W →
        min (5 * y) (5 * W - 5 * y) = 5 * min y (W - y) := by
      intro y hy
      have hsub : 5 * W - 5 * y = 5 * (W - y) := by omega
      rw [hsub, Nat.mul_min_mul_left]
    apply Finset.card_bij' (fun u _ => u / 5) (fun u' _ => 5 * u')
    · intro u hu
      rw [Finset.mem_filter] at hu
      exact Nat.mul_div_cancel' hu.2
    · intro u' _
      show (5 * u') / 5 = u'
      omega
    · intro u hu
      rw [Finset.mem_filter, mem_badAll5] at hu
      rw [Finset.mem_filter, Finset.mem_range]
      obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
      obtain ⟨u', rfl⟩ := hu3
      have hdiv : (5 * u') / 5 = u' := by omega
      rw [hdiv]
      have hu'W : u' < W := by omega
      refine ⟨hu'W, ?_⟩
      have hmod := five_mul_mod_five_mul u' v W
      rw [hmod] at hu2
      rw [hmin _ (le_of_lt (Nat.mod_lt _ hW))] at hu2
      omega
    · intro u' hu'
      rw [Finset.mem_filter, Finset.mem_range] at hu'
      rw [Finset.mem_filter, mem_badAll5]
      obtain ⟨hu1, hu2⟩ := hu'
      refine ⟨⟨by omega, ?_⟩, ⟨u', rfl⟩⟩
      have hmod := five_mul_mod_five_mul u' v W
      rw [hmod, hmin _ (le_of_lt (Nat.mod_lt _ hW))]
      omega
  rw [hstep]
  exact card_scaled_min_le W v ((W - 1) / 5) hW (bound_fiber W v hW)

/-- **K4-2a 一般闭式（主结果）**：对一切 `W ≥ 1` 与一切 `v`，
`|badG5 W v| = gcd(v,5W)·(2·((W−1)/gcd(v,5W)) + 1)
  − gcd(v,W)·(2·(((W−1)/5)/gcd(v,W)) + 1)`。
`gcd = 1` 时退化为 M35 的单位纤维闭式 `2W − 2 − 2·((W−1)/5)`。 -/
theorem badG5_card_general (W v : ℕ) (hW : 0 < W) :
    (badG5 W v).card
      = Nat.gcd v (5 * W) * (2 * ((W - 1) / Nat.gcd v (5 * W)) + 1)
        - Nat.gcd v W * (2 * (((W - 1) / 5) / Nat.gcd v W) + 1) := by
  classical
  have h1 := card_badAll5_general W v hW
  have h2 := card_badAll5_filter_dvd_general W v hW
  have h3 := Finset.card_filter_add_card_filter_not
    (s := badAll5 W v) (fun u => 5 ∣ u)
  have h4 : (badAll5 W v).filter (fun u => ¬ 5 ∣ u) = badG5 W v := by
    ext u
    simp only [Finset.mem_filter, mem_badAll5, mem_badG5]
    tauto
  rw [h4] at h3
  omega

/-- **K4-2b 恒等式层**：成对交集和减三重交集 = 单集和减并集
（`card_union_three` 的等价重述；点态恒等式
`C(k,2) − [k = 3] = k − 1`（`k ≤ 3`）的集级形式）。 -/
theorem sum_pairs_sub_triple (A B C : Finset ℕ) :
    (A ∩ B).card + (A ∩ C).card + (B ∩ C).card
      = A.card + B.card + C.card + (A ∩ B ∩ C).card - (A ∪ B ∪ C).card := by
  have h := card_union_three A B C
  omega

/-- **A 班 `hinter` ⟺ 并集界**：在 A 班数据面（`5 ∣ W`、三杀手与 `W`
的 gcd 皆 1）下，M35 条件救援链的交集下界假设 `hinter` 与并集基数界
`|∪ badG5| ≤ 4W − 1` 等价——K4-2b 在 A 班的全部内容就是并集界本身，
计数恒等式不能提供捷径，缺口在覆盖/几何层。 -/
theorem a_class_hinter_iff_union_le (W v₀ v₁ v₂ : ℕ) (hW : 0 < W)
    (h5W : 5 ∣ W) (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1) :
    ((badG5 W v₀ ∩ badG5 W v₁ ∩ badG5 W v₂).card + (4 * W / 5 + 1)
      ≤ (badG5 W v₀ ∩ badG5 W v₁).card + (badG5 W v₀ ∩ badG5 W v₂).card
        + (badG5 W v₁ ∩ badG5 W v₂).card)
    ↔ (badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂).card ≤ 4 * W - 1 := by
  have hc0 := badG5_card_of_coprime W v₀ hW
    (coprime_five_mul_of_gcd_eq_one h5W hg0)
  have hc1 := badG5_card_of_coprime W v₁ hW
    (coprime_five_mul_of_gcd_eq_one h5W hg1)
  have hc2 := badG5_card_of_coprime W v₂ hW
    (coprime_five_mul_of_gcd_eq_one h5W hg2)
  have hIE := card_union_three (badG5 W v₀) (badG5 W v₁) (badG5 W v₂)
  obtain ⟨k, hk⟩ := h5W
  subst hk
  constructor <;> intro h <;> omega

/-- **一般条件救援（K4-2a 后的形状）**：三杀手的成对交集和达到
`Σ|badG5| + 1 − 4W`（以三重交集为单位的等价显式形）时孤独点存在。
与 `badG5_card_general` 合用：每个班类的 `Σ|badG5|` 由 gcd 数据
闭式给出，D9 放电由此归约到一条成对交集下界（K4-2b 的剩余内容）。 -/
theorem g5_rescue_of_pairs_ge (W v₀ v₁ v₂ : ℕ) (hW : 0 < W)
    (hgen : (badG5 W v₀ ∩ badG5 W v₁ ∩ badG5 W v₂).card
        + ((badG5 W v₀).card + (badG5 W v₁).card + (badG5 W v₂).card + 1)
      ≤ (badG5 W v₀ ∩ badG5 W v₁).card + (badG5 W v₀ ∩ badG5 W v₂).card
        + (badG5 W v₁ ∩ badG5 W v₂).card + 4 * W) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  have hIE := card_union_three (badG5 W v₀) (badG5 W v₁) (badG5 W v₂)
  apply exists_lonely_of_badG5_union_lt W v₀ v₁ v₂ hW
  omega

end LonelyRunner
