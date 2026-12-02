/-
# K4Classif — 2-FC 约化对的分类（里程碑 29：K4-1d-T 关闭）

支 (ii) 2-FC 层残余 K4-1d-T 的证明：覆盖 + 两 FC 时，提升交集计数
`t = |Ã₀ ∩ Ã₁| = 0`。路线（进展-29 §4）：

* 纤维覆盖（M20 `fc_pair_fiber_cover_of_two_fc`）给出逐点
  `a ∈ BadF5 W v₀ ∨ a ∈ BadF5 W v₁`（`a < W / 5`）；
* CRT 逐类全覆盖（`class_cover_of_two_fc`）：约化交集按
  `d = gcd (W'₀, W'₁)` 的剩余类分解，每一类被某一侧的约化坏集
  `Bpat5` 整类吞没；
* 无全类引理（`bpat5_not_full_class`）：互素约化坏集在
  `d < W'` 时不含任何整 mod-`d` 类——类点坏值构成模
  `h = 2·d·gcd(v', m)` 的陪集（`m = W' / d`），陪集在好区
  `[⌈2W'/5⌉, ⌊8W'/5⌋]`（长 ≥ `W' ≥ h`）必有点；
* 于是 `W'₀ = W'₁ =: W*`，且 `5(|A₀| + |A₁|) = 4W* + e₀ + e₁`
  与覆盖 `|A₀| + |A₁| ≥ W*` 给出 `W* ≤ 8`；有限核查
  （`reduced_disjoint_small`，`decide`）给出 `A₀ ∩ A₁ = ∅` 且
  `W* ∈ {3, 4, 8}`；
* `t = 0` 由约化不交经 `mem_badF5_mod` 直接读出
  （`two_fc_t_eq_zero`）。

假设 (ii) 全程未使用。
-/

import LonelyRunner.K4Main
import LonelyRunner.K4Fiber

namespace LonelyRunner

/-- 好区引理：`σ ∈ [⌈M/5⌉, ⌊4M/5⌋]` 时 `badCond5 M σ` 不成立
（`5 * min σ (M - σ) ≥ M`：左端由 `σ ≥ ⌈M/5⌉`、右端由
`M - σ ≥ M - ⌊4M/5⌋ ≥ M/5`）。 -/
theorem not_badCond5_of_good_zone {M σ : ℕ} (hlo : (M + 4) / 5 ≤ σ)
    (hhi : σ ≤ (4 * M) / 5) : ¬ badCond5 M σ := by
  unfold badCond5
  omega

/-- 乘法模的缩放恒等式：`(d * z) % (d * m) = d * (z % m)`。 -/
theorem mul_mod_mul (d z m : ℕ) (hm : 0 < m) (hd : 0 < d) :
    (d * z) % (d * m) = d * (z % m) := by
  have h := Nat.div_add_mod z m
  have hz : d * z = d * (z % m) + (d * m) * (z / m) := by
    calc d * z = d * (m * (z / m) + z % m) := by rw [h]
    _ = d * (z % m) + (d * m) * (z / m) := by ring
  rw [hz, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  exact (Nat.mul_lt_mul_left hd).mpr (Nat.mod_lt z hm)

/-- 类点坏值 `σ_j`：约化类点 `r_j = c + d * j` 在 `Bpat5 W' v'`
判据中的取模值（无全类引理陪集论证的载体）。 -/
def classSigma (W' v' c d j : ℕ) : ℕ :=
  ((2 * (c + d * j) + 1) * v') % (2 * W')

/-- **无全类引理（陪集论证部分）**：参数已约化
（`W' = d * m`、`g₀ * q = m`、`g₀ * w = v'`、`gcd (q, w) = 1`、
`q ≥ 2`）时，`Bpat5 W' v'` 不含整个 mod-`d` 类 `c`。

类点坏值 `σ_j` 两两不同（`j < q`，经 `q ∣ (j₁ - j₂)`）、同余
`ρ = (2c+1) v' mod h`（`h = 2 * d * g₀`），故像集是模 `h` 类在
`[0, 2W')` 中的全部 `q` 个点；好区长 `≥ W' ≥ h` 必含类点。 -/
theorem bpat5_not_full_class_aux {W' v' d c m g₀ q w : ℕ}
    (hW' : 2 ≤ W') (hm : W' = d * m) (hdpos : 0 < d) (hc : c < d)
    (hg0pos : 0 < g₀) (hmq : g₀ * q = m) (hvw : g₀ * w = v')
    (hcopqw : Nat.Coprime q w) (hq2 : 2 ≤ q) :
    ∃ x < W', x % d = c ∧ x ∉ Bpat5 W' v' := by
  classical
  have hHpos : 0 < 2 * d * g₀ :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) hdpos) hg0pos
  have hHdvd : (2 * d * g₀) ∣ (2 * W') :=
    ⟨q, by rw [hm, ← hmq]; ring⟩
  have hHq : (2 * d * g₀) * q = 2 * W' := by rw [hm, ← hmq]; ring
  -- 坏值的模 `h` 读出恒定
  have hσmod : ∀ j : ℕ, classSigma W' v' c d j % (2 * d * g₀)
      = ((2 * c + 1) * v') % (2 * d * g₀) := by
    intro j
    have h1 : classSigma W' v' c d j % (2 * d * g₀)
        = ((2 * (c + d * j) + 1) * v') % (2 * d * g₀) :=
      Nat.mod_mod_of_dvd _ hHdvd
    rw [h1]
    have h2 : (2 * (c + d * j) + 1) * v'
        = (2 * c + 1) * v' + (2 * d * g₀) * (j * w) := by
      rw [← hvw]; ring
    rw [h2, Nat.add_mul_mod_self_left]
  -- 坏值相等 ⟹ `q ∣ (j₁ - j₂)`
  have hσdvd : ∀ j₁ j₂ : ℕ, j₂ ≤ j₁ →
      classSigma W' v' c d j₁ = classSigma W' v' c d j₂ → q ∣ (j₁ - j₂) := by
    intro j₁ j₂ hj hσ
    have hV : ∀ j : ℕ, (2 * W') * (((2 * (c + d * j) + 1) * v') / (2 * W'))
        + classSigma W' v' c d j = (2 * (c + d * j) + 1) * v' := by
      intro j
      exact Nat.div_add_mod ((2 * (c + d * j) + 1) * v') (2 * W')
    have hfact : (2 * (c + d * j₁) + 1) * v'
        = (2 * (c + d * j₂) + 1) * v' + (2 * d * g₀) * ((j₁ - j₂) * w) := by
      have hA : d * j₁ = d * j₂ + d * (j₁ - j₂) := by
        rw [← Nat.mul_add, Nat.add_comm j₂ (j₁ - j₂), Nat.sub_add_cancel hj]
      have hsub : (c + d * j₁) = (c + d * j₂) + d * (j₁ - j₂) := by omega
      rw [← hvw, hsub]; ring
    have hX : 2 * W' = (2 * d * g₀) * q := by rw [hm, ← hmq]; ring
    have hlin : (2 * W') * (((2 * (c + d * j₁) + 1) * v') / (2 * W'))
        = (2 * W') * (((2 * (c + d * j₂) + 1) * v') / (2 * W'))
          + (2 * d * g₀) * ((j₁ - j₂) * w) := by
      have e1 := hV j₁
      have e2 := hV j₂
      omega
    have hkey : (2 * d * g₀) * (q * (((2 * (c + d * j₁) + 1) * v') / (2 * W')))
        = (2 * d * g₀) * (q * (((2 * (c + d * j₂) + 1) * v') / (2 * W'))
          + (j₁ - j₂) * w) := by
      calc (2 * d * g₀) * (q * (((2 * (c + d * j₁) + 1) * v') / (2 * W')))
          = (2 * W') * (((2 * (c + d * j₁) + 1) * v') / (2 * W')) := by
            rw [hX]; ring
        _ = (2 * W') * (((2 * (c + d * j₂) + 1) * v') / (2 * W'))
            + (2 * d * g₀) * ((j₁ - j₂) * w) := hlin
        _ = (2 * d * g₀) * (q * (((2 * (c + d * j₂) + 1) * v') / (2 * W'))
            + (j₁ - j₂) * w) := by rw [hX]; ring
    have hcancel : q * (((2 * (c + d * j₁) + 1) * v') / (2 * W'))
        = q * (((2 * (c + d * j₂) + 1) * v') / (2 * W')) + (j₁ - j₂) * w :=
      Nat.mul_left_cancel hHpos hkey
    have hdvd2 : q ∣ (j₁ - j₂) * w :=
      ⟨(((2 * (c + d * j₁) + 1) * v') / (2 * W'))
        - (((2 * (c + d * j₂) + 1) * v') / (2 * W')), by
        rw [mul_tsub]; omega⟩
    exact hcopqw.dvd_of_dvd_mul_right hdvd2
  -- 坏值在 `range q` 上单射
  have hinj : Set.InjOn (classSigma W' v' c d) (Finset.range q) := by
    intro j₁ hj₁ j₂ hj₂ hσ
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rcases le_total j₁ j₂ with hle | hle
    · have hdvd := hσdvd j₂ j₁ hle hσ.symm
      have hz : j₂ - j₁ = 0 := by
        rcases Nat.eq_zero_or_pos (j₂ - j₁) with h0 | hpos
        · exact h0
        · exfalso
          have hle2 := Nat.le_of_dvd hpos hdvd
          omega
      omega
    · have hdvd := hσdvd j₁ j₂ hle hσ
      have hz : j₁ - j₂ = 0 := by
        rcases Nat.eq_zero_or_pos (j₁ - j₂) with h0 | hpos
        · exact h0
        · exfalso
          have hle2 := Nat.le_of_dvd hpos hdvd
          omega
      omega
  -- 像集 = 模 `h` 类在 `[0, 2W')` 中的全部点
  have himg : Finset.image (classSigma W' v' c d) (Finset.range q)
      = Finset.image
          (fun k => ((2 * c + 1) * v') % (2 * d * g₀) + (2 * d * g₀) * k)
          (Finset.range q) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      apply Finset.mem_image.mpr
      refine ⟨classSigma W' v' c d j / (2 * d * g₀), ?_, ?_⟩
      · rw [Finset.mem_range]
        apply Nat.div_lt_of_lt_mul
        rw [hHq]
        exact Nat.mod_lt _ (by omega)
      · have h := Nat.div_add_mod (classSigma W' v' c d j) (2 * d * g₀)
        rw [hσmod j] at h
        rw [add_comm]
        exact h
    · have hcardσ : (Finset.image (classSigma W' v' c d)
          (Finset.range q)).card = q := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have hinjf : Set.InjOn
          (fun k => ((2 * c + 1) * v') % (2 * d * g₀) + (2 * d * g₀) * k)
          (Finset.range q) := by
        intro j₁ hj₁ j₂ hj₂ h
        rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        dsimp only at h
        have h2 : (2 * d * g₀) * j₁ = (2 * d * g₀) * j₂ := by omega
        exact Nat.mul_left_cancel hHpos h2
      have hcardf : (Finset.image
          (fun k => ((2 * c + 1) * v') % (2 * d * g₀) + (2 * d * g₀) * k)
          (Finset.range q)).card = q := by
        rw [Finset.card_image_of_injOn hinjf, Finset.card_range]
      omega
  -- 好区命中类点
  have hG : 2 * d * g₀ ≤ (4 * (2 * W')) / 5 - (2 * W' + 4) / 5 + 1 := by
    have hHW : 2 * d * g₀ ≤ W' := by
      calc 2 * d * g₀ = (d * g₀) * 2 := by ring
      _ ≤ (d * g₀) * q := Nat.mul_le_mul (le_refl _) hq2
      _ = d * m := by rw [← hmq]; ring
      _ = W' := hm.symm
    omega
  have hρlt : ((2 * c + 1) * v') % (2 * d * g₀) < 2 * d * g₀ :=
    Nat.mod_lt _ hHpos
  have hdivmod := Nat.div_add_mod
    ((2 * W' + 4) / 5 + (2 * d * g₀) - 1 - ((2 * c + 1) * v') % (2 * d * g₀))
    (2 * d * g₀)
  have hmodlt := Nat.mod_lt
    ((2 * W' + 4) / 5 + (2 * d * g₀) - 1 - ((2 * c + 1) * v') % (2 * d * g₀))
    hHpos
  have hσlo : (2 * W' + 4) / 5 ≤ ((2 * c + 1) * v') % (2 * d * g₀)
      + (2 * d * g₀) * (((2 * W' + 4) / 5 + (2 * d * g₀) - 1
        - ((2 * c + 1) * v') % (2 * d * g₀)) / (2 * d * g₀)) := by omega
  have hσhi : ((2 * c + 1) * v') % (2 * d * g₀)
      + (2 * d * g₀) * (((2 * W' + 4) / 5 + (2 * d * g₀) - 1
        - ((2 * c + 1) * v') % (2 * d * g₀)) / (2 * d * g₀))
      ≤ (4 * (2 * W')) / 5 := by omega
  have hKq : ((2 * W' + 4) / 5 + (2 * d * g₀) - 1
      - ((2 * c + 1) * v') % (2 * d * g₀)) / (2 * d * g₀) < q := by
    have hlt : (2 * d * g₀) * (((2 * W' + 4) / 5 + (2 * d * g₀) - 1
        - ((2 * c + 1) * v') % (2 * d * g₀)) / (2 * d * g₀))
        < (2 * d * g₀) * q := by
      rw [hHq]; omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hmemf : ((2 * c + 1) * v') % (2 * d * g₀)
      + (2 * d * g₀) * (((2 * W' + 4) / 5 + (2 * d * g₀) - 1
        - ((2 * c + 1) * v') % (2 * d * g₀)) / (2 * d * g₀))
      ∈ Finset.image
          (fun k => ((2 * c + 1) * v') % (2 * d * g₀) + (2 * d * g₀) * k)
          (Finset.range q) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hKq, rfl⟩
  have hmem : ((2 * c + 1) * v') % (2 * d * g₀)
      + (2 * d * g₀) * (((2 * W' + 4) / 5 + (2 * d * g₀) - 1
        - ((2 * c + 1) * v') % (2 * d * g₀)) / (2 * d * g₀))
      ∈ Finset.image (classSigma W' v' c d) (Finset.range q) := himg.symm ▸ hmemf
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hjσ⟩
  rw [Finset.mem_range] at hj
  refine ⟨c + d * j, ?_, ?_, ?_⟩
  · have hqm : q ≤ m := by
      have h1 : q * 1 ≤ q * g₀ := Nat.mul_le_mul (le_refl q) hg0pos
      rw [Nat.mul_one, Nat.mul_comm q g₀, hmq] at h1
      exact h1
    have hjq : j ≤ m - 1 := by omega
    have hdm : d * (m - 1) = d * m - d := by
      rw [mul_tsub, Nat.mul_one]
    have hdm2 : d ≤ d * m :=
      calc d = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * m := Nat.mul_le_mul (le_refl d) (by omega)
    calc c + d * j ≤ c + d * (m - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul (le_refl d) hjq) c
    _ < d * m := by omega
    _ = W' := hm.symm
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · intro hmemB
    obtain ⟨-, hbad⟩ := Finset.mem_filter.mp hmemB
    have hbad' : badCond5 (2 * W') (classSigma W' v' c d j) := hbad
    rw [hjσ] at hbad'
    exact not_badCond5_of_good_zone hσlo hσhi hbad'

/-- **无全类引理**：互素约化坏集 `Bpat5 W' v'`（`gcd (v', W') = 1`）
在 `d ∣ W'`、`d < W'` 时不含任何整个 mod-`d` 类。 -/
theorem bpat5_not_full_class {W' v' d c : ℕ} (hW' : 2 ≤ W')
    (hcop : Nat.Coprime v' W') (hdvd : d ∣ W') (hdlt : d < W') (hc : c < d) :
    ∃ x < W', x % d = c ∧ x ∉ Bpat5 W' v' := by
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  obtain ⟨m, hm⟩ := hdvd
  have hm2 : 2 ≤ m := by
    by_contra h
    push Not at h
    interval_cases m
    · simp at hm; omega
    · simp at hm; omega
  have hg0pos : 0 < Nat.gcd v' m := Nat.gcd_pos_of_pos_right v' (by omega)
  have hmq : Nat.gcd v' m * (m / Nat.gcd v' m) = m :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v' m)
  by_cases hq1 : m / Nat.gcd v' m = 1
  · exfalso
    have hgm : Nat.gcd v' m = m := by
      rw [hq1, Nat.mul_one] at hmq; exact hmq
    have hmdvd : m ∣ Nat.gcd v' W' :=
      Nat.dvd_gcd (hgm ▸ Nat.gcd_dvd_left v' m) ⟨d, by rw [hm, Nat.mul_comm]⟩
    rw [hcop] at hmdvd
    have hle : m ≤ 1 := Nat.le_of_dvd (by norm_num) hmdvd
    omega
  · have hq2 : 2 ≤ m / Nat.gcd v' m := by
      have hpos : 0 < m / Nat.gcd v' m :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right v' m)) hg0pos
      omega
    exact bpat5_not_full_class_aux hW' hm hdpos hc hg0pos hmq
      (Nat.mul_div_cancel' (Nat.gcd_dvd_left v' m))
      (Nat.coprime_div_gcd_div_gcd hg0pos).symm hq2

/-- **CRT 逐类全覆盖**：2-FC 覆盖时，对每个 `c < d`
（`d = gcd (W'₀, W'₁)`），mod-`d` 类 `c` 被某一侧约化坏集整类
吞没。逆否：两侧各有一类点漏掉时，CRT 在两互素模数
`W'₀ / d`、`W'₁ / d` 上拼出 `a < W / 5`，其两边约化读数恰为
漏点，与纤维覆盖矛盾。 -/
theorem class_cover_of_two_fc {W v₀ v₁ v₂ d : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    (hv₀ : 0 < v₀ ∧ v₀ < W) (hv₁ : 0 < v₁ ∧ v₁ < W)
    (hd : d = Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W)) :
    ∀ c < d,
      (∀ x < W / v₀.gcd W, x % d = c →
        x ∈ Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W))
      ∨ (∀ y < W / v₁.gcd W, y % d = c →
          y ∈ Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W)) := by
  classical
  intro c hc
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x₀, hx₀lt, hx₀mod, hx₀out⟩, ⟨y₀, hy₀lt, hy₀mod, hy₀out⟩⟩ := hcon
  have hW0pos : 0 < W / v₀.gcd W :=
    Nat.div_pos (Nat.gcd_le_right v₀ hW) (Nat.gcd_pos_of_pos_right v₀ hW)
  have hW1pos : 0 < W / v₁.gcd W :=
    Nat.div_pos (Nat.gcd_le_right v₁ hW) (Nat.gcd_pos_of_pos_right v₁ hW)
  have hdpos : 0 < d := by
    rw [hd]
    exact Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hW0pos
  have hm₀ : d * ((W / v₀.gcd W) / d) = W / v₀.gcd W :=
    Nat.mul_div_cancel' (by rw [hd]; exact Nat.gcd_dvd_left _ _)
  have hm₁ : d * ((W / v₁.gcd W) / d) = W / v₁.gcd W :=
    Nat.mul_div_cancel' (by rw [hd]; exact Nat.gcd_dvd_right _ _)
  have hM0pos : 0 < (W / v₀.gcd W) / d :=
    Nat.pos_of_dvd_of_pos ⟨d, by rw [Nat.mul_comm]; exact hm₀.symm⟩ hW0pos
  have hM1pos : 0 < (W / v₁.gcd W) / d :=
    Nat.pos_of_dvd_of_pos ⟨d, by rw [Nat.mul_comm]; exact hm₁.symm⟩ hW1pos
  have hcop01 : Nat.Coprime ((W / v₀.gcd W) / d) ((W / v₁.gcd W) / d) := by
    rw [hd]
    exact Nat.coprime_div_gcd_div_gcd
      (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hW0pos)
  have hx0 : x₀ = d * (x₀ / d) + c := by
    have h := Nat.div_add_mod x₀ d
    rw [hx₀mod] at h
    exact h.symm
  have hy0 : y₀ = d * (y₀ / d) + c := by
    have h := Nat.div_add_mod y₀ d
    rw [hy₀mod] at h
    exact h.symm
  obtain ⟨k, hk⟩ := Nat.chineseRemainder hcop01 (x₀ / d) (y₀ / d)
  -- `z` 为 CRT 拼出的类代表（模 `M₀ * M₁` 约化）
  have hz0 : (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)))
      % ((W / v₀.gcd W) / d) = x₀ / d := by
    have h1 : (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)))
        % ((W / v₀.gcd W) / d) = k % ((W / v₀.gcd W) / d) :=
      Nat.mod_mod_of_dvd _ ⟨((W / v₁.gcd W) / d), rfl⟩
    rw [h1]
    have h2 : k % ((W / v₀.gcd W) / d) = (x₀ / d) % ((W / v₀.gcd W) / d) := hk.1
    rw [h2, Nat.mod_eq_of_lt]
    have hlt : d * (x₀ / d) < d * ((W / v₀.gcd W) / d) := by
      rw [hm₀]; omega
    exact (Nat.mul_lt_mul_left hdpos).mp hlt
  have hz1 : (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)))
      % ((W / v₁.gcd W) / d) = y₀ / d := by
    have h1 : (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)))
        % ((W / v₁.gcd W) / d) = k % ((W / v₁.gcd W) / d) :=
      Nat.mod_mod_of_dvd _ ⟨((W / v₀.gcd W) / d), by rw [Nat.mul_comm]⟩
    rw [h1]
    have h2 : k % ((W / v₁.gcd W) / d) = (y₀ / d) % ((W / v₁.gcd W) / d) := hk.2
    rw [h2, Nat.mod_eq_of_lt]
    have hlt : d * (y₀ / d) < d * ((W / v₁.gcd W) / d) := by
      rw [hm₁]; omega
    exact (Nat.mul_lt_mul_left hdpos).mp hlt
  -- 拼点 `a = c + d * z` 小于 `lcm (W'₀, W'₁) ≤ W / 5`
  have hapos : c + d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)))
      < (W / v₀.gcd W) * ((W / v₁.gcd W) / d) := by
    have hzlt : k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d))
        < ((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d) :=
      Nat.mod_lt _ (Nat.mul_pos hM0pos hM1pos)
    have hL : (W / v₀.gcd W) * ((W / v₁.gcd W) / d)
        = d * (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)) := by
      conv_lhs => rw [← hm₀]
      ring
    have h1 : d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)) + 1)
        ≤ d * (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)) :=
      Nat.mul_le_mul (le_refl d) (by omega)
    have h2 : c + d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)))
        < d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)) + 1) := by
      have he : d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)) + 1)
          = d + d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d))) := by
        ring
      omega
    rw [hL]
    omega
  have hLdvdN : (W / v₀.gcd W) * ((W / v₁.gcd W) / d) ∣ W / 5 := by
    have h0N : (W / v₀.gcd W) ∣ W / 5 := by
      have hkey : 5 * (W / 5)
          = 5 * ((W / v₀.gcd W) * (v₀.gcd W / 5)) := by
        calc 5 * (W / 5) = W := Nat.mul_div_cancel' h5
        _ = (v₀.gcd W) * (W / v₀.gcd W) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
        _ = (5 * (v₀.gcd W / 5)) * (W / v₀.gcd W) := by
            rw [Nat.mul_div_cancel' hfc0]
        _ = 5 * ((W / v₀.gcd W) * (v₀.gcd W / 5)) := by ring
      exact ⟨v₀.gcd W / 5, Nat.mul_left_cancel (by norm_num) hkey⟩
    have h1N : (W / v₁.gcd W) ∣ W / 5 := by
      have hkey : 5 * (W / 5)
          = 5 * ((W / v₁.gcd W) * (v₁.gcd W / 5)) := by
        calc 5 * (W / 5) = W := Nat.mul_div_cancel' h5
        _ = (v₁.gcd W) * (W / v₁.gcd W) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)).symm
        _ = (5 * (v₁.gcd W / 5)) * (W / v₁.gcd W) := by
            rw [Nat.mul_div_cancel' hfc1]
        _ = 5 * ((W / v₁.gcd W) * (v₁.gcd W / 5)) := by ring
      exact ⟨v₁.gcd W / 5, Nat.mul_left_cancel (by norm_num) hkey⟩
    have hlcm : Nat.lcm (W / v₀.gcd W) (W / v₁.gcd W)
        = (W / v₀.gcd W) * ((W / v₁.gcd W) / d) := by
      apply Nat.mul_left_cancel hdpos
      calc d * Nat.lcm (W / v₀.gcd W) (W / v₁.gcd W)
          = (W / v₀.gcd W) * (W / v₁.gcd W) := by
            rw [hd, Nat.gcd_mul_lcm]
        _ = d * ((W / v₀.gcd W) * ((W / v₁.gcd W) / d)) := by
            conv_lhs => rw [← hm₁]
            ring
    exact hlcm ▸ Nat.lcm_dvd h0N h1N
  have haN : c + d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d)))
      < W / 5 :=
    lt_of_lt_of_le hapos
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hW h5) (by norm_num)) hLdvdN)
  -- 拼点的约化读数恰为两侧漏点
  have ha0 : (c + d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d))))
      % (W / v₀.gcd W) = x₀ := by
    have hcM : c < d * ((W / v₀.gcd W) / d) :=
      lt_of_lt_of_le hc (by
        calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * ((W / v₀.gcd W) / d) := Nat.mul_le_mul (le_refl d) hM0pos)
    have hsum : c + d * (x₀ / d) = x₀ := by
      rw [Nat.add_comm]; exact hx0.symm
    have hx0' : x₀ < d * ((W / v₀.gcd W) / d) := by
      rwa [← hm₀] at hx₀lt
    have hstep : (c + d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d))))
        % (d * ((W / v₀.gcd W) / d)) = x₀ := by
      rw [Nat.add_mod, mul_mod_mul d _ ((W / v₀.gcd W) / d) hM0pos hdpos,
        hz0, Nat.mod_eq_of_lt hcM, hsum]
      exact Nat.mod_eq_of_lt hx0'
    rwa [hm₀] at hstep
  have ha1 : (c + d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d))))
      % (W / v₁.gcd W) = y₀ := by
    have hcM : c < d * ((W / v₁.gcd W) / d) :=
      lt_of_lt_of_le hc (by
        calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * ((W / v₁.gcd W) / d) := Nat.mul_le_mul (le_refl d) hM1pos)
    have hsum : c + d * (y₀ / d) = y₀ := by
      rw [Nat.add_comm]; exact hy0.symm
    have hy0' : y₀ < d * ((W / v₁.gcd W) / d) := by
      rwa [← hm₁] at hy₀lt
    have hstep : (c + d * (k % (((W / v₀.gcd W) / d) * ((W / v₁.gcd W) / d))))
        % (d * ((W / v₁.gcd W) / d)) = y₀ := by
      rw [Nat.add_mod, mul_mod_mul d _ ((W / v₁.gcd W) / d) hM1pos hdpos,
        hz1, Nat.mod_eq_of_lt hcM, hsum]
      exact Nat.mod_eq_of_lt hy0'
    rwa [hm₁] at hstep
  have hfiber := fc_pair_fiber_cover_of_two_fc hW h5 hcov hfc0 hfc1 h2 haN
  rcases hfiber with hf | hf
  · have hmem := (mem_badF5_mod hW).mp hf
    rw [ha0] at hmem
    exact hx₀out hmem.2
  · have hmem := (mem_badF5_mod hW).mp hf
    rw [ha1] at hmem
    exact hy₀out hmem.2

/-- 约化深度至少 2：`0 < v < W` 时 `2 ≤ W / gcd (v, W)`。 -/
theorem two_le_div_gcd {W v : ℕ} (hW : 0 < W) (hv : 0 < v ∧ v < W) :
    2 ≤ W / v.gcd W := by
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W / v.gcd W :=
    Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  by_contra hlt
  push Not at hlt
  have h1 : W / v.gcd W = 1 := by omega
  have hWeq : W = v.gcd W * (W / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  rw [h1, Nat.mul_one] at hWeq
  have hle : v.gcd W ≤ v := Nat.gcd_le_left W hv.1
  omega

/-- 约化坏集不满全集：`Bpat5 W' v' ≠ range W'`——否则
`e5Of = 3 * W' ≤ 4` 与 `W' ≥ 2` 矛盾。 -/
theorem bpat5_ne_full_range {W v : ℕ} (hW : 0 < W) (hv : 0 < v ∧ v < W) :
    ¬ ∀ c < W / v.gcd W, c ∈ Bpat5 (W / v.gcd W) (v / v.gcd W) := by
  intro hfull
  have hA : Bpat5 (W / v.gcd W) (v / v.gcd W)
      = Finset.range (W / v.gcd W) := by
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro x hx
    exact hfull x (Finset.mem_range.mp hx)
  have hcard : (Bpat5 (W / v.gcd W) (v / v.gcd W)).card
      = W / v.gcd W := by rw [hA, Finset.card_range]
  have he : e5Of W v = 3 * ((W / v.gcd W : ℕ) : ℤ) := by
    have h1 : e5Of W v = 5 * ((Bset5 (W / v.gcd W) (v / v.gcd W)).card : ℤ)
        - 2 * ((W / v.gcd W : ℕ) : ℤ) := rfl
    rw [← bpat5_card_eq, hcard] at h1
    rw [h1]; push_cast; ring
  have hb := (e5Of_bounds hW (v := v)).2
  rw [he] at hb
  have hW' : 2 ≤ W / v.gcd W := two_le_div_gcd hW hv
  have hW'z : (2 : ℤ) ≤ ((W / v.gcd W : ℕ) : ℤ) := by exact_mod_cast hW'
  omega

/-- **小 `W'` 有限核查**（`decide`）：`W' ≤ 8` 的互素约化对若
覆盖全集则必不交且 `W' ∈ {3, 4, 8}`（探针中四对互补对的
`(3, ·)`, `(4, ·)`, `(8, ·)` 三层）。 -/
theorem reduced_disjoint_small :
    ∀ W' < 9, ∀ v₀ < 9, ∀ v₁ < 9, 2 ≤ W' → v₀ < W' → v₁ < W' →
      Nat.Coprime v₀ W' → Nat.Coprime v₁ W' →
      Bpat5 W' v₀ ∪ Bpat5 W' v₁ = Finset.range W' →
      (Bpat5 W' v₀ ∩ Bpat5 W' v₁).card = 0 ∧ (W' = 3 ∨ W' = 4 ∨ W' = 8) := by
  intro W' hW' v₀ hv₀ v₁ hv₁ h2 hlt0 hlt1 hcop0 hcop1 hunion
  interval_cases W' <;> interval_cases v₀ <;> interval_cases v₁ <;>
    first
      | exact absurd hcop0 (by decide)
      | exact absurd hcop1 (by decide)
      | exact absurd hunion (by decide)
      | exact ⟨by decide, by decide⟩

/-- **2-FC 约化对分类**：覆盖 + 两 FC 时两约化深度相等、
`∈ {3, 4, 8}`，且两约化坏集不交。 -/
theorem two_fc_classif {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    (hv₀ : 0 < v₀ ∧ v₀ < W) (hv₁ : 0 < v₁ ∧ v₁ < W) :
    W / v₀.gcd W = W / v₁.gcd W
      ∧ (W / v₀.gcd W = 3 ∨ W / v₀.gcd W = 4 ∨ W / v₀.gcd W = 8)
      ∧ (Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W)
          ∩ Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W)).card = 0 := by
  classical
  have hW0 : 2 ≤ W / v₀.gcd W := two_le_div_gcd hW hv₀
  have hW1 : 2 ≤ W / v₁.gcd W := two_le_div_gcd hW hv₁
  have hcop0 : Nat.Coprime (v₀ / v₀.gcd W) (W / v₀.gcd W) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v₀ hW)
  have hcop1 : Nat.Coprime (v₁ / v₁.gcd W) (W / v₁.gcd W) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v₁ hW)
  have hB := class_cover_of_two_fc hW h5 hcov hfc0 hfc1 h2 hv₀ hv₁ rfl
  have hA0 : ∀ c < Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W),
      Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) < W / v₀.gcd W →
      ¬ ∀ x < W / v₀.gcd W, x % Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) = c →
        x ∈ Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W) := by
    intro c hc hdlt hfull
    obtain ⟨x, hxlt, hxmod, hxout⟩ :=
      bpat5_not_full_class hW0 hcop0 (Nat.gcd_dvd_left _ _) hdlt hc
    exact hxout (hfull x hxlt hxmod)
  have hA1 : ∀ c < Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W),
      Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) < W / v₁.gcd W →
      ¬ ∀ y < W / v₁.gcd W, y % Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) = c →
        y ∈ Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W) := by
    intro c hc hdlt hfull
    obtain ⟨x, hxlt, hxmod, hxout⟩ :=
      bpat5_not_full_class hW1 hcop1 (Nat.gcd_dvd_right _ _) hdlt hc
    exact hxout (hfull x hxlt hxmod)
  have hdpos : 0 < Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) :=
    Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) (by omega)
  have hdeq : Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) = W / v₀.gcd W
      ∨ Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) = W / v₁.gcd W := by
    by_contra hcon
    push Not at hcon
    have hd0 : Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) < W / v₀.gcd W :=
      lt_of_le_of_ne (Nat.gcd_le_left _ (by omega)) hcon.1
    have hd1 : Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) < W / v₁.gcd W :=
      lt_of_le_of_ne (Nat.gcd_le_right _ (by omega)) hcon.2
    rcases hB 0 hdpos with hf | hf
    · exact hA0 0 hdpos hd0 hf
    · exact hA1 0 hdpos hd1 hf
  have hWeq : W / v₀.gcd W = W / v₁.gcd W := by
    rcases hdeq with hd | hd
    · by_cases hd1 : Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) < W / v₁.gcd W
      · exfalso
        apply bpat5_ne_full_range hW hv₀
        intro c hc
        rcases hB c (by rw [hd]; exact hc) with hf | hf
        · exact hf c hc (by rw [hd]; exact Nat.mod_eq_of_lt hc)
        · exact absurd hf (hA1 c (by rw [hd]; exact hc) hd1)
      · have he : Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) = W / v₁.gcd W :=
          le_antisymm (Nat.gcd_le_right _ (by omega)) (by omega)
        rw [hd] at he
        exact he
    · by_cases hd0 : Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) < W / v₀.gcd W
      · exfalso
        apply bpat5_ne_full_range hW hv₁
        intro c hc
        rcases hB c (by rw [hd]; exact hc) with hf | hf
        · exact absurd hf (hA0 c (by rw [hd]; exact hc) hd0)
        · exact hf c hc (by rw [hd]; exact Nat.mod_eq_of_lt hc)
      · have he : Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) = W / v₀.gcd W :=
          le_antisymm (Nat.gcd_le_left _ (by omega)) (by omega)
        rw [hd] at he
        exact he.symm
  have hdW : Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) = W / v₀.gcd W := by
    rcases hdeq with h | h
    · exact h
    · rw [h]; exact hWeq.symm
  -- 同层并覆盖
  have hunion : Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W)
      ∪ Bpat5 (W / v₀.gcd W) (v₁ / v₁.gcd W)
      = Finset.range (W / v₀.gcd W) := by
    apply Finset.Subset.antisymm
    · apply Finset.union_subset (Finset.filter_subset _ _)
      have hsub : Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W)
          ⊆ Finset.range (W / v₁.gcd W) := Finset.filter_subset _ _
      rwa [← hWeq] at hsub
    · intro x hx
      rw [Finset.mem_range] at hx
      have hx' : x < Nat.gcd (W / v₀.gcd W) (W / v₁.gcd W) := by
        rw [hdW]; exact hx
      rcases hB x hx' with hf | hf
      · exact Finset.mem_union.mpr
          (Or.inl (hf x hx (by rw [hdW]; exact Nat.mod_eq_of_lt hx)))
      · have hx1 : x < W / v₁.gcd W := by rw [← hWeq]; exact hx
        have hmem1 := hf x hx1 (by rw [hdW]; exact Nat.mod_eq_of_lt hx)
        exact Finset.mem_union.mpr (Or.inr (by rwa [← hWeq] at hmem1))
  -- 尺寸界：`5 * W'₀ ≤ 5 * (|A₀| + |A₁|) = 4 * W'₀ + e₀ + e₁ ≤ 4 * W'₀ + 8`
  have hsize : W / v₀.gcd W ≤ 8 := by
    have he0 : (5 : ℤ) * ((Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W)).card : ℤ)
        = 2 * ((W / v₀.gcd W : ℕ) : ℤ) + e5Of W v₀ := by
      have h1 : e5Of W v₀
          = 5 * ((Bset5 (W / v₀.gcd W) (v₀ / v₀.gcd W)).card : ℤ)
            - 2 * ((W / v₀.gcd W : ℕ) : ℤ) := rfl
      rw [← bpat5_card_eq] at h1
      omega
    have he1 : (5 : ℤ) * ((Bpat5 (W / v₀.gcd W) (v₁ / v₁.gcd W)).card : ℤ)
        = 2 * ((W / v₀.gcd W : ℕ) : ℤ) + e5Of W v₁ := by
      have h1 : e5Of W v₁
          = 5 * ((Bset5 (W / v₁.gcd W) (v₁ / v₁.gcd W)).card : ℤ)
            - 2 * ((W / v₁.gcd W : ℕ) : ℤ) := rfl
      rw [← bpat5_card_eq] at h1
      have h2 : (5 : ℤ) * ((Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W)).card : ℤ)
          = 2 * ((W / v₁.gcd W : ℕ) : ℤ) + e5Of W v₁ := by omega
      rwa [← hWeq] at h2
    have hge : ((W / v₀.gcd W : ℕ) : ℤ)
        ≤ ((Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W)).card : ℤ)
          + ((Bpat5 (W / v₀.gcd W) (v₁ / v₁.gcd W)).card : ℤ) := by
      have h := Finset.card_union_le
        (Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W))
        (Bpat5 (W / v₀.gcd W) (v₁ / v₁.gcd W))
      rw [hunion, Finset.card_range] at h
      exact_mod_cast h
    have hb0 := (e5Of_bounds hW (v := v₀)).2
    have hb1 := (e5Of_bounds hW (v := v₁)).2
    have hW0z : (2 : ℤ) ≤ ((W / v₀.gcd W : ℕ) : ℤ) := by exact_mod_cast hW0
    omega
  -- 有限核查收尾
  have hv0' : v₀ / v₀.gcd W < W / v₀.gcd W := by
    have hle : v₀ / v₀.gcd W ≤ W / v₀.gcd W := Nat.div_le_div_right hv₀.2.le
    have hne : v₀ / v₀.gcd W ≠ W / v₀.gcd W := by
      intro heq
      have hcop0' : Nat.gcd (v₀ / v₀.gcd W) (W / v₀.gcd W) = 1 := hcop0
      have hgg : Nat.gcd (v₀ / v₀.gcd W) (W / v₀.gcd W)
          = W / v₀.gcd W := by
        conv_lhs => rw [heq]
        exact Nat.gcd_self _
      rw [hcop0'] at hgg
      omega
    exact lt_of_le_of_ne hle hne
  have hv1' : v₁ / v₁.gcd W < W / v₀.gcd W := by
    have hle : v₁ / v₁.gcd W ≤ W / v₁.gcd W := Nat.div_le_div_right hv₁.2.le
    have hne : v₁ / v₁.gcd W ≠ W / v₁.gcd W := by
      intro heq
      have hcop1' : Nat.gcd (v₁ / v₁.gcd W) (W / v₁.gcd W) = 1 := hcop1
      have hgg : Nat.gcd (v₁ / v₁.gcd W) (W / v₁.gcd W)
          = W / v₁.gcd W := by
        conv_lhs => rw [heq]
        exact Nat.gcd_self _
      rw [hcop1'] at hgg
      omega
    have hlt : v₁ / v₁.gcd W < W / v₁.gcd W := lt_of_le_of_ne hle hne
    rwa [← hWeq] at hlt
  have hcop1' : Nat.Coprime (v₁ / v₁.gcd W) (W / v₀.gcd W) := by
    rwa [← hWeq] at hcop1
  obtain ⟨hdisj, hmem⟩ := reduced_disjoint_small (W / v₀.gcd W) (by omega)
    (v₀ / v₀.gcd W) (by omega) (v₁ / v₁.gcd W) (by omega)
    hW0 hv0' hv1' hcop0 hcop1' hunion
  have hfeq : Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W)
      = Bpat5 (W / v₀.gcd W) (v₁ / v₁.gcd W) := by rw [hWeq]
  exact ⟨hWeq, hmem, by rw [hfeq]; exact hdisj⟩

/-- **K4-1d-T 关闭**：2-FC 覆盖时提升交集计数 `t = 0`
（强于 `4 ∣ t`；即 K4-1c-F 在 2-FC 层的计数形）。 -/
theorem two_fc_t_eq_zero {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    (hv₀ : 0 < v₀ ∧ v₀ < W) (hv₁ : 0 < v₁ ∧ v₁ < W) :
    (((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₀))
      ∩ ((Finset.range (W / 5)).filter (fun a => a ∈ BadF5 W v₁))).card
      = 0 := by
  classical
  obtain ⟨hWeq, -, hdisj⟩ := two_fc_classif hW h5 hcov hfc0 hfc1 h2 hv₀ hv₁
  rw [Finset.card_eq_zero] at hdisj
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have ha' := Finset.mem_inter.mp ha
  have ha0 := (Finset.mem_filter.mp ha'.1).2
  have ha1 := (Finset.mem_filter.mp ha'.2).2
  have hm0 := (mem_badF5_mod hW).mp ha0
  have hm1 := (mem_badF5_mod hW).mp ha1
  have hmem : a % (W / v₀.gcd W) ∈ Bpat5 (W / v₀.gcd W) (v₀ / v₀.gcd W)
      ∩ Bpat5 (W / v₁.gcd W) (v₁ / v₁.gcd W) := by
    apply Finset.mem_inter.mpr
    refine ⟨hm0.2, ?_⟩
    have e : a % (W / v₁.gcd W) = a % (W / v₀.gcd W) := by rw [hWeq]
    rw [e] at hm1
    exact hm1.2
  rw [hdisj] at hmem
  exact Finset.notMem_empty _ hmem

end LonelyRunner
