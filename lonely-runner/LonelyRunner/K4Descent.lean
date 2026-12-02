/-
# Lonely Runner — k=4 支 (iii)：截面下降（集合层）与素数层界（里程碑 30）

M23 的截面机制停在计数层：不交覆盖 ⟹ 每个奇素数 `p ∣ W` 的
截面被三坏集恰好分划、约化层重过算术筛。本文件把截面提升到
**集合层**：截面点双射 `r ↦ (p(2r+1)−1)/2` 逐点保持坏性
（`mem_badF5_div_iff`），故不交覆盖沿任何奇素数截面**下降**
为同杀手在 `W/p` 层的不交覆盖（`disjoint_cover_descent_odd`），
原始性保持（约化层 gcd 整除原 gcd），迭代得任意奇因子 `d ∣ W`
的下降（`primitive_disjoint_cover_descent_odd`）。于是「W' 层
无原始不交覆盖」沿奇数倍向上遗传（15·奇数、30·奇数两族
推论）——这是 K4-4c-P-C 组装的下降机器。

另含不交覆盖的失败方程（`sum_e5Of_eq_of_disjoint_cover`）
与**素数层一致界**：素数层 `p > 15` 无原始不交覆盖
（`no_primitive_disjoint_cover_prime`；失败方程模 p 化归 +
`e5Of ∈ [−5, 4]` 界 + 五倍计数模 5 约束，纯算术）。
假设 (ii) 全程未使用。
-/

import LonelyRunner.K4Sect
import LonelyRunner.K4Prim
import LonelyRunner.K4Close30

namespace LonelyRunner

/-- 截面点的层间换算：`2·((p(2r+1)−1)/2) + 1 = p(2r+1)`（p 奇）。 -/
theorem two_mul_section_pt_add_one {p r : ℕ} (hp : Odd p) :
    2 * ((p * (2 * r + 1) - 1) / 2) + 1 = p * (2 * r + 1) := by
  obtain ⟨s, hs⟩ := hp.mul ⟨r, rfl⟩
  have h1 : (p * (2 * r + 1) - 1) / 2 = s := by omega
  omega

/-- **截面成员等价（点级）**：`p` 奇、`p ∣ W` 时，约化层点
`r ∈ BadF5 (W/p) v` ⟺ 截面点 `(p(2r+1)−1)/2 ∈ BadF5 W v`。
这是 `badF5_inter_classP_card` 的集合层原型（同一双射）。 -/
theorem mem_badF5_div_iff {p W v r : ℕ} (hp : Odd p) (hW : 0 < W)
    (hpW : p ∣ W) :
    r ∈ BadF5 (W / p) v ↔ (p * (2 * r + 1) - 1) / 2 ∈ BadF5 W v := by
  have hp_pos : 0 < p := by
    obtain ⟨t, ht⟩ := hp; omega
  have h2m : 2 * ((p * (2 * r + 1) - 1) / 2) + 1 = p * (2 * r + 1) :=
    two_mul_section_pt_add_one hp
  have hmul : p * (2 * (W / p)) = 2 * W := by
    rw [show p * (2 * (W / p)) = 2 * (p * (W / p)) from by ring,
      Nat.mul_div_cancel' hpW]
  rw [mem_badF5, mem_badF5]
  constructor
  · rintro ⟨hr, hbad⟩
    have hle : p * (2 * r + 1) ≤ 2 * W := by
      have h1 : 2 * r + 1 ≤ 2 * (W / p) := by omega
      have h2 := Nat.mul_le_mul_left p h1
      rwa [hmul] at h2
    refine ⟨by omega, ?_⟩
    have e : (2 * ((p * (2 * r + 1) - 1) / 2) + 1) * v
        = (p * (2 * r + 1)) * v := by rw [h2m]
    rw [e]
    exact (badCond5_p_mul hp_pos hW hpW).mpr hbad
  · rintro ⟨hmW, hbad⟩
    refine ⟨?_, ?_⟩
    · have hle : p * (2 * r + 1) ≤ 2 * W := by omega
      have hle' : p * (2 * r + 1) ≤ p * (2 * (W / p)) := by
        rwa [← hmul] at hle
      have hle2 : 2 * r + 1 ≤ 2 * (W / p) :=
        Nat.le_of_mul_le_mul_left hle' hp_pos
      omega
    · have e : (2 * ((p * (2 * r + 1) - 1) / 2) + 1) * v
          = (p * (2 * r + 1)) * v := by rw [h2m]
      rw [e] at hbad
      exact (badCond5_p_mul hp_pos hW hpW).mp hbad

/-- **截面下降（集合层，一步）**：`p` 奇、`p ∣ W` 时，`W` 层的
不交覆盖 ⟹ 同杀手在 `W/p` 层仍是不交覆盖。 -/
theorem disjoint_cover_descent_odd {p W v₀ v₁ v₂ : ℕ} (hp : Odd p)
    (hW : 0 < W) (hpW : p ∣ W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hcover : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    (BadF5 (W / p) v₀ ∩ BadF5 (W / p) v₁).card = 0
    ∧ (BadF5 (W / p) v₀ ∩ BadF5 (W / p) v₂).card = 0
    ∧ (BadF5 (W / p) v₁ ∩ BadF5 (W / p) v₂).card = 0
    ∧ BadF5 (W / p) v₀ ∪ BadF5 (W / p) v₁ ∪ BadF5 (W / p) v₂
      = Finset.range (W / p) := by
  have hdisj : ∀ {a b : ℕ}, (BadF5 W a ∩ BadF5 W b).card = 0 →
      (BadF5 (W / p) a ∩ BadF5 (W / p) b).card = 0 := by
    intro a b hab
    rw [Finset.card_eq_zero] at hab ⊢
    rw [Finset.eq_empty_iff_forall_notMem] at hab ⊢
    intro x hx
    rw [Finset.mem_inter] at hx
    have h1 := (mem_badF5_div_iff hp hW hpW (v := a)).mp hx.1
    have h2 := (mem_badF5_div_iff hp hW hpW (v := b)).mp hx.2
    exact hab _ (Finset.mem_inter.mpr ⟨h1, h2⟩)
  refine ⟨hdisj h01, hdisj h02, hdisj h12, ?_⟩
  apply Finset.Subset.antisymm
  · intro r hr
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hr with h | h
    · rcases Finset.mem_union.mp h with h | h <;> exact (mem_badF5.mp h).1
    · exact (mem_badF5.mp h).1
  · intro r hr
    rw [Finset.mem_range] at hr
    have hmr : (p * (2 * r + 1) - 1) / 2 < W := by
      have h2m : 2 * ((p * (2 * r + 1) - 1) / 2) + 1 = p * (2 * r + 1) :=
        two_mul_section_pt_add_one hp
      have hle : p * (2 * r + 1) ≤ 2 * W := by
        have h1 : 2 * r + 1 ≤ 2 * (W / p) := by omega
        have h2 := Nat.mul_le_mul_left p h1
        rwa [show p * (2 * (W / p)) = 2 * (p * (W / p)) from by ring,
          Nat.mul_div_cancel' hpW] at h2
      omega
    have hmem : (p * (2 * r + 1) - 1) / 2
        ∈ BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ := by
      rw [hcover]; exact Finset.mem_range.mpr hmr
    rcases Finset.mem_union.mp hmem with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inl ((mem_badF5_div_iff hp hW hpW).mpr h))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
          (Or.inr ((mem_badF5_div_iff hp hW hpW).mpr h))))
    · exact Finset.mem_union.mpr
        (Or.inr ((mem_badF5_div_iff hp hW hpW).mpr h))

/-- 截面下降保持原始性（整除层）：约化层联合 gcd 整除原联合 gcd。 -/
theorem gcd_div_dvd_gcd {p W v₀ v₁ v₂ : ℕ} (hp : 0 < p) (hpW : p ∣ W) :
    Nat.gcd (W / p) (Nat.gcd v₀ (Nat.gcd v₁ v₂))
      ∣ Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ v₂)) := by
  apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
  apply dvd_trans (Nat.gcd_dvd_left _ _)
  obtain ⟨q, hq⟩ := hpW
  refine ⟨p, ?_⟩
  rw [hq, Nat.mul_div_cancel_left q hp]
  exact Nat.mul_comm p q

/-- **截面下降（迭代）**：`d` 奇、`d ∣ W` 时，`W` 层的原始不交
覆盖 ⟹ 同杀手在 `W/d` 层仍是原始不交覆盖。对 `d` 强归纳：
取素因子 `p ∣ d` 一步下降后递归（约化层 gcd 整除 1 故为 1）。 -/
theorem primitive_disjoint_cover_descent_odd {v₀ v₁ v₂ : ℕ} :
    ∀ (W d : ℕ), 0 < W → Odd d → d ∣ W →
    Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1 →
    (BadF5 W v₀ ∩ BadF5 W v₁).card = 0 →
    (BadF5 W v₀ ∩ BadF5 W v₂).card = 0 →
    (BadF5 W v₁ ∩ BadF5 W v₂).card = 0 →
    BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W →
    Nat.gcd (W / d) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1
    ∧ (BadF5 (W / d) v₀ ∩ BadF5 (W / d) v₁).card = 0
    ∧ (BadF5 (W / d) v₀ ∩ BadF5 (W / d) v₂).card = 0
    ∧ (BadF5 (W / d) v₁ ∩ BadF5 (W / d) v₂).card = 0
    ∧ BadF5 (W / d) v₀ ∪ BadF5 (W / d) v₁ ∪ BadF5 (W / d) v₂
        = Finset.range (W / d) := by
  intro W d
  induction d using Nat.strong_induction_on generalizing W with
  | _ d ih =>
    intro hW hd hdW hprim h01 h02 h12 hcover
    have hdpos : 0 < d := by
      obtain ⟨t, ht⟩ := hd; omega
    by_cases hd1 : d = 1
    · subst hd1
      rw [Nat.div_one]
      exact ⟨hprim, h01, h02, h12, hcover⟩
    · obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      have hpodd : Odd p := by
        rcases hpp.eq_two_or_odd with h | h
        · exfalso
          obtain ⟨r, hr⟩ : Even d := even_iff_two_dvd.mpr (h ▸ hpd)
          obtain ⟨t, ht⟩ := hd
          omega
        · exact Nat.odd_iff.mpr h
      have hpW : p ∣ W := dvd_trans hpd hdW
      obtain ⟨h01', h02', h12', hcover'⟩ :=
        disjoint_cover_descent_odd hpodd hW hpW h01 h02 h12 hcover
      have hprim' : Nat.gcd (W / p) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1 :=
        Nat.dvd_one.mp (hprim ▸ gcd_div_dvd_gcd hpp.pos hpW)
      have hWp_pos : 0 < W / p := Nat.div_pos (Nat.le_of_dvd hW hpW) hpp.pos
      have hd'odd : Odd (d / p) := by
        have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
        rw [← hd_eq] at hd
        exact (Nat.odd_mul.mp hd).2
      have hd'W : d / p ∣ W / p := by
        obtain ⟨k, hk⟩ := hdW
        refine ⟨k, ?_⟩
        have hdk : d * k = p * ((d / p) * k) := by
          calc d * k = (p * (d / p)) * k := by rw [Nat.mul_div_cancel' hpd]
            _ = p * ((d / p) * k) := by ring
        rw [hk, hdk, Nat.mul_div_cancel_left _ hpp.pos]
      have hlt : d / p < d := Nat.div_lt_self hdpos hpp.one_lt
      have hres := ih (d / p) hlt (W / p) hWp_pos hd'odd hd'W hprim'
        h01' h02' h12' hcover'
      rwa [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hpd] at hres

/-- **组装推论（15 的奇数倍）**：W₀ = 15·d（d 奇）无原始不交
覆盖——下降到 M22 已关闭的 W₀ = 15。 -/
theorem no_primitive_disjoint_cover_15_mul_odd {d v₀ v₁ v₂ : ℕ}
    (hd : Odd d) (hd0 : 0 < d)
    (hprim : Nat.gcd (15 * d) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (15 * d) v₀ ∩ BadF5 (15 * d) v₁).card = 0)
    (h02 : (BadF5 (15 * d) v₀ ∩ BadF5 (15 * d) v₂).card = 0)
    (h12 : (BadF5 (15 * d) v₁ ∩ BadF5 (15 * d) v₂).card = 0)
    (hcover : BadF5 (15 * d) v₀ ∪ BadF5 (15 * d) v₁
      ∪ BadF5 (15 * d) v₂ = Finset.range (15 * d)) :
    False := by
  have h := primitive_disjoint_cover_descent_odd (15 * d) d
    (Nat.mul_pos (by norm_num) hd0) hd (dvd_mul_left d 15) hprim
    h01 h02 h12 hcover
  have hdiv : (15 * d) / d = 15 := by
    rw [Nat.mul_comm 15 d]; exact Nat.mul_div_cancel_left 15 hd0
  rw [hdiv] at h
  exact no_primitive_disjoint_cover_15 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **组装推论（30 的奇数倍）**：W₀ = 30·d（d 奇）无原始不交
覆盖——下降到 M23 已关闭的 W₀ = 30。 -/
theorem no_primitive_disjoint_cover_30_mul_odd {d v₀ v₁ v₂ : ℕ}
    (hd : Odd d) (hd0 : 0 < d)
    (hprim : Nat.gcd (30 * d) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (30 * d) v₀ ∩ BadF5 (30 * d) v₁).card = 0)
    (h02 : (BadF5 (30 * d) v₀ ∩ BadF5 (30 * d) v₂).card = 0)
    (h12 : (BadF5 (30 * d) v₁ ∩ BadF5 (30 * d) v₂).card = 0)
    (hcover : BadF5 (30 * d) v₀ ∪ BadF5 (30 * d) v₁
      ∪ BadF5 (30 * d) v₂ = Finset.range (30 * d)) :
    False := by
  have h := primitive_disjoint_cover_descent_odd (30 * d) d
    (Nat.mul_pos (by norm_num) hd0) hd (dvd_mul_left d 30) hprim
    h01 h02 h12 hcover
  have hdiv : (30 * d) / d = 30 := by
    rw [Nat.mul_comm 30 d]; exact Nat.mul_div_cancel_left 30 hd0
  rw [hdiv] at h
  exact no_primitive_disjoint_cover_30 h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **不交覆盖的失败方程**：两两不交 + 全覆盖 ⟹
`Σᵢ gcd(vᵢ, W)·e5Of W vᵢ = −W`（由 `five_mul_badF5_card`
对三杀手求和、基数和为 W）。 -/
theorem sum_e5Of_eq_of_disjoint_cover {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hcover : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    (v₀.gcd W : ℤ) * e5Of W v₀ + (v₁.gcd W : ℤ) * e5Of W v₁
      + (v₂.gcd W : ℤ) * e5Of W v₂ = -(W : ℤ) := by
  have hdisj : ∀ {a b : ℕ}, (BadF5 W a ∩ BadF5 W b).card = 0 →
      Disjoint (BadF5 W a) (BadF5 W b) := by
    intro a b hab
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.card_eq_zero.mp hab
  have hcard : (BadF5 W v₀).card + (BadF5 W v₁).card
      + (BadF5 W v₂).card = W := by
    have h1 : (BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂).card
        = (BadF5 W v₀).card + (BadF5 W v₁).card + (BadF5 W v₂).card := by
      rw [Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨hdisj h02, hdisj h12⟩),
        Finset.card_union_of_disjoint (hdisj h01)]
    rw [hcover, Finset.card_range] at h1
    exact h1.symm
  have h0 := five_mul_badF5_card hW (v := v₀)
  have h1 := five_mul_badF5_card hW (v := v₁)
  have h2 := five_mul_badF5_card hW (v := v₂)
  have hcardZ : ((BadF5 W v₀).card : ℤ) + ((BadF5 W v₁).card : ℤ)
      + ((BadF5 W v₂).card : ℤ) = (W : ℤ) := by exact_mod_cast hcard
  omega

/-- 5 与素数 `p > 15` 互素意义下的整除传递（ℤ）：`5 ∣ p·X ⟹ 5 ∣ X`。 -/
theorem five_dvd_of_five_dvd_mul_prime {p : ℕ} (hp : p.Prime)
    (hp15 : 15 < p) {X : ℤ} (h : (5 : ℤ) ∣ (p : ℤ) * X) : (5 : ℤ) ∣ X := by
  have h5p : Nat.Prime 5 := by decide
  have h5abs : (5 : ℤ).natAbs = 5 := by decide
  have h1 : 5 ∣ p * X.natAbs := by
    have h' := (Int.natAbs_dvd_natAbs).mpr h
    rw [Int.natAbs_mul, Int.natAbs_natCast, h5abs] at h'
    exact h'
  rcases (h5p.dvd_mul).mp h1 with h | h
  · exfalso
    rcases (Nat.dvd_prime hp).mp h with h' | h' <;> omega
  · exact (Int.natAbs_dvd_natAbs).mp (by rwa [h5abs])

/-- **素数层算术引理**：`gᵢ ∈ {1, p}`（p 素数 > 15）、
`eᵢ ∈ [−5, 4]`、五倍计数 `5cᵢ = 2p + gᵢeᵢ`（`cᵢ ≥ 0`）与失败
方程 `Σ gᵢeᵢ = −p` 联立无解，除非三 `gᵢ` 全为 `p`（该情形由
原始性排除、在应用点以 `hnotall` 排除）。八种 `(g₀,g₁,g₂)`
逐一：全 1 由界直接关；恰一 `p` 由五倍计数模 5 迫其余两
`e ∈ {−2, 3}` 后由界关；恰两 `p` 由失败方程迫余下一 `e`
被 `p` 整除故为 0、再由五倍计数迫 `5 ∣ 2p` 关。 -/
theorem prime_arith_impossible {p : ℕ} (hp : p.Prime) (hp15 : 15 < p)
    {g₀ g₁ g₂ : ℕ} {e₀ e₁ e₂ c₀ c₁ c₂ : ℤ}
    (hg₀ : g₀ = 1 ∨ g₀ = p) (hg₁ : g₁ = 1 ∨ g₁ = p) (hg₂ : g₂ = 1 ∨ g₂ = p)
    (he₀ : -5 ≤ e₀ ∧ e₀ ≤ 4) (he₁ : -5 ≤ e₁ ∧ e₁ ≤ 4)
    (he₂ : -5 ≤ e₂ ∧ e₂ ≤ 4)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h5₀ : 5 * c₀ = 2 * (p : ℤ) + (g₀ : ℤ) * e₀)
    (h5₁ : 5 * c₁ = 2 * (p : ℤ) + (g₁ : ℤ) * e₁)
    (h5₂ : 5 * c₂ = 2 * (p : ℤ) + (g₂ : ℤ) * e₂)
    (hge : (g₀ : ℤ) * e₀ + (g₁ : ℤ) * e₁ + (g₂ : ℤ) * e₂ = -(p : ℤ))
    (hnotall : ¬ (g₀ = p ∧ g₁ = p ∧ g₂ = p)) :
    False := by
  have hp15' : (15 : ℤ) < (p : ℤ) := by exact_mod_cast hp15
  have hg0' : (g₀ : ℤ) = 1 ∨ (g₀ : ℤ) = (p : ℤ) := by exact_mod_cast hg₀
  have hg1' : (g₁ : ℤ) = 1 ∨ (g₁ : ℤ) = (p : ℤ) := by exact_mod_cast hg₁
  have hg2' : (g₂ : ℤ) = 1 ∨ (g₂ : ℤ) = (p : ℤ) := by exact_mod_cast hg₂
  rcases hg0' with h0 | h0 <;> rcases hg1' with h1 | h1 <;>
    rcases hg2' with h2 | h2 <;>
    (rw [h0] at hge h5₀; rw [h1] at hge h5₁; rw [h2] at hge h5₂)
  · -- (1,1,1)：界直接关
    omega
  · -- (1,1,p)：对杀手 0,1 用五倍计数模 5
    have hA : e₀ + e₁ + (p : ℤ) * e₂ = -(p : ℤ) := by omega
    have hB : 5 * (c₀ + c₁) = 3 * (p : ℤ) - (p : ℤ) * e₂ := by omega
    have hdvd : (5 : ℤ) ∣ (3 - e₂) :=
      five_dvd_of_five_dvd_mul_prime hp hp15
        ⟨c₀ + c₁, by rw [mul_sub]; omega⟩
    obtain ⟨k, hk⟩ := hdvd
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have he : e₂ = 3 := by omega
      rw [he] at hge; omega
    · have he : e₂ = -2 := by omega
      rw [he] at hge; omega
  · -- (1,p,1)：对杀手 0,2 用五倍计数模 5
    have hA : e₀ + e₂ + (p : ℤ) * e₁ = -(p : ℤ) := by omega
    have hB : 5 * (c₀ + c₂) = 3 * (p : ℤ) - (p : ℤ) * e₁ := by omega
    have hdvd : (5 : ℤ) ∣ (3 - e₁) :=
      five_dvd_of_five_dvd_mul_prime hp hp15
        ⟨c₀ + c₂, by rw [mul_sub]; omega⟩
    obtain ⟨k, hk⟩ := hdvd
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have he : e₁ = 3 := by omega
      rw [he] at hge; omega
    · have he : e₁ = -2 := by omega
      rw [he] at hge; omega
  · -- (1,p,p)：失败方程迫 p ∣ e₀ 故 e₀ = 0，五倍计数迫 5 ∣ 2p
    have hA : e₀ + (p : ℤ) * e₁ + (p : ℤ) * e₂ = -(p : ℤ) := by omega
    have hA2 : e₀ = -((p : ℤ) * (1 + e₁ + e₂)) := by
      rw [mul_add, mul_add]; omega
    have he0 : e₀ = 0 := by
      by_cases hX : 1 + e₁ + e₂ = 0
      · rw [hA2, hX]; simp
      · have habs : (p : ℤ) ≤ |(p : ℤ) * (1 + e₁ + e₂)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ))]
          exact calc (p : ℤ) = (p : ℤ) * 1 := by ring
            _ ≤ (p : ℤ) * |1 + e₁ + e₂| :=
                Int.mul_le_mul_of_nonneg_left (Int.one_le_abs hX)
                  (by positivity)
        have habs2 : |e₀| ≤ 5 := abs_le.mpr ⟨he₀.1, by omega⟩
        rw [hA2] at habs2
        simp only [abs_neg] at habs2
        omega
    rw [he0] at h5₀
    have hdvd : (5 : ℤ) ∣ (2 : ℤ) :=
      five_dvd_of_five_dvd_mul_prime hp hp15 ⟨c₀, by omega⟩
    obtain ⟨k, hk⟩ := hdvd
    omega
  · -- (p,1,1)：对杀手 1,2 用五倍计数模 5
    have hA : e₁ + e₂ + (p : ℤ) * e₀ = -(p : ℤ) := by omega
    have hB : 5 * (c₁ + c₂) = 3 * (p : ℤ) - (p : ℤ) * e₀ := by omega
    have hdvd : (5 : ℤ) ∣ (3 - e₀) :=
      five_dvd_of_five_dvd_mul_prime hp hp15
        ⟨c₁ + c₂, by rw [mul_sub]; omega⟩
    obtain ⟨k, hk⟩ := hdvd
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have he : e₀ = 3 := by omega
      rw [he] at hge; omega
    · have he : e₀ = -2 := by omega
      rw [he] at hge; omega
  · -- (p,1,p)：失败方程迫 p ∣ e₁ 故 e₁ = 0，五倍计数迫 5 ∣ 2p
    have hA : e₁ + (p : ℤ) * e₀ + (p : ℤ) * e₂ = -(p : ℤ) := by omega
    have hA2 : e₁ = -((p : ℤ) * (1 + e₀ + e₂)) := by
      rw [mul_add, mul_add]; omega
    have he1 : e₁ = 0 := by
      by_cases hX : 1 + e₀ + e₂ = 0
      · rw [hA2, hX]; simp
      · have habs : (p : ℤ) ≤ |(p : ℤ) * (1 + e₀ + e₂)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ))]
          exact calc (p : ℤ) = (p : ℤ) * 1 := by ring
            _ ≤ (p : ℤ) * |1 + e₀ + e₂| :=
                Int.mul_le_mul_of_nonneg_left (Int.one_le_abs hX)
                  (by positivity)
        have habs2 : |e₁| ≤ 5 := abs_le.mpr ⟨he₁.1, by omega⟩
        rw [hA2] at habs2
        simp only [abs_neg] at habs2
        omega
    rw [he1] at h5₁
    have hdvd : (5 : ℤ) ∣ (2 : ℤ) :=
      five_dvd_of_five_dvd_mul_prime hp hp15 ⟨c₁, by omega⟩
    obtain ⟨k, hk⟩ := hdvd
    omega
  · -- (p,p,1)：失败方程迫 p ∣ e₂ 故 e₂ = 0，五倍计数迫 5 ∣ 2p
    have hA : e₂ + (p : ℤ) * e₀ + (p : ℤ) * e₁ = -(p : ℤ) := by omega
    have hA2 : e₂ = -((p : ℤ) * (1 + e₀ + e₁)) := by
      rw [mul_add, mul_add]; omega
    have he2 : e₂ = 0 := by
      by_cases hX : 1 + e₀ + e₁ = 0
      · rw [hA2, hX]; simp
      · have habs : (p : ℤ) ≤ |(p : ℤ) * (1 + e₀ + e₁)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p : ℤ))]
          exact calc (p : ℤ) = (p : ℤ) * 1 := by ring
            _ ≤ (p : ℤ) * |1 + e₀ + e₁| :=
                Int.mul_le_mul_of_nonneg_left (Int.one_le_abs hX)
                  (by positivity)
        have habs2 : |e₂| ≤ 5 := abs_le.mpr ⟨he₂.1, by omega⟩
        rw [hA2] at habs2
        simp only [abs_neg] at habs2
        omega
    rw [he2] at h5₂
    have hdvd : (5 : ℤ) ∣ (2 : ℤ) :=
      five_dvd_of_five_dvd_mul_prime hp hp15 ⟨c₂, by omega⟩
    obtain ⟨k, hk⟩ := hdvd
    omega
  · -- (p,p,p)：原始性排除（应用点以 hnotall 形式给出）
    exact hnotall ⟨by exact_mod_cast h0, by exact_mod_cast h1,
      by exact_mod_cast h2⟩

/-- **素数层一致界**：素数 `p > 15` 层无原始不交覆盖。
`gcd(vᵢ, p) ∈ {1, p}`，失败方程 + `e5Of` 界 + 五倍计数
模 5 约束联立无解（`prime_arith_impossible`）；三 gcd 全为
`p` 时与原始性矛盾。 -/
theorem no_primitive_disjoint_cover_prime {p v₀ v₁ v₂ : ℕ}
    (hp : p.Prime) (hp15 : 15 < p)
    (hprim : Nat.gcd p (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 p v₀ ∩ BadF5 p v₁).card = 0)
    (h02 : (BadF5 p v₀ ∩ BadF5 p v₂).card = 0)
    (h12 : (BadF5 p v₁ ∩ BadF5 p v₂).card = 0)
    (hcover : BadF5 p v₀ ∪ BadF5 p v₁ ∪ BadF5 p v₂ = Finset.range p) :
    False := by
  have hp0 : 0 < p := hp.pos
  have hg0 : v₀.gcd p = 1 ∨ v₀.gcd p = p :=
    (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right v₀ p)
  have hg1 : v₁.gcd p = 1 ∨ v₁.gcd p = p :=
    (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right v₁ p)
  have hg2 : v₂.gcd p = 1 ∨ v₂.gcd p = p :=
    (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right v₂ p)
  have hnotall : ¬ (v₀.gcd p = p ∧ v₁.gcd p = p ∧ v₂.gcd p = p) := by
    rintro ⟨h0, h1, h2⟩
    have hv0 : p ∣ v₀ := h0 ▸ Nat.gcd_dvd_left v₀ p
    have hv1 : p ∣ v₁ := h1 ▸ Nat.gcd_dvd_left v₁ p
    have hv2 : p ∣ v₂ := h2 ▸ Nat.gcd_dvd_left v₂ p
    have hdvd : p ∣ Nat.gcd p (Nat.gcd v₀ (Nat.gcd v₁ v₂)) :=
      Nat.dvd_gcd dvd_rfl (Nat.dvd_gcd hv0 (Nat.dvd_gcd hv1 hv2))
    rw [hprim] at hdvd
    exact hp.ne_one (Nat.dvd_one.mp hdvd)
  exact prime_arith_impossible hp hp15 hg0 hg1 hg2
    (e5Of_bounds hp0) (e5Of_bounds hp0) (e5Of_bounds hp0)
    (by exact_mod_cast (BadF5 p v₀).card.zero_le)
    (by exact_mod_cast (BadF5 p v₁).card.zero_le)
    (by exact_mod_cast (BadF5 p v₂).card.zero_le)
    (five_mul_badF5_card hp0) (five_mul_badF5_card hp0)
    (five_mul_badF5_card hp0)
    (sum_e5Of_eq_of_disjoint_cover hp0 h01 h02 h12 hcover) hnotall

end LonelyRunner
