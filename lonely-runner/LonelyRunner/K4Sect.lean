/-
# Lonely Runner — k=4 p-截面机制层（里程碑 23，K4-4c-P-C 剩余族收口）

对应进展-23.md：把里程碑 22 的类 C（p = 5 截面）机制推广到任意奇
素数 p ∣ W 的截面，并给出一般 W 的 decide 组装桥：

- `badCond5_p_mul`：坏性缩放的一般 p 版（`badCond5_five_mul` 的推广）；
- `classP p W = {m < W : (2m+1) % p = 0}`，`classP_card`：基数 = W / p；
- `badF5_card_eq_bset5_card`：`|BadF5 W v| = |Bset5 W v|`（双射 m ↦ 2m+1）；
- `badF5_inter_classP_card`：**p-截面缩放恒等式**
  `|BadF5 W v ∩ classP p W| = |Bset5 (W/p) v|`；
- `sum_bset5_card_eq_of_disjoint_cover_p`：不交覆盖 ⟹ p-截面被三坏集
  恰好分划，`Σᵢ |Bset5 (W/p) vᵢ| = W/p`；
- `sum_e5Of_section_eq_of_disjoint_cover`：算术形推论——不交覆盖 ⟹
  约化层缺陷和 `Σᵢ gcd(vᵢ, W/p)·e5Of (W/p) vᵢ = −(W/p)`，即同一杀手
  三元组必须在每个约化层 W/p（p ∣ W 奇素数）重过算术筛；
- `badRep` / `badRep_mod_eq_true_iff` / `gcd_reps_dvd_gen` /
  `no_primitive_disjoint_cover_of_check`：一般 W 的代表元 decide
  核查组装桥（W₀ = 15 的 K4Prim 版本的一般化）。

探针 `notes/probe_m23.py` / `notes/probe_m23b.py`（本地 + insta-dgnew
双跑 md5 一致）：截面恒等式对 p ∈ {3,5,7,11} 验算 8,760 组 0 违例；
C-精确剩余族（W₀ ∈ {15,30,45,60,90,105}）被 p=3 截面全歼（探针级）。
-/

import LonelyRunner.K4Prim
import LonelyRunner.K4

namespace LonelyRunner

open Finset

/-- p-截面类：`σ = 2m+1` 被 `p` 整除的点（p = 5 时即类 C）。 -/
def classP (p W : ℕ) : Finset ℕ := (Finset.range W).filter (fun m => (2 * m + 1) % p = 0)

theorem mem_classP {p W m : ℕ} : m ∈ classP p W ↔ m < W ∧ (2 * m + 1) % p = 0 := by
  simp [classP, Finset.mem_filter, Finset.mem_range]

/-- 坏性缩放（一般 p 版）：`σ = p·s` 处的坏性 ⟺ `s` 在约化层
`2(W/p)` 处的坏性（`r` 与 `min` 同步缩放）。 -/
theorem badCond5_p_mul {p W s v : ℕ} (hp : 0 < p) (hW : 0 < W) (hpW : p ∣ W) :
    badCond5 (2 * W) (((p * s) * v) % (2 * W))
      ↔ badCond5 (2 * (W / p)) ((s * v) % (2 * (W / p))) := by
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
  unfold badCond5
  rw [hmin, h2W,
    show 5 * (p * min ((s * v) % (2 * q)) (2 * q - (s * v) % (2 * q)))
      = p * (5 * min ((s * v) % (2 * q)) (2 * q - (s * v) % (2 * q))) from by ring]
  exact Nat.mul_lt_mul_left hp

/-- `|BadF5 W v| = |Bset5 W v|`：`m ↦ 2m+1` 是 `[0, W)` 到奇剩余
`[0, 2W)` 的双射，且逐点保持坏性。 -/
theorem badF5_card_eq_bset5_card (W v : ℕ) :
    (BadF5 W v).card = (Bset5 W v).card := by
  classical
  refine Finset.card_bij' (i := fun m _ => 2 * m + 1) (j := fun σ _ => σ / 2)
    (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [mem_badF5] at hm
    rw [mem_Bset5]
    exact ⟨by omega, ⟨m, rfl⟩, hm.2⟩
  · intro σ hσ
    rw [mem_Bset5] at hσ
    obtain ⟨hσlt, hσodd, hσbad⟩ := hσ
    rw [mem_badF5]
    have hσeq : 2 * (σ / 2) + 1 = σ := by obtain ⟨s, hs⟩ := hσodd; omega
    refine ⟨by omega, ?_⟩
    rw [hσeq]
    exact hσbad
  · intro m _
    show (2 * m + 1) / 2 = m
    omega
  · intro σ hσ
    rw [mem_Bset5] at hσ
    obtain ⟨s, hs⟩ := hσ.2.1
    show 2 * (σ / 2) + 1 = σ
    omega

/-- p-截面类的基数：`(classP p W).card = W / p`（p 奇、p ∣ W；
双射 `k ↦ p·k + (p−1)/2`）。 -/
theorem classP_card {p W : ℕ} (hp : Odd p) (hpW : p ∣ W) :
    (classP p W).card = W / p := by
  classical
  obtain ⟨t, ht⟩ := hp
  have hp_pos : 0 < p := by omega
  obtain ⟨q, hq⟩ : ∃ q, W = p * q := ⟨W / p, (Nat.mul_div_cancel' hpW).symm⟩
  have hWp : W / p = q := by rw [hq]; exact Nat.mul_div_cancel_left q hp_pos
  have hpt : (p - 1) / 2 = t := by omega
  have hf : Function.Injective (fun k => p * k + (p - 1) / 2) := by
    intro a b h
    have h' : p * a = p * b := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_left hp_pos h'
  have hset : classP p W = (Finset.range q).image (fun k => p * k + (p - 1) / 2) := by
    ext m
    simp only [mem_classP, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hmW, hm0⟩
      obtain ⟨s, hs⟩ : ∃ s, 2 * m + 1 = p * s :=
        ⟨(2 * m + 1) / p, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm0)).symm⟩
      have hsodd : Odd s := by
        rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
        · exfalso
          have h1 : p * s = p * k + p * k := by rw [hk]; ring
          omega
        · exact ⟨k, hk⟩
      obtain ⟨k, hk⟩ := hsodd
      have hps : p * s = 2 * (p * k) + p := by rw [hk]; ring
      have hm_eq : m = p * k + (p - 1) / 2 := by rw [hpt]; omega
      have hlt : p * k < p * q := by
        have hmW' : m < p * q := by rwa [hq] at hmW
        omega
      exact ⟨k, (Nat.mul_lt_mul_left hp_pos).mp hlt, hm_eq.symm⟩
    · rintro ⟨k, hkq, rfl⟩
      constructor
      · have h1 : p * k + (p - 1) / 2 < p * k + p := by omega
        have h2 : p * k + p ≤ p * q := by
          have h3 : p * (k + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
          rwa [Nat.mul_add, Nat.mul_one] at h3
        omega
      · have h2m : 2 * (p * k + (p - 1) / 2) + 1 = p * (2 * k + 1) := by
          rw [hpt, ht]; ring
        rw [h2m, Nat.mul_mod_right]
  rw [hset, Finset.card_image_of_injective _ hf, Finset.card_range, ← hWp]

/-- **p-截面缩放恒等式**（类 C 恒等式的一般 p 版）：坏集在 p-截面类
上的点数等于约化层坏计数 `|Bset5 (W/p) v|`（双射 `m ↦ (2m+1)/p`，
逆 `σ ↦ (pσ−1)/2`）。 -/
theorem badF5_inter_classP_card {p W v : ℕ} (hp : Odd p) (hW : 0 < W) (hpW : p ∣ W) :
    (BadF5 W v ∩ classP p W).card = (Bset5 (W / p) v).card := by
  classical
  obtain ⟨t, ht⟩ := hp
  have hp_pos : 0 < p := by omega
  have hWp : p * (W / p) = W := Nat.mul_div_cancel' hpW
  have hsec : p * (2 * (W / p)) = 2 * W := by
    rw [show p * (2 * (W / p)) = 2 * (p * (W / p)) from by ring, hWp]
  refine Finset.card_bij' (i := fun m _ => (2 * m + 1) / p)
    (j := fun σ _ => (p * σ - 1) / 2) (hi := ?_) (hj := ?_)
    (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [Finset.mem_inter, mem_badF5, mem_classP] at hm
    obtain ⟨⟨hmW, hbad⟩, ⟨-, hm0⟩⟩ := hm
    obtain ⟨s, hs⟩ : ∃ s, 2 * m + 1 = p * s :=
      ⟨(2 * m + 1) / p, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm0)).symm⟩
    have hsodd : Odd s := by
      rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso
        have h1 : p * s = p * k + p * k := by rw [hk]; ring
        omega
      · exact ⟨k, hk⟩
    have hi_eq : (2 * m + 1) / p = s := by
      rw [hs]; exact Nat.mul_div_cancel_left s hp_pos
    have hlt : p * s < p * (2 * (W / p)) := by
      rw [hsec]; omega
    rw [mem_Bset5, hi_eq]
    refine ⟨(Nat.mul_lt_mul_left hp_pos).mp hlt, hsodd, ?_⟩
    rw [hs] at hbad
    exact (badCond5_p_mul hp_pos hW hpW).mp hbad
  · intro σ hσ
    rw [mem_Bset5] at hσ
    obtain ⟨hσlt, hσodd, hbad⟩ := hσ
    have h2j : 2 * ((p * σ - 1) / 2) + 1 = p * σ := by
      obtain ⟨k, hk⟩ := hσodd
      have hps : p * σ = 2 * (2 * (t * k) + t + k) + 1 := by rw [hk, ht]; ring
      omega
    have hlt : p * σ < 2 * W := by
      have h1 := (Nat.mul_lt_mul_left hp_pos).mpr hσlt
      rwa [hsec] at h1
    rw [Finset.mem_inter, mem_badF5, mem_classP]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, by rw [h2j, Nat.mul_mod_right]⟩⟩
    rw [h2j]
    exact (badCond5_p_mul hp_pos hW hpW).mpr hbad
  · intro m hm
    rw [Finset.mem_inter, mem_classP] at hm
    obtain ⟨s, hs⟩ : ∃ s, 2 * m + 1 = p * s :=
      ⟨(2 * m + 1) / p, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm.2.2)).symm⟩
    have hdiv : (2 * m + 1) / p = s := by
      rw [hs]; exact Nat.mul_div_cancel_left s hp_pos
    have hps : p * s = 2 * m + 1 := hs.symm
    show (p * ((2 * m + 1) / p) - 1) / 2 = m
    rw [hdiv]
    omega
  · intro σ hσ
    rw [mem_Bset5] at hσ
    obtain ⟨-, hσodd, -⟩ := hσ
    have h2j : 2 * ((p * σ - 1) / 2) + 1 = p * σ := by
      obtain ⟨k, hk⟩ := hσodd
      have hps : p * σ = 2 * (2 * (t * k) + t + k) + 1 := by rw [hk, ht]; ring
      omega
    show (2 * ((p * σ - 1) / 2) + 1) / p = σ
    rw [h2j]
    exact Nat.mul_div_cancel_left σ hp_pos

/-- 不交覆盖 ⟹ p-截面被三坏集恰好分划：约化层计数
`Σᵢ |Bset5 (W/p) vᵢ| = W/p`。 -/
theorem sum_bset5_card_eq_of_disjoint_cover_p {p W v₀ v₁ v₂ : ℕ}
    (hp : Odd p) (hW : 0 < W) (hpW : p ∣ W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hcover : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    (Bset5 (W / p) v₀).card + (Bset5 (W / p) v₁).card
      + (Bset5 (W / p) v₂).card = W / p := by
  classical
  have hdisj : ∀ {a b : ℕ}, (BadF5 W a ∩ BadF5 W b).card = 0 →
      Disjoint (BadF5 W a ∩ classP p W) (BadF5 W b ∩ classP p W) := by
    intro a b hab
    rw [Finset.card_eq_zero] at hab
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 : m ∈ BadF5 W a := (Finset.mem_inter.mp hm1).1
    have h2 : m ∈ BadF5 W b := (Finset.mem_inter.mp hm2).1
    have hmi : m ∈ BadF5 W a ∩ BadF5 W b := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [hab] at hmi
    exact Finset.notMem_empty m hmi
  have hunion : (BadF5 W v₀ ∩ classP p W) ∪ (BadF5 W v₁ ∩ classP p W)
      ∪ (BadF5 W v₂ ∩ classP p W) = classP p W := by
    ext m
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_inter.mp h).2
        · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
    · intro hC
      have hmW : m ∈ Finset.range W := Finset.mem_range.mpr (mem_classP.mp hC).1
      rw [← hcover] at hmW
      rcases Finset.mem_union.mp hmW with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_inter.mpr ⟨h, hC⟩))))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inr (Finset.mem_inter.mpr ⟨h, hC⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨h, hC⟩))
  have hcard : ((BadF5 W v₀ ∩ classP p W) ∪ (BadF5 W v₁ ∩ classP p W)
      ∪ (BadF5 W v₂ ∩ classP p W)).card
      = (BadF5 W v₀ ∩ classP p W).card + (BadF5 W v₁ ∩ classP p W).card
        + (BadF5 W v₂ ∩ classP p W).card := by
    rw [Finset.card_union_of_disjoint
        (disjoint_sup_left.mpr ⟨hdisj h02, hdisj h12⟩),
      Finset.card_union_of_disjoint (hdisj h01)]
  rw [hunion, classP_card hp hpW, badF5_inter_classP_card hp hW hpW,
    badF5_inter_classP_card hp hW hpW,
    badF5_inter_classP_card hp hW hpW] at hcard
  exact hcard.symm

/-- **截面算术推论**：不交覆盖 ⟹ 同一杀手三元组在约化层 `W/p` 重过
算术筛：`Σᵢ gcd(vᵢ, W/p)·e5Of (W/p) vᵢ = −(W/p)`（整数式）。 -/
theorem sum_e5Of_section_eq_of_disjoint_cover {p W v₀ v₁ v₂ : ℕ}
    (hp : Odd p) (hW : 0 < W) (hpW : p ∣ W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hcover : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    (v₀.gcd (W / p) : ℤ) * e5Of (W / p) v₀
      + (v₁.gcd (W / p) : ℤ) * e5Of (W / p) v₁
      + (v₂.gcd (W / p) : ℤ) * e5Of (W / p) v₂ = -((W / p : ℕ) : ℤ) := by
  have ⟨t, ht⟩ := hp
  have hp_pos : 0 < p := by omega
  have hWp : 0 < W / p := Nat.div_pos (Nat.le_of_dvd hW hpW) hp_pos
  have hsum := sum_bset5_card_eq_of_disjoint_cover_p hp hW hpW h01 h02 h12 hcover
  have hsumZ : ((Bset5 (W / p) v₀).card : ℤ) + ((Bset5 (W / p) v₁).card : ℤ)
      + ((Bset5 (W / p) v₂).card : ℤ) = ((W / p : ℕ) : ℤ) := by exact_mod_cast hsum
  have e0 := five_mul_badF5_card (W := W / p) (v := v₀) hWp
  have e1 := five_mul_badF5_card (W := W / p) (v := v₁) hWp
  have e2 := five_mul_badF5_card (W := W / p) (v := v₂) hWp
  rw [badF5_card_eq_bset5_card] at e0 e1 e2
  linarith

/-- 一般 W 的坏性 Bool 读法（供内核 `decide` 核查）。 -/
def badRep (W v m : ℕ) : Bool := decide (badCond5 (2 * W) (((2 * m + 1) * v) % (2 * W)))

theorem badRep_eq_true_iff {W v m : ℕ} (hm : m < W) :
    badRep W v m = true ↔ m ∈ BadF5 W v := by
  rw [mem_badF5]
  constructor
  · intro h
    have h' : badCond5 (2 * W) (((2 * m + 1) * v) % (2 * W)) := by
      simpa [badRep] using h
    exact ⟨hm, h'⟩
  · intro h
    have h' : badCond5 (2 * W) (((2 * m + 1) * v) % (2 * W)) := h.2
    simpa [badRep] using h'

/-- 代表元桥（一般 W）：`badRep W (v % (2W))` 的坏性 ⟺ `v` 在
`BadF5 W` 的成员资格（坏性只依赖 `v % (2W)`）。 -/
theorem badRep_mod_eq_true_iff {W v m : ℕ} (hm : m < W) :
    badRep W (v % (2 * W)) m = true ↔ m ∈ BadF5 W v := by
  have hmod : ((2 * m + 1) * (v % (2 * W))) % (2 * W)
      = ((2 * m + 1) * v) % (2 * W) :=
    (Nat.mod_modEq v (2 * W)).mul_left (2 * m + 1)
  rw [mem_badF5]
  constructor
  · intro h
    have h' : badCond5 (2 * W) (((2 * m + 1) * (v % (2 * W))) % (2 * W)) := by
      simpa [badRep] using h
    rw [hmod] at h'
    exact ⟨hm, h'⟩
  · intro h
    have h' : badCond5 (2 * W) (((2 * m + 1) * v) % (2 * W)) := h.2
    rw [← hmod] at h'
    simpa [badRep] using h'

/-- 原始性在代表元约化下保持（一般 W 版）：约化 gcd 整除原 gcd
（因其整除 W 从而整除 2W，进而整除每个 `vᵢ`）。 -/
theorem gcd_reps_dvd_gen {W v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1) :
    Nat.gcd W (Nat.gcd (v₀ % (2 * W)) (Nat.gcd (v₁ % (2 * W)) (v₂ % (2 * W)))) = 1 := by
  have hdvd : Nat.gcd W (Nat.gcd (v₀ % (2 * W)) (Nat.gcd (v₁ % (2 * W)) (v₂ % (2 * W))))
      ∣ Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ v₂)) := by
    set d := Nat.gcd W (Nat.gcd (v₀ % (2 * W)) (Nat.gcd (v₁ % (2 * W)) (v₂ % (2 * W)))) with hd
    have hdW : d ∣ W := Nat.gcd_dvd_left _ _
    have hd2W : d ∣ 2 * W := dvd_trans hdW ⟨2, by ring⟩
    have hdv : ∀ v : ℕ, d ∣ v % (2 * W) → d ∣ v := by
      intro v hv
      have h1 : d ∣ (2 * W) * (v / (2 * W)) := dvd_mul_of_dvd_left hd2W _
      have h2 := Nat.dvd_add hv h1
      rwa [Nat.mod_add_div] at h2
    refine Nat.dvd_gcd hdW (Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_))
    · exact hdv v₀ (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    · exact hdv v₁ (dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _)
        (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_left _ _))
    · exact hdv v₂ (dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _)
        (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
  rw [hprim] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- **一般 W 的 decide 组装桥**：代表元（mod 2W）全量核查 ⟹ 原始
不交覆盖在 W 不存在（K4Prim 的 W₀ = 15 组装的一般化）。 -/
theorem no_primitive_disjoint_cover_of_check {W : ℕ} (hW : 0 < W)
    (check : ∀ a < 2 * W, ∀ b < 2 * W, ∀ c < 2 * W,
      Nat.gcd W (Nat.gcd a (Nat.gcd b c)) = 1 →
      (∀ m < W, (if badRep W a m then 1 else 0) + (if badRep W b m then 1 else 0)
        + (if badRep W c m then 1 else 0) = 1) → False)
    {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hcover : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    False := by
  have h01' : BadF5 W v₀ ∩ BadF5 W v₁ = ∅ := Finset.card_eq_zero.mp h01
  have h02' : BadF5 W v₀ ∩ BadF5 W v₂ = ∅ := Finset.card_eq_zero.mp h02
  have h12' : BadF5 W v₁ ∩ BadF5 W v₂ = ∅ := Finset.card_eq_zero.mp h12
  apply check (v₀ % (2 * W)) (Nat.mod_lt _ (by omega)) (v₁ % (2 * W))
    (Nat.mod_lt _ (by omega)) (v₂ % (2 * W)) (Nat.mod_lt _ (by omega))
    (gcd_reps_dvd_gen hprim)
  intro m hm
  have hmem : m ∈ BadF5 W v₀ ∨ m ∈ BadF5 W v₁ ∨ m ∈ BadF5 W v₂ := by
    have hmr : m ∈ Finset.range W := Finset.mem_range.mpr hm
    rw [← hcover] at hmr
    simpa [Finset.mem_union] using hmr
  have hn01 : ¬ (m ∈ BadF5 W v₀ ∧ m ∈ BadF5 W v₁) := by
    rintro ⟨h1, h2⟩
    have hmi : m ∈ BadF5 W v₀ ∩ BadF5 W v₁ := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [h01'] at hmi
    exact Finset.notMem_empty m hmi
  have hn02 : ¬ (m ∈ BadF5 W v₀ ∧ m ∈ BadF5 W v₂) := by
    rintro ⟨h1, h2⟩
    have hmi : m ∈ BadF5 W v₀ ∩ BadF5 W v₂ := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [h02'] at hmi
    exact Finset.notMem_empty m hmi
  have hn12 : ¬ (m ∈ BadF5 W v₁ ∧ m ∈ BadF5 W v₂) := by
    rintro ⟨h1, h2⟩
    have hmi : m ∈ BadF5 W v₁ ∩ BadF5 W v₂ := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [h12'] at hmi
    exact Finset.notMem_empty m hmi
  have e0 : (if badRep W (v₀ % (2 * W)) m then 1 else 0)
      = if m ∈ BadF5 W v₀ then 1 else 0 := by
    by_cases h : m ∈ BadF5 W v₀
    · rw [if_pos h, if_pos ((badRep_mod_eq_true_iff hm).mpr h)]
    · rw [if_neg h, if_neg (fun hc => h ((badRep_mod_eq_true_iff hm).mp hc))]
  have e1 : (if badRep W (v₁ % (2 * W)) m then 1 else 0)
      = if m ∈ BadF5 W v₁ then 1 else 0 := by
    by_cases h : m ∈ BadF5 W v₁
    · rw [if_pos h, if_pos ((badRep_mod_eq_true_iff hm).mpr h)]
    · rw [if_neg h, if_neg (fun hc => h ((badRep_mod_eq_true_iff hm).mp hc))]
  have e2 : (if badRep W (v₂ % (2 * W)) m then 1 else 0)
      = if m ∈ BadF5 W v₂ then 1 else 0 := by
    by_cases h : m ∈ BadF5 W v₂
    · rw [if_pos h, if_pos ((badRep_mod_eq_true_iff hm).mpr h)]
    · rw [if_neg h, if_neg (fun hc => h ((badRep_mod_eq_true_iff hm).mp hc))]
  rw [e0, e1, e2]
  rcases hmem with h | h | h
  · rw [if_pos h, if_neg (fun hc => hn01 ⟨h, hc⟩), if_neg (fun hc => hn02 ⟨h, hc⟩)]
  · rw [if_neg (fun hc => hn01 ⟨hc, h⟩), if_pos h,
      if_neg (fun hc => hn12 ⟨h, hc⟩)]
  · rw [if_neg (fun hc => hn02 ⟨hc, h⟩), if_neg (fun hc => hn12 ⟨hc, h⟩),
      if_pos h]

/-- 覆盖计数（Bool 层求值用，与组装桥的计数式同形）。 -/
def cntBad (W a b c m : ℕ) : ℕ :=
  (if badRep W a m then 1 else 0) + (if badRep W b m then 1 else 0)
    + (if badRep W c m then 1 else 0)

/-- 三元组的 Bool 核查：原始 ⟹ 存在未被恰覆盖一次的点。
（`∀`-形 `decide` 在 W₀ ≥ 30 时求值项爆炸，改走 Bool 路线，
同 K4Check 的 `check5`/`check10` 先例。） -/
def tripleOkB (W a b c : ℕ) : Bool :=
  if Nat.gcd W (Nat.gcd a (Nat.gcd b c)) = 1 then
    (List.range W).any (fun m => decide (cntBad W a b c m ≠ 1))
  else true

/-- 全量 Bool 核查：代表元（mod 2W）三元组逐个过 `tripleOkB`。 -/
def wCheckB (W : ℕ) : Bool :=
  (List.range (2 * W)).all (fun a => (List.range (2 * W)).all (fun b =>
    (List.range (2 * W)).all (fun c => tripleOkB W a b c)))

/-- Bool 核查 ⟹ 组装桥所需的 `∀`-形核查。 -/
theorem check_of_wCheckB {W : ℕ} (h : wCheckB W = true) :
    ∀ a < 2 * W, ∀ b < 2 * W, ∀ c < 2 * W,
      Nat.gcd W (Nat.gcd a (Nat.gcd b c)) = 1 →
      (∀ m < W, cntBad W a b c m = 1) → False := by
  intro a ha b hb c hc hg hcount
  have h' : (List.range (2 * W)).all (fun a => (List.range (2 * W)).all
      (fun b => (List.range (2 * W)).all (fun c => tripleOkB W a b c))) = true := h
  have h1 := List.all_eq_true.mp h' a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  have hT : tripleOkB W a b c = true :=
    List.all_eq_true.mp h2 c (List.mem_range.mpr hc)
  have hT2 : (if Nat.gcd W (Nat.gcd a (Nat.gcd b c)) = 1 then
      (List.range W).any (fun m => decide (cntBad W a b c m ≠ 1))
      else true) = true := hT
  rw [if_pos hg] at hT2
  obtain ⟨m, hm, hmb⟩ := List.any_eq_true.mp hT2
  rw [List.mem_range] at hm
  rw [decide_eq_true_eq] at hmb
  exact hmb (hcount m hm)

/-- 坏集只依赖杀手 mod `2W`（集合版）。 -/
theorem badF5_mod_eq {W v : ℕ} : BadF5 W (v % (2 * W)) = BadF5 W v := by
  ext m
  have hmod : ((2 * m + 1) * (v % (2 * W))) % (2 * W)
      = ((2 * m + 1) * v) % (2 * W) :=
    (Nat.mod_modEq v (2 * W)).mul_left (2 * m + 1)
  simp only [mem_badF5, hmod]

/-- 约化层坏计数只依赖杀手 mod `2W`（p ∣ W 的截面层，集合版）。 -/
theorem bset5_mod_eq {W v : ℕ} {p : ℕ} (hpW : p ∣ W) :
    Bset5 (W / p) (v % (2 * W)) = Bset5 (W / p) v := by
  have hdvd : 2 * (W / p) ∣ 2 * W := by
    refine ⟨p, ?_⟩
    calc 2 * W = 2 * (W / p * p) := by rw [Nat.div_mul_cancel hpW]
    _ = 2 * (W / p) * p := by ring
  have hmodeq : ∀ σ : ℕ, (σ * (v % (2 * W))) % (2 * (W / p))
      = (σ * v) % (2 * (W / p)) := by
    intro σ
    have e1 : (v % (2 * W)) % (2 * (W / p)) = v % (2 * (W / p)) :=
      Nat.mod_mod_of_dvd v hdvd
    exact (show v % (2 * W) ≡ v [MOD 2 * (W / p)] from e1).mul_left σ
  ext σ
  simp only [mem_Bset5, hmodeq σ]

/-- `gcd (v % (2W)) W = gcd v W`。 -/
theorem gcd_mod_two_mul {W v : ℕ} :
    Nat.gcd (v % (2 * W)) W = Nat.gcd v W := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have h1 : Nat.gcd (v % (2 * W)) W ∣ v % (2 * W) := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (v % (2 * W)) W ∣ 2 * W :=
      dvd_trans (Nat.gcd_dvd_right _ _) ⟨2, by ring⟩
    have h3 := Nat.dvd_add h1 (dvd_mul_of_dvd_left h2 (v / (2 * W)))
    rwa [Nat.mod_add_div] at h3
  · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
    have hd1 : Nat.gcd v W ∣ v := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd v W ∣ 2 * W :=
      dvd_trans (Nat.gcd_dvd_right _ _) ⟨2, by ring⟩
    have hmod : v % (2 * W) = v - (2 * W) * (v / (2 * W)) := by
      have h := Nat.mod_add_div v (2 * W)
      omega
    rw [hmod]
    exact Nat.dvd_sub hd1 (dvd_mul_of_dvd_left hd2 _)

/-- 原始性的 gcd 代入：`gcd W (gcd a (gcd b c))` 只依赖各
`gcd · W`。 -/
theorem gcd_gcd_subst {W a b c : ℕ} :
    Nat.gcd W (Nat.gcd a (Nat.gcd b c))
      = Nat.gcd W (Nat.gcd (Nat.gcd a W)
          (Nat.gcd (Nat.gcd b W) (Nat.gcd c W))) := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_))
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_left _ _)
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (Nat.gcd_dvd_left _ _)
    · exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
        (Nat.gcd_dvd_left _ _)
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_))
    · exact dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
        (Nat.gcd_dvd_left _ _)
    · exact dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))
        (Nat.gcd_dvd_left _ _)

/-- 逐杀手类型：`(5·|BadF5 W v|, |Bset5 (W/5) v|, |Bset5 (W/3) v|, gcd v W)`。
不交覆盖迫使三杀手的类型和满足三条和条件（筛 + 类 C + 3-截面）
与原始性——类型层有限核查即可排除整个 W（见组装定理）。 -/
def typeOf (W v : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (5 * (BadF5 W v).card, (Bset5 (W / 5) v).card, (Bset5 (W / 3) v).card,
    Nat.gcd v W)

/-- 类型只依赖杀手 mod `2W`。 -/
theorem typeOf_mod {W v : ℕ} (h3 : 3 ∣ W) (h5 : 5 ∣ W) :
    typeOf W (v % (2 * W)) = typeOf W v := by
  unfold typeOf
  rw [badF5_mod_eq, bset5_mod_eq h5, bset5_mod_eq h3, gcd_mod_two_mul]

/-- **类型组装定理**：若逐杀手类型表 `L` 经核查完备（每个代表元的
类型都在 `L` 中）且 `L` 上无三元组满足三条和条件 + 原始性，则 W
无原始不交覆盖。和条件来自：筛（Σ|Bad| = W）、类 C 截面
（`sum_bset5_card_eq_of_disjoint_cover_p` p = 5)、3-截面（p = 3）。 -/
theorem no_primitive_disjoint_cover_of_types {W : ℕ} (hW : 0 < W)
    (h3 : 3 ∣ W) (h5 : 5 ∣ W)
    (L : List (ℕ × ℕ × ℕ × ℕ))
    (hmem : (List.range (2 * W)).all (fun v => decide (typeOf W v ∈ L)) = true)
    (hsum : ∀ t ∈ L, ∀ u ∈ L, ∀ w ∈ L,
      t.1 + u.1 + w.1 = 5 * W → t.2.1 + u.2.1 + w.2.1 = W / 5 →
      t.2.2.1 + u.2.2.1 + w.2.2.1 = W / 3 →
      Nat.gcd W (Nat.gcd t.2.2.2 (Nat.gcd u.2.2.2 w.2.2.2)) = 1 → False)
    {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd W (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hcover : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    False := by
  classical
  have hdisj : ∀ {a b : ℕ}, (BadF5 W a ∩ BadF5 W b).card = 0 →
      Disjoint (BadF5 W a) (BadF5 W b) := by
    intro a b hab
    rw [Finset.card_eq_zero] at hab
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have hmi : m ∈ BadF5 W a ∩ BadF5 W b := Finset.mem_inter.mpr ⟨hm1, hm2⟩
    rw [hab] at hmi
    exact Finset.notMem_empty m hmi
  have hsumcards : (BadF5 W v₀).card + (BadF5 W v₁).card
      + (BadF5 W v₂).card = W := by
    have hunion := congrArg Finset.card hcover
    rw [Finset.card_range] at hunion
    have e1 : (BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂).card
        = (BadF5 W v₀ ∪ BadF5 W v₁).card + (BadF5 W v₂).card :=
      Finset.card_union_of_disjoint (disjoint_sup_left.mpr ⟨hdisj h02, hdisj h12⟩)
    have e2 : (BadF5 W v₀ ∪ BadF5 W v₁).card
        = (BadF5 W v₀).card + (BadF5 W v₁).card :=
      Finset.card_union_of_disjoint (hdisj h01)
    omega
  have h5sum := sum_bset5_card_eq_of_disjoint_cover_p (show Odd 5 from ⟨2, rfl⟩)
    hW h5 h01 h02 h12 hcover
  have h3sum := sum_bset5_card_eq_of_disjoint_cover_p (show Odd 3 from ⟨1, rfl⟩)
    hW h3 h01 h02 h12 hcover
  have ht0 : typeOf W v₀ ∈ L := by
    have h : decide (typeOf W (v₀ % (2 * W)) ∈ L) = true :=
      List.all_eq_true.mp hmem _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [typeOf_mod h3 h5] at h
    exact of_decide_eq_true h
  have ht1 : typeOf W v₁ ∈ L := by
    have h : decide (typeOf W (v₁ % (2 * W)) ∈ L) = true :=
      List.all_eq_true.mp hmem _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [typeOf_mod h3 h5] at h
    exact of_decide_eq_true h
  have ht2 : typeOf W v₂ ∈ L := by
    have h : decide (typeOf W (v₂ % (2 * W)) ∈ L) = true :=
      List.all_eq_true.mp hmem _ (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
    rw [typeOf_mod h3 h5] at h
    exact of_decide_eq_true h
  refine hsum _ ht0 _ ht1 _ ht2 ?_ ?_ ?_ ?_
  · show (typeOf W v₀).1 + (typeOf W v₁).1 + (typeOf W v₂).1 = 5 * W
    have e0 : (typeOf W v₀).1 = 5 * (BadF5 W v₀).card := rfl
    have e1 : (typeOf W v₁).1 = 5 * (BadF5 W v₁).card := rfl
    have e2 : (typeOf W v₂).1 = 5 * (BadF5 W v₂).card := rfl
    omega
  · show (typeOf W v₀).2.1 + (typeOf W v₁).2.1 + (typeOf W v₂).2.1 = W / 5
    have e0 : (typeOf W v₀).2.1 = (Bset5 (W / 5) v₀).card := rfl
    have e1 : (typeOf W v₁).2.1 = (Bset5 (W / 5) v₁).card := rfl
    have e2 : (typeOf W v₂).2.1 = (Bset5 (W / 5) v₂).card := rfl
    omega
  · show (typeOf W v₀).2.2.1 + (typeOf W v₁).2.2.1 + (typeOf W v₂).2.2.1 = W / 3
    have e0 : (typeOf W v₀).2.2.1 = (Bset5 (W / 3) v₀).card := rfl
    have e1 : (typeOf W v₁).2.2.1 = (Bset5 (W / 3) v₁).card := rfl
    have e2 : (typeOf W v₂).2.2.1 = (Bset5 (W / 3) v₂).card := rfl
    omega
  · show Nat.gcd W (Nat.gcd (typeOf W v₀).2.2.2
      (Nat.gcd (typeOf W v₁).2.2.2 (typeOf W v₂).2.2.2)) = 1
    have e0 : (typeOf W v₀).2.2.2 = Nat.gcd v₀ W := rfl
    have e1 : (typeOf W v₁).2.2.2 = Nat.gcd v₁ W := rfl
    have e2 : (typeOf W v₂).2.2.2 = Nat.gcd v₂ W := rfl
    rw [e0, e1, e2, ← gcd_gcd_subst]
    exact hprim

/-- 区间版 Bool 核查：只查 `a ∈ [lo, hi)` 的代表元三元组
（整体 `wCheckB` 的 `decide` 求值内存随外层进度累积，W₀ ≥ 60 时
在 8 GiB 盒子上 OOM，故按外层变量分块、逐块独立进程核查）。 -/
def wCheckBFrom (W lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all (fun a => (List.range (2 * W)).all (fun b =>
    (List.range (2 * W)).all (fun c => tripleOkB W a b c)))

/-- 区间版 Bool 核查 ⟹ 该区间上的 `∀`-形核查。 -/
theorem check_of_wCheckBFrom {W lo hi : ℕ} (h : wCheckBFrom W lo hi = true) :
    ∀ a < 2 * W, lo ≤ a → a < hi → ∀ b < 2 * W, ∀ c < 2 * W,
      Nat.gcd W (Nat.gcd a (Nat.gcd b c)) = 1 →
      (∀ m < W, cntBad W a b c m = 1) → False := by
  intro a ha hlo hhi b hb c hc hg hcount
  have h' : (List.range' lo (hi - lo)).all (fun a => (List.range (2 * W)).all
      (fun b => (List.range (2 * W)).all (fun c => tripleOkB W a b c))) = true := h
  have h1 := List.all_eq_true.mp h' a
    (List.mem_range'.mpr ⟨a - lo, by omega, by omega⟩)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  have hT : tripleOkB W a b c = true :=
    List.all_eq_true.mp h2 c (List.mem_range.mpr hc)
  have hT2 : (if Nat.gcd W (Nat.gcd a (Nat.gcd b c)) = 1 then
      (List.range W).any (fun m => decide (cntBad W a b c m ≠ 1))
      else true) = true := hT
  rw [if_pos hg] at hT2
  obtain ⟨m, hm, hmb⟩ := List.any_eq_true.mp hT2
  rw [List.mem_range] at hm
  rw [decide_eq_true_eq] at hmb
  exact hmb (hcount m hm)

end LonelyRunner
