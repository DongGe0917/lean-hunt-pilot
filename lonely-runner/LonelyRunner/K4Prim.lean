/-
# Lonely Runner — k=4 原始不交覆盖层（里程碑 22，K4-4c-P 本体）

对应进展-22.md：卡点 K4-4c-P（原始不交覆盖 ∧ 5 ∣ W₀ ⟹ W₀ ∈ {5, 10}）
的机制层与首个正式排除层：

- `inter_card_pos_of_two_even`：W 奇时两名偶杀手必在反射不动点
  `(W−1)/2` 相交（组装 K4Odd 的 `fixed_mem_badF5_iff`）——奇 W₀ 的
  偶杀手数 ≥ 2 情形整体排除；
- `badCond5_five_mul` + `badF5_inter_classC_card`：**类 C 缩放恒等式**
  `|BadF5 W v ∩ C| = |Bset5 (W/5) v|`，其中类 C 为
  `C = {m < W : m % 5 = 2}`（σ = 2m+1 被 5 整除的点）；探针
  `notes/probe_m22.py` Part 2 对 5∣W≤120 全部 v 核验 2,976 组 0 违例；
- `sum_bset5_card_eq_of_disjoint_cover`：不交覆盖 ⟹ 约化层计数
  `Σᵢ |Bset5 (W/5) vᵢ| = W/5`（类 C 被三坏集恰好分划）；
- `no_primitive_disjoint_cover_15`：W₀ = 15 的原始不交覆盖不存在
  （代表元 mod 30 的内核 `decide` 全量核查 + 约化桥）——K4-4c-P 的
  最小非平凡实例（W=15 近失例所在层）正式关闭。

探针 `notes/probe_m22.py` / `notes/probe_m22b.py`（本地 + insta-dgnew
双跑 md5 一致）：原始不交覆盖普查扩至 W₀ ≤ 120，三坏集全非空者恰
W₀ ∈ {5,6,7,10,12}、含空坏集者恰 {3,4,6,8}，5 ∣ W₀ 者恰 {5, 10}。
-/

import LonelyRunner.K4Odd

namespace LonelyRunner

open Finset

/-- 类 C：`σ = 2m+1` 被 5 整除的点，即 `m % 5 = 2` 者。 -/
def classC (W : ℕ) : Finset ℕ := (Finset.range W).filter (fun m => m % 5 = 2)

theorem mem_classC {W m : ℕ} : m ∈ classC W ↔ m < W ∧ m % 5 = 2 := by
  simp [classC, Finset.mem_filter, Finset.mem_range]

/-- 两名偶杀手在反射不动点相交（W 奇）：交集基数为正。 -/
theorem inter_card_pos_of_two_even {W v₀ v₁ : ℕ} (hW : Odd W)
    (h₀ : Even v₀) (h₁ : Even v₁) :
    0 < (BadF5 W v₀ ∩ BadF5 W v₁).card := by
  rw [Finset.card_pos]
  exact ⟨(W - 1) / 2,
    Finset.mem_inter.mpr ⟨(fixed_mem_badF5_iff hW).mpr h₀,
      (fixed_mem_badF5_iff hW).mpr h₁⟩⟩

/-- 两名偶杀手的不交性排除（W 奇）。 -/
theorem card_ne_zero_of_two_even {W v₀ v₁ : ℕ} (hW : Odd W)
    (h₀ : Even v₀) (h₁ : Even v₁) :
    (BadF5 W v₀ ∩ BadF5 W v₁).card ≠ 0 :=
  ne_of_gt (inter_card_pos_of_two_even hW h₀ h₁)

/-- 坏性缩放：`σ = 5s` 处的坏性 ⟺ `s` 在约化层 `2(W/5)` 处的坏性
（`r = (5s·v) % (2W) = 5 · ((s·v) % (2(W/5)))`，min 同步缩放）。 -/
theorem badCond5_five_mul {W s v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W) :
    badCond5 (2 * W) (((5 * s) * v) % (2 * W))
      ↔ badCond5 (2 * (W / 5)) ((s * v) % (2 * (W / 5))) := by
  obtain ⟨q, hq⟩ : ∃ q, W = 5 * q := ⟨W / 5, (Nat.mul_div_cancel' h5).symm⟩
  have hW5 : W / 5 = q := by omega
  rw [hW5]
  have hqpos : 0 < q := by omega
  have h2W : 2 * W = 5 * (2 * q) := by omega
  have hmod : ((5 * s) * v) % (2 * W) = 5 * ((s * v) % (2 * q)) := by
    have e1 : (5 * s) * v = 5 * (s * v) := by ring
    rw [e1, h2W, Nat.mul_mod_mul_left]
  rw [hmod]
  have hx : (s * v) % (2 * q) < 2 * q := Nat.mod_lt _ (by omega)
  have hmin : min (5 * ((s * v) % (2 * q))) (2 * W - 5 * ((s * v) % (2 * q)))
      = 5 * min ((s * v) % (2 * q)) (2 * q - (s * v) % (2 * q)) := by
    have e3 : 2 * W - 5 * ((s * v) % (2 * q))
        = 5 * (2 * q - (s * v) % (2 * q)) := by omega
    rw [e3, ← mul_min]
  unfold badCond5
  rw [hmin, h2W]
  exact Nat.mul_lt_mul_left (by norm_num : 0 < 5)

/-- **类 C 缩放恒等式**：坏集在类 C 上的点数等于约化层坏计数
`|Bset5 (W/5) v|`（双射 `m ↦ (2m+1)/5`，逆 `σ ↦ (5σ−1)/2`）。 -/
theorem badF5_inter_classC_card {W v : ℕ} (hW : 0 < W) (h5 : 5 ∣ W) :
    (BadF5 W v ∩ classC W).card = (Bset5 (W / 5) v).card := by
  classical
  have h5q : 5 * (W / 5) = W := Nat.mul_div_cancel' h5
  refine Finset.card_bij' (i := fun m _ => (2 * m + 1) / 5)
    (j := fun σ _ => (5 * σ - 1) / 2) (hi := ?_) (hj := ?_)
    (left_inv := ?_) (right_inv := ?_)
  · intro m hm
    rw [Finset.mem_inter, mem_badF5, mem_classC] at hm
    obtain ⟨⟨hmW, hbad⟩, ⟨-, hm5⟩⟩ := hm
    obtain ⟨k, hk⟩ : ∃ k, m = 5 * k + 2 := ⟨m / 5, by omega⟩
    have h5dvd : 5 * ((2 * m + 1) / 5) = 2 * m + 1 :=
      Nat.mul_div_cancel' (by omega)
    have hi_eq : (2 * m + 1) / 5 = 2 * k + 1 := by omega
    rw [mem_Bset5]
    refine ⟨by omega, ⟨k, hi_eq⟩, ?_⟩
    have htr := badCond5_five_mul hW h5 (s := (2 * m + 1) / 5) (v := v)
    rw [h5dvd] at htr
    exact htr.mp hbad
  · intro σ hσ
    rw [mem_Bset5] at hσ
    obtain ⟨hσlt, hσodd, hbad⟩ := hσ
    obtain ⟨k, hk⟩ := hσodd
    have h2j : 2 * ((5 * σ - 1) / 2) + 1 = 5 * σ := by omega
    rw [Finset.mem_inter, mem_badF5, mem_classC]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩
    have htr := badCond5_five_mul hW h5 (s := σ) (v := v)
    have harg : ((2 * ((5 * σ - 1) / 2) + 1) * v) % (2 * W)
        = ((5 * σ) * v) % (2 * W) := by rw [h2j]
    rw [harg]
    exact htr.mpr hbad
  · intro m hm
    rw [Finset.mem_inter, mem_classC] at hm
    have h5dvd : 5 * ((2 * m + 1) / 5) = 2 * m + 1 :=
      Nat.mul_div_cancel' (by omega)
    omega
  · intro σ hσ
    rw [mem_Bset5] at hσ
    obtain ⟨-, hσodd, -⟩ := hσ
    obtain ⟨k, hk⟩ := hσodd
    have h2j : 2 * ((5 * σ - 1) / 2) + 1 = 5 * σ := by omega
    omega

/-- 类 C 的基数：`(classC W).card = W / 5`（双射 `m ↦ m / 5`）。 -/
theorem classC_card {W : ℕ} (h5 : 5 ∣ W) : (classC W).card = W / 5 := by
  classical
  have h5q : 5 * (W / 5) = W := Nat.mul_div_cancel' h5
  have hbij := Finset.card_bij' (s := classC W) (t := Finset.range (W / 5))
    (i := fun m _ => m / 5) (j := fun k _ => 5 * k + 2)
    (hi := by
      intro m hm
      rw [mem_classC] at hm
      rw [Finset.mem_range]
      omega)
    (hj := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [mem_classC]
      constructor <;> omega)
    (left_inv := by
      intro m hm
      rw [mem_classC] at hm
      omega)
    (right_inv := by
      intro k _
      omega)
  rw [hbij, Finset.card_range]

/-- 不交覆盖 ⟹ 类 C 被三坏集恰好分划：约化层计数
`Σᵢ |Bset5 (W/5) vᵢ| = W/5`。 -/
theorem sum_bset5_card_eq_of_disjoint_cover {W v₀ v₁ v₂ : ℕ} (hW : 0 < W) (h5 : 5 ∣ W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hcover : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W) :
    (Bset5 (W / 5) v₀).card + (Bset5 (W / 5) v₁).card
      + (Bset5 (W / 5) v₂).card = W / 5 := by
  classical
  have hdisj : ∀ {a b : ℕ}, (BadF5 W a ∩ BadF5 W b).card = 0 →
      Disjoint (BadF5 W a ∩ classC W) (BadF5 W b ∩ classC W) := by
    intro a b hab
    rw [Finset.card_eq_zero] at hab
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have h1 : m ∈ BadF5 W a := (Finset.mem_inter.mp hm1).1
    have h2 : m ∈ BadF5 W b := (Finset.mem_inter.mp hm2).1
    have hmi : m ∈ BadF5 W a ∩ BadF5 W b := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [hab] at hmi
    exact Finset.notMem_empty m hmi
  have hunion : (BadF5 W v₀ ∩ classC W) ∪ (BadF5 W v₁ ∩ classC W)
      ∪ (BadF5 W v₂ ∩ classC W) = classC W := by
    ext m
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_inter.mp h).2
        · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
    · intro hC
      have hmW : m ∈ Finset.range W := Finset.mem_range.mpr (mem_classC.mp hC).1
      rw [← hcover] at hmW
      rcases Finset.mem_union.mp hmW with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_inter.mpr ⟨h, hC⟩))))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inr (Finset.mem_inter.mpr ⟨h, hC⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨h, hC⟩))
  have hcard : ((BadF5 W v₀ ∩ classC W) ∪ (BadF5 W v₁ ∩ classC W)
      ∪ (BadF5 W v₂ ∩ classC W)).card
      = (BadF5 W v₀ ∩ classC W).card + (BadF5 W v₁ ∩ classC W).card
        + (BadF5 W v₂ ∩ classC W).card := by
    rw [Finset.card_union_of_disjoint
        (disjoint_sup_left.mpr ⟨hdisj h02, hdisj h12⟩),
      Finset.card_union_of_disjoint (hdisj h01)]
  rw [hunion, classC_card h5, badF5_inter_classC_card hW h5,
    badF5_inter_classC_card hW h5, badF5_inter_classC_card hW h5] at hcard
  exact hcard.symm

/-- W = 15 坏性的 Bool 读法（纯自然数算术，供内核 `decide` 核查）。 -/
def bad15 (v m : ℕ) : Bool := decide (badCond5 30 (((2 * m + 1) * v) % 30))

theorem bad15_eq_true_iff {v m : ℕ} (hm : m < 15) :
    bad15 v m = true ↔ m ∈ BadF5 15 v := by
  rw [mem_badF5]
  constructor
  · intro h
    have h' : badCond5 30 (((2 * m + 1) * v) % 30) := by
      simpa [bad15] using h
    exact ⟨hm, h'⟩
  · intro h
    have h' : badCond5 30 (((2 * m + 1) * v) % 30) := h.2
    simpa [bad15] using h'

/-- 代表元桥：`bad15 (v % 30)` 的坏性 ⟺ `v` 在 `BadF5 15` 的成员资格
（坏性只依赖 `v % 30`，由 `Nat.mul_mod` 读出）。 -/
theorem bad15_mod_eq_true_iff {v m : ℕ} (hm : m < 15) :
    bad15 (v % 30) m = true ↔ m ∈ BadF5 15 v := by
  have hmod : ((2 * m + 1) * (v % 30)) % 30 = ((2 * m + 1) * v) % 30 :=
    (Nat.mod_modEq v 30).mul_left (2 * m + 1)
  rw [mem_badF5]
  constructor
  · intro h
    have h' : badCond5 30 (((2 * m + 1) * (v % 30)) % 30) := by
      simpa [bad15] using h
    rw [hmod] at h'
    exact ⟨hm, h'⟩
  · intro h
    have h' : badCond5 30 (((2 * m + 1) * v) % 30) := h.2
    rw [← hmod] at h'
    simpa [bad15] using h'

/-- 原始性在代表元约化下保持：`gcd 15 (gcd (v₀%30) (gcd (v₁%30) (v₂%30)))`
整除原 `gcd`（因其整除 15 从而整除 30，进而整除每个 `vᵢ`）。 -/
theorem gcd15_reps_dvd {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 15 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1) :
    Nat.gcd 15 (Nat.gcd (v₀ % 30) (Nat.gcd (v₁ % 30) (v₂ % 30))) = 1 := by
  have hdvd : Nat.gcd 15 (Nat.gcd (v₀ % 30) (Nat.gcd (v₁ % 30) (v₂ % 30)))
      ∣ Nat.gcd 15 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) := by
    set d := Nat.gcd 15 (Nat.gcd (v₀ % 30) (Nat.gcd (v₁ % 30) (v₂ % 30))) with hd
    have hd15 : d ∣ 15 := Nat.gcd_dvd_left _ _
    have hd30 : d ∣ 30 := dvd_trans hd15 (by norm_num)
    have hdv : ∀ v : ℕ, d ∣ v % 30 → d ∣ v := by
      intro v hv
      have h1 : d ∣ 30 * (v / 30) := dvd_mul_of_dvd_left hd30 _
      have h2 := Nat.dvd_add hv h1
      rwa [Nat.mod_add_div] at h2
    refine Nat.dvd_gcd hd15 (Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_))
    · exact hdv v₀ (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    · exact hdv v₁ (dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _)
        (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_left _ _))
    · exact hdv v₂ (dvd_trans (dvd_trans (Nat.gcd_dvd_right _ _)
        (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
  rw [hprim] at hdvd
  exact Nat.dvd_one.mp hdvd

set_option maxHeartbeats 0 in
/-- W = 15 代表元全量核查（内核 `decide`）：原始三元组（代表元 mod 30）
无一使三坏集在每个点恰覆盖一次。 -/
theorem w15_check : ∀ a < 30, ∀ b < 30, ∀ c < 30,
    Nat.gcd 15 (Nat.gcd a (Nat.gcd b c)) = 1 →
    (∀ m < 15, (if bad15 a m then 1 else 0) + (if bad15 b m then 1 else 0)
      + (if bad15 c m then 1 else 0) = 1) → False := by
  decide

/-- **K4-4c-P 的 W₀ = 15 实例**：原始不交覆盖在 W₀ = 15 不存在
（W=15 近失例所在层正式关闭）。 -/
theorem no_primitive_disjoint_cover_15 {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd 15 (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 15 v₀ ∩ BadF5 15 v₁).card = 0)
    (h02 : (BadF5 15 v₀ ∩ BadF5 15 v₂).card = 0)
    (h12 : (BadF5 15 v₁ ∩ BadF5 15 v₂).card = 0)
    (hcover : BadF5 15 v₀ ∪ BadF5 15 v₁ ∪ BadF5 15 v₂ = Finset.range 15) :
    False := by
  have h01' : BadF5 15 v₀ ∩ BadF5 15 v₁ = ∅ := Finset.card_eq_zero.mp h01
  have h02' : BadF5 15 v₀ ∩ BadF5 15 v₂ = ∅ := Finset.card_eq_zero.mp h02
  have h12' : BadF5 15 v₁ ∩ BadF5 15 v₂ = ∅ := Finset.card_eq_zero.mp h12
  apply w15_check (v₀ % 30) (Nat.mod_lt _ (by norm_num)) (v₁ % 30)
    (Nat.mod_lt _ (by norm_num)) (v₂ % 30) (Nat.mod_lt _ (by norm_num))
    (gcd15_reps_dvd hprim)
  intro m hm
  have hmem : m ∈ BadF5 15 v₀ ∨ m ∈ BadF5 15 v₁ ∨ m ∈ BadF5 15 v₂ := by
    have hmr : m ∈ Finset.range 15 := Finset.mem_range.mpr hm
    rw [← hcover] at hmr
    simpa [Finset.mem_union] using hmr
  have hn01 : ¬ (m ∈ BadF5 15 v₀ ∧ m ∈ BadF5 15 v₁) := by
    rintro ⟨h1, h2⟩
    have hmi : m ∈ BadF5 15 v₀ ∩ BadF5 15 v₁ := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [h01'] at hmi
    exact Finset.notMem_empty m hmi
  have hn02 : ¬ (m ∈ BadF5 15 v₀ ∧ m ∈ BadF5 15 v₂) := by
    rintro ⟨h1, h2⟩
    have hmi : m ∈ BadF5 15 v₀ ∩ BadF5 15 v₂ := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [h02'] at hmi
    exact Finset.notMem_empty m hmi
  have hn12 : ¬ (m ∈ BadF5 15 v₁ ∧ m ∈ BadF5 15 v₂) := by
    rintro ⟨h1, h2⟩
    have hmi : m ∈ BadF5 15 v₁ ∩ BadF5 15 v₂ := Finset.mem_inter.mpr ⟨h1, h2⟩
    rw [h12'] at hmi
    exact Finset.notMem_empty m hmi
  have e0 : (if bad15 (v₀ % 30) m then 1 else 0)
      = if m ∈ BadF5 15 v₀ then 1 else 0 := by
    by_cases h : m ∈ BadF5 15 v₀
    · rw [if_pos h, if_pos ((bad15_mod_eq_true_iff hm).mpr h)]
    · rw [if_neg h, if_neg (fun hc => h ((bad15_mod_eq_true_iff hm).mp hc))]
  have e1 : (if bad15 (v₁ % 30) m then 1 else 0)
      = if m ∈ BadF5 15 v₁ then 1 else 0 := by
    by_cases h : m ∈ BadF5 15 v₁
    · rw [if_pos h, if_pos ((bad15_mod_eq_true_iff hm).mpr h)]
    · rw [if_neg h, if_neg (fun hc => h ((bad15_mod_eq_true_iff hm).mp hc))]
  have e2 : (if bad15 (v₂ % 30) m then 1 else 0)
      = if m ∈ BadF5 15 v₂ then 1 else 0 := by
    by_cases h : m ∈ BadF5 15 v₂
    · rw [if_pos h, if_pos ((bad15_mod_eq_true_iff hm).mpr h)]
    · rw [if_neg h, if_neg (fun hc => h ((bad15_mod_eq_true_iff hm).mp hc))]
  rw [e0, e1, e2]
  rcases hmem with h | h | h
  · rw [if_pos h, if_neg (fun hc => hn01 ⟨h, hc⟩), if_neg (fun hc => hn02 ⟨h, hc⟩)]
  · rw [if_neg (fun hc => hn01 ⟨hc, h⟩), if_pos h,
      if_neg (fun hc => hn12 ⟨h, hc⟩)]
  · rw [if_neg (fun hc => hn02 ⟨hc, h⟩), if_neg (fun hc => hn12 ⟨hc, h⟩),
      if_pos h]

end LonelyRunner
