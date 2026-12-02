/-
# Lonely Runner k=4：G5 坏数闭式（单位纤维）与条件救援链（里程碑 35，K4-2 开局）

对应 `进展-35.md`。G5 网格族 `G5 = {u/(5W) : u < 5W, 5 ∤ u}`（见 `K4Check`）。
本文件三件事：

1. **K4-2 第一纤维（单杀手闭式）**：`Nat.Coprime v (5W)` 时
   `|badG5 W v| = 2W − 2 − 2·((W−1)/5)`（`badG5_card_of_coprime`）。
   证明：`u ↦ u·v mod 5W` 是置换，坏剩余类集（`min r (5W−r) < W`，基数
   `2W−1`）的原像基数不变；再扣除 `5 ∣ u` 的纤维（经 `u = 5u'` 与模 `W`
   置换化约到坏类集 `T`，基数 `2·((W−1)/5)+1`）。
   一般 `gcd` 的纤维（`5 ∣ W'`、`5 ∣ v'` 情形）仍开，是 K4-2 的残余。
2. **救援桥（一般 `W`）**：三杀手 G5 坏点并集基数 `< 4W` ⟹ 孤独时刻存在
   （`exists_lonely_of_badG5_union_lt`，经 `K4Check.g5_kill` 放电）。
3. **A 班形状的条件救援链**：三杀手与 `W` 的 gcd 皆 1（A 班刚性形状
   `g = (1,1,1)` 的数据面，经 `coprime_five_mul_of_gcd_eq_one` 给出与
   `5W` 互素）+ 一条显式的 G5 成对交集下界假设 `hinter` ⟹ 孤独时刻存在
   （`a_class_g5_rescue`）。**A 班刚性本身（K4-1g-A-R）与交集下界
   （K4-2 在 A 班的剩余内容）都未证明**，本定理只把救援归约到这两条
   显式条件，不冒充放电。
-/

import LonelyRunner.K4Check

namespace LonelyRunner

open Finset

/-- G5 网格上速度 `v` 的坏指标集：`u < 5W`、`5 ∤ u`、且 `t = u/(5W)` 处
圆距离 `< 1/5`（与 `K4Check.g5Good` 的坏条件逐字一致：`min … < W`）。 -/
def badG5 (W v : ℕ) : Finset ℕ :=
  (Finset.range (5 * W)).filter
    (fun u => ¬ 5 ∣ u ∧ min ((u * v) % (5 * W)) (5 * W - (u * v) % (5 * W)) < W)

/-- G5 坏性的「全指标」版（不要求 `5 ∤ u`），计数用。 -/
def badAll5 (W v : ℕ) : Finset ℕ :=
  (Finset.range (5 * W)).filter
    (fun u => min ((u * v) % (5 * W)) (5 * W - (u * v) % (5 * W)) < W)

theorem mem_badG5 {W v u : ℕ} : u ∈ badG5 W v ↔
    u < 5 * W ∧ ¬ 5 ∣ u ∧
      min ((u * v) % (5 * W)) (5 * W - (u * v) % (5 * W)) < W := by
  simp only [badG5, Finset.mem_filter, Finset.mem_range]

theorem mem_badAll5 {W v u : ℕ} : u ∈ badAll5 W v ↔
    u < 5 * W ∧ min ((u * v) % (5 * W)) (5 * W - (u * v) % (5 * W)) < W := by
  simp only [badAll5, Finset.mem_filter, Finset.mem_range]

/-- 互素逆元：`Nat.Coprime v M` ⟹ 存在 `v'` 使 `v * v' ≡ 1 [MOD M]`
（Bezout：`Nat.gcd_eq_gcd_ab`，取 `v' = (gcdA v M mod M).toNat`）。 -/
theorem exists_inv_mod {v M : ℕ} (hM : 0 < M) (h : Nat.Coprime v M) :
    ∃ v' : ℕ, (v * v') % M = 1 % M := by
  classical
  have hbez : ((Nat.gcd v M : ℕ) : ℤ)
      = (v : ℤ) * (Nat.gcdA v M) + (M : ℤ) * (Nat.gcdB v M) :=
    Nat.gcd_eq_gcd_ab v M
  rw [h, Nat.cast_one] at hbez
  refine ⟨(Nat.gcdA v M % (M : ℤ)).toNat, ?_⟩
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hcast : (((Nat.gcdA v M % (M : ℤ)).toNat : ℕ) : ℤ)
      = Nat.gcdA v M % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hM')
  have hmodeq : ((v * (Nat.gcdA v M % (M : ℤ)).toNat : ℕ) : ℤ)
      ≡ 1 [ZMOD (M : ℤ)] := by
    rw [Nat.cast_mul, hcast]
    refine ((Int.ModEq.refl (v : ℤ)).mul (Int.mod_modEq _ _)).trans ?_
    have h2 : (v : ℤ) * Nat.gcdA v M = 1 - (M : ℤ) * Nat.gcdB v M := by
      linarith [hbez]
    rw [h2]
    exact Int.modEq_iff_dvd.mpr ⟨Nat.gcdB v M, by ring⟩
  have hInt : ((v * (Nat.gcdA v M % (M : ℤ)).toNat : ℕ) : ℤ) % (M : ℤ)
      = ((1 : ℕ) : ℤ) % (M : ℤ) := by
    rw [Nat.cast_one]
    exact hmodeq
  apply Nat.cast_injective (R := ℤ)
  rw [Int.natCast_mod, Int.natCast_mod, hInt]

/-- 模消去：`(v * v') ≡ 1` 时 `((u·v) mod M · v') mod M = u`（`u < M`）。 -/
theorem mod_mul_cancel_right {M u v v' : ℕ} (hM : 0 < M)
    (hvv : v * v' ≡ 1 [MOD M]) (hu : u < M) :
    ((u * v) % M * v') % M = u := by
  have hmodeq : ((u * v) % M * v') % M ≡ u [MOD M] := by
    calc ((u * v) % M * v') % M ≡ (u * v) % M * v' [MOD M] :=
          Nat.mod_modEq _ _
      _ ≡ (u * v) * v' [MOD M] :=
          (Nat.mod_modEq (u * v) M).mul (Nat.ModEq.refl v')
      _ ≡ u * (v * v') [MOD M] := by rw [Nat.mul_assoc]
      _ ≡ u * 1 [MOD M] := (Nat.ModEq.refl u).mul hvv
      _ = u := by rw [Nat.mul_one]
  exact Nat.ModEq.eq_of_lt_of_lt hmodeq (Nat.mod_lt _ hM) hu

/-- 置换不变性：`u ↦ u·v mod M`（`v` 与 `M` 互素）不改变
「`P` 在像上成立」的指标集基数。 -/
theorem card_filter_comp_mul_mod (M v : ℕ) (hM : 0 < M) (hv : Nat.Coprime v M)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range M).filter (fun u => P ((u * v) % M))).card
      = ((Finset.range M).filter P).card := by
  classical
  obtain ⟨v', hv'⟩ := exists_inv_mod hM hv
  have hvv : v * v' ≡ 1 [MOD M] := hv'
  have hvv' : v' * v ≡ 1 [MOD M] := by
    have : (v' * v) % M = 1 % M := by rwa [Nat.mul_comm]
    exact this
  apply Finset.card_bij' (fun u _ => (u * v) % M) (fun r _ => (r * v') % M)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
    exact ⟨Nat.mod_lt _ hM, hu.2⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ hM, ?_⟩
    have hrr : ((r * v') % M * v) % M = r :=
      mod_mul_cancel_right hM hvv' hr.1
    rw [hrr]
    exact hr.2
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    exact mod_mul_cancel_right hM hvv hu.1
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    exact mod_mul_cancel_right hM hvv' hr.1

/-- 坏剩余类集的基数：`min r (5W−r) < W`（`r < 5W`）恰 `2W − 1` 个。 -/
theorem card_bad_residues (W : ℕ) (hW : 0 < W) :
    ((Finset.range (5 * W)).filter (fun r => min r (5 * W - r) < W)).card
      = 2 * W - 1 := by
  have hset : (Finset.range (5 * W)).filter (fun r => min r (5 * W - r) < W)
      = Finset.range W ∪ Finset.Ico (4 * W + 1) (5 * W) := by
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

/-- 化约坏类集 `T` 的基数：`5 * min y (W−y) < W`（`y < W`）恰
`2·((W−1)/5) + 1` 个（两端区间 `y ≤ (W−1)/5` 与 `W − y ≤ (W−1)/5`）。 -/
theorem card_T (W : ℕ) (hW : 0 < W) :
    ((Finset.range W).filter (fun y => 5 * min y (W - y) < W)).card
      = 2 * ((W - 1) / 5) + 1 := by
  have hset : (Finset.range W).filter (fun y => 5 * min y (W - y) < W)
      = Finset.range ((W - 1) / 5 + 1) ∪ Finset.Ico (W - (W - 1) / 5) W := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_Ico]
    omega
  rw [hset, Finset.card_union_of_disjoint, Finset.card_range, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_range, Finset.mem_Ico] at hy1 hy2
    omega

/-- `(5u' · v) % (5W) = 5 · ((u'v) % W)`。 -/
theorem five_mul_mod_five_mul (u' v W : ℕ) :
    (5 * u' * v) % (5 * W) = 5 * ((u' * v) % W) := by
  have h : (5 * u' * v) = 5 * (u' * v) := by ring
  rw [h, Nat.mul_mod_mul_left]

/-- 单位纤维下全指标坏集的基数：置换不变性 + 坏剩余类计数。 -/
theorem card_badAll5_of_coprime (W v : ℕ) (hW : 0 < W)
    (hv : Nat.Coprime v (5 * W)) :
    (badAll5 W v).card = 2 * W - 1 := by
  have h := card_filter_comp_mul_mod (5 * W) v (by omega) hv
    (fun r => min r (5 * W - r) < W)
  have hshow : (badAll5 W v).card
      = ((Finset.range (5 * W)).filter
          (fun u => min ((u * v) % (5 * W)) (5 * W - (u * v) % (5 * W)) < W)).card :=
    rfl
  rw [hshow, h]
  exact card_bad_residues W hW

/-- `5 ∣ u` 纤维的基数：经 `u = 5u'` 与模 `W` 置换化约到 `T`。 -/
theorem card_badAll5_filter_dvd (W v : ℕ) (hW : 0 < W)
    (hv : Nat.Coprime v (5 * W)) :
    ((badAll5 W v).filter (fun u => 5 ∣ u)).card = 2 * ((W - 1) / 5) + 1 := by
  classical
  have hvW : Nat.Coprime v W := (Nat.coprime_mul_iff_right.mp hv).2
  have hcard : ((Finset.range W).filter
        (fun u' => 5 * min ((u' * v) % W) (W - (u' * v) % W) < W)).card
      = 2 * ((W - 1) / 5) + 1 := by
    have h := card_filter_comp_mul_mod W v hW hvW
      (fun y => 5 * min y (W - y) < W)
    rw [h]
    exact card_T W hW
  rw [← hcard]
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
    exact hu2
  · intro u' hu'
    rw [Finset.mem_filter, Finset.mem_range] at hu'
    rw [Finset.mem_filter, mem_badAll5]
    obtain ⟨hu1, hu2⟩ := hu'
    refine ⟨⟨by omega, ?_⟩, ⟨u', rfl⟩⟩
    have hmod := five_mul_mod_five_mul u' v W
    rw [hmod, hmin _ (le_of_lt (Nat.mod_lt _ hW))]
    exact hu2

/-- **K4-2 单位纤维闭式**：`Nat.Coprime v (5W)` 时
`|badG5 W v| = 2W − 2 − 2·((W−1)/5)`。特别地 `5 ∣ W` 时 `= 8W/5`。 -/
theorem badG5_card_of_coprime (W v : ℕ) (hW : 0 < W)
    (hv : Nat.Coprime v (5 * W)) :
    (badG5 W v).card = 2 * W - 2 - 2 * ((W - 1) / 5) := by
  classical
  have h1 := card_badAll5_of_coprime W v hW hv
  have h2 := card_badAll5_filter_dvd W v hW hv
  have h3 := Finset.card_filter_add_card_filter_not
    (s := badAll5 W v) (fun u => 5 ∣ u)
  have h4 : (badAll5 W v).filter (fun u => ¬ 5 ∣ u) = badG5 W v := by
    ext u
    simp only [Finset.mem_filter, mem_badAll5, mem_badG5, Finset.mem_range]
    tauto
  rw [h4] at h3
  omega

/-- G5 指标全集的基数：`{u < 5W : 5 ∤ u}` 恰 `4W` 个。 -/
theorem card_g5_index (W : ℕ) (hW : 0 < W) :
    ((Finset.range (5 * W)).filter (fun u => ¬ 5 ∣ u)).card = 4 * W := by
  classical
  have himg : (Finset.range (5 * W)).filter (fun u => 5 ∣ u)
      = (Finset.range W).image (fun j => 5 * j) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, ⟨j, rfl⟩⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, ⟨j, rfl⟩⟩
  have hcardimg : ((Finset.range W).image (fun j => 5 * j)).card = W := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ hab
    simp only [] at hab
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : (0:ℕ) < 5) hab
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.range (5 * W)) (fun u => 5 ∣ u)
  rw [himg, hcardimg] at h3
  simp only [Finset.card_range] at h3
  omega

/-- **救援桥（一般 `W`）**：三杀手 G5 坏点并集基数 `< 4W` ⟹ 存在
`t ≥ 0` 使锚（速度 `W`）与三杀手在 `t` 处圆距离都 `≥ 1/5`。 -/
theorem exists_lonely_of_badG5_union_lt (W v₀ v₁ v₂ : ℕ) (hW : 0 < W)
    (h : (badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂).card < 4 * W) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 := by
  classical
  have hsub : badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂
      ⊆ (Finset.range (5 * W)).filter (fun u => ¬ 5 ∣ u) := by
    intro u hu
    simp only [Finset.mem_union] at hu
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hu with (h0 | h1) | h2
    · rw [mem_badG5] at h0; exact ⟨h0.1, h0.2.1⟩
    · rw [mem_badG5] at h1; exact ⟨h1.1, h1.2.1⟩
    · rw [mem_badG5] at h2; exact ⟨h2.1, h2.2.1⟩
  have hcardG := card_g5_index W hW
  obtain ⟨u, huG, huU⟩ :
      ∃ u ∈ (Finset.range (5 * W)).filter (fun u => ¬ 5 ∣ u),
        u ∉ (badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂) := by
    by_contra hcon
    push_neg at hcon
    have hle := Finset.card_le_card (s := (Finset.range (5 * W)).filter
      (fun u => ¬ 5 ∣ u)) (t := badG5 W v₀ ∪ badG5 W v₁ ∪ badG5 W v₂)
      (fun u hu => hcon u hu)
    omega
  rw [Finset.mem_filter, Finset.mem_range] at huG
  obtain ⟨hu5W, hu5⟩ := huG
  have hu0 : u ∉ badG5 W v₀ :=
    fun hh => huU (Finset.mem_union_left _ (Finset.mem_union_left _ hh))
  have hu1 : u ∉ badG5 W v₁ :=
    fun hh => huU (Finset.mem_union_left _ (Finset.mem_union_right _ hh))
  have hu2 : u ∉ badG5 W v₂ :=
    fun hh => huU (Finset.mem_union_right _ hh)
  have key : ∀ v : ℕ, u ∉ badG5 W v →
      W ≤ min ((u * v) % (5 * W)) (5 * W - (u * v) % (5 * W)) := by
    intro v hv
    rw [mem_badG5] at hv
    push_neg at hv
    exact hv hu5W hu5
  have hanchor : W ≤ min ((u * W) % (5 * W)) (5 * W - (u * W) % (5 * W)) := by
    have hmod : (u * W) % (5 * W) = W * (u % 5) := by
      have e1 : u * W = W * u := by ring
      have e2 : (5 : ℕ) * W = W * 5 := by ring
      rw [e1, e2, Nat.mul_mod_mul_left]
    have hu5' : u % 5 ≠ 0 := fun h0 => hu5 (Nat.dvd_of_mod_eq_zero h0)
    have hge : 1 ≤ u % 5 := Nat.pos_of_ne_zero hu5'
    have hlt : u % 5 < 5 := Nat.mod_lt u (by norm_num)
    rw [hmod]
    interval_cases h : u % 5 <;> (apply le_min <;> omega)
  refine ⟨(u : ℝ) / ((5 * W : ℕ) : ℝ), by positivity,
    g5_kill hW hanchor, g5_kill hW (key v₀ hu0), g5_kill hW (key v₁ hu1),
    g5_kill hW (key v₂ hu2)⟩

/-- 三集容斥（加法形，无截断减法）。 -/
theorem card_union_three (A B C : Finset ℕ) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card
      = A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) C
  have h3 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have h4 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h5 : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [h3] at h2
  rw [h5] at h4
  omega

/-- A 班数据面：`5 ∣ W` 且 `gcd(v, W) = 1` ⟹ `v` 与 `5W` 互素。 -/
theorem coprime_five_mul_of_gcd_eq_one {W v : ℕ} (h5 : 5 ∣ W)
    (hg : Nat.gcd v W = 1) :
    Nat.Coprime v (5 * W) := by
  rw [Nat.coprime_mul_iff_right]
  constructor
  · have hdvd : Nat.gcd v 5 ∣ 5 := Nat.gcd_dvd_right v 5
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd with h | h
    · exact h
    · have h5v : 5 ∣ v := h ▸ Nat.gcd_dvd_left v 5
      have hd : 5 ∣ Nat.gcd v W := Nat.dvd_gcd h5v h5
      rw [hg] at hd
      exact absurd hd (by norm_num)
  · exact hg

/-- **A 班形状的条件救援链**（条件显式）：`5 ∣ W`、三杀手与 `W` 的 gcd
皆 1（A 班刚性形状 `g = (1,1,1)` 的数据面），且 G5 成对交集满足显式
下界 `hinter`，则孤独时刻存在。A 班刚性（K4-1g-A-R）与交集下界
（K4-2 在 A 班的剩余内容）均未证明，本定理只做归约。 -/
theorem a_class_g5_rescue (W v₀ v₁ v₂ : ℕ) (hW : 0 < W) (h5W : 5 ∣ W)
    (hg0 : Nat.gcd v₀ W = 1) (hg1 : Nat.gcd v₁ W = 1)
    (hg2 : Nat.gcd v₂ W = 1)
    (hinter : (badG5 W v₀ ∩ badG5 W v₁ ∩ badG5 W v₂).card + (4 * W / 5 + 1)
      ≤ (badG5 W v₀ ∩ badG5 W v₁).card + (badG5 W v₀ ∩ badG5 W v₂).card
        + (badG5 W v₁ ∩ badG5 W v₂).card) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / 5 := by
  have hc0 := badG5_card_of_coprime W v₀ hW
    (coprime_five_mul_of_gcd_eq_one h5W hg0)
  have hc1 := badG5_card_of_coprime W v₁ hW
    (coprime_five_mul_of_gcd_eq_one h5W hg1)
  have hc2 := badG5_card_of_coprime W v₂ hW
    (coprime_five_mul_of_gcd_eq_one h5W hg2)
  have hIE := card_union_three (badG5 W v₀) (badG5 W v₁) (badG5 W v₂)
  obtain ⟨k, hk⟩ := h5W
  apply exists_lonely_of_badG5_union_lt W v₀ v₁ v₂ hW
  omega

end LonelyRunner
