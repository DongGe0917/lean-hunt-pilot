/-
# Lonely Runner — k=3 四分之一族层（里程碑 3b：进展-03 §1.7 的形式化）

- F8 `quarter_bad_card`：`F+` 族上单个杀手的坏集基数 `= W/2`；
- F9 `quarter_overlap_card_of_rel`：给定杀手间的残差关系 `F` 与
  both-bad 的区间刻画时，重叠基数 `= W/4`；四个具体关系
  （`+W`、`+3W`、`5W−r`、`7W−r`）的 both-bad 引理附于其后。
-/

import LonelyRunner.Tight

namespace LonelyRunner

open Finset

/-- 输送映射的模 4 类：`((4j+1)·v) % (4W)` 落在 `v % 4` 类。 -/
theorem quarter_class {W v j : ℕ} : ((4 * j + 1) * v) % (4 * W) % 4 = v % 4 := by
  calc ((4 * j + 1) * v) % (4 * W) % 4 = ((4 * j + 1) * v) % 4 :=
        Nat.mod_mod_of_dvd _ ⟨W, by ring⟩
    _ = ((4 * j + 1) % 4 * (v % 4)) % 4 := Nat.mul_mod _ _ _
    _ = v % 4 := by
        rw [show (4 * j + 1) % 4 = 1 by omega, Nat.one_mul,
          Nat.mod_eq_of_lt (Nat.mod_lt v (by norm_num : 0 < 4))]

/-- 原像的模 4 类：乘逆后回到 1 类。 -/
theorem quarter_preimage_class {W v u r : ℕ} (hprod : (v % 4) * (u % 4) % 4 = 1)
    (hr4 : r % 4 = v % 4) : ((r * u) % (4 * W)) % 4 = 1 := by
  calc ((r * u) % (4 * W)) % 4 = (r * u) % 4 := Nat.mod_mod_of_dvd _ ⟨W, by ring⟩
    _ = ((r % 4) * (u % 4)) % 4 := Nat.mul_mod _ _ _
    _ = 1 := by rw [hr4]; exact hprod

/-- 原像的显式形式：`4·(((r·u) % 4W) / 4) + 1 = (r·u) % 4W`。 -/
theorem quarter_preimage_eq {W v u r : ℕ} (hprod : (v % 4) * (u % 4) % 4 = 1)
    (hr4 : r % 4 = v % 4) : 4 * (((r * u) % (4 * W)) / 4) + 1 = (r * u) % (4 * W) := by
  have h := Nat.div_add_mod ((r * u) % (4 * W)) 4
  have hx4 := quarter_preimage_class (W := W) hprod hr4
  omega

/-- 计数：低端区间 `[0, W)` 内 `a` 类残差的个数 `= W/4`。 -/
theorem card_class_low {W : ℕ} (hW4 : W % 4 = 0) (a : ℕ) (ha : a < 4) :
    (Finset.filter (fun r => r % 4 = a ∧ r < W) (Finset.range (4 * W))).card = W / 4 := by
  have hWdiv : 4 * (W / 4) = W := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hW4)
  have hset : Finset.filter (fun r => r % 4 = a ∧ r < W) (Finset.range (4 * W))
      = (Finset.range (W / 4)).image (fun s => 4 * s + a) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, hr4, hrW⟩
      have h := Nat.div_add_mod r 4
      refine ⟨r / 4, (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 4)).mpr (by omega), by omega⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [add_comm (4 * s) a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro x _ y _ h
  have h' : 4 * x + a = 4 * y + a := h
  omega

/-- 计数：高端区间 `(3W, 4W)` 内 `a` 类残差的个数 `= W/4`（`a ≠ 0`）。 -/
theorem card_class_high {W : ℕ} (hW4 : W % 4 = 0) (a : ℕ) (ha : a < 4) (ha0 : a ≠ 0) :
    (Finset.filter (fun r => r % 4 = a ∧ 3 * W < r) (Finset.range (4 * W))).card = W / 4 := by
  have h34 : (3 * W) % 4 = 0 := by omega
  have hset : Finset.filter (fun r => r % 4 = a ∧ 3 * W < r) (Finset.range (4 * W))
      = (Finset.filter (fun r => r % 4 = a ∧ r < W) (Finset.range (4 * W))).image
        (fun x => x + 3 * W) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hrlt, hr4, hr3⟩
      have hmod : (r - 3 * W) % 4 = r % 4 := by omega
      exact ⟨r - 3 * W, ⟨by omega, by omega, by omega⟩, by omega⟩
    · rintro ⟨x, ⟨-, hx4, hxW⟩, rfl⟩
      have hx0 : 0 < x := by
        by_contra hcon
        push_neg at hcon
        have e : x % 4 = a := hx4
        have hx0' : x = 0 := by omega
        rw [hx0'] at e
        exact ha0 (by simpa using e.symm)
      refine ⟨by omega, ?_, by omega⟩
      rw [Nat.add_mod, h34, add_zero, Nat.mod_mod]
      exact hx4
  rw [hset, Finset.card_image_of_injOn, card_class_low hW4 a ha]
  intro x _ y _ h
  have h' : x + 3 * W = y + 3 * W := h
  omega

/-- **F8**：`F+` 族上奇杀手（与 `4W` 互素）的坏集基数 `= W/2`（进展-03 §1.7）。 -/
theorem quarter_bad_card {W v : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0) (hv : Odd v)
    (hcop : Nat.Coprime v (4 * W)) : (BadQ W v).card = W / 2 := by
  obtain ⟨u, hult, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega : 1 < 4 * W)
  have hba : v * u ≡ 1 [MOD 4 * W] := by
    show v * u % (4 * W) = 1 % (4 * W)
    rw [Nat.mod_eq_of_lt (by omega : 1 < 4 * W)]
    exact hu
  have hba2 : u * v ≡ 1 [MOD 4 * W] := by
    show u * v % (4 * W) = 1 % (4 * W)
    rw [mul_comm u v]
    exact hba
  have hprod : (v % 4) * (u % 4) % 4 = 1 := by
    have e1 : (v * u) % (4 * W) % 4 = (v * u) % 4 := Nat.mod_mod_of_dvd _ ⟨W, by ring⟩
    rw [hu, Nat.mul_mod] at e1
    omega
  have hbij : (BadQ W v).card
      = (Finset.filter (fun r => r % 4 = v % 4 ∧ min r (4 * W - r) < W)
          (Finset.range (4 * W))).card := by
    refine Finset.card_bij' (i := fun j _ => ((4 * j + 1) * v) % (4 * W))
      (j := fun r _ => ((r * u) % (4 * W)) / 4) (hi := ?_) (hj := ?_) (left_inv := ?_)
      (right_inv := ?_)
    · intro j hj
      rw [mem_badQ] at hj
      obtain ⟨hjW, hjbad⟩ := hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (by omega), quarter_class, hjbad⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨hrlt, hr4, hrmin⟩ := hr
      have hxlt : (r * u) % (4 * W) < 4 * W := Nat.mod_lt _ (by omega)
      rw [mem_badQ]
      refine ⟨(Nat.div_lt_iff_lt_mul (by norm_num : 0 < 4)).mpr (by omega), ?_⟩
      have h4j : 4 * (((r * u) % (4 * W)) / 4) + 1 = (r * u) % (4 * W) :=
        quarter_preimage_eq hprod hr4
      rw [h4j, mod_inv_mul hba2 hrlt]
      exact hrmin
    · intro j hj
      rw [mem_badQ] at hj
      show (((4 * j + 1) * v) % (4 * W) * u) % (4 * W) / 4 = j
      rw [mod_inv_mul hba (by omega : 4 * j + 1 < 4 * W)]
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨hrlt, hr4, -⟩ := hr
      have h4j : 4 * (((r * u) % (4 * W)) / 4) + 1 = (r * u) % (4 * W) :=
        quarter_preimage_eq hprod hr4
      show ((4 * (((r * u) % (4 * W)) / 4) + 1) * v) % (4 * W) = r
      rw [h4j]
      exact mod_inv_mul hba2 hrlt
  have hTq : (Finset.filter (fun r => r % 4 = v % 4 ∧ min r (4 * W - r) < W)
        (Finset.range (4 * W))).card = W / 2 := by
    have hsplit : Finset.filter (fun r => r % 4 = v % 4 ∧ min r (4 * W - r) < W)
          (Finset.range (4 * W))
        = Finset.filter (fun r => r % 4 = v % 4 ∧ r < W) (Finset.range (4 * W))
          ∪ Finset.filter (fun r => r % 4 = v % 4 ∧ 3 * W < r) (Finset.range (4 * W)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
      constructor
      · rintro ⟨hrlt, hr4, hmin⟩
        by_cases h1 : r < W
        · exact Or.inl ⟨hrlt, hr4, h1⟩
        · by_cases h2 : 3 * W < r
          · exact Or.inr ⟨hrlt, hr4, h2⟩
          · exfalso
            have hge : W ≤ min r (4 * W - r) := le_min (by omega) (by omega)
            omega
      · rintro (⟨hrlt, hr4, h1⟩ | ⟨hrlt, hr4, h2⟩)
        · exact ⟨hrlt, hr4, lt_of_le_of_lt (min_le_left r (4 * W - r)) h1⟩
        · refine ⟨hrlt, hr4, ?_⟩
          have hle : min r (4 * W - r) ≤ 4 * W - r := min_le_right _ _
          omega
    have hdisj : Disjoint (Finset.filter (fun r => r % 4 = v % 4 ∧ r < W) (Finset.range (4 * W)))
        (Finset.filter (fun r => r % 4 = v % 4 ∧ 3 * W < r) (Finset.range (4 * W))) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [Finset.mem_filter] at ha hb
      omega
    have hv4 : v % 4 ≠ 0 := by
      have h2 : v % 2 = 1 := Nat.odd_iff.mp hv
      have h4 : v % 4 < 4 := Nat.mod_lt _ (by norm_num)
      have h24 : v % 2 = (v % 4) % 2 := (Nat.mod_mod_of_dvd v ⟨2, rfl⟩).symm
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      card_class_low hW4 (v % 4) (Nat.mod_lt _ (by norm_num)),
      card_class_high hW4 (v % 4) (Nat.mod_lt _ (by norm_num)) hv4]
    omega
  rw [hbij, hTq]

/-- **F9（通用形）**：给定输送关系 `F` 与 both-bad 的区间刻画 `P`
（且 `P`-计数为 `W/4`），两杀手在 `F+` 上的重叠基数 `= W/4`。 -/
theorem quarter_overlap_card_of_rel {W v₀ v₁ : ℕ} (hW : 0 < W) (hW4 : W % 4 = 0)
    (hv₀ : Odd v₀) (hcop₀ : Nat.Coprime v₀ (4 * W))
    (F : ℕ → ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hrel : ∀ j : ℕ, j < W → ((4 * j + 1) * v₁) % (4 * W) = F (((4 * j + 1) * v₀) % (4 * W)))
    (hboth : ∀ r : ℕ, r < 4 * W → r % 4 = v₀ % 4 →
      ((min r (4 * W - r) < W ∧ min (F r) (4 * W - F r) < W) ↔ P r))
    (hcount : (Finset.filter (fun r => r % 4 = v₀ % 4 ∧ P r) (Finset.range (4 * W))).card
      = W / 4) :
    (BadQ W v₀ ∩ BadQ W v₁).card = W / 4 := by
  obtain ⟨u, hult, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop₀ (by omega : 1 < 4 * W)
  have hba : v₀ * u ≡ 1 [MOD 4 * W] := by
    show v₀ * u % (4 * W) = 1 % (4 * W)
    rw [Nat.mod_eq_of_lt (by omega : 1 < 4 * W)]
    exact hu
  have hba2 : u * v₀ ≡ 1 [MOD 4 * W] := by
    show u * v₀ % (4 * W) = 1 % (4 * W)
    rw [mul_comm u v₀]
    exact hba
  have hprod : (v₀ % 4) * (u % 4) % 4 = 1 := by
    have e1 : (v₀ * u) % (4 * W) % 4 = (v₀ * u) % 4 := Nat.mod_mod_of_dvd _ ⟨W, by ring⟩
    rw [hu, Nat.mul_mod] at e1
    omega
  have hbij : (BadQ W v₀ ∩ BadQ W v₁).card
      = (Finset.filter (fun r => r % 4 = v₀ % 4 ∧ P r) (Finset.range (4 * W))).card := by
    refine Finset.card_bij' (i := fun j _ => ((4 * j + 1) * v₀) % (4 * W))
      (j := fun r _ => ((r * u) % (4 * W)) / 4) (hi := ?_) (hj := ?_) (left_inv := ?_)
      (right_inv := ?_)
    · intro j hj
      rw [Finset.mem_inter, mem_badQ, mem_badQ] at hj
      obtain ⟨⟨hjW, hj0⟩, ⟨-, hj1⟩⟩ := hj
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (by omega), quarter_class, ?_⟩
      rw [hrel j hjW] at hj1
      exact (hboth _ (Nat.mod_lt _ (by omega)) quarter_class).mp ⟨hj0, hj1⟩
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨hrlt, hr4, hrP⟩ := hr
      have h4j : 4 * (((r * u) % (4 * W)) / 4) + 1 = (r * u) % (4 * W) :=
        quarter_preimage_eq hprod hr4
      have hxlt : (r * u) % (4 * W) < 4 * W := Nat.mod_lt _ (by omega)
      have hj'W : ((r * u) % (4 * W)) / 4 < W :=
        (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 4)).mpr (by omega)
      have hρ : ((4 * (((r * u) % (4 * W)) / 4) + 1) * v₀) % (4 * W) = r := by
        rw [h4j]
        exact mod_inv_mul hba2 hrlt
      obtain ⟨hA, hB⟩ := (hboth r hrlt hr4).mpr hrP
      rw [Finset.mem_inter, mem_badQ, mem_badQ]
      refine ⟨⟨hj'W, ?_⟩, ⟨hj'W, ?_⟩⟩
      · rw [hρ]
        exact hA
      · rw [hrel _ hj'W, hρ]
        exact hB
    · intro j hj
      rw [Finset.mem_inter, mem_badQ] at hj
      show (((4 * j + 1) * v₀) % (4 * W) * u) % (4 * W) / 4 = j
      rw [mod_inv_mul hba (by omega : 4 * j + 1 < 4 * W)]
      omega
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨hrlt, hr4, -⟩ := hr
      have h4j : 4 * (((r * u) % (4 * W)) / 4) + 1 = (r * u) % (4 * W) :=
        quarter_preimage_eq hprod hr4
      show ((4 * (((r * u) % (4 * W)) / 4) + 1) * v₀) % (4 * W) = r
      rw [h4j]
      exact mod_inv_mul hba2 hrlt
  rw [hbij, hcount]

/-- both-bad 刻画：关系 `F r = (r + W) % (4W)`（差型、提升 `W`）时，
双坏 ⟺ `r` 在高端区间。 -/
theorem both_bad_addW {W : ℕ} (hW : 0 < W) (r : ℕ) (hr : r < 4 * W) :
    (min r (4 * W - r) < W ∧ min ((r + W) % (4 * W)) (4 * W - (r + W) % (4 * W)) < W)
      ↔ 3 * W < r := by
  by_cases h1 : r < W
  · have hF : (r + W) % (4 * W) = r + W := Nat.mod_eq_of_lt (by omega)
    rw [hF]
    constructor
    · rintro ⟨-, h2⟩
      have hge : W ≤ min (r + W) (4 * W - (r + W)) := le_min (by omega) (by omega)
      omega
    · intro h
      exact absurd h (by omega)
  · by_cases h2 : 3 * W < r
    · have hF : (r + W) % (4 * W) = r - 3 * W := by
        have e : r + W = (r - 3 * W) + (4 * W) * 1 := by omega
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show r - 3 * W < 4 * W by omega)]
      rw [hF]
      constructor
      · intro _
        exact h2
      · intro _
        refine ⟨lt_of_le_of_lt (min_le_right r (4 * W - r)) (by omega),
          lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
    · constructor
      · rintro ⟨h1', -⟩
        have hge : W ≤ min r (4 * W - r) := le_min (by omega) (by omega)
        omega
      · intro h
        exact absurd h h2

/-- both-bad 刻画：关系 `F r = (r + 3W) % (4W)`（差型、提升 `3W`）时，
双坏 ⟺ `r` 在低端区间。 -/
theorem both_bad_add3W {W : ℕ} (hW : 0 < W) (r : ℕ) (hr : r < 4 * W) (hodd : Odd r) :
    (min r (4 * W - r) < W ∧ min ((r + 3 * W) % (4 * W)) (4 * W - (r + 3 * W) % (4 * W)) < W)
      ↔ r < W := by
  obtain ⟨t, ht⟩ := hodd
  by_cases h1 : r < W
  · have hF : (r + 3 * W) % (4 * W) = r + 3 * W := Nat.mod_eq_of_lt (by omega)
    rw [hF]
    constructor
    · intro _
      exact h1
    · intro _
      refine ⟨lt_of_le_of_lt (min_le_left r (4 * W - r)) h1,
        lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
  · by_cases h2 : 3 * W < r
    · have hF : (r + 3 * W) % (4 * W) = r - W := by
        have e : r + 3 * W = (r - W) + (4 * W) * 1 := by omega
        rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show r - W < 4 * W by omega)]
      rw [hF]
      constructor
      · rintro ⟨-, h2'⟩
        have hge : W ≤ min (r - W) (4 * W - (r - W)) := le_min (by omega) (by omega)
        omega
      · intro h
        exact absurd h (by omega)
    · constructor
      · rintro ⟨h1', -⟩
        have hge : W ≤ min r (4 * W - r) := le_min (by omega) (by omega)
        omega
      · intro h
        exact absurd h h1

/-- both-bad 刻画：关系 `F r = (5W − r) % (4W)`（和型、提升 `W`）时，
双坏 ⟺ `r` 在低端区间。 -/
theorem both_bad_subW {W : ℕ} (hW : 0 < W) (r : ℕ) (hr : r < 4 * W) (hodd : Odd r) :
    (min r (4 * W - r) < W ∧ min ((5 * W - r) % (4 * W)) (4 * W - (5 * W - r) % (4 * W)) < W)
      ↔ r < W := by
  obtain ⟨t, ht⟩ := hodd
  by_cases h1 : r < W
  · have hF : (5 * W - r) % (4 * W) = W - r := by
      have e : 5 * W - r = (W - r) + (4 * W) * 1 := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show W - r < 4 * W by omega)]
    rw [hF]
    constructor
    · intro _
      exact h1
    · intro _
      refine ⟨lt_of_le_of_lt (min_le_left r (4 * W - r)) h1,
        lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  · by_cases h2 : 3 * W < r
    · have hF : (5 * W - r) % (4 * W) = 5 * W - r := Nat.mod_eq_of_lt (by omega)
      rw [hF]
      constructor
      · rintro ⟨-, h2'⟩
        have hge : W ≤ min (5 * W - r) (4 * W - (5 * W - r)) := le_min (by omega) (by omega)
        omega
      · intro h
        exact absurd h (by omega)
    · constructor
      · rintro ⟨h1', -⟩
        have hge : W ≤ min r (4 * W - r) := le_min (by omega) (by omega)
        omega
      · intro h
        exact absurd h h1

/-- both-bad 刻画：关系 `F r = (7W − r) % (4W)`（和型、提升 `3W`）时，
双坏 ⟺ `r` 在高端区间。 -/
theorem both_bad_sub3W {W : ℕ} (hW : 0 < W) (r : ℕ) (hr : r < 4 * W) :
    (min r (4 * W - r) < W ∧ min ((7 * W - r) % (4 * W)) (4 * W - (7 * W - r) % (4 * W)) < W)
      ↔ 3 * W < r := by
  by_cases h1 : r < W
  · have hF : (7 * W - r) % (4 * W) = 3 * W - r := by
      have e : 7 * W - r = (3 * W - r) + (4 * W) * 1 := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show 3 * W - r < 4 * W by omega)]
    rw [hF]
    constructor
    · rintro ⟨-, h2⟩
      have hge : W ≤ min (3 * W - r) (4 * W - (3 * W - r)) := le_min (by omega) (by omega)
      omega
    · intro h
      exact absurd h (by omega)
  · by_cases h2 : 3 * W < r
    · have hF : (7 * W - r) % (4 * W) = 7 * W - r := Nat.mod_eq_of_lt (by omega)
      rw [hF]
      constructor
      · intro _
        exact h2
      · intro _
        refine ⟨lt_of_le_of_lt (min_le_right r (4 * W - r)) (by omega),
          lt_of_le_of_lt (min_le_right _ _) (by omega)⟩
    · constructor
      · rintro ⟨h1', -⟩
        have hge : W ≤ min r (4 * W - r) := le_min (by omega) (by omega)
        omega
      · intro h
        exact absurd h h2

end LonelyRunner
