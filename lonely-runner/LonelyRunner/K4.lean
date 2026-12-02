/-
# Lonely Runner — k=4 计数层起步（里程碑 4，轨道 B）

对应进展-04.md §3：把 k=3 的计数骨架（Counting.lean 的 F1–F3）按同款口径
搬到 N=5（阈值 `1/5`，锚 `W` 满足 `5 ∣ W`）：

- `badF5_card_eq`：F1 的 N=5 类似物，`|BadF5 W v| = g · |Bset5 W' v'|`；
- `e5Of` 与 `five_mul_badF5_card`：`5·|BadF5 W v| = 2W + g·e5Of W v`，
  其中 `e5Of = 5·B(W', v') − 2W'`（探针记号 E5，取值集经探针测得 ⊆ [−5, 4]）；
- `bset5_card_odd` / `bset5_card_even`：F2/F3 的 N=5 类似物（闭式）；
- `badF_periodic` / `badF5_periodic`：坏集的平移不变性
  （`m ↦ m + W'` 保持 `BadF`/`BadF5` 成员资格）——进展-04 §1 的轨道 A
  闭合论证与 k=4 骨架共同的基础设施（F12 的第一步）。

坏条件取 A3 桥（`Infra.dist_candidate_ge_iff`，`N = 5`）的否定式：
`5 * min r (2W − r) < 2W`，其中 `r = ((2m+1)·v) % (2W)`。
-/

import LonelyRunner.Counting

namespace LonelyRunner

open Finset

/-- 模 `M` 剩余 `r` 的 N=5 坏条件：`5 * min r (M − r) < M`。 -/
def badCond5 (M r : ℕ) : Prop := 5 * min r (M - r) < M

instance (M r : ℕ) : Decidable (badCond5 M r) := Nat.decLt _ _

/-- 对径族 `F = {t_m = (2m+1)/(2W)}` 中速度 `v` 的坏指标集（阈值 `1/5`）。 -/
def BadF5 (W v : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun m => badCond5 (2 * W) (((2 * m + 1) * v) % (2 * W)))

/-- 约化后的 N=5 坏计数集合：奇剩余 `σ ∈ [0, 2W')` 中使 `σ·v'` 坏的那些。 -/
def Bset5 (W' v' : ℕ) : Finset ℕ :=
  (Finset.range (2 * W')).filter (fun σ => Odd σ ∧ badCond5 (2 * W') ((σ * v') % (2 * W')))

theorem mem_badF5 {W v m : ℕ} : m ∈ BadF5 W v ↔
    m < W ∧ badCond5 (2 * W) (((2 * m + 1) * v) % (2 * W)) := by
  simp [BadF5, Finset.mem_filter, Finset.mem_range]

theorem mem_Bset5 {W' v' σ : ℕ} : σ ∈ Bset5 W' v' ↔
    σ < 2 * W' ∧ Odd σ ∧ badCond5 (2 * W') ((σ * v') % (2 * W')) := by
  simp [Bset5, Finset.mem_filter, Finset.mem_range]

/-- **F1 的 N=5 类似物**：`|BadF5 W v| = g · |Bset5 W' v'|`。
约化机制与 N=4 逐字相同（坏剩余同除以 `g`、奇剩余类纤维计数）。 -/
theorem badF5_card_eq (W v : ℕ) (hW : 0 < W) :
    (BadF5 W v).card
      = Nat.gcd v W * (Bset5 (W / Nat.gcd v W) (v / Nat.gcd v W)).card := by
  classical
  set g := Nat.gcd v W with hg
  set W' := W / g with hW'
  set v' := v / g with hv'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hWeq : W = g * W' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)).symm
  have hmod : ∀ m : ℕ, ((2 * m + 1) * v) % (2 * W)
      = g * (((2 * (m % W') + 1) * v') % (2 * W')) := by
    intro m
    have hoddmod : (2 * m + 1) % (2 * W') = 2 * (m % W') + 1 := by
      have e1 : 2 * m + 1 = (2 * (m % W') + 1) + (2 * W') * (m / W') := by
        have h := Nat.div_add_mod m W'
        have e2 : (2 * W') * (m / W') = 2 * (W' * (m / W')) := by ring
        omega
      rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have := Nat.mod_lt m hW'pos
      omega
    have hmodeq : (2 * m + 1) ≡ (2 * (m % W') + 1) [MOD 2 * W'] := by
      have hlt : 2 * (m % W') + 1 < 2 * W' := by
        have := Nat.mod_lt m hW'pos
        omega
      show (2 * m + 1) % (2 * W') = (2 * (m % W') + 1) % (2 * W')
      rw [hoddmod, Nat.mod_eq_of_lt hlt]
    have step1 : ((2 * m + 1) * v') % (2 * W') = ((2 * (m % W') + 1) * v') % (2 * W') :=
      hmodeq.mul_right v'
    have h2W : 2 * W = g * (2 * W') := by rw [hWeq]; ring
    calc ((2 * m + 1) * v) % (2 * W)
        = (g * ((2 * m + 1) * v')) % (g * (2 * W')) := by rw [h2W]; congr 1; rw [hveq]; ring
      _ = g * (((2 * m + 1) * v') % (2 * W')) := Nat.mul_mod_mul_left _ _ _
      _ = g * (((2 * (m % W') + 1) * v') % (2 * W')) := by rw [step1]
  have hbad : ∀ m : ℕ, badCond5 (2 * W) (((2 * m + 1) * v) % (2 * W))
      ↔ badCond5 (2 * W') (((2 * (m % W') + 1) * v') % (2 * W')) := by
    intro m
    have h2W : 2 * W = g * (2 * W') := by rw [hWeq]; ring
    have hsub : 2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W'))
        = g * (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W')) := by
      rw [h2W, Nat.mul_sub_left_distrib]
    have hkey : 5 * min (g * (((2 * (m % W') + 1) * v') % (2 * W')))
          (2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W')))
        = g * (5 * min (((2 * (m % W') + 1) * v') % (2 * W'))
            (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W'))) := by
      rw [hsub, ← mul_min g _ _]; ring
    rw [hmod m]
    unfold badCond5
    rw [hkey, h2W]
    exact Nat.mul_lt_mul_left hgpos
  have hset : BadF5 W v
      = Finset.filter
          (fun m => badCond5 (2 * W') (((2 * (m % W') + 1) * v') % (2 * W'))) (Finset.range (g * W')) := by
    ext m
    simp only [mem_badF5, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hm, hb⟩
      exact ⟨by omega, (hbad m).mp hb⟩
    · rintro ⟨hm, hb⟩
      exact ⟨by omega, (hbad m).mpr hb⟩
  have hfib := card_filter_mod_fiber
    (P := fun σ => badCond5 (2 * W') ((σ * v') % (2 * W'))) hW'pos g
  have hbij : (Finset.filter
        (fun r => badCond5 (2 * W') (((2 * r + 1) * v') % (2 * W'))) (Finset.range W')).card
      = (Bset5 W' v').card := by
    refine Finset.card_bij' (i := fun r _ => 2 * r + 1) (j := fun σ _ => σ / 2)
      (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [mem_Bset5]
      refine ⟨?_, ?_, hr.2⟩
      · show 2 * r + 1 < 2 * W'
        omega
      · exact ⟨r, rfl⟩
    · intro σ hσ
      rw [mem_Bset5] at hσ
      obtain ⟨hσlt, hσodd, hσbad⟩ := hσ
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hσeq : 2 * (σ / 2) + 1 = σ := by
        obtain ⟨s, hs⟩ := hσodd
        omega
      rw [hσeq]
      exact hσbad
    · intro r _
      show (2 * r + 1) / 2 = r
      omega
    · intro σ hσ
      rw [mem_Bset5] at hσ
      obtain ⟨s, hs⟩ := hσ.2.1
      show 2 * (σ / 2) + 1 = σ
      omega
  calc (BadF5 W v).card
      = (Finset.filter
          (fun m => badCond5 (2 * W') (((2 * (m % W') + 1) * v') % (2 * W'))) (Finset.range (g * W'))).card := by
        rw [hset]
    _ = g * ((Finset.range W').filter
          (fun r => badCond5 (2 * W') (((2 * r + 1) * v') % (2 * W')))).card := hfib
    _ = g * (Bset5 W' v').card := by rw [hbij]

/-- N=5 缺陷整数 `e5Of(W, v) = 5·B(W', v') − 2W'`（探针记号 E5）。 -/
def e5Of (W v : ℕ) : ℤ :=
  5 * (Bset5 (W / v.gcd W) (v / v.gcd W)).card - 2 * ((W / v.gcd W : ℕ) : ℤ)

/-- `5|BadF5 W v| = 2W + g·e5Of W v`（F1 的 N=5 类似物 + `e5Of` 定义）。 -/
theorem five_mul_badF5_card {W v : ℕ} (hW : 0 < W) :
    (5 * (BadF5 W v).card : ℤ) = 2 * W + (v.gcd W : ℤ) * e5Of W v := by
  have h := badF5_card_eq W v hW
  have hWeq : ((W : ℕ) : ℤ) = (v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ) := by
    have h' := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
    exact_mod_cast h'.symm
  have hcast : ((BadF5 W v).card : ℤ)
      = (v.gcd W : ℤ) * ((Bset5 (W / v.gcd W) (v / v.gcd W)).card : ℤ) := by
    exact_mod_cast h
  unfold e5Of
  rw [hcast, hWeq]
  ring

/-- 计数：`{σ < 2W' : Odd σ ∧ 5σ < 2W'}` 的基数 `= ((2W'−1)/5 + 1)/2`。 -/
theorem card_odd_small5 (W' : ℕ) :
    (Finset.filter (fun σ => Odd σ ∧ 5 * σ < 2 * W') (Finset.range (2 * W'))).card
      = ((2 * W' - 1) / 5 + 1) / 2 := by
  have hset : Finset.filter (fun σ => Odd σ ∧ 5 * σ < 2 * W') (Finset.range (2 * W'))
      = (Finset.range (((2 * W' - 1) / 5 + 1) / 2)).image (fun s => 2 * s + 1) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, hodd, hlt⟩
      obtain ⟨s, hs⟩ := hodd
      exact ⟨σ / 2, by omega, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by omega, ⟨s, rfl⟩, by omega⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro a _ b _ h
  have h' : 2 * a + 1 = 2 * b + 1 := h
  omega

/-- **F2 的 N=5 类似物**：`v'` 奇时 `B5(W', v') = 2·(((2W'−1)/5 + 1)/2)`。 -/
theorem bset5_card_odd {W' v' : ℕ} (hW' : 0 < W') (hv' : Odd v') (hcop : Nat.Coprime v' W') :
    (Bset5 W' v').card = 2 * (((2 * W' - 1) / 5 + 1) / 2) := by
  have hv2 : v' % 2 = 1 := Nat.odd_iff.mp hv'
  have hcop2 : Nat.Coprime v' (2 * W') := by
    have h2 : Nat.Coprime v' 2 := by
      show Nat.gcd v' 2 = 1
      rw [Nat.gcd_comm v' 2, Nat.gcd_rec, hv2, Nat.gcd_one_left]
    exact h2.mul_right hcop
  obtain ⟨u, hu_lt, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop2 (by omega : 1 < 2 * W')
  have hba : v' * u ≡ 1 [MOD 2 * W'] := by
    show v' * u % (2 * W') = 1 % (2 * W')
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * W')]
    exact hu
  have hba2 : u * v' ≡ 1 [MOD 2 * W'] := by
    show u * v' % (2 * W') = 1 % (2 * W')
    rw [mul_comm u v']
    exact hba
  have huodd : Odd u := by
    rw [Nat.odd_iff]
    have hba' : v' * u % (2 * W') = 1 := hu
    have e1 : (v' * u) % (2 * W') % 2 = (v' * u) % 2 := Nat.mod_mod_of_dvd _ ⟨W', rfl⟩
    rw [hba'] at e1
    have h3 : (v' * u) % 2 = u % 2 := by
      rw [Nat.mul_mod, hv2, Nat.one_mul, Nat.mod_eq_of_lt (Nat.mod_lt u (by norm_num : 0 < 2))]
    omega
  have hperm : ∀ x : ℕ, x < 2 * W' → ((x * v') % (2 * W') * u) % (2 * W') = x :=
    fun x hx => mod_inv_mul hba hx
  have hperm' : ∀ x : ℕ, x < 2 * W' → ((x * u) % (2 * W') * v') % (2 * W') = x :=
    fun x hx => mod_inv_mul hba2 hx
  have hbij : (Bset5 W' v').card
      = (Finset.filter (fun τ => Odd τ ∧ badCond5 (2 * W') τ) (Finset.range (2 * W'))).card := by
    refine Finset.card_bij' (i := fun σ _ => (σ * v') % (2 * W'))
      (j := fun τ _ => (τ * u) % (2 * W'))
      (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
    · intro σ hσ
      rw [mem_Bset5] at hσ
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (by omega), odd_mod_mul hσ.2.1 hv', hσ.2.2⟩
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_range] at hτ
      rw [mem_Bset5]
      refine ⟨Nat.mod_lt _ (by omega), odd_mod_mul hτ.2.1 huodd, ?_⟩
      rw [hperm' τ hτ.1]
      exact hτ.2.2
    · intro σ hσ
      rw [mem_Bset5] at hσ
      show ((σ * v') % (2 * W') * u) % (2 * W') = σ
      exact hperm σ hσ.1
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_range] at hτ
      show ((τ * u) % (2 * W') * v') % (2 * W') = τ
      exact hperm' τ hτ.1
  have hmid : ∀ τ : ℕ, τ < 2 * W' → badCond5 (2 * W') τ → ¬ (5 * τ < 2 * W') →
      8 * W' < 5 * τ := by
    intro τ hτlt hτbad hτn
    by_contra hcon
    push_neg at hcon
    have hbc : 5 * min τ (2 * W' - τ) < 2 * W' := hτbad
    omega
  have hsplit : (Finset.filter (fun τ => Odd τ ∧ badCond5 (2 * W') τ) (Finset.range (2 * W'))).card
      = 2 * (Finset.filter (fun τ => Odd τ ∧ 5 * τ < 2 * W') (Finset.range (2 * W'))).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.filter (fun τ => Odd τ ∧ badCond5 (2 * W') τ) (Finset.range (2 * W')))
      (fun τ => 5 * τ < 2 * W')
    have h2 : Finset.filter (fun τ => 5 * τ < 2 * W')
          (Finset.filter (fun τ => Odd τ ∧ badCond5 (2 * W') τ) (Finset.range (2 * W')))
        = Finset.filter (fun τ => Odd τ ∧ 5 * τ < 2 * W') (Finset.range (2 * W')) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro τ _
      constructor
      · rintro ⟨⟨hodd, -⟩, hlt⟩
        exact ⟨hodd, hlt⟩
      · rintro ⟨hodd, hlt⟩
        refine ⟨⟨hodd, ?_⟩, hlt⟩
        show 5 * min τ (2 * W' - τ) < 2 * W'
        have hmin : min τ (2 * W' - τ) ≤ τ := min_le_left _ _
        omega
    have h3 : (Finset.filter (fun τ => ¬ 5 * τ < 2 * W')
          (Finset.filter (fun τ => Odd τ ∧ badCond5 (2 * W') τ) (Finset.range (2 * W')))).card
        = (Finset.filter (fun τ => 5 * τ < 2 * W')
          (Finset.filter (fun τ => Odd τ ∧ badCond5 (2 * W') τ) (Finset.range (2 * W')))).card := by
      refine Finset.card_bij' (i := fun τ _ => 2 * W' - τ) (j := fun τ _ => 2 * W' - τ)
        (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        obtain ⟨hτT, hτn⟩ := hτ
        rw [Finset.mem_filter, Finset.mem_range] at hτT
        obtain ⟨hτlt, hτodd, hτbad⟩ := hτT
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_, ?_⟩
          · obtain ⟨s, hs⟩ := hτodd
            exact ⟨W' - s - 1, by omega⟩
          · show 5 * min (2 * W' - τ) (2 * W' - (2 * W' - τ)) < 2 * W'
            rw [Nat.sub_sub_self (by omega : τ ≤ 2 * W'), min_comm]
            exact hτbad
        · have h8 := hmid τ hτlt hτbad hτn
          omega
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        obtain ⟨hτT, hτp⟩ := hτ
        rw [Finset.mem_filter, Finset.mem_range] at hτT
        obtain ⟨hτlt, hτodd, hτbad⟩ := hτT
        obtain ⟨sτ, hsτ⟩ := hτodd
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_, ?_⟩
          · exact ⟨W' - sτ - 1, by omega⟩
          · show 5 * min (2 * W' - τ) (2 * W' - (2 * W' - τ)) < 2 * W'
            rw [Nat.sub_sub_self (by omega : τ ≤ 2 * W'), min_comm]
            exact hτbad
        · omega
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        show 2 * W' - (2 * W' - τ) = τ
        exact Nat.sub_sub_self (by
          have h1 := hτ.1
          rw [Finset.mem_filter, Finset.mem_range] at h1
          omega)
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        show 2 * W' - (2 * W' - τ) = τ
        exact Nat.sub_sub_self (by
          have h1 := hτ.1
          rw [Finset.mem_filter, Finset.mem_range] at h1
          omega)
    have h1' : (Finset.filter (fun τ => Odd τ ∧ 5 * τ < 2 * W') (Finset.range (2 * W'))).card
        + (Finset.filter (fun τ => ¬ 5 * τ < 2 * W')
            (Finset.filter (fun τ => Odd τ ∧ badCond5 (2 * W') τ) (Finset.range (2 * W')))).card
        = (Finset.filter (fun τ => Odd τ ∧ badCond5 (2 * W') τ) (Finset.range (2 * W'))).card := by
      rw [← h2]
      exact Finset.card_filter_add_card_filter_not _
    rw [h3] at h1'
    omega
  rw [hbij, hsplit, card_odd_small5]

/-- 计数：`{τ < W' : 5τ < W'}` 的基数 `= (W'+4)/5`。 -/
theorem card_fifth (W' : ℕ) :
    (Finset.filter (fun τ => 5 * τ < W') (Finset.range W')).card = (W' + 4) / 5 := by
  have hset : Finset.filter (fun τ => 5 * τ < W') (Finset.range W')
      = Finset.range ((W' + 4) / 5) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; omega
  rw [hset, Finset.card_range]

/-- **F3 的 N=5 类似物**：`v'` 偶（此时 `W'` 奇）时 `B5(W', v') = 2·((W'+4)/5) − 1`。 -/
theorem bset5_card_even {W' v' : ℕ} (hW' : 0 < W') (hv' : Even v') (hcop : Nat.Coprime v' W') :
    (Bset5 W' v').card = 2 * ((W' + 4) / 5) - 1 := by
  have hcop1 : Nat.gcd v' W' = 1 := hcop
  have hW'odd : Odd W' := by
    rcases Nat.even_or_odd W' with hev | hodd
    · exfalso
      obtain ⟨a, ha⟩ := hev
      obtain ⟨b, hb⟩ := hv'
      have hdvd : 2 ∣ Nat.gcd v' W' := Nat.dvd_gcd ⟨b, by omega⟩ ⟨a, by omega⟩
      rw [hcop1] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      omega
    · exact hodd
  obtain ⟨u2, hu2⟩ : ∃ u2, v' = 2 * u2 := by
    obtain ⟨b, hb⟩ := hv'
    exact ⟨b, by omega⟩
  have hcop2 : Nat.Coprime u2 W' := by
    have hdvd : Nat.gcd u2 W' ∣ Nat.gcd v' W' :=
      Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left u2 W') ⟨2, by rw [hu2]; ring⟩)
        (Nat.gcd_dvd_right u2 W')
    rw [hcop1] at hdvd
    exact Nat.dvd_one.mp hdvd
  by_cases h1 : W' = 1
  · subst h1
    have hv2 : v' % 2 = 0 := by
      obtain ⟨b, hb⟩ := hv'
      omega
    have hset : Bset5 1 v' = {1} := by
      ext σ
      simp only [mem_Bset5, Finset.mem_singleton]
      constructor
      · rintro ⟨hσlt, hodd, -⟩
        obtain ⟨s, hs⟩ := hodd
        omega
      · intro hσ
        rw [hσ]
        refine ⟨by norm_num, ⟨0, rfl⟩, ?_⟩
        show 5 * min ((1 * v') % 2) (2 - (1 * v') % 2) < 2
        rw [Nat.one_mul, hv2]
        norm_num
    rw [hset, Finset.card_singleton]
  · have hW'3 : 3 ≤ W' := by
      obtain ⟨s, hs⟩ := hW'odd
      omega
    obtain ⟨u, hu_lt, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop2 (by omega : 1 < W')
    have hba : u2 * u ≡ 1 [MOD W'] := by
      show u2 * u % W' = 1 % W'
      rw [Nat.mod_eq_of_lt (by omega : 1 < W')]
      exact hu
    have hba2 : u * u2 ≡ 1 [MOD W'] := by
      show u * u2 % W' = 1 % W'
      rw [mul_comm u u2]
      exact hba
    have hkey : ∀ σ : ℕ, (σ * v') % (2 * W') = 2 * (((σ % W') * u2) % W') := by
      intro σ
      have e1 : σ * v' = 2 * (σ * u2) := by rw [hu2]; ring
      have hmod2 : (σ * u2) % W' = (σ % W' * u2) % W' := by
        rw [Nat.mul_mod]
        conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
      rw [e1, Nat.mul_mod_mul_left, hmod2]
    have hbad : ∀ σ : ℕ, badCond5 (2 * W') ((σ * v') % (2 * W'))
        ↔ badCond5 W' (((σ % W') * u2) % W') := by
      intro σ
      rw [hkey σ]
      show (5 * min (2 * (((σ % W') * u2) % W')) (2 * W' - 2 * (((σ % W') * u2) % W')) < 2 * W') ↔
        (5 * min (((σ % W') * u2) % W') (W' - ((σ % W') * u2) % W') < W')
      have e2 : 2 * W' - 2 * (((σ % W') * u2) % W') = 2 * (W' - ((σ % W') * u2) % W') := by
        rw [← Nat.mul_sub_left_distrib]
      rw [e2, ← mul_min]
      constructor <;> intro h <;> omega
    have hbij : (Bset5 W' v').card
        = (Finset.filter (fun τ => badCond5 W' τ) (Finset.range W')).card := by
      refine Finset.card_bij' (i := fun σ _ => ((σ % W') * u2) % W')
        (j := fun τ _ => if Odd ((τ * u) % W') then (τ * u) % W' else (τ * u) % W' + W')
        (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
      · intro σ hσ
        rw [mem_Bset5] at hσ
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ hW', (hbad σ).mp hσ.2.2⟩
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_range] at hτ
        obtain ⟨hτlt, hτbad⟩ := hτ
        set ρ := (τ * u) % W' with hρdef
        have hρlt : ρ < W' := Nat.mod_lt _ hW'
        have hρeq : (ρ * u2) % W' = τ := mod_inv_mul hba2 hτlt
        rw [mem_Bset5]
        by_cases hρodd : Odd ρ
        · rw [if_pos hρodd]
          refine ⟨by omega, hρodd, ?_⟩
          apply (hbad ρ).mpr
          rw [Nat.mod_eq_of_lt hρlt, hρeq]
          exact hτbad
        · have hρev : Even ρ := by
            rcases Nat.even_or_odd ρ with hev | hodd
            · exact hev
            · exact absurd hodd hρodd
          rw [if_neg hρodd]
          refine ⟨by omega, ?_, ?_⟩
          · obtain ⟨a, ha⟩ := hρev
            obtain ⟨b, hb⟩ := hW'odd
            exact ⟨a + b, by omega⟩
          · apply (hbad (ρ + W')).mpr
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hρlt, hρeq]
            exact hτbad
      · intro σ hσ
        rw [mem_Bset5] at hσ
        obtain ⟨hσlt, hσodd, hσbad⟩ := hσ
        have hρ : (((σ % W') * u2) % W' * u) % W' = σ % W' :=
          mod_inv_mul hba (Nat.mod_lt σ hW')
        show (if Odd ((((σ % W') * u2) % W' * u) % W') then (((σ % W') * u2) % W' * u) % W'
          else (((σ % W') * u2) % W' * u) % W' + W') = σ
        rw [hρ]
        by_cases hσW : σ < W'
        · have hodd : Odd (σ % W') := by rwa [Nat.mod_eq_of_lt hσW]
          rw [if_pos hodd, Nat.mod_eq_of_lt hσW]
        · have hmod : σ % W' = σ - W' := by
            have e1 : σ = W' + (σ - W') := by omega
            conv_lhs => rw [e1]
            rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : σ - W' < W')]
          have hne : ¬ Odd (σ % W') := by
            rintro ⟨c, hc⟩
            obtain ⟨a, ha⟩ := hσodd
            obtain ⟨b, hb⟩ := hW'odd
            omega
          rw [if_neg hne, hmod]
          omega
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_range] at hτ
        obtain ⟨hτlt, hτbad⟩ := hτ
        set ρ := (τ * u) % W' with hρdef
        have hρlt : ρ < W' := Nat.mod_lt _ hW'
        have hρeq : (ρ * u2) % W' = τ := mod_inv_mul hba2 hτlt
        show ((if Odd ρ then ρ else ρ + W') % W' * u2) % W' = τ
        by_cases hρodd : Odd ρ
        · rw [if_pos hρodd, Nat.mod_eq_of_lt hρlt]
          exact hρeq
        · rw [if_neg hρodd, Nat.add_mod_right, Nat.mod_eq_of_lt hρlt]
          exact hρeq
    rw [hbij]
    -- 计数：坏 τ 集 = 小侧（5τ < W'）+ 反射像，τ = 0 只计一次
    have hS1 : (Finset.filter (fun τ => 5 * τ < W')
        (Finset.filter (fun τ => badCond5 W' τ) (Finset.range W'))).card
        = (W' + 4) / 5 := by
      have hset : Finset.filter (fun τ => 5 * τ < W')
            (Finset.filter (fun τ => badCond5 W' τ) (Finset.range W'))
          = Finset.filter (fun τ => 5 * τ < W') (Finset.range W') := by
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro τ _
        constructor
        · rintro ⟨hbad, hsmall⟩
          exact hsmall
        · intro hsmall
          refine ⟨?_, hsmall⟩
          show 5 * min τ (W' - τ) < W'
          have hmin : min τ (W' - τ) ≤ τ := min_le_left _ _
          omega
      rw [hset, card_fifth]
    have hS2 : (Finset.filter (fun τ => ¬ 5 * τ < W')
        (Finset.filter (fun τ => badCond5 W' τ) (Finset.range W'))).card
        = (W' + 4) / 5 - 1 := by
      have hT : (Finset.filter (fun τ => 5 * τ < W' ∧ τ ≠ 0) (Finset.range W')).card
          = (W' + 4) / 5 - 1 := by
        have h0 : (0 : ℕ) ∈ Finset.filter (fun τ => 5 * τ < W') (Finset.range W') := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨hW', by omega⟩
        have hset : Finset.filter (fun τ => 5 * τ < W' ∧ τ ≠ 0) (Finset.range W')
            = (Finset.filter (fun τ => 5 * τ < W') (Finset.range W')).erase 0 := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h3, h1, h2⟩
          · rintro ⟨h3, h1, h2⟩
            exact ⟨h1, h2, h3⟩
        rw [hset, Finset.card_erase_of_mem h0, card_fifth]
      rw [← hT]
      refine Finset.card_bij' (i := fun τ _ => W' - τ) (j := fun τ _ => W' - τ)
        (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        obtain ⟨hτT, hτn⟩ := hτ
        rw [Finset.mem_filter, Finset.mem_range] at hτT
        obtain ⟨hτlt, hτbad⟩ := hτT
        have hτpos : 0 < τ := by omega
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_, by omega⟩
        have hbc : 5 * min τ (W' - τ) < W' := hτbad
        omega
      · intro τ hτ
        rw [Finset.mem_filter, Finset.mem_range] at hτ
        obtain ⟨hτlt, hτsmall, hτne⟩ := hτ
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          show 5 * min (W' - τ) (W' - (W' - τ)) < W'
          rw [Nat.sub_sub_self (by omega : τ ≤ W'), min_comm]
          have hmin : min τ (W' - τ) ≤ τ := min_le_left _ _
          omega
        · omega
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        show W' - (W' - τ) = τ
        exact Nat.sub_sub_self (by
          have h1 := hτ.1
          rw [Finset.mem_filter, Finset.mem_range] at h1
          omega)
      · intro τ hτ
        rw [Finset.mem_filter, Finset.mem_range] at hτ
        show W' - (W' - τ) = τ
        exact Nat.sub_sub_self (by omega)
    have hsum : (Finset.filter (fun τ => badCond5 W' τ) (Finset.range W')).card
        = (W' + 4) / 5 + ((W' + 4) / 5 - 1) := by
      rw [← hS2, ← hS1, Finset.card_filter_add_card_filter_not]
    rw [hsum]
    omega

/-- **平移不变性（N=4）**：坏集 `BadF W v` 在指标平移 `m ↦ m + W'`
（`W' = W / gcd(v, W)`）下保持成员资格——因 `(2(m+W')+1)·v ≡ (2m+1)·v (mod 2W)`。
进展-04 §1 轨道 A 论证（与 k=4 骨架）的共同基础设施。 -/
theorem badF_periodic {W v : ℕ} (hW : 0 < W) {m : ℕ}
    (hm : m + W / Nat.gcd v W < W) :
    m + W / Nat.gcd v W ∈ BadF W v ↔ m ∈ BadF W v := by
  classical
  set g := Nat.gcd v W with hg
  set W' := W / g with hW'def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hWeq : W = g * W' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  set v' := v / g with hv'def
  have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)).symm
  have hmod : ((2 * (m + W') + 1) * v) % (2 * W) = ((2 * m + 1) * v) % (2 * W) := by
    have e2 : W' * v = W * v' := by
      calc W' * v = W' * (g * v') := by rw [hveq]
        _ = (g * W') * v' := by ring
        _ = W * v' := by rw [hWeq]
    have e1 : (2 * (m + W') + 1) * v = (2 * m + 1) * v + (2 * W) * v' := by
      calc (2 * (m + W') + 1) * v = (2 * m + 1) * v + 2 * (W' * v) := by ring
        _ = (2 * m + 1) * v + (2 * W) * v' := by rw [e2]; ring
    rw [e1, Nat.add_mul_mod_self_left]
  rw [mem_badF, mem_badF]
  constructor
  · rintro ⟨-, hb⟩
    exact ⟨by omega, by rwa [hmod] at hb⟩
  · rintro ⟨-, hb⟩
    exact ⟨hm, by rwa [hmod]⟩

/-- **平移不变性（N=5）**：`badF_periodic` 的 k=4 版本。 -/
theorem badF5_periodic {W v : ℕ} (hW : 0 < W) {m : ℕ}
    (hm : m + W / Nat.gcd v W < W) :
    m + W / Nat.gcd v W ∈ BadF5 W v ↔ m ∈ BadF5 W v := by
  classical
  set g := Nat.gcd v W with hg
  set W' := W / g with hW'def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hWeq : W = g * W' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  set v' := v / g with hv'def
  have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)).symm
  have hmod : ((2 * (m + W') + 1) * v) % (2 * W) = ((2 * m + 1) * v) % (2 * W) := by
    have e2 : W' * v = W * v' := by
      calc W' * v = W' * (g * v') := by rw [hveq]
        _ = (g * W') * v' := by ring
        _ = W * v' := by rw [hWeq]
    have e1 : (2 * (m + W') + 1) * v = (2 * m + 1) * v + (2 * W) * v' := by
      calc (2 * (m + W') + 1) * v = (2 * m + 1) * v + 2 * (W' * v) := by ring
        _ = (2 * m + 1) * v + (2 * W) * v' := by rw [e2]; ring
    rw [e1, Nat.add_mul_mod_self_left]
  rw [mem_badF5, mem_badF5]
  constructor
  · rintro ⟨-, hb⟩
    exact ⟨by omega, by rwa [hmod] at hb⟩
  · rintro ⟨-, hb⟩
    exact ⟨hm, by rwa [hmod]⟩
