/-
# Lonely Runner — k=3 精确计数层（里程碑 3b：进展-03 §1.2–§1.4 的形式化）

对应进展-03.md §3 清单：
- F1 `badF_card_eq`：`|BadF W v| = gcd(v, W) · |Bset W' v'|`（约化机制）；
- F2 `bset_card_odd`：`v'` 奇时 `|Bset W' v'| = 2·⌊(W'+1)/4⌋`；
- F3 `bset_card_even`：`v'` 偶（`W'` 奇）时 `|Bset W' v'| = 2·⌊(W'+3)/4⌋ − 1`；
- F4 `antipodal_fail_iff`：对径族失败 ⟺ `2Ω = D₂`（整数形式）；
- F5 `bad_overlap_even`：重叠 `Ω` 恒为偶数（反射对合）。

记号沿用进展-03 §1：锚 `W`（`4 ∣ W`），杀手 `v`，`g = gcd(v, W)`，
`W = g·W'`，`v = g·v'`。坏条件取 A3 桥（`Infra.dist_candidate_ge_iff`，`N = 4`）
的否定式：`4 * min r (2W − r) < 2W`，其中 `r = ((2m+1)·v) % (2W)`。
-/

import LonelyRunner.Infra

namespace LonelyRunner

open Finset

/-- 模 `M` 剩余 `r` 的坏条件（阈值 `1/4` 的整数形式）：
`4 * min r (M − r) < M`。在 `M = 2W` 时即 A3 桥在 `N = 4` 的坏条件。 -/
def badCond (M r : ℕ) : Prop := 4 * min r (M - r) < M

instance (M r : ℕ) : Decidable (badCond M r) := Nat.decLt _ _

/-- 对径族 `F = {t_m = (2m+1)/(2W)}` 中速度 `v` 的坏指标集。 -/
def BadF (W v : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun m => badCond (2 * W) (((2 * m + 1) * v) % (2 * W)))

/-- 四分之一族 `F+ = {t_j = (4j+1)/(4W)}` 中速度 `v` 的坏指标集
（坏 ⟺ `min r (4W − r) < W`，`r = ((4j+1)·v) % (4W)`）。 -/
def BadQ (W v : ℕ) : Finset ℕ :=
  (Finset.range W).filter
    (fun j => min (((4 * j + 1) * v) % (4 * W)) (4 * W - ((4 * j + 1) * v) % (4 * W)) < W)

/-- 约化后的坏计数集合：奇剩余 `σ ∈ [0, 2W')` 中使 `σ·v'` 坏的那些。
`Bset W' v'` 的基数即进展-03 引理 2 的 `B(W', v')`。 -/
def Bset (W' v' : ℕ) : Finset ℕ :=
  (Finset.range (2 * W')).filter (fun σ => Odd σ ∧ badCond (2 * W') ((σ * v') % (2 * W')))

/-- 坏区 `Z`（奇剩余中坏的）与好区 `GZ`（奇剩余中不坏的），模 `2W`。 -/
def Zset (W : ℕ) : Finset ℕ :=
  (Finset.range (2 * W)).filter (fun r => Odd r ∧ badCond (2 * W) r)

def GZset (W : ℕ) : Finset ℕ :=
  (Finset.range (2 * W)).filter (fun r => Odd r ∧ ¬ badCond (2 * W) r)

theorem mem_badF {W v m : ℕ} : m ∈ BadF W v ↔
    m < W ∧ badCond (2 * W) (((2 * m + 1) * v) % (2 * W)) := by
  simp [BadF, Finset.mem_filter, Finset.mem_range]

theorem mem_badQ {W v j : ℕ} : j ∈ BadQ W v ↔
    j < W ∧ min (((4 * j + 1) * v) % (4 * W)) (4 * W - ((4 * j + 1) * v) % (4 * W)) < W := by
  simp [BadQ, Finset.mem_filter, Finset.mem_range]

theorem mem_Bset {W' v' σ : ℕ} : σ ∈ Bset W' v' ↔
    σ < 2 * W' ∧ Odd σ ∧ badCond (2 * W') ((σ * v') % (2 * W')) := by
  simp [Bset, Finset.mem_filter, Finset.mem_range]

theorem mem_Zset {W r : ℕ} : r ∈ Zset W ↔ r < 2 * W ∧ Odd r ∧ badCond (2 * W) r := by
  simp [Zset, Finset.mem_filter, Finset.mem_range]

theorem mem_GZset {W r : ℕ} : r ∈ GZset W ↔ r < 2 * W ∧ Odd r ∧ ¬ badCond (2 * W) r := by
  simp [GZset, Finset.mem_filter, Finset.mem_range]

theorem badF_subset_range (W v : ℕ) : BadF W v ⊆ Finset.range W :=
  Finset.filter_subset _ _

theorem badQ_subset_range (W v : ℕ) : BadQ W v ⊆ Finset.range W :=
  Finset.filter_subset _ _

/-- `a * min b c = min (a*b) (a*c)`（自然数版，小工具）。 -/
theorem mul_min (a b c : ℕ) : a * min b c = min (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left a h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left a h)]

/-- 纤维计数：谓词只依赖 `m % n`（经 `2·(m%n)+1`）时，
`[0, g·n)` 上的过滤基数是 `[0, n)` 上的 `g` 倍。 -/
theorem card_filter_mod_fiber {P : ℕ → Prop} [DecidablePred P] {n : ℕ} (hn : 0 < n) (g : ℕ) :
    ((Finset.range (g * n)).filter (fun m => P (2 * (m % n) + 1))).card
      = g * (Finset.filter (fun r => P (2 * r + 1)) (Finset.range n)).card := by
  classical
  have hmaps : (Finset.filter (fun m => P (2 * (m % n) + 1)) (Finset.range (g * n)) : Set ℕ).MapsTo
      (fun m => m % n) (Finset.filter (fun r => P (2 * r + 1)) (Finset.range n)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt x hn, hx.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ r ∈ Finset.filter (fun r => P (2 * r + 1)) (Finset.range n),
      Finset.card (Finset.filter (fun m => m % n = r)
        (Finset.filter (fun m => P (2 * (m % n) + 1)) (Finset.range (g * n)))) = g := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrn, hrP⟩ := hr
    have hset : Finset.filter (fun m => m % n = r)
          (Finset.filter (fun m => P (2 * (m % n) + 1)) (Finset.range (g * n)))
        = (Finset.range g).image (fun j => r + j * n) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm, -⟩, hmr⟩
        refine ⟨m / n, Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hm), ?_⟩
        have h := Nat.div_add_mod m n
        rw [hmr] at h
        calc r + (m / n) * n = n * (m / n) + r := by ring
          _ = m := h
      · rintro ⟨j, hj, rfl⟩
        have hmod : (r + j * n) % n = r := by
          have e : r + j * n = r + n * j := by ring
          rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrn]
        refine ⟨⟨?_, ?_⟩, hmod⟩
        · calc r + j * n < n + j * n := Nat.add_lt_add_right hrn _
            _ = (j + 1) * n := by ring
            _ ≤ g * n := Nat.mul_le_mul (by omega : j + 1 ≤ g) (le_refl n)
        · rwa [hmod]
    rw [hset, Finset.card_image_of_injOn, Finset.card_range]
    intro a _ b _ hab
    simp only at hab
    have h2 : a * n = b * n := by omega
    exact Nat.mul_right_cancel hn h2
  calc (∑ r ∈ Finset.filter (fun r => P (2 * r + 1)) (Finset.range n),
        Finset.card (Finset.filter (fun m => m % n = r)
          (Finset.filter (fun m => P (2 * (m % n) + 1)) (Finset.range (g * n)))))
      = ∑ _r ∈ Finset.filter (fun r => P (2 * r + 1)) (Finset.range n), g :=
        Finset.sum_congr rfl hfib
    _ = g * (Finset.filter (fun r => P (2 * r + 1)) (Finset.range n)).card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- **F1**：`|BadF W v| = g · |Bset W' v'|`，其中 `g = gcd(v, W)`、`W' = W/g`、`v' = v/g`。
约化机制：`((2m+1)·v) % (2W) = g · (((2m+1)·v') % (2W'))`，坏条件同除以 `g`，
且 `(2m+1) % (2W') = 2·(m % W') + 1`，每个奇剩余类恰出现 `g` 次。 -/
theorem badF_card_eq (W v : ℕ) (hW : 0 < W) :
    (BadF W v).card
      = Nat.gcd v W * (Bset (W / Nat.gcd v W) (v / Nat.gcd v W)).card := by
  classical
  set g := Nat.gcd v W with hg
  set W' := W / g with hW'
  set v' := v / g with hv'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W' := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have hWeq : W = g * W' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hveq : v = g * v' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)).symm
  -- 关键同余：坏剩余的约化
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
  -- 坏条件同除以 g
  have hbad : ∀ m : ℕ, badCond (2 * W) (((2 * m + 1) * v) % (2 * W))
      ↔ badCond (2 * W') (((2 * (m % W') + 1) * v') % (2 * W')) := by
    intro m
    have h2W : 2 * W = g * (2 * W') := by rw [hWeq]; ring
    have hsub : 2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W'))
        = g * (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W')) := by
      rw [h2W, Nat.mul_sub_left_distrib]
    have hkey : 4 * min (g * (((2 * (m % W') + 1) * v') % (2 * W')))
          (2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W')))
        = g * (4 * min (((2 * (m % W') + 1) * v') % (2 * W'))
            (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W'))) := by
      rw [hsub, ← mul_min g _ _]; ring
    rw [hmod m]
    unfold badCond
    rw [hkey, h2W]
    exact Nat.mul_lt_mul_left hgpos
  -- 集合层面化约 + 纤维计数 + σ = 2r+1 双射
  have hset : BadF W v
      = Finset.filter
          (fun m => badCond (2 * W') (((2 * (m % W') + 1) * v') % (2 * W'))) (Finset.range (g * W')) := by
    ext m
    simp only [mem_badF, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hm, hb⟩
      exact ⟨by omega, (hbad m).mp hb⟩
    · rintro ⟨hm, hb⟩
      exact ⟨by omega, (hbad m).mpr hb⟩
  have hfib := card_filter_mod_fiber
    (P := fun σ => badCond (2 * W') ((σ * v') % (2 * W'))) hW'pos g
  have hbij : (Finset.filter
        (fun r => badCond (2 * W') (((2 * r + 1) * v') % (2 * W'))) (Finset.range W')).card
      = (Bset W' v').card := by
    refine Finset.card_bij' (i := fun r _ => 2 * r + 1) (j := fun σ _ => σ / 2)
      (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [mem_Bset]
      refine ⟨?_, ?_, hr.2⟩
      · show 2 * r + 1 < 2 * W'
        omega
      · exact ⟨r, rfl⟩
    · intro σ hσ
      rw [mem_Bset] at hσ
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
      rw [mem_Bset] at hσ
      obtain ⟨s, hs⟩ := hσ.2.1
      show 2 * (σ / 2) + 1 = σ
      omega
  calc (BadF W v).card
      = (Finset.filter
          (fun m => badCond (2 * W') (((2 * (m % W') + 1) * v') % (2 * W'))) (Finset.range (g * W'))).card := by
        rw [hset]
    _ = g * ((Finset.range W').filter
          (fun r => badCond (2 * W') (((2 * r + 1) * v') % (2 * W')))).card := hfib
    _ = g * (Bset W' v').card := by rw [hbij]

/-- 模逆置换：`b * a ≡ 1 (mod M)` 时 `x ↦ (x * b) % M` 与 `· * a` 互逆。 -/
theorem mod_inv_mul {M a b x : ℕ} (hba : b * a ≡ 1 [MOD M]) (hx : x < M) :
    ((x * b) % M * a) % M = x := by
  have h : ((x * b) % M * a) ≡ x [MOD M] := by
    calc ((x * b) % M * a) ≡ (x * b * a) [MOD M] := (Nat.mod_modEq (x * b) M).mul_right a
      _ = x * (b * a) := by ring
      _ ≡ x * 1 [MOD M] := Nat.ModEq.mul_left x hba
      _ = x := by ring
  have h' : ((x * b) % M * a) % M = x % M := h
  rwa [Nat.mod_eq_of_lt hx] at h'

/-- 奇偶性在模乘下保持。 -/
theorem odd_mod_mul {W' x y : ℕ} (hx : Odd x) (hy : Odd y) : Odd ((x * y) % (2 * W')) := by
  rw [Nat.odd_iff]
  have e1 : (x * y) % (2 * W') % 2 = (x * y) % 2 := Nat.mod_mod_of_dvd _ ⟨W', rfl⟩
  have e2 : (x * y) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.odd_iff.mp hx, Nat.odd_iff.mp hy]
  omega

/-- 计数：`{σ < 2W' : Odd σ ∧ 2σ < W'}` 的基数 `= (W'+1)/4`。 -/
theorem card_odd_small (W' : ℕ) :
    (Finset.filter (fun σ => Odd σ ∧ 2 * σ < W') (Finset.range (2 * W'))).card
      = (W' + 1) / 4 := by
  have hset : Finset.filter (fun σ => Odd σ ∧ 2 * σ < W') (Finset.range (2 * W'))
      = (Finset.range ((W' + 1) / 4)).image (fun s => 2 * s + 1) := by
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

/-- 计数：`{τ < W' : 4τ < W'}` 的基数 `= (W'+3)/4`。 -/
theorem card_small_quarter (W' : ℕ) :
    (Finset.filter (fun τ => 4 * τ < W') (Finset.range W')).card = (W' + 3) / 4 := by
  have hset : Finset.filter (fun τ => 4 * τ < W') (Finset.range W')
      = Finset.range ((W' + 3) / 4) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; omega
  rw [hset, Finset.card_range]

/-- **F2**：`v'` 奇时 `B(W', v')` 的闭式（进展-03 §1.3 表，`2δ` 由此读出）。 -/
theorem bset_card_odd {W' v' : ℕ} (hW' : 0 < W') (hv' : Odd v') (hcop : Nat.Coprime v' W') :
    (Bset W' v').card = if W' % 4 = 0 then W' / 2
      else if W' % 4 = 1 then (W' - 1) / 2
      else if W' % 4 = 2 then W' / 2 - 1 else (W' + 1) / 2 := by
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
  have hbij : (Bset W' v').card
      = (Finset.filter (fun τ => Odd τ ∧ badCond (2 * W') τ) (Finset.range (2 * W'))).card := by
    refine Finset.card_bij' (i := fun σ _ => (σ * v') % (2 * W'))
      (j := fun τ _ => (τ * u) % (2 * W'))
      (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
    · intro σ hσ
      rw [mem_Bset] at hσ
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (by omega), odd_mod_mul hσ.2.1 hv', hσ.2.2⟩
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_range] at hτ
      rw [mem_Bset]
      refine ⟨Nat.mod_lt _ (by omega), odd_mod_mul hτ.2.1 huodd, ?_⟩
      rw [hperm' τ hτ.1]
      exact hτ.2.2
    · intro σ hσ
      rw [mem_Bset] at hσ
      show ((σ * v') % (2 * W') * u) % (2 * W') = σ
      exact hperm σ hσ.1
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_range] at hτ
      show ((τ * u) % (2 * W') * v') % (2 * W') = τ
      exact hperm' τ hτ.1
  have hmid : ∀ τ : ℕ, τ < 2 * W' → badCond (2 * W') τ → ¬ (2 * τ < W') → 3 * W' < 2 * τ := by
    intro τ hτlt hτbad hτn
    by_contra hcon
    push_neg at hcon
    have hbc : 4 * min τ (2 * W' - τ) < 2 * W' := hτbad
    omega
  have hsplit : (Finset.filter (fun τ => Odd τ ∧ badCond (2 * W') τ) (Finset.range (2 * W'))).card
      = 2 * (Finset.filter (fun τ => Odd τ ∧ 2 * τ < W') (Finset.range (2 * W'))).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.filter (fun τ => Odd τ ∧ badCond (2 * W') τ) (Finset.range (2 * W')))
      (fun τ => 2 * τ < W')
    have h2 : Finset.filter (fun τ => 2 * τ < W')
          (Finset.filter (fun τ => Odd τ ∧ badCond (2 * W') τ) (Finset.range (2 * W')))
        = Finset.filter (fun τ => Odd τ ∧ 2 * τ < W') (Finset.range (2 * W')) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro τ _
      constructor
      · rintro ⟨⟨hodd, -⟩, hlt⟩
        exact ⟨hodd, hlt⟩
      · rintro ⟨hodd, hlt⟩
        refine ⟨⟨hodd, ?_⟩, hlt⟩
        show 4 * min τ (2 * W' - τ) < 2 * W'
        have hmin : min τ (2 * W' - τ) ≤ τ := min_le_left _ _
        omega
    have h3 : (Finset.filter (fun τ => ¬ 2 * τ < W')
          (Finset.filter (fun τ => Odd τ ∧ badCond (2 * W') τ) (Finset.range (2 * W')))).card
        = (Finset.filter (fun τ => 2 * τ < W')
          (Finset.filter (fun τ => Odd τ ∧ badCond (2 * W') τ) (Finset.range (2 * W')))).card := by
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
          · show 4 * min (2 * W' - τ) (2 * W' - (2 * W' - τ)) < 2 * W'
            rw [Nat.sub_sub_self (by omega : τ ≤ 2 * W'), min_comm]
            exact hτbad
        · have h3W := hmid τ hτlt hτbad hτn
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
          · show 4 * min (2 * W' - τ) (2 * W' - (2 * W' - τ)) < 2 * W'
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
    have h1' : (Finset.filter (fun τ => Odd τ ∧ 2 * τ < W') (Finset.range (2 * W'))).card
        + (Finset.filter (fun τ => ¬ 2 * τ < W')
            (Finset.filter (fun τ => Odd τ ∧ badCond (2 * W') τ) (Finset.range (2 * W')))).card
        = (Finset.filter (fun τ => Odd τ ∧ badCond (2 * W') τ) (Finset.range (2 * W'))).card := by
      rw [← h2]
      exact Finset.card_filter_add_card_filter_not _
    rw [h3] at h1'
    omega
  rw [hbij, hsplit, card_odd_small]
  split_ifs with h1 h2 h3 <;> omega

/-- **F3**：`v'` 偶（此时 `W'` 必奇）时 `B(W', v')` 的闭式（进展-03 §1.3）。 -/
theorem bset_card_even {W' v' : ℕ} (hW' : 0 < W') (hv' : Even v') (hcop : Nat.Coprime v' W') :
    (Bset W' v').card = if W' % 4 = 1 then (W' + 1) / 2 else (W' - 1) / 2 := by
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
    have hset : Bset 1 v' = {1} := by
      ext σ
      simp only [mem_Bset, Finset.mem_singleton]
      constructor
      · rintro ⟨hσlt, hodd, -⟩
        obtain ⟨s, hs⟩ := hodd
        omega
      · intro hσ
        rw [hσ]
        refine ⟨by norm_num, ⟨0, rfl⟩, ?_⟩
        show 4 * min ((1 * v') % 2) (2 - (1 * v') % 2) < 2
        rw [Nat.one_mul, hv2]
        norm_num
    rw [hset, Finset.card_singleton]
    norm_num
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
    have hbad : ∀ σ : ℕ, badCond (2 * W') ((σ * v') % (2 * W'))
        ↔ badCond W' (((σ % W') * u2) % W') := by
      intro σ
      rw [hkey σ]
      show (4 * min (2 * (((σ % W') * u2) % W')) (2 * W' - 2 * (((σ % W') * u2) % W')) < 2 * W') ↔
        (4 * min (((σ % W') * u2) % W') (W' - ((σ % W') * u2) % W') < W')
      have e2 : 2 * W' - 2 * (((σ % W') * u2) % W') = 2 * (W' - ((σ % W') * u2) % W') := by
        rw [← Nat.mul_sub_left_distrib]
      rw [e2, ← mul_min]
      constructor <;> intro h <;> omega
    have hbij : (Bset W' v').card
        = (Finset.filter (fun τ => badCond W' τ) (Finset.range W')).card := by
      refine Finset.card_bij' (i := fun σ _ => ((σ % W') * u2) % W')
        (j := fun τ _ => if Odd ((τ * u) % W') then (τ * u) % W' else (τ * u) % W' + W')
        (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
      · intro σ hσ
        rw [mem_Bset] at hσ
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ hW', (hbad σ).mp hσ.2.2⟩
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_range] at hτ
        obtain ⟨hτlt, hτbad⟩ := hτ
        set ρ := (τ * u) % W' with hρdef
        have hρlt : ρ < W' := Nat.mod_lt _ hW'
        have hρeq : (ρ * u2) % W' = τ := mod_inv_mul hba2 hτlt
        rw [mem_Bset]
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
        rw [mem_Bset] at hσ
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
        show (((if Odd ρ then ρ else ρ + W') % W') * u2) % W' = τ
        by_cases hρodd : Odd ρ
        · rw [if_pos hρodd, Nat.mod_eq_of_lt hρlt]
          exact hρeq
        · rw [if_neg hρodd, Nat.add_mod_right, Nat.mod_eq_of_lt hρlt]
          exact hρeq
    have hA : Finset.filter (fun τ => 2 * τ < W')
          (Finset.filter (fun τ => badCond W' τ) (Finset.range W'))
        = Finset.filter (fun τ => 4 * τ < W') (Finset.range W') := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro τ hτ
      rw [Finset.mem_range] at hτ
      constructor
      · rintro ⟨hbad, hlt⟩
        have hbad' : 4 * min τ (W' - τ) < W' := hbad
        have hmin : min τ (W' - τ) = τ := min_eq_left (by omega)
        omega
      · intro h4
        refine ⟨?_, by omega⟩
        show 4 * min τ (W' - τ) < W'
        have hle : 4 * min τ (W' - τ) ≤ 4 * τ :=
          Nat.mul_le_mul_left 4 (min_le_left τ (W' - τ))
        omega
    have hB : (Finset.filter (fun τ => ¬ 2 * τ < W')
          (Finset.filter (fun τ => badCond W' τ) (Finset.range W'))).card
        = (Finset.filter (fun τ => 2 * τ < W')
          (Finset.filter (fun τ => badCond W' τ) (Finset.range W'))).card - 1 := by
      have h0 : (0 : ℕ) ∈ Finset.filter (fun τ => 2 * τ < W')
          (Finset.filter (fun τ => badCond W' τ) (Finset.range W')) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨hW', ?_⟩, by omega⟩
        show 4 * min (0 : ℕ) (W' - 0) < W'
        have hmin : min (0 : ℕ) (W' - 0) = 0 := min_eq_left (Nat.zero_le _)
        omega
      rw [← Finset.card_erase_of_mem h0]
      refine Finset.card_bij' (i := fun τ _ => W' - τ) (j := fun τ _ => W' - τ)
        (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        obtain ⟨hτT, hτn⟩ := hτ
        rw [Finset.mem_filter, Finset.mem_range] at hτT
        obtain ⟨hτlt, hτbad⟩ := hτT
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ⟨by omega, ?_⟩, ?_⟩
        · show 4 * min (W' - τ) (W' - (W' - τ)) < W'
          rw [Nat.sub_sub_self (by omega : τ ≤ W'), min_comm]
          exact hτbad
        · obtain ⟨b, hb⟩ := hW'odd
          omega
      · intro τ hτ
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hτ
        obtain ⟨hτne, ⟨hτlt, hτbad⟩, hτp⟩ := hτ
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        show 4 * min (W' - τ) (W' - (W' - τ)) < W'
        rw [Nat.sub_sub_self (by omega : τ ≤ W'), min_comm]
        exact hτbad
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        have h1 := hτ.1
        rw [Finset.mem_filter, Finset.mem_range] at h1
        show W' - (W' - τ) = τ
        exact Nat.sub_sub_self (by omega)
      · intro τ hτ
        rw [Finset.mem_erase, Finset.mem_filter] at hτ
        have h1 := hτ.2.1
        rw [Finset.mem_filter, Finset.mem_range] at h1
        show W' - (W' - τ) = τ
        exact Nat.sub_sub_self (by omega)
    have hT' : (Finset.filter (fun τ => badCond W' τ) (Finset.range W')).card
        = 2 * ((W' + 3) / 4) - 1 := by
      have hcard' : (Finset.filter (fun τ => 2 * τ < W')
            (Finset.filter (fun τ => badCond W' τ) (Finset.range W'))).card
          + (Finset.filter (fun τ => ¬ 2 * τ < W')
            (Finset.filter (fun τ => badCond W' τ) (Finset.range W'))).card
          = (Finset.filter (fun τ => badCond W' τ) (Finset.range W')).card :=
        Finset.card_filter_add_card_filter_not _
      have hAcard : (Finset.filter (fun τ => 2 * τ < W')
          (Finset.filter (fun τ => badCond W' τ) (Finset.range W'))).card = (W' + 3) / 4 := by
        rw [hA]
        exact card_small_quarter W'
      omega
    rw [hbij, hT']
    split_ifs with h1
    · omega
    · obtain ⟨b, hb⟩ := hW'odd
      omega

/-- 缺陷整数 `e(W, v) = 2·B(W', v') − W'`（进展-03 §1.3 的 `2δ`，此处 `e = 2δ`）。 -/
def eOf (W v : ℕ) : ℤ :=
  2 * (Bset (W / v.gcd W) (v / v.gcd W)).card - ((W / v.gcd W : ℕ) : ℤ)

/-- `2|BadF W v| = W + g·e(W, v)`（F1 + `eOf` 定义）。 -/
theorem two_mul_badF_card {W v : ℕ} (hW : 0 < W) :
    (2 * (BadF W v).card : ℤ) = W + (v.gcd W : ℤ) * eOf W v := by
  have h := badF_card_eq W v hW
  have hWeq : ((W : ℕ) : ℤ) = (v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ) := by
    have h' := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
    exact_mod_cast h'.symm
  have hcast : ((BadF W v).card : ℤ)
      = (v.gcd W : ℤ) * ((Bset (W / v.gcd W) (v / v.gcd W)).card : ℤ) := by
    exact_mod_cast h
  unfold eOf
  rw [hcast, hWeq]
  ring

/-- `eOf = 0` 的分类（紧角提取用）：必 `v'` 奇且 `W' ≡ 0 (mod 4)`。 -/
theorem eOf_zero_imp' {W' v' : ℕ} (hW' : 0 < W') (hcop : Nat.Coprime v' W')
    (h : 2 * (Bset W' v').card = W') : Odd v' ∧ W' % 4 = 0 := by
  rcases Nat.even_or_odd v' with heven | hodd
  · exfalso
    have hW'odd : Odd W' := by
      rcases Nat.even_or_odd W' with hev | hodd
      · obtain ⟨a, ha⟩ := hev
        obtain ⟨b, hb⟩ := heven
        have hdvd : 2 ∣ Nat.gcd v' W' := Nat.dvd_gcd ⟨b, by omega⟩ ⟨a, by omega⟩
        have hcop1 : Nat.gcd v' W' = 1 := hcop
        rw [hcop1] at hdvd
        obtain ⟨c, hc⟩ := hdvd
        omega
      · exact hodd
    rw [bset_card_even hW' heven hcop] at h
    obtain ⟨b, hb⟩ := hW'odd
    split_ifs at h with h1 <;> omega
  · refine ⟨hodd, ?_⟩
    rw [bset_card_odd hW' hodd hcop] at h
    split_ifs at h with h1 h2 h3 <;> omega

theorem eOf_zero_imp {W v : ℕ} (hW : 0 < W) (h : eOf W v = 0) :
    Odd (v / v.gcd W) ∧ (W / v.gcd W) % 4 = 0 := by
  have hgpos : 0 < v.gcd W := Nat.gcd_pos_of_pos_right v hW
  have hW'pos : 0 < W / v.gcd W := Nat.div_pos (Nat.gcd_le_right v hW) hgpos
  have h2B : 2 * (Bset (W / v.gcd W) (v / v.gcd W)).card = W / v.gcd W := by
    have h' : ((2 * (Bset (W / v.gcd W) (v / v.gcd W)).card : ℕ) : ℤ)
        = ((W / v.gcd W : ℕ) : ℤ) := by
      unfold eOf at h
      push_cast
      omega
    exact_mod_cast h'
  exact eOf_zero_imp' hW'pos (Nat.coprime_div_gcd_div_gcd hgpos) h2B

/-- **F4**：对径族失败 ⟺ `2Ω = D₂`（`D₂ = g₀e₀ + g₁e₁`，整数方程）。 -/
theorem antipodal_fail_iff {W v₀ v₁ : ℕ} (hW : 0 < W) :
    BadF W v₀ ∪ BadF W v₁ = Finset.range W ↔
      (2 * ((BadF W v₀ ∩ BadF W v₁).card : ℤ)
        = (v₀.gcd W : ℤ) * eOf W v₀ + (v₁.gcd W : ℤ) * eOf W v₁) := by
  have hA := two_mul_badF_card (v := v₀) hW
  have hB := two_mul_badF_card (v := v₁) hW
  have hUI : ((BadF W v₀ ∪ BadF W v₁).card : ℤ) + ((BadF W v₀ ∩ BadF W v₁).card : ℤ)
      = (BadF W v₀).card + (BadF W v₁).card := by
    have h := Finset.card_union_add_card_inter (BadF W v₀) (BadF W v₁)
    exact_mod_cast h
  have hsub : BadF W v₀ ∪ BadF W v₁ ⊆ Finset.range W :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  constructor
  · intro hfail
    have hcard : ((BadF W v₀ ∪ BadF W v₁).card : ℤ) = W := by
      rw [hfail, Finset.card_range]
    omega
  · intro hΩ
    have hcard : (BadF W v₀ ∪ BadF W v₁).card = W := by
      have h' : ((BadF W v₀ ∪ BadF W v₁).card : ℤ) = W := by omega
      exact_mod_cast h'
    have hrc : (Finset.range W).card = W := Finset.card_range W
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- 反射 `s ↦ M − s`（模 `M`）保持 `badCond`。 -/
theorem badCond_sub_mod {M s : ℕ} (hs : s ≤ M) (hM : 0 < M) :
    badCond M ((M - s) % M) ↔ badCond M s := by
  by_cases hs0 : s = 0
  · subst hs0
    simp only [Nat.sub_zero, Nat.mod_self]
  · have h1 : (M - s) % M = M - s := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    show (4 * min (M - s) (M - (M - s)) < M) ↔ (4 * min s (M - s) < M)
    rw [Nat.sub_sub_self hs, min_comm]

/-- 反射的模计算：`((2W − u)·v) % (2W) = (2W − (u·v) % (2W)) % (2W)`。 -/
theorem hmod_reflect {W u v : ℕ} (hu : u < 2 * W) :
    ((2 * W - u) * v) % (2 * W) = (2 * W - (u * v) % (2 * W)) % (2 * W) := by
  by_cases hv : v = 0
  · simp [hv]
  · have hvpos : 0 < v := Nat.pos_of_ne_zero hv
    have hdecomp : u * v = 2 * W * ((u * v) / (2 * W)) + (u * v) % (2 * W) :=
      (Nat.div_add_mod (u * v) (2 * W)).symm
    have huv : u * v < 2 * W * v := by
      have h1 : u * v ≤ (2 * W - 1) * v := Nat.mul_le_mul (by omega) (le_refl v)
      have h2 : (2 * W - 1) * v = 2 * W * v - 1 * v := Nat.sub_mul _ _ _
      have hA : 2 * W ≤ 2 * W * v := Nat.le_mul_of_pos_right _ hvpos
      omega
    have hq : (u * v) / (2 * W) < v := by
      by_contra hcon
      push_neg at hcon
      have h2 : 2 * W * v ≤ 2 * W * ((u * v) / (2 * W)) :=
        Nat.mul_le_mul (le_refl (2 * W)) hcon
      omega
    by_cases hs0 : (u * v) % (2 * W) = 0
    · have e1 : (2 * W - u) * v = 2 * W * (v - (u * v) / (2 * W)) := by
        have h2 : (2 * W - u) * v = 2 * W * v - u * v := Nat.sub_mul _ _ _
        have h3 : 2 * W * (v - (u * v) / (2 * W))
            = 2 * W * v - 2 * W * ((u * v) / (2 * W)) := Nat.mul_sub_left_distrib _ _ _
        omega
      calc ((2 * W - u) * v) % (2 * W) = (2 * W * (v - (u * v) / (2 * W))) % (2 * W) := by
            rw [e1]
        _ = 0 := Nat.mod_eq_zero_of_dvd ⟨v - (u * v) / (2 * W), by ring⟩
        _ = (2 * W - (u * v) % (2 * W)) % (2 * W) := by
            rw [hs0, Nat.sub_zero, Nat.mod_self]
    · have hslt : (u * v) % (2 * W) < 2 * W := Nat.mod_lt _ (by omega)
      have hB : 2 * W * ((u * v) / (2 * W)) + 2 * W ≤ 2 * W * v := by
        have h4 : 2 * W * ((u * v) / (2 * W) + 1) ≤ 2 * W * v :=
          Nat.mul_le_mul (le_refl _) (by omega)
        rwa [Nat.mul_add, mul_one] at h4
      have e1 : (2 * W - u) * v
          = (2 * W - (u * v) % (2 * W)) + 2 * W * (v - (u * v) / (2 * W) - 1) := by
        have h2 : (2 * W - u) * v = 2 * W * v - u * v := Nat.sub_mul _ _ _
        have h3 : 2 * W * (v - (u * v) / (2 * W) - 1)
            = 2 * W * v - 2 * W * ((u * v) / (2 * W)) - 2 * W := by
          calc 2 * W * (v - (u * v) / (2 * W) - 1)
              = 2 * W * (v - (u * v) / (2 * W)) - 2 * W * 1 := Nat.mul_sub_left_distrib _ _ _
            _ = (2 * W * v - 2 * W * ((u * v) / (2 * W))) - 2 * W := by
                rw [Nat.mul_sub_left_distrib]; ring
        omega
      rw [e1, Nat.add_mul_mod_self_left]

/-- 反射 `m ↦ W − 1 − m` 保持 `BadF` 成员资格。 -/
theorem badF_reflect_mem {W v m : ℕ} (hW : 0 < W) (hm : m < W) :
    (W - 1 - m ∈ BadF W v) ↔ (m ∈ BadF W v) := by
  have hu : 2 * (W - 1 - m) + 1 = 2 * W - (2 * m + 1) := by omega
  rw [mem_badF, mem_badF]
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨hm, ?_⟩
    rw [hu, hmod_reflect (by omega : 2 * m + 1 < 2 * W)] at hb
    exact (badCond_sub_mod (le_of_lt (Nat.mod_lt _ (by omega : 0 < 2 * W)))
      (by omega : 0 < 2 * W)).mp hb
  · rintro ⟨-, hb⟩
    refine ⟨by omega, ?_⟩
    rw [hu, hmod_reflect (by omega : 2 * m + 1 < 2 * W)]
    exact (badCond_sub_mod (le_of_lt (Nat.mod_lt _ (by omega : 0 < 2 * W)))
      (by omega : 0 < 2 * W)).mpr hb

/-- **F5**：`W` 偶时重叠 `Ω = |BadF W v₀ ∩ BadF W v₁|` 为偶数（反射无不动点）。 -/
theorem bad_overlap_even {W v₀ v₁ : ℕ} (hW : Even W) :
    Even ((BadF W v₀ ∩ BadF W v₁).card) := by
  by_cases hW0 : W = 0
  · subst hW0
    exact ⟨0, by simp [BadF]⟩
  · have hWpos : 0 < W := Nat.pos_of_ne_zero hW0
    set A : Finset ℕ := BadF W v₀ ∩ BadF W v₁ with hA
    set f : ℕ → ℕ := fun m => min m (W - 1 - m) with hf
    have hmaps : Set.MapsTo f ↑A ↑(A.image f) := by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
    have hfiber : ∀ x ∈ A.image f, (A.filter (fun m => f m = x)).card = 2 := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨m, hmA, rfl⟩ := hx
      have hmW : m < W := by
        have h1 := hmA
        rw [hA, Finset.mem_inter, mem_badF] at h1
        exact h1.1.1
      rw [hA, Finset.mem_inter] at hmA
      have hne : m ≠ W - 1 - m := by
        obtain ⟨k, hk⟩ := hW
        intro hcon
        omega
      have hfiber_set : A.filter (fun y => f y = f m) = {m, W - 1 - m} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hyA, hyf⟩
          have hyW : y < W := by
            have h1 := hyA
            rw [hA, Finset.mem_inter, mem_badF] at h1
            exact h1.1.1
          have hyf' : min y (W - 1 - y) = min m (W - 1 - m) := hyf
          have e1 := min_choice y (W - 1 - y)
          have e2 := min_choice m (W - 1 - m)
          omega
        · rintro (rfl | rfl)
          · exact ⟨by rw [hA, Finset.mem_inter]; exact hmA, rfl⟩
          · refine ⟨?_, ?_⟩
            · rw [hA, Finset.mem_inter]
              exact ⟨(badF_reflect_mem hWpos hmW).mpr hmA.1,
                (badF_reflect_mem hWpos hmW).mpr hmA.2⟩
            · show min (W - 1 - m) (W - 1 - (W - 1 - m)) = min m (W - 1 - m)
              rw [Nat.sub_sub_self (by omega : m ≤ W - 1), min_comm]
      rw [hfiber_set, Finset.card_pair hne]
    refine ⟨(A.image f).card, ?_⟩
    calc A.card = ∑ x ∈ A.image f, (A.filter (fun m => f m = x)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ _x ∈ A.image f, 2 := Finset.sum_congr rfl hfiber
      _ = (A.image f).card + (A.image f).card := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]; ring

end LonelyRunner
