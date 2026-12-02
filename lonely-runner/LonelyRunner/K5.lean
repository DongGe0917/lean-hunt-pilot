/-
# Lonely Runner — k=5 计数层骨架（里程碑 39）

对应进展-39.md §3：把 k=4 的计数骨架（K4.lean / K4Main.lean，N=5）
按同款口径平行搬到 N=6（阈值 `1/6`，锚 `W` 满足 `6 ∣ W`，四名杀手）：

- `badF6_card_eq`：F1 的 N=6 类似物，`|BadF6 W v| = g · |Bset6 W' v'|`；
- `e6Of` 与 `six_mul_badF6_card`：`6·|BadF6 W v| = 2W + g·e6Of W v`，
  其中 `e6Of = 6·B(W', v') − 2W'`（探针 M39 自检 F：`e6Of` 只依赖
  `W' mod 6` 与 `v'` 奇偶，取值 ⊆ [−6, 4]）；
- `bset6_card_odd` / `bset6_card_even`：F2/F3 的 N=6 类似物（闭式，
  探针 M39 自检 E 在 `W' ≤ 240` 全量核对 0 违例）；
- `badF6_periodic` / `badF6_antipodal`：平移不变性与对径对称性；
- `K5FailEq` 与 `antipodal6_fail_iff`：四元容斥的失败方程
  `6·(ΣΩ对 − ΣΩ三 + Ω四) = 2W + Σ gᵢ·e6Ofᵢ`（探针 M39 自检 A 在
  505,689 个实例上全量核对失败 ⟺ 方程）；
- `core_lonely6`：k=5 核心骨架（以 `¬K5FailEq` 为唯一显式残差假设），
  与 `h2_5_outside_gap` / `h2_5_of_gapfree` 的 H2_5 拼合；
- 第一层同余：不交失败 ⟹ `Σ gᵢe6Ofᵢ = −2W`；失败 ∧ `6 ∣ W` ⟹
  `6 ∣ Σ gᵢe6Ofᵢ`（ℤ）；`e6Of` 恒偶。

坏条件取 A3 桥（`Infra.dist_candidate_ge_iff`，`N = 6`）的否定式：
`6 * min r (2W − r) < 2W`，其中 `r = ((2m+1)·v) % (2W)`。
-/

import LonelyRunner.K4Main

namespace LonelyRunner

open Finset

/-- 模 `M` 剩余 `r` 的 N=6 坏条件：`6 * min r (M − r) < M`。 -/
def badCond6 (M r : ℕ) : Prop := 6 * min r (M - r) < M

instance (M r : ℕ) : Decidable (badCond6 M r) := Nat.decLt _ _

/-- 对径族 `F = {t_m = (2m+1)/(2W)}` 中速度 `v` 的坏指标集（阈值 `1/6`）。 -/
def BadF6 (W v : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun m => badCond6 (2 * W) (((2 * m + 1) * v) % (2 * W)))

/-- 约化后的 N=6 坏计数集合：奇剩余 `σ ∈ [0, 2W')` 中使 `σ·v'` 坏的那些。 -/
def Bset6 (W' v' : ℕ) : Finset ℕ :=
  (Finset.range (2 * W')).filter (fun σ => Odd σ ∧ badCond6 (2 * W') ((σ * v') % (2 * W')))

theorem mem_badF6 {W v m : ℕ} : m ∈ BadF6 W v ↔
    m < W ∧ badCond6 (2 * W) (((2 * m + 1) * v) % (2 * W)) := by
  simp [BadF6, Finset.mem_filter, Finset.mem_range]

theorem mem_Bset6 {W' v' σ : ℕ} : σ ∈ Bset6 W' v' ↔
    σ < 2 * W' ∧ Odd σ ∧ badCond6 (2 * W') ((σ * v') % (2 * W')) := by
  simp [Bset6, Finset.mem_filter, Finset.mem_range]

/-- **F1 的 N=6 类似物**：`|BadF6 W v| = g · |Bset6 W' v'|`。
约化机制与 N=5 逐字相同（坏剩余同除以 `g`、奇剩余类纤维计数）。 -/
theorem badF6_card_eq (W v : ℕ) (hW : 0 < W) :
    (BadF6 W v).card
      = Nat.gcd v W * (Bset6 (W / Nat.gcd v W) (v / Nat.gcd v W)).card := by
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
  have hbad : ∀ m : ℕ, badCond6 (2 * W) (((2 * m + 1) * v) % (2 * W))
      ↔ badCond6 (2 * W') (((2 * (m % W') + 1) * v') % (2 * W')) := by
    intro m
    have h2W : 2 * W = g * (2 * W') := by rw [hWeq]; ring
    have hsub : 2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W'))
        = g * (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W')) := by
      rw [h2W, Nat.mul_sub_left_distrib]
    have hkey : 6 * min (g * (((2 * (m % W') + 1) * v') % (2 * W')))
          (2 * W - g * (((2 * (m % W') + 1) * v') % (2 * W')))
        = g * (6 * min (((2 * (m % W') + 1) * v') % (2 * W'))
            (2 * W' - ((2 * (m % W') + 1) * v') % (2 * W'))) := by
      rw [hsub, ← mul_min g _ _]; ring
    rw [hmod m]
    unfold badCond6
    rw [hkey, h2W]
    exact Nat.mul_lt_mul_left hgpos
  have hset : BadF6 W v
      = Finset.filter
          (fun m => badCond6 (2 * W') (((2 * (m % W') + 1) * v') % (2 * W'))) (Finset.range (g * W')) := by
    ext m
    simp only [mem_badF6, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hm, hb⟩
      exact ⟨by omega, (hbad m).mp hb⟩
    · rintro ⟨hm, hb⟩
      exact ⟨by omega, (hbad m).mpr hb⟩
  have hfib := card_filter_mod_fiber
    (P := fun σ => badCond6 (2 * W') ((σ * v') % (2 * W'))) hW'pos g
  have hbij : (Finset.filter
        (fun r => badCond6 (2 * W') (((2 * r + 1) * v') % (2 * W'))) (Finset.range W')).card
      = (Bset6 W' v').card := by
    refine Finset.card_bij' (i := fun r _ => 2 * r + 1) (j := fun σ _ => σ / 2)
      (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rw [mem_Bset6]
      refine ⟨?_, ?_, hr.2⟩
      · show 2 * r + 1 < 2 * W'
        omega
      · exact ⟨r, rfl⟩
    · intro σ hσ
      rw [mem_Bset6] at hσ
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
      rw [mem_Bset6] at hσ
      obtain ⟨s, hs⟩ := hσ.2.1
      show 2 * (σ / 2) + 1 = σ
      omega
  calc (BadF6 W v).card
      = (Finset.filter
          (fun m => badCond6 (2 * W') (((2 * (m % W') + 1) * v') % (2 * W'))) (Finset.range (g * W'))).card := by
        rw [hset]
    _ = g * ((Finset.range W').filter
          (fun r => badCond6 (2 * W') (((2 * r + 1) * v') % (2 * W')))).card := hfib
    _ = g * (Bset6 W' v').card := by rw [hbij]

/-- N=6 缺陷整数 `e6Of(W, v) = 6·B(W', v') − 2W'`（探针记号 E6）。 -/
def e6Of (W v : ℕ) : ℤ :=
  6 * (Bset6 (W / v.gcd W) (v / v.gcd W)).card - 2 * ((W / v.gcd W : ℕ) : ℤ)

/-- `6|BadF6 W v| = 2W + g·e6Of W v`（F1 的 N=6 类似物 + `e6Of` 定义）。 -/
theorem six_mul_badF6_card {W v : ℕ} (hW : 0 < W) :
    (6 * (BadF6 W v).card : ℤ) = 2 * W + (v.gcd W : ℤ) * e6Of W v := by
  have h := badF6_card_eq W v hW
  have hWeq : ((W : ℕ) : ℤ) = (v.gcd W : ℤ) * ((W / v.gcd W : ℕ) : ℤ) := by
    have h' := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
    exact_mod_cast h'.symm
  have hcast : ((BadF6 W v).card : ℤ)
      = (v.gcd W : ℤ) * ((Bset6 (W / v.gcd W) (v / v.gcd W)).card : ℤ) := by
    exact_mod_cast h
  unfold e6Of
  rw [hcast, hWeq]
  ring

/-- **平移不变性（N=6）**：坏集 `BadF6 W v` 在指标平移 `m ↦ m + W'`
（`W' = W / gcd(v, W)`）下保持成员资格——因 `(2(m+W')+1)·v ≡ (2m+1)·v (mod 2W)`。 -/
theorem badF6_periodic {W v : ℕ} (hW : 0 < W) {m : ℕ}
    (hm : m + W / Nat.gcd v W < W) :
    m + W / Nat.gcd v W ∈ BadF6 W v ↔ m ∈ BadF6 W v := by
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
  rw [mem_badF6, mem_badF6]
  constructor
  · rintro ⟨-, hb⟩
    exact ⟨by omega, by rwa [hmod] at hb⟩
  · rintro ⟨-, hb⟩
    exact ⟨hm, by rwa [hmod]⟩

/-- 坏条件在剩余取负（模 `2W`）下不变：`min r (2W − r)` 的对径对称性。 -/
theorem badCond6_mod_neg {W : ℕ} (hW : 0 < W) (x : ℕ) :
    badCond6 (2 * W) ((2 * W - x % (2 * W)) % (2 * W)) ↔ badCond6 (2 * W) (x % (2 * W)) := by
  set r := x % (2 * W) with hrdef
  have hr : r < 2 * W := Nat.mod_lt _ (by omega)
  by_cases h0 : r = 0
  · rw [h0]
    simp [badCond6]
  · have h1 : (2 * W - r) % (2 * W) = 2 * W - r := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    unfold badCond6
    rw [Nat.sub_sub_self (by omega : r ≤ 2 * W), min_comm]

/-- **对径对称性（N=6）**：`m ∈ BadF6 W v ↔ W − 1 − m ∈ BadF6 W v`
（对径点 `(2(W−1−m)+1)·v ≡ −(2m+1)·v (mod 2W)`，坏条件对取负不变）。 -/
theorem badF6_antipodal {W v : ℕ} (hW : 0 < W) {m : ℕ} (hm : m < W) :
    (W - 1 - m) ∈ BadF6 W v ↔ m ∈ BadF6 W v := by
  have hodd : 2 * (W - 1 - m) + 1 = 2 * W - (2 * m + 1) := by omega
  have hmul : (2 * (W - 1 - m) + 1) * v = 2 * W * v - (2 * m + 1) * v := by
    rw [hodd, tsub_mul]
  have hA : (2 * m + 1) * v ≤ 2 * W * v := by
    have hle : (2 * m + 1) * v ≤ (2 * W) * v := Nat.mul_le_mul (by omega) (Nat.le_refl v)
    rwa [show (2 * W) * v = 2 * W * v from by ring] at hle
  -- 关键模恒等式：手工证（omega 不处理「差的模」：隔离实验已确认）。
  have hmod : ((2 * (W - 1 - m) + 1) * v) % (2 * W)
      = (2 * W - ((2 * m + 1) * v) % (2 * W)) % (2 * W) := by
    rw [hmul]
    obtain ⟨q, r, hr, hAeq⟩ : ∃ q r : ℕ, r < 2 * W ∧ (2 * m + 1) * v = (2 * W) * q + r :=
      ⟨((2 * m + 1) * v) / (2 * W), ((2 * m + 1) * v) % (2 * W), Nat.mod_lt _ (by omega),
       (Nat.div_add_mod _ _).symm⟩
    have hr_eq : ((2 * m + 1) * v) % (2 * W) = r := by
      have h1 : ((2 * m + 1) * v) % (2 * W) = ((2 * W) * q + r) % (2 * W) := by rw [hAeq]
      rw [add_comm ((2 * W) * q) r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] at h1
      exact h1
    by_cases hr0 : r = 0
    · subst hr0
      have hqle : q ≤ v := by
        by_contra hcon
        push_neg at hcon
        have hle : (2 * W) * (v + 1) ≤ (2 * W) * q :=
          Nat.mul_le_mul (le_refl _) (by omega : v + 1 ≤ q)
        have hsucc : (2 * W) * (v + 1) = 2 * W * v + 2 * W := by ring
        omega
      have h5 : (2 * W) * (v - q) + (2 * W) * q = 2 * W * v := by
        rw [← mul_add, Nat.sub_add_cancel hqle]
      have hsub : 2 * W * v - (2 * m + 1) * v = (2 * W) * (v - q) := by
        rw [hAeq]
        omega
      rw [hsub, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right (2 * W) (v - q)), hr_eq,
        Nat.sub_zero, Nat.mod_self]
    · have hqv : q < v := by
        by_contra hcon
        push_neg at hcon
        have hle : (2 * W) * v ≤ (2 * W) * q := Nat.mul_le_mul (le_refl _) hcon
        omega
      have h5 : (2 * W) * (v - q) + (2 * W) * q = 2 * W * v := by
        rw [← mul_add, Nat.sub_add_cancel (by omega : q ≤ v)]
      have h3 : (2 * W) * (v - q - 1) + (2 * W) = (2 * W) * (v - q) := by
        have hstep : (2 * W) * (v - q) = (2 * W) * (v - q - 1 + 1) := by
          congr 1
          omega
        rw [hstep, mul_add, mul_one]
      have hsub : 2 * W * v - (2 * m + 1) * v = (2 * W) * (v - q - 1) + (2 * W - r) := by
        rw [hAeq]
        omega
      rw [hsub, hr_eq, add_comm ((2 * W) * (v - q - 1)) (2 * W - r),
        Nat.add_mul_mod_self_left]
  rw [mem_badF6, mem_badF6]
  constructor
  · rintro ⟨-, hb⟩
    exact ⟨hm, by rwa [hmod, badCond6_mod_neg hW] at hb⟩
  · rintro ⟨-, hb⟩
    refine ⟨by omega, ?_⟩
    rwa [hmod, badCond6_mod_neg hW]


/-- 计数：`{σ < 2W' : Odd σ ∧ 6σ < 2W'}` 的基数 `= ((2W'−1)/6 + 1)/2`。 -/
theorem card_odd_small6 (W' : ℕ) :
    (Finset.filter (fun σ => Odd σ ∧ 6 * σ < 2 * W') (Finset.range (2 * W'))).card
      = ((2 * W' - 1) / 6 + 1) / 2 := by
  have hset : Finset.filter (fun σ => Odd σ ∧ 6 * σ < 2 * W') (Finset.range (2 * W'))
      = (Finset.range (((2 * W' - 1) / 6 + 1) / 2)).image (fun s => 2 * s + 1) := by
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

/-- **F2 的 N=6 类似物**：`v'` 奇时 `B6(W', v') = 2·(((2W'−1)/6 + 1)/2)`。 -/
theorem bset6_card_odd {W' v' : ℕ} (hW' : 0 < W') (hv' : Odd v') (hcop : Nat.Coprime v' W') :
    (Bset6 W' v').card = 2 * (((2 * W' - 1) / 6 + 1) / 2) := by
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
  have hbij : (Bset6 W' v').card
      = (Finset.filter (fun τ => Odd τ ∧ badCond6 (2 * W') τ) (Finset.range (2 * W'))).card := by
    refine Finset.card_bij' (i := fun σ _ => (σ * v') % (2 * W'))
      (j := fun τ _ => (τ * u) % (2 * W'))
      (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
    · intro σ hσ
      rw [mem_Bset6] at hσ
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt _ (by omega), odd_mod_mul hσ.2.1 hv', hσ.2.2⟩
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_range] at hτ
      rw [mem_Bset6]
      refine ⟨Nat.mod_lt _ (by omega), odd_mod_mul hτ.2.1 huodd, ?_⟩
      rw [hperm' τ hτ.1]
      exact hτ.2.2
    · intro σ hσ
      rw [mem_Bset6] at hσ
      show ((σ * v') % (2 * W') * u) % (2 * W') = σ
      exact hperm σ hσ.1
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_range] at hτ
      show ((τ * u) % (2 * W') * v') % (2 * W') = τ
      exact hperm' τ hτ.1
  have hmid : ∀ τ : ℕ, τ < 2 * W' → badCond6 (2 * W') τ → ¬ (6 * τ < 2 * W') →
      6 * (2 * W' - τ) < 2 * W' := by
    intro τ hτlt hτbad hτn
    have hbc : 6 * min τ (2 * W' - τ) < 2 * W' := hτbad
    omega
  have hsplit : (Finset.filter (fun τ => Odd τ ∧ badCond6 (2 * W') τ) (Finset.range (2 * W'))).card
      = 2 * (Finset.filter (fun τ => Odd τ ∧ 6 * τ < 2 * W') (Finset.range (2 * W'))).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.filter (fun τ => Odd τ ∧ badCond6 (2 * W') τ) (Finset.range (2 * W')))
      (fun τ => 6 * τ < 2 * W')
    have h2 : Finset.filter (fun τ => 6 * τ < 2 * W')
          (Finset.filter (fun τ => Odd τ ∧ badCond6 (2 * W') τ) (Finset.range (2 * W')))
        = Finset.filter (fun τ => Odd τ ∧ 6 * τ < 2 * W') (Finset.range (2 * W')) := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro τ _
      constructor
      · rintro ⟨⟨hodd, -⟩, hlt⟩
        exact ⟨hodd, hlt⟩
      · rintro ⟨hodd, hlt⟩
        refine ⟨⟨hodd, ?_⟩, hlt⟩
        show 6 * min τ (2 * W' - τ) < 2 * W'
        have hmin : min τ (2 * W' - τ) ≤ τ := min_le_left _ _
        omega
    have h3 : (Finset.filter (fun τ => ¬ 6 * τ < 2 * W')
          (Finset.filter (fun τ => Odd τ ∧ badCond6 (2 * W') τ) (Finset.range (2 * W')))).card
        = (Finset.filter (fun τ => 6 * τ < 2 * W')
          (Finset.filter (fun τ => Odd τ ∧ badCond6 (2 * W') τ) (Finset.range (2 * W')))).card := by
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
          · show 6 * min (2 * W' - τ) (2 * W' - (2 * W' - τ)) < 2 * W'
            rw [Nat.sub_sub_self (by omega : τ ≤ 2 * W'), min_comm]
            exact hτbad
        · exact hmid τ hτlt hτbad hτn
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
          · show 6 * min (2 * W' - τ) (2 * W' - (2 * W' - τ)) < 2 * W'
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
        exact Nat.sub_sub_self (by omega)
    have h1' : (Finset.filter (fun τ => Odd τ ∧ 6 * τ < 2 * W') (Finset.range (2 * W'))).card
        + (Finset.filter (fun τ => ¬ 6 * τ < 2 * W')
            (Finset.filter (fun τ => Odd τ ∧ badCond6 (2 * W') τ) (Finset.range (2 * W')))).card
        = (Finset.filter (fun τ => Odd τ ∧ badCond6 (2 * W') τ) (Finset.range (2 * W'))).card := by
      rw [← h2]
      exact Finset.card_filter_add_card_filter_not _
    have h2c : (Finset.filter (fun τ => 6 * τ < 2 * W')
          (Finset.filter (fun τ => Odd τ ∧ badCond6 (2 * W') τ) (Finset.range (2 * W')))).card
        = (Finset.filter (fun τ => Odd τ ∧ 6 * τ < 2 * W') (Finset.range (2 * W'))).card := by
      rw [h2]
    rw [h3] at h1'
    omega
  rw [hbij, hsplit, card_odd_small6]

/-- 计数：`{τ < W' : 6τ < W'}` 的基数 `= (W'+5)/6`。 -/
theorem card_fifth6 (W' : ℕ) :
    (Finset.filter (fun τ => 6 * τ < W') (Finset.range W')).card = (W' + 5) / 6 := by
  have hset : Finset.filter (fun τ => 6 * τ < W') (Finset.range W')
      = Finset.range ((W' + 5) / 6) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; omega
  rw [hset, Finset.card_range]

/-- **F3 的 N=6 类似物**：`v'` 偶（此时 `W'` 奇）时 `B6(W', v') = 2·((W'+5)/6) − 1`。 -/
theorem bset6_card_even {W' v' : ℕ} (hW' : 0 < W') (hv' : Even v') (hcop : Nat.Coprime v' W') :
    (Bset6 W' v').card = 2 * ((W' + 5) / 6) - 1 := by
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
    have hset : Bset6 1 v' = {1} := by
      ext σ
      simp only [mem_Bset6, Finset.mem_singleton]
      constructor
      · rintro ⟨hσlt, hodd, -⟩
        obtain ⟨s, hs⟩ := hodd
        omega
      · intro hσ
        rw [hσ]
        refine ⟨by norm_num, ⟨0, rfl⟩, ?_⟩
        show 6 * min ((1 * v') % 2) (2 - (1 * v') % 2) < 2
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
    have hbad : ∀ σ : ℕ, badCond6 (2 * W') ((σ * v') % (2 * W'))
        ↔ badCond6 W' (((σ % W') * u2) % W') := by
      intro σ
      rw [hkey σ]
      show (6 * min (2 * (((σ % W') * u2) % W')) (2 * W' - 2 * (((σ % W') * u2) % W')) < 2 * W') ↔
        (6 * min (((σ % W') * u2) % W') (W' - ((σ % W') * u2) % W') < W')
      have e2 : 2 * W' - 2 * (((σ % W') * u2) % W') = 2 * (W' - ((σ % W') * u2) % W') := by
        rw [← Nat.mul_sub_left_distrib]
      rw [e2, ← mul_min]
      constructor <;> intro h <;> omega
    have hbij : (Bset6 W' v').card
        = (Finset.filter (fun τ => badCond6 W' τ) (Finset.range W')).card := by
      refine Finset.card_bij' (i := fun σ _ => ((σ % W') * u2) % W')
        (j := fun τ _ => if Odd ((τ * u) % W') then (τ * u) % W' else (τ * u) % W' + W')
        (hi := ?_) (hj := ?_) (left_inv := ?_) (right_inv := ?_)
      · intro σ hσ
        rw [mem_Bset6] at hσ
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt _ hW', (hbad σ).mp hσ.2.2⟩
      · intro τ hτ
        simp only [Finset.mem_filter, Finset.mem_range] at hτ
        obtain ⟨hτlt, hτbad⟩ := hτ
        set ρ := (τ * u) % W' with hρdef
        have hρlt : ρ < W' := Nat.mod_lt _ hW'
        have hρeq : (ρ * u2) % W' = τ := mod_inv_mul hba2 hτlt
        rw [mem_Bset6]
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
        rw [mem_Bset6] at hσ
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
    -- 计数：坏 τ 集 = 小侧（6τ < W'）+ 反射像，τ = 0 只计一次
    have hS1 : (Finset.filter (fun τ => 6 * τ < W')
        (Finset.filter (fun τ => badCond6 W' τ) (Finset.range W'))).card
        = (W' + 5) / 6 := by
      have hset : Finset.filter (fun τ => 6 * τ < W')
            (Finset.filter (fun τ => badCond6 W' τ) (Finset.range W'))
          = Finset.filter (fun τ => 6 * τ < W') (Finset.range W') := by
        rw [Finset.filter_filter]
        apply Finset.filter_congr
        intro τ _
        constructor
        · rintro ⟨hbad, hsmall⟩
          exact hsmall
        · intro hsmall
          refine ⟨?_, hsmall⟩
          show 6 * min τ (W' - τ) < W'
          have hmin : min τ (W' - τ) ≤ τ := min_le_left _ _
          omega
      rw [hset, card_fifth6]
    have hS2 : (Finset.filter (fun τ => ¬ 6 * τ < W')
        (Finset.filter (fun τ => badCond6 W' τ) (Finset.range W'))).card
        = (W' + 5) / 6 - 1 := by
      have hT : (Finset.filter (fun τ => 6 * τ < W' ∧ τ ≠ 0) (Finset.range W')).card
          = (W' + 5) / 6 - 1 := by
        have h0 : (0 : ℕ) ∈ Finset.filter (fun τ => 6 * τ < W') (Finset.range W') := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨hW', by omega⟩
        have hset : Finset.filter (fun τ => 6 * τ < W' ∧ τ ≠ 0) (Finset.range W')
            = (Finset.filter (fun τ => 6 * τ < W') (Finset.range W')).erase 0 := by
          ext τ
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h3, h1, h2⟩
          · rintro ⟨h3, h1, h2⟩
            exact ⟨h1, h2, h3⟩
        rw [hset, Finset.card_erase_of_mem h0, card_fifth6]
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
        have hbc : 6 * min τ (W' - τ) < W' := hτbad
        omega
      · intro τ hτ
        rw [Finset.mem_filter, Finset.mem_range] at hτ
        obtain ⟨hτlt, hτsmall, hτne⟩ := hτ
        rw [Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          show 6 * min (W' - τ) (W' - (W' - τ)) < W'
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
    have hsum : (Finset.filter (fun τ => badCond6 W' τ) (Finset.range W')).card
        = (W' + 5) / 6 + ((W' + 5) / 6 - 1) := by
      rw [← hS2, ← hS1, Finset.card_filter_add_card_filter_not]
    rw [hsum]
    omega

/-- 三集容斥（ℤ 基数版），`antipodal6_fail_iff` 的构件。 -/
theorem card_union_three_int (A B C : Finset ℕ) :
    ((A ∪ B ∪ C).card : ℤ) = ((A.card : ℤ) + (B.card : ℤ) + (C.card : ℤ))
      - (((A ∩ B).card : ℤ) + ((A ∩ C).card : ℤ) + ((B ∩ C).card : ℤ))
      + ((A ∩ B ∩ C).card : ℤ) := by
  have c1 := Finset.card_union_add_card_inter (A ∪ B) C
  have c2 := Finset.card_union_add_card_inter A B
  have c3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have e1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right _ _ _
  have e2 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩
  rw [e1] at c1
  rw [e2] at c3
  omega

/-- **K5FailEq**：k=5 的失败等式——四杀手坏集并满格点 ⟺ 此式（`antipodal6_fail_iff`）。
左边 `X := Σpairs − Σtriples + quad` 是重叠修正量。 -/
def K5FailEq (W v₀ v₁ v₂ v₃ : ℕ) : Prop :=
  6 * ((((BadF6 W v₀ ∩ BadF6 W v₁).card : ℤ)
        + ((BadF6 W v₀ ∩ BadF6 W v₂).card : ℤ)
        + ((BadF6 W v₀ ∩ BadF6 W v₃).card : ℤ)
        + ((BadF6 W v₁ ∩ BadF6 W v₂).card : ℤ)
        + ((BadF6 W v₁ ∩ BadF6 W v₃).card : ℤ)
        + ((BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ))
      - (((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂).card : ℤ)
        + ((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₃).card : ℤ)
        + ((BadF6 W v₀ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ)
        + ((BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ))
      + ((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ))
    = 2 * (W : ℤ) + (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁
      + (v₂.gcd W : ℤ) * e6Of W v₂ + (v₃.gcd W : ℤ) * e6Of W v₃

/-- **失败 ⟺ K5FailEq**（四集容斥 + 四条 `six_mul_badF6_card`）。 -/
theorem antipodal6_fail_iff {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) :
    BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W
      ↔ K5FailEq W v₀ v₁ v₂ v₃ := by
  have hA := six_mul_badF6_card (W := W) (v := v₀) hW
  have hB := six_mul_badF6_card (W := W) (v := v₁) hW
  have hC := six_mul_badF6_card (W := W) (v := v₂) hW
  have hD := six_mul_badF6_card (W := W) (v := v₃) hW
  have h3a := card_union_three_int (BadF6 W v₀) (BadF6 W v₁) (BadF6 W v₂)
  have h3b := card_union_three_int (BadF6 W v₀ ∩ BadF6 W v₃) (BadF6 W v₁ ∩ BadF6 W v₃)
    (BadF6 W v₂ ∩ BadF6 W v₃)
  have c1 := Finset.card_union_add_card_inter
    (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂) (BadF6 W v₃)
  have e1 : (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂) ∩ BadF6 W v₃
      = (BadF6 W v₀ ∩ BadF6 W v₃) ∪ (BadF6 W v₁ ∩ BadF6 W v₃)
        ∪ (BadF6 W v₂ ∩ BadF6 W v₃) := by
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right]
  have e2 : (BadF6 W v₀ ∩ BadF6 W v₃) ∩ (BadF6 W v₁ ∩ BadF6 W v₃)
      = BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₃ := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩
  have e3 : (BadF6 W v₀ ∩ BadF6 W v₃) ∩ (BadF6 W v₂ ∩ BadF6 W v₃)
      = BadF6 W v₀ ∩ BadF6 W v₂ ∩ BadF6 W v₃ := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩
  have e4 : (BadF6 W v₁ ∩ BadF6 W v₃) ∩ (BadF6 W v₂ ∩ BadF6 W v₃)
      = BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃ := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, -⟩⟩
      exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩
  have e5 : (BadF6 W v₀ ∩ BadF6 W v₃) ∩ (BadF6 W v₁ ∩ BadF6 W v₃)
        ∩ (BadF6 W v₂ ∩ BadF6 W v₃)
      = BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃ := by
    ext x
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, -⟩⟩, ⟨h4, -⟩⟩
      exact ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
    · rintro ⟨⟨⟨h1, h3⟩, h4⟩, h2⟩
      exact ⟨⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩, ⟨h4, h2⟩⟩
  rw [e1] at c1
  rw [e5, e2, e3, e4] at h3b
  have hU : ((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃).card : ℤ)
      = (((BadF6 W v₀).card : ℤ) + ((BadF6 W v₁).card : ℤ) + ((BadF6 W v₂).card : ℤ)
          + ((BadF6 W v₃).card : ℤ))
        - (((BadF6 W v₀ ∩ BadF6 W v₁).card : ℤ) + ((BadF6 W v₀ ∩ BadF6 W v₂).card : ℤ)
          + ((BadF6 W v₀ ∩ BadF6 W v₃).card : ℤ) + ((BadF6 W v₁ ∩ BadF6 W v₂).card : ℤ)
          + ((BadF6 W v₁ ∩ BadF6 W v₃).card : ℤ) + ((BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ))
        + (((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂).card : ℤ)
          + ((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₃).card : ℤ)
          + ((BadF6 W v₀ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ)
          + ((BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ))
        - ((BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card : ℤ) := by
    omega
  have hsub : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ ⊆ Finset.range W :=
    Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hrc : (Finset.range W).card = W := Finset.card_range W
  constructor
  · intro hfail
    have hcard : ((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃).card : ℤ) = (W : ℤ) := by
      have h' : (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃).card = W := by
        rw [hfail, Finset.card_range]
      exact_mod_cast h'
    unfold K5FailEq
    omega
  · intro hEq
    have hcard : (BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃).card = W := by
      have h6 : ((BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃).card : ℤ) = (W : ℤ) := by
        unfold K5FailEq at hEq
        omega
      exact_mod_cast h6
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- 非坏对径点给出杀手 `v` 的孤独见证（`dist_candidate_ge_iff` 的 N=6 实例化，
该桥对 N 完全一般）。 -/
theorem antipodal6_kill {W v m : ℕ} (hW : 0 < W) (hmW : m < W) (hm : m ∉ BadF6 W v) :
    dist (((((2 * m + 1 : ℕ) : ℝ) / ((2 * W : ℕ) : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0
      ≥ 1 / ((6 : ℕ) : ℝ) := by
  rw [mem_badF6] at hm
  have hnb : ¬ badCond6 (2 * W) (((2 * m + 1) * v) % (2 * W)) := fun h => hm ⟨hmW, h⟩
  have hnb' : ¬ (6 * min (((2 * m + 1) * v) % (2 * W))
      (2 * W - ((2 * m + 1) * v) % (2 * W)) < 2 * W) := hnb
  have hge : 2 * W ≤ 6 * min (((2 * m + 1) * v) % (2 * W))
      (2 * W - ((2 * m + 1) * v) % (2 * W)) := by omega
  exact (dist_candidate_ge_iff (2 * m + 1) v W 6 hW (by norm_num)).mpr hge

/-- **core_lonely6**：k=5 的组合核心——若 `(W; v₀,v₁,v₂,v₃)` 不满足 K5FailEq，
则对径点列里有真见证 `t`，锚点与四杀手在 `t` 处距离都 `≥ 1/6`。 -/
theorem core_lonely6 {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (hgap : ¬ K5FailEq W v₀ v₁ v₂ v₃) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) := by
  by_cases hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W
  · exact absurd ((antipodal6_fail_iff hW).mp hfail) hgap
  · obtain ⟨m, hmW, hm⟩ : ∃ m ∈ Finset.range W,
        m ∉ BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ := by
      by_contra hcon
      refine hfail (Finset.eq_of_subset_of_card_le ?_ ?_)
      · exact Finset.union_subset
          (Finset.union_subset
            (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            (Finset.filter_subset _ _))
          (Finset.filter_subset _ _)
      · exact Finset.card_le_card (fun x hx => by_contra (fun hxnot => hcon ⟨x, hx, hxnot⟩))
    rw [Finset.mem_range] at hmW
    have hm0 : m ∉ BadF6 W v₀ :=
      fun h => hm (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    have hm1 : m ∉ BadF6 W v₁ :=
      fun h => hm (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have hm2 : m ∉ BadF6 W v₂ :=
      fun h => hm (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hm3 : m ∉ BadF6 W v₃ :=
      fun h => hm (Finset.mem_union_right _ h)
    refine ⟨((2 * m + 1 : ℕ) : ℝ) / ((2 * W : ℕ) : ℝ), by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · have h := dist_antipode_anchor (2 * m + 1) W hW ⟨m, rfl⟩
      rw [h]
      norm_num
    · exact antipodal6_kill hW hmW hm0
    · exact antipodal6_kill hW hmW hm1
    · exact antipodal6_kill hW hmW hm2
    · exact antipodal6_kill hW hmW hm3

/-- 第一层：`e6Of` 恒偶（6·card − 2W' 是偶数）。 -/
theorem e6Of_even (W v : ℕ) : Even (e6Of W v) :=
  ⟨3 * ((Bset6 (W / v.gcd W) (v / v.gcd W)).card : ℤ) - ((W / v.gcd W : ℕ) : ℤ), by
    unfold e6Of
    ring⟩

/-- 第一层：两两不交的失败迫使 `Σ gᵢ·e6Of = −2W`（K5FailEq 中 X = 0）。 -/
theorem sum_e6Of_eq_neg_two_mul_of_disjoint_fail {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0) :
    (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁
      + (v₂.gcd W : ℤ) * e6Of W v₂ + (v₃.gcd W : ℤ) * e6Of W v₃ = -2 * (W : ℤ) := by
  have hEq := (antipodal6_fail_iff hW).mp hfail
  have ht012 : (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂).card = 0 := by
    have hle : (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂).card
        ≤ (BadF6 W v₀ ∩ BadF6 W v₁).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  have ht013 : (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₃).card = 0 := by
    have hle : (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₃).card
        ≤ (BadF6 W v₀ ∩ BadF6 W v₁).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  have ht023 : (BadF6 W v₀ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card = 0 := by
    have hle : (BadF6 W v₀ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card
        ≤ (BadF6 W v₀ ∩ BadF6 W v₂).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  have ht123 : (BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card = 0 := by
    have hle : (BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card
        ≤ (BadF6 W v₁ ∩ BadF6 W v₂).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  have hq : (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card = 0 := by
    have hle : (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂ ∩ BadF6 W v₃).card
        ≤ (BadF6 W v₀ ∩ BadF6 W v₁ ∩ BadF6 W v₂).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  unfold K5FailEq at hEq
  rw [h01, h02, h03, h12, h13, h23, ht012, ht013, ht023, ht123, hq] at hEq
  omega

/-- 第一层：`6 ∣ W` 时失败迫使 `6 ∣ Σ gᵢ·e6Of`（K5FailEq 两边模 6）。 -/
theorem six_dvd_sum_e6Of_of_fail {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (hW6 : 6 ∣ W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃ = Finset.range W) :
    (6 : ℤ) ∣ (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁
      + (v₂.gcd W : ℤ) * e6Of W v₂ + (v₃.gcd W : ℤ) * e6Of W v₃ := by
  have hEq := (antipodal6_fail_iff hW).mp hfail
  unfold K5FailEq at hEq
  obtain ⟨k, hk⟩ := hW6
  have hk' : (W : ℤ) = 6 * (k : ℤ) := by exact_mod_cast hk
  omega

/-- 锚点：自上而下第一个被 6 整除的速度下标（`anchorIdx4` 的 Fin 5 版）。 -/
def anchorIdx5 (w : Fin 5 → ℕ) : Fin 5 :=
  if (5 + 1) ∣ w 4 then 4
  else if (5 + 1) ∣ w 3 then 3
  else if (5 + 1) ∣ w 2 then 2
  else if (5 + 1) ∣ w 1 then 1
  else 0

/-- 杀手 0：锚点之外的第 1 个下标。 -/
def killerA5 (w : Fin 5 → ℕ) : Fin 5 :=
  if (5 + 1) ∣ w 4 then 0
  else if (5 + 1) ∣ w 3 then 0
  else if (5 + 1) ∣ w 2 then 0
  else if (5 + 1) ∣ w 1 then 0
  else 1

/-- 杀手 1：锚点之外的第 2 个下标。 -/
def killerB5 (w : Fin 5 → ℕ) : Fin 5 :=
  if (5 + 1) ∣ w 4 then 1
  else if (5 + 1) ∣ w 3 then 1
  else if (5 + 1) ∣ w 2 then 1
  else if (5 + 1) ∣ w 1 then 2
  else 2

/-- 杀手 2：锚点之外的第 3 个下标。 -/
def killerC5 (w : Fin 5 → ℕ) : Fin 5 :=
  if (5 + 1) ∣ w 4 then 2
  else if (5 + 1) ∣ w 3 then 2
  else if (5 + 1) ∣ w 2 then 3
  else if (5 + 1) ∣ w 1 then 3
  else 3

/-- 杀手 3：锚点之外的第 4 个下标。 -/
def killerD5 (w : Fin 5 → ℕ) : Fin 5 :=
  if (5 + 1) ∣ w 4 then 3
  else if (5 + 1) ∣ w 3 then 4
  else if (5 + 1) ∣ w 2 then 4
  else if (5 + 1) ∣ w 1 then 4
  else 4

/-- 锚点层装配：给定锚点构型不满足 K5FailEq，则 H2_5 的结论对该 `w` 成立。 -/
theorem h2_5_outside_gap (w : Fin 5 → ℕ)
    (hpos : ∀ i : Fin 5, 0 < w i)
    (hmono : StrictMono w)
    (hgcd : Finset.univ.gcd w = 1)
    (hi : ∃ i : Fin 5, (5 + 1) ∣ w i)
    (hii : ∃ i j : Fin 5, i.val + 1 = j.val ∧ j.val + 1 < 5 ∧ (5 - 1) * w j < 2 * 5 * w i)
    (hgap : ¬ K5FailEq (w (anchorIdx5 w)) (w (killerA5 w)) (w (killerB5 w))
      (w (killerC5 w)) (w (killerD5 w))) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin 5,
      dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 + 1 : ℕ) : ℝ) := by
  have hdvd : (5 + 1) ∣ w (anchorIdx5 w) := by
    by_cases h4 : (5 + 1) ∣ w 4
    · rw [show anchorIdx5 w = 4 from by unfold anchorIdx5; rw [if_pos h4]]
      exact h4
    · by_cases h3 : (5 + 1) ∣ w 3
      · rw [show anchorIdx5 w = 3 from by unfold anchorIdx5; rw [if_neg h4, if_pos h3]]
        exact h3
      · by_cases h2 : (5 + 1) ∣ w 2
        · rw [show anchorIdx5 w = 2 from by
            unfold anchorIdx5; rw [if_neg h4, if_neg h3, if_pos h2]]
          exact h2
        · by_cases h1 : (5 + 1) ∣ w 1
          · rw [show anchorIdx5 w = 1 from by
              unfold anchorIdx5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]]
            exact h1
          · rw [show anchorIdx5 w = 0 from by
              unfold anchorIdx5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]]
            obtain ⟨i, hi'⟩ := hi
            fin_cases i
            · exact hi'
            · exact absurd hi' h1
            · exact absurd hi' h2
            · exact absurd hi' h3
            · exact absurd hi' h4
  obtain ⟨t, ht0, hWd, hv₀d, hv₁d, hv₂d, hv₃d⟩ := core_lonely6 (W := w (anchorIdx5 w))
    (v₀ := w (killerA5 w)) (v₁ := w (killerB5 w)) (v₂ := w (killerC5 w))
    (v₃ := w (killerD5 w)) (hpos _) hgap
  have h16 : (1 : ℝ) / ((5 + 1 : ℕ) : ℝ) = 1 / ((6 : ℕ) : ℝ) := by norm_num
  refine ⟨t, ht0, fun i => ?_⟩
  rw [h16]
  by_cases h4 : (5 + 1) ∣ w 4
  ·
    have ha : anchorIdx5 w = 4 := by unfold anchorIdx5; rw [if_pos h4]
    have hA : killerA5 w = 0 := by unfold killerA5; rw [if_pos h4]
    have hB : killerB5 w = 1 := by unfold killerB5; rw [if_pos h4]
    have hC : killerC5 w = 2 := by unfold killerC5; rw [if_pos h4]
    have hD : killerD5 w = 3 := by unfold killerD5; rw [if_pos h4]
    fin_cases i
    · rwa [hA] at hv₀d
    · rwa [hB] at hv₁d
    · rwa [hC] at hv₂d
    · rwa [hD] at hv₃d
    · rwa [ha] at hWd
  ·
    by_cases h3 : (5 + 1) ∣ w 3
    ·
      have ha : anchorIdx5 w = 3 := by unfold anchorIdx5; rw [if_neg h4, if_pos h3]
      have hA : killerA5 w = 0 := by unfold killerA5; rw [if_neg h4, if_pos h3]
      have hB : killerB5 w = 1 := by unfold killerB5; rw [if_neg h4, if_pos h3]
      have hC : killerC5 w = 2 := by unfold killerC5; rw [if_neg h4, if_pos h3]
      have hD : killerD5 w = 4 := by unfold killerD5; rw [if_neg h4, if_pos h3]
      fin_cases i
      · rwa [hA] at hv₀d
      · rwa [hB] at hv₁d
      · rwa [hC] at hv₂d
      · rwa [ha] at hWd
      · rwa [hD] at hv₃d
    ·
      by_cases h2 : (5 + 1) ∣ w 2
      ·
        have ha : anchorIdx5 w = 2 := by unfold anchorIdx5; rw [if_neg h4, if_neg h3, if_pos h2]
        have hA : killerA5 w = 0 := by unfold killerA5; rw [if_neg h4, if_neg h3, if_pos h2]
        have hB : killerB5 w = 1 := by unfold killerB5; rw [if_neg h4, if_neg h3, if_pos h2]
        have hC : killerC5 w = 3 := by unfold killerC5; rw [if_neg h4, if_neg h3, if_pos h2]
        have hD : killerD5 w = 4 := by unfold killerD5; rw [if_neg h4, if_neg h3, if_pos h2]
        fin_cases i
        · rwa [hA] at hv₀d
        · rwa [hB] at hv₁d
        · rwa [ha] at hWd
        · rwa [hC] at hv₂d
        · rwa [hD] at hv₃d
      ·
        by_cases h1 : (5 + 1) ∣ w 1
        ·
          have ha : anchorIdx5 w = 1 := by unfold anchorIdx5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          have hA : killerA5 w = 0 := by unfold killerA5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          have hB : killerB5 w = 2 := by unfold killerB5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          have hC : killerC5 w = 3 := by unfold killerC5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          have hD : killerD5 w = 4 := by unfold killerD5; rw [if_neg h4, if_neg h3, if_neg h2, if_pos h1]
          fin_cases i
          · rwa [hA] at hv₀d
          · rwa [ha] at hWd
          · rwa [hB] at hv₁d
          · rwa [hC] at hv₂d
          · rwa [hD] at hv₃d
        ·
          have ha : anchorIdx5 w = 0 := by unfold anchorIdx5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          have hA : killerA5 w = 1 := by unfold killerA5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          have hB : killerB5 w = 2 := by unfold killerB5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          have hC : killerC5 w = 3 := by unfold killerC5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          have hD : killerD5 w = 4 := by unfold killerD5; rw [if_neg h4, if_neg h3, if_neg h2, if_neg h1]
          fin_cases i
          · rwa [ha] at hWd
          · rwa [hA] at hv₀d
          · rwa [hB] at hv₁d
          · rwa [hC] at hv₂d
          · rwa [hD] at hv₃d

/-- 若一切锚点构型都不满足 K5FailEq，则 H2_5 成立（骨架的条件式关闭，
与 k=4 的 `h2_4_of_gapfree` 同级）。 -/
theorem h2_5_of_gapfree
    (hgap : ∀ w : Fin 5 → ℕ, (∀ i, 0 < w i) → StrictMono w → Finset.univ.gcd w = 1 →
      ¬ K5FailEq (w (anchorIdx5 w)) (w (killerA5 w)) (w (killerB5 w)) (w (killerC5 w))
        (w (killerD5 w))) :
    H2_5 := by
  intro w hpos hmono hgcd hi hii
  exact h2_5_outside_gap w hpos hmono hgcd hi hii (hgap w hpos hmono hgcd)
end LonelyRunner
