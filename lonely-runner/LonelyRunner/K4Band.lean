/-
# Lonely Runner — k=4 图样类计数带界（里程碑 14：K4-1b′-L1 形式化）

对应进展-14.md §1。里程碑 13 §4 在纸面关闭 L1：`5 ∣ W'`、
`gcd(v', W') = 1` 时图样类计数 `cnt'(c) = #{r ∈ Bpat5 W' v' : r % 5 = c}`
的散布 ≤ 1，从而 `|5·cnt'(c) − B5| ≤ 4`（`c < 5`）。本文件落其三步：

* (i) **陪集公式**（`pcnt_eq_coset`）：`r ↦ ((2r+1)v') % (2W')` 把
  `c`-纤维双射到陪集 `{x < 2W' : x % 10 = a_c}`（`a_c = ((2c+1)v') % 10`）
  与坏集的交；注入力来自 `gcd(10v', 2W') = 10` 的消去，满射按
  `v'` 奇偶分案（奇：模 `2W'` 可逆；偶：约化到模 `W'` 后用
  `s / s + W'` 修奇偶）；
* (ii) **反射分解 + `f` 闭式**（`coset_count_eq`、`fcnt_eq`）：
  坏集在 `[0, 2W')` 上恰为 `[0, N) ∪ (2W'−N, 2W')`（`N = 2W'/5`），
  反射 `x ↦ 2W' − x` 把上弧折回，`f(a) = #{x < N : x % 10 = a}`
  `= q + [a < s]`（`N = 10q + s`）；
* (iii) **五情形窗**（`pcnt_mem_window`）：`s = N % 10 ∈ {0,2,4,6,8}`
  逐案给出统一窗 `[t, t+1]`，带界（`pattern_class_band`）随之。
-/

import LonelyRunner.K4Closed

namespace LonelyRunner

open Finset

/-- 图样类计数 `cnt'(c)`：`Bpat5 W' v'` 中落入 mod 5 类 `c` 的点数。 -/
def pcnt (W' v' c : ℕ) : ℕ :=
  ((Bpat5 W' v').filter (fun x => x % 5 = c)).card

/-- 类计数之和为图样基数（类是 `Bpat5` 的纤维分解）。 -/
theorem bpat5_card_eq_sum_pcnt (W' v' : ℕ) :
    (Bpat5 W' v').card = ∑ c ∈ Finset.range 5, pcnt W' v' c := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x => x % 5) (s := Bpat5 W' v') (t := Finset.range 5)
    (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
  rfl

/-- 区间剩余计数 `f(a) = #{x < N : x % 10 = a}`。 -/
def fcnt (N a : ℕ) : ℕ :=
  ((Finset.range N).filter (fun x => x % 10 = a)).card

/-- **`f` 闭式**：`N = 10q + s`（`s ≤ 10`）、`a < 10` 时
`f(a) = q + [a < s]`。整块部分由纤维计数（`card_filter_mod_fiber_gen`），
尾块由平移双射。 -/
theorem fcnt_eq {q s a : ℕ} (hs : s ≤ 10) (ha : a < 10) :
    fcnt (10 * q + s) a = q + (if a < s then 1 else 0) := by
  classical
  have h10 : 10 * q = q * 10 := by ring
  have hsplit : Finset.range (10 * q + s)
      = Finset.range (q * 10) ∪ (Finset.range s).image (fun y => y + q * 10) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hx
      by_cases h : x < q * 10
      · exact Or.inl h
      · exact Or.inr ⟨x - q * 10, by omega, by omega⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · omega
      · show y + q * 10 < 10 * q + s
        omega
  have hdisj : Disjoint (Finset.range (q * 10))
      ((Finset.range s).image (fun y => y + q * 10)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range] at hx1
    simp only [Finset.mem_image, Finset.mem_range] at hx2
    obtain ⟨y, hy, rfl⟩ := hx2
    omega
  have hcard1 : ((Finset.range (q * 10)).filter (fun x => x % 10 = a)).card = q := by
    have hstep := card_filter_mod_fiber_gen (P := fun x => x = a)
      (n := 10) (by norm_num) q
    have hfil : (Finset.filter (fun x => x = a) (Finset.range 10)).card = 1 := by
      have hset : Finset.filter (fun x => x = a) (Finset.range 10) = {a} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨-, rfl⟩; rfl
        · intro hx
          rw [hx]
          exact ⟨ha, rfl⟩
      rw [hset, Finset.card_singleton]
    rw [hfil, Nat.mul_one] at hstep
    exact hstep
  have hcard2 : (((Finset.range s).image (fun y => y + q * 10)).filter
        (fun x => x % 10 = a)).card = (if a < s then 1 else 0) := by
    have hinj : Function.Injective (fun y : ℕ => y + q * 10) := by
      intro x y h
      change x + q * 10 = y + q * 10 at h
      omega
    have hset : ((Finset.range s).image (fun y => y + q * 10)).filter
          (fun x => x % 10 = a)
        = ((Finset.range s).filter (fun y => y = a)).image (fun y => y + q * 10) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        have hymod : (y + q * 10) % 10 = y := by
          rw [Nat.mul_comm q 10, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega : y < 10)]
        rw [hymod] at hx
        exact ⟨y, ⟨hy, hx⟩, rfl⟩
      · rintro ⟨y, ⟨hy, rfl⟩, rfl⟩
        refine ⟨⟨y, by omega, rfl⟩, ?_⟩
        have hymod : (y + q * 10) % 10 = y := by
          rw [Nat.mul_comm q 10, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega : y < 10)]
        rw [hymod]
    have hfil : ((Finset.range s).filter (fun y => y = a)).card
        = (if a < s then 1 else 0) := by
      by_cases h : a < s
      · have hset2 : (Finset.range s).filter (fun y => y = a) = {a} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨-, rfl⟩; rfl
          · intro hx; rw [hx]; exact ⟨h, rfl⟩
        rw [hset2, Finset.card_singleton, if_pos h]
      · have hset2 : (Finset.range s).filter (fun y => y = a) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hx1, hx2⟩
            exfalso
            omega
          · intro hx
            exact absurd hx (Finset.notMem_empty x)
        rw [hset2, Finset.card_empty, if_neg h]
    rw [hset, Finset.card_image_of_injective _ hinj, hfil]
  have hdisjF : Disjoint ((Finset.range (q * 10)).filter (fun x => x % 10 = a))
      (((Finset.range s).image (fun y => y + q * 10)).filter
        (fun x => x % 10 = a)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.disjoint_left.mp hdisj) (Finset.mem_filter.mp hx1).1
      (Finset.mem_filter.mp hx2).1
  unfold fcnt
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisjF,
    hcard1, hcard2]

/-- 模逆元存在：`gcd(a, n) = 1`、`n > 1` 时有 `u` 使 `(a * u) % n = 1`
（经 `ZMod.unitOfCoprime` 取单位元之逆的代表元）。 -/
theorem exists_mul_mod_eq_one_of_coprime {n a : ℕ} (hn : 1 < n)
    (h : Nat.Coprime a n) : ∃ u, (a * u) % n = 1 := by
  have hNe : NeZero n := ⟨by omega⟩
  have hFact : Fact (1 < n) := ⟨hn⟩
  obtain ⟨U, hU⟩ : ∃ U : (ZMod n)ˣ, (U : ZMod n) = (a : ZMod n) :=
    ⟨ZMod.unitOfCoprime a h, ZMod.coe_unitOfCoprime a h⟩
  refine ⟨(U⁻¹).val.val, ?_⟩
  have h1 : ((a * (U⁻¹).val.val : ℕ) : ZMod n) = 1 := by
    rw [Nat.cast_mul, ZMod.natCast_val, ← hU]
    simpa using Units.mul_inv U
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_one] at h2
  exact h2

/-- 奇数在 mod 5 下的消去：`(2r+1) % 5 = (2c+1) % 5`、`c < 5`
⟹ `r % 5 = c`（25 格逐案）。 -/
theorem eq_of_mod_five_odd {r c : ℕ} (hc : c < 5)
    (h : (2 * r + 1) % 5 = (2 * c + 1) % 5) : r % 5 = c := by
  have e2 : (2 * r + 1) % 5 = (2 * (r % 5) + 1) % 5 := by
    have h1 : 2 * r + 1 = (2 * (r % 5) + 1) + 5 * (2 * (r / 5)) := by
      have h := Nat.div_add_mod r 5
      omega
    rw [h1, Nat.add_mul_mod_self_left]
  rw [e2] at h
  have hr5 : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by
    have := Nat.mod_lt r (by norm_num : 0 < 5)
    omega
  have hc5 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
  rcases hr5 with hρ | hρ | hρ | hρ | hρ <;>
    rcases hc5 with rfl | rfl | rfl | rfl | rfl <;> rw [hρ] at h ⊢ <;> omega

/-- **陪集公式**：`5 ∣ W'`、`gcd(v', W') = 1`、`c < 5` 时，`c`-纤维的
图样类计数等于陪集 `{x < 2W' : x % 10 = a_c}`（`a_c = ((2c+1)v') % 10`）
中坏剩余的个数。双射 `r ↦ ((2r+1)v') % (2W')`：注入力来自
`2W' ∣ 10·v'·Δt ⟹ (W'/5) ∣ Δt` 的消去链；满射按 `v'` 奇偶分案，
用模逆元解同余后（偶支）以 `s / s + W'` 修奇偶。 -/
theorem pcnt_eq_coset {W' v' : ℕ} (h5 : 5 ∣ W') (hcop : Nat.Coprime v' W')
    {c : ℕ} (hc : c < 5) :
    pcnt W' v' c = ((Finset.range (2 * W')).filter
      (fun x => x % 10 = ((2 * c + 1) * v') % 10 ∧ badCond5 (2 * W') x)).card := by
  classical
  rcases Nat.eq_zero_or_pos W' with h0 | hW'pos
  · subst h0
    simp [pcnt, Bpat5]
  obtain ⟨W₅, hW₅⟩ := h5
  have h5 : 5 ∣ W' := ⟨W₅, hW₅⟩
  have hW'10 : 10 ∣ 2 * W' := ⟨W₅, by rw [hW₅]; ring⟩
  have hW'5 : W' / 5 = W₅ := by
    rw [hW₅]
    exact Nat.mul_div_cancel_left W₅ (by norm_num)
  have hcong : ∀ r : ℕ, r % 5 = c →
      ((2 * r + 1) * v') % 10 = ((2 * c + 1) * v') % 10 := by
    intro r hr
    have hrw2 : (2 * r + 1) = (2 * c + 1) + 10 * (r / 5) := by
      have h := Nat.div_add_mod r 5
      omega
    have e : (2 * r + 1) * v' = (2 * c + 1) * v' + 10 * ((r / 5) * v') := by
      rw [hrw2]; ring
    rw [e, Nat.add_mul_mod_self_left]
  have hexp : ∀ r : ℕ, r % 5 = c →
      (2 * r + 1) * v' = (2 * c + 1) * v' + 10 * ((r / 5) * v') := by
    intro r hr
    have hrw2 : (2 * r + 1) = (2 * c + 1) + 10 * (r / 5) := by
      have h := Nat.div_add_mod r 5
      omega
    rw [hrw2]; ring
  have er : ∀ r : ℕ, r % 5 = c → r = c + 5 * (r / 5) := by
    intro r hr
    have h := Nat.div_add_mod r 5
    omega
  have h5' : Nat.Coprime v' 5 := by
    have hdvd : Nat.gcd v' 5 ∣ Nat.gcd v' W' :=
      Nat.dvd_gcd (Nat.gcd_dvd_left v' 5)
        (dvd_trans (Nat.gcd_dvd_right v' 5) h5)
    rw [hcop] at hdvd
    exact Nat.dvd_one.mp hdvd
  unfold pcnt
  refine Finset.card_bij (i := fun r _ => ((2 * r + 1) * v') % (2 * W')) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hrB, hrc⟩ := Finset.mem_filter.mp hr
    rw [mem_Bpat5] at hrB
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_, hrB.2⟩
    rw [Nat.mod_mod_of_dvd _ hW'10]
    exact hcong r hrc
  · intro r₁ hr₁ r₂ hr₂ h
    obtain ⟨hr₁B, hr₁c⟩ := Finset.mem_filter.mp hr₁
    obtain ⟨hr₂B, hr₂c⟩ := Finset.mem_filter.mp hr₂
    rw [mem_Bpat5] at hr₁B hr₂B
    have cancel2 : ∀ {a b : ℕ}, 2 * a ∣ 2 * b → a ∣ b := by
      intro a b h
      obtain ⟨k, hk⟩ := h
      exact ⟨k, Nat.mul_left_cancel (by norm_num : 0 < 2) (by rw [hk]; ring)⟩
    have cancel5 : ∀ {a b : ℕ}, 5 * a ∣ 5 * b → a ∣ b := by
      intro a b h
      obtain ⟨k, hk⟩ := h
      exact ⟨k, Nat.mul_left_cancel (by norm_num : 0 < 5) (by rw [hk]; ring)⟩
    have key : ∀ a b : ℕ, a % 5 = c → b % 5 = c → a < W' → b < W' →
        ((2 * a + 1) * v') % (2 * W') = ((2 * b + 1) * v') % (2 * W') →
        a / 5 ≤ b / 5 → a = b := by
      intro a b hac hbc haW hbW hab hle
      rw [hexp a hac, hexp b hbc] at hab
      have hME : (10 * ((a / 5) * v')) ≡ (10 * ((b / 5) * v')) [MOD 2 * W'] :=
        Nat.ModEq.add_left_cancel' _ hab
      have hle2 : (a / 5) * v' ≤ (b / 5) * v' := Nat.mul_le_mul_right v' hle
      have hle3 : 10 * ((a / 5) * v') ≤ 10 * ((b / 5) * v') :=
        Nat.mul_le_mul_left 10 hle2
      have hdvd : 2 * W' ∣ 10 * ((b / 5) * v') - 10 * ((a / 5) * v') :=
        (Nat.modEq_iff_dvd' hle3).mp hME
      have hsub : 10 * ((b / 5) * v') - 10 * ((a / 5) * v')
          = 10 * v' * (b / 5 - a / 5) := by
        have a1 : 10 * ((b / 5) * v') = (10 * v') * (b / 5) := by ring
        have a2 : 10 * ((a / 5) * v') = (10 * v') * (a / 5) := by ring
        rw [a1, a2, ← Nat.mul_sub_left_distrib]
      rw [hsub] at hdvd
      have hdvd2 : W' ∣ 5 * v' * (b / 5 - a / 5) := by
        have e : 10 * v' * (b / 5 - a / 5) = 2 * (5 * v' * (b / 5 - a / 5)) := by ring
        rw [e] at hdvd
        exact cancel2 hdvd
      have hdvd3 : W' ∣ 5 * (b / 5 - a / 5) := by
        have e : 5 * v' * (b / 5 - a / 5) = v' * (5 * (b / 5 - a / 5)) := by ring
        rw [e] at hdvd2
        exact hcop.symm.dvd_of_dvd_mul_left hdvd2
      have hdvd4 : W' / 5 ∣ (b / 5 - a / 5) := by
        have e : W' = 5 * (W' / 5) := by
          rw [hW'5]
          exact hW₅
        rw [e] at hdvd3
        exact cancel5 hdvd3
      have hΔ : b / 5 - a / 5 < W' / 5 := by
        have h2 : b / 5 < W' / 5 := by
          rw [hW'5]
          omega
        omega
      have hΔ0 : b / 5 - a / 5 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd4 hΔ
      have ea := er a hac
      have eb := er b hbc
      omega
    rcases le_total (r₁ / 5) (r₂ / 5) with hle | hle
    · exact key r₁ r₂ hr₁c hr₂c hr₁B.1 hr₂B.1 h hle
    · exact (key r₂ r₁ hr₂c hr₁c hr₂B.1 hr₁B.1 h.symm hle).symm
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxlt, hxmod, hxbad⟩ := hx
    rcases Nat.even_or_odd v' with hev | hodd
    · -- v' 偶支：W' 奇，约化到模 W' 解同余，s / s + W' 修奇偶
      obtain ⟨w, hw⟩ := hev
      have hv' : v' = 2 * w := by omega
      have hW'odd : Odd W' := by
        rcases Nat.even_or_odd W' with he | ho
        · exfalso
          obtain ⟨a, ha⟩ := he
          have h2dvd : 2 ∣ Nat.gcd v' W' :=
            Nat.dvd_gcd ⟨w, by omega⟩ ⟨a, by omega⟩
          rw [hcop] at h2dvd
          omega
        · exact ho
      have hwcop : Nat.Coprime w W' :=
        hcop.coprime_dvd_left ⟨2, by rw [hv']; ring⟩
      have hwcop5 : Nat.Coprime w 5 := by
        have hdvd : Nat.gcd w 5 ∣ Nat.gcd w W' :=
          Nat.dvd_gcd (Nat.gcd_dvd_left w 5)
            (dvd_trans (Nat.gcd_dvd_right w 5) h5)
        rw [hwcop] at hdvd
        exact Nat.dvd_one.mp hdvd
      obtain ⟨u, hu⟩ := exists_mul_mod_eq_one_of_coprime (n := W') (a := w)
        (by omega) hwcop
      have hxev : Even x := by
        have ha2 : (((2 * c + 1) * v') % 10) % 2 = 0 := by
          have e1 : (((2 * c + 1) * v') % 10) % 2 = ((2 * c + 1) * v') % 2 :=
            Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 10)
          have e2 : ((2 * c + 1) * v') % 2 = 0 := by
            have e : (2 * c + 1) * v' = 2 * ((2 * c + 1) * w) := by rw [hv']; ring
            rw [e]
            omega
          rw [e1, e2]
        have hx2 : x % 2 = 0 := by
          have e1 : x % 2 = (x % 10) % 2 :=
            (Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 10)).symm
          rw [e1, hxmod, ha2]
        exact even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hx2)
      obtain ⟨y, hy⟩ : ∃ y, x = 2 * y := ⟨x / 2, by
        have hx2 : x % 2 = 0 := Nat.even_iff.mp hxev
        have h := Nat.div_add_mod x 2
        omega⟩
      have hylt : y < W' := by omega
      set s := (y * u) % W' with hs
      have hslt : s < W' := Nat.mod_lt _ hW'pos
      have hswW : (s * w) % W' = y % W' := by
        have e1 : s * w ≡ (y * u) * w [MOD W'] := (Nat.mod_modEq _ _).mul_right w
        have e3 : (y * u) * w ≡ y * 1 [MOD W'] := by
          have h3 : y * (w * u) ≡ y * 1 [MOD W'] := by
            apply Nat.ModEq.mul_left
            show (w * u) % W' = 1 % W'
            rw [hu, Nat.mod_eq_of_lt (by omega : 1 < W')]
          have e2 : (y * u) * w = y * (w * u) := by ring
          rwa [e2]
        have e4 : (s * w) % W' = (y * 1) % W' := e1.trans e3
        rwa [Nat.mul_one] at e4
      have hs5 : s % 5 = (2 * c + 1) % 5 := by
        have hsw : (s * w) % 5 = ((2 * c + 1) * w) % 5 := by
          have d1 : (s * w) % 5 = ((s * w) % W') % 5 :=
            (Nat.mod_mod_of_dvd _ h5).symm
          have d2 : ((2 * c + 1) * w) % 5 = (y % W') % 5 := by
            have hx5 : x % 5 = ((2 * c + 1) * v') % 5 := by
              have e1 : x % 5 = (x % 10) % 5 :=
                (Nat.mod_mod_of_dvd x (by norm_num : 5 ∣ 10)).symm
              have e2 : (((2 * c + 1) * v') % 10) % 5 = ((2 * c + 1) * v') % 5 :=
                Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 10)
              rw [e1, hxmod, e2]
            have hcan : y ≡ (2 * c + 1) * w [MOD 5] :=
              modEq_cancel_of_coprime (by norm_num) (show Nat.Coprime 2 5 from by decide) (by
                show (2 * y) % 5 = (2 * ((2 * c + 1) * w)) % 5
                have e : 2 * ((2 * c + 1) * w) = (2 * c + 1) * v' := by rw [hv']; ring
                rw [e, ← hy]
                exact hx5)
            have hy5 : y % 5 = ((2 * c + 1) * w) % 5 := hcan
            have e1 : y % 5 = (y % W') % 5 := (Nat.mod_mod_of_dvd y h5).symm
            rw [e1] at hy5
            exact hy5.symm
          rw [d1, hswW, d2]
        have hcan : s ≡ (2 * c + 1) [MOD 5] :=
          modEq_cancel_of_coprime (by norm_num) hwcop5 (by
            show (w * s) % 5 = (w * (2 * c + 1)) % 5
            rw [Nat.mul_comm w s, Nat.mul_comm w (2 * c + 1)]
            exact hsw)
        exact hcan
      set s' := (if Odd s then s else s + W') with hs'
      have hs'W : s' % W' = s % W' := by
        by_cases hodd : Odd s
        · rw [hs', if_pos hodd]
        · rw [hs', if_neg hodd, show s + W' = s + W' * 1 from by ring,
            Nat.add_mul_mod_self_left]
      have hs'5 : s' % 5 = (2 * c + 1) % 5 := by
        by_cases hodd : Odd s
        · rw [hs', if_pos hodd]
          exact hs5
        · rw [hs', if_neg hodd]
          have e1 : (s + W') % 5 = s % 5 := by
            obtain ⟨W₅', hW₅'⟩ := h5
            rw [hW₅']
            omega
          rw [e1]
          exact hs5
      have hs'lt : s' < 2 * W' := by
        by_cases hodd : Odd s
        · rw [hs', if_pos hodd]
          omega
        · rw [hs', if_neg hodd]
          omega
      obtain ⟨r, hr'⟩ : ∃ r, s' = 2 * r + 1 := by
        by_cases hodd : Odd s
        · rw [hs', if_pos hodd]
          exact hodd
        · rw [hs', if_neg hodd]
          have hseven : Even s := Nat.not_odd_iff_even.mp hodd
          obtain ⟨k, hk⟩ := hseven
          obtain ⟨k2, hk2⟩ := hW'odd
          exact ⟨k + k2, by omega⟩
      have hφ : ((2 * r + 1) * v') % (2 * W') = x := by
        have e1 : (2 * r + 1) * v' = 2 * (s' * w) := by rw [← hr', hv']; ring
        have e2 : (s' * w) % W' = y := by
          have h1 : s' * w ≡ s * w [MOD W'] := by
            show (s' * w) % W' = (s * w) % W'
            rw [Nat.mul_mod, hs'W, ← Nat.mul_mod]
          have e3 : (s' * w) % W' = (s * w) % W' := h1
          rw [e3, hswW, Nat.mod_eq_of_lt hylt]
        rw [e1, Nat.mul_mod_mul_left, e2, ← hy]
      refine ⟨r, ?_, hφ⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_Bpat5]
        exact ⟨by omega, by rw [hφ]; exact hxbad⟩
      · have hmod5 : (2 * r + 1) % 5 = (2 * c + 1) % 5 := by
          rw [← hr']
          exact hs'5
        exact eq_of_mod_five_odd hc hmod5
    · -- v' 奇支：模 2W' 可逆，直接解同余
      have hcop2 : Nat.Coprime v' (2 * W') := by
        rw [Nat.coprime_mul_iff_right]
        refine ⟨?_, hcop⟩
        rw [Nat.coprime_comm, (Nat.prime_two).coprime_iff_not_dvd]
        intro hdvd
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
      obtain ⟨u, hu⟩ := exists_mul_mod_eq_one_of_coprime (n := 2 * W') (a := v')
        (by omega) hcop2
      set σ := (x * u) % (2 * W') with hσ
      have hσlt : σ < 2 * W' := Nat.mod_lt _ (by omega)
      have huodd : Odd u := by
        have h2 := Nat.div_add_mod (v' * u) (2 * W')
        rw [hu] at h2
        have h3 : (2 * W') * ((v' * u) / (2 * W'))
            = 2 * (W' * ((v' * u) / (2 * W'))) := by ring
        have hodd2 : Odd (v' * u) := ⟨W' * ((v' * u) / (2 * W')), by omega⟩
        exact (Nat.odd_mul.mp hodd2).2
      have hxodd : Odd x := by
        have ha2 : ((2 * c + 1) * v') % 2 = 1 := by
          have hodd3 : Odd ((2 * c + 1) * v') := (show Odd (2 * c + 1) from ⟨c, rfl⟩).mul hodd
          exact Nat.odd_iff.mp hodd3
        have hx2 : x % 2 = 1 := by
          have e1 : x % 2 = (x % 10) % 2 :=
            (Nat.mod_mod_of_dvd x (by norm_num : 2 ∣ 10)).symm
          have e2 : ((2 * c + 1) * v') % 2 = (((2 * c + 1) * v') % 10) % 2 :=
            (Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 10)).symm
          rw [e1, hxmod, ← e2, ha2]
        exact Nat.odd_iff.mpr hx2
      have hσodd : Odd σ := by
        have e1 : σ % 2 = (x * u) % 2 :=
          Nat.mod_mod_of_dvd _ (dvd_mul_right 2 W')
        have e2 : (x * u) % 2 = 1 := Nat.odd_iff.mp (hxodd.mul huodd)
        exact Nat.odd_iff.mpr (by rw [e1, e2])
      obtain ⟨r, hrσ⟩ := hσodd
      have hφ : ((2 * r + 1) * v') % (2 * W') = x := by
        have e1 : (2 * r + 1) * v' = σ * v' := by rw [hrσ]
        have e3 : (σ * v') % (2 * W') = ((x * u) * v') % (2 * W') := by
          have h1 : σ * v' ≡ (x * u) * v' [MOD 2 * W'] := by
            have h2 : σ ≡ (x * u) [MOD 2 * W'] := Nat.mod_modEq _ _
            exact h2.mul_right v'
          exact h1
        have e4 : (x * u) * v' = x * (v' * u) := by ring
        rw [e1, e3, e4, Nat.mul_mod, hu, Nat.mul_one, Nat.mod_mod,
          Nat.mod_eq_of_lt hxlt]
      refine ⟨r, ?_, hφ⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_Bpat5]
        exact ⟨by omega, by rw [hφ]; exact hxbad⟩
      · have hmod5 : (2 * r + 1) % 5 = (2 * c + 1) % 5 := by
          have hφ' : (σ * v') % (2 * W') = x := by
            rw [hrσ]
            exact hφ
          have hcop10 : Nat.Coprime v' 10 := by
            rw [show (10 : ℕ) = 2 * 5 from by norm_num, Nat.coprime_mul_iff_right]
            exact ⟨by
              rw [Nat.coprime_comm, (Nat.prime_two).coprime_iff_not_dvd]
              intro hdvd
              exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd), h5'⟩
          have h10 : σ % 10 = (2 * c + 1) % 10 :=
            modEq_cancel_of_coprime (by norm_num) hcop10 (by
              show (v' * σ) % 10 = (v' * (2 * c + 1)) % 10
              rw [Nat.mul_comm v' σ, Nat.mul_comm v' (2 * c + 1)]
              have e2 : (σ * v') % 10 = ((σ * v') % (2 * W')) % 10 :=
                (Nat.mod_mod_of_dvd _ hW'10).symm
              rw [e2, hφ']
              exact hxmod)
          have d1 : (2 * r + 1) % 5 = ((2 * r + 1) % 10) % 5 :=
            (Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 10)).symm
          have d2 : (2 * c + 1) % 5 = ((2 * c + 1) % 10) % 5 :=
            (Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 10)).symm
          rw [d1, d2, ← hrσ, h10]
        exact eq_of_mod_five_odd hc hmod5


/-- 坏条件在 `2W'` 上的窗口刻画：`x < 2W'`、`5 ∣ W'` 时
`badCond5 (2W') x ↔ x < 2(W'/5) ∨ 2W' − 2(W'/5) < x`。 -/
theorem badCond5_two_mul_iff {W' x : ℕ} (h5 : 5 ∣ W') (hx : x < 2 * W') :
    badCond5 (2 * W') x ↔ x < 2 * (W' / 5) ∨ 2 * W' - 2 * (W' / 5) < x := by
  obtain ⟨W₅, hW₅⟩ := h5
  have hdiv : W' / 5 = W₅ := by rw [hW₅, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hdiv, hW₅]
  unfold badCond5
  omega

/-- **反射分解**（陪集层）：`a < 10` 时陪集中坏剩余计数加 `a = 0`
修正等于两窗口的纯剩余计数之和：低窗 `[0, 2(W'/5))` 全坏，高窗经
`x ↦ 2W' − x` 反射到低窗（`y = 0` 的像 `x = 2W'` 不可达，故修正）。 -/
theorem coset_card_reflect {W' : ℕ} (h5 : 5 ∣ W') (hW' : 0 < W')
    {a : ℕ} (ha : a < 10) :
    ((Finset.range (2 * W')).filter
        (fun x => x % 10 = a ∧ badCond5 (2 * W') x)).card
      + (if a = 0 then 1 else 0)
    = fcnt (2 * (W' / 5)) a + fcnt (2 * (W' / 5)) ((10 - a) % 10) := by
  classical
  obtain ⟨W₅, hW₅⟩ := h5
  have h5 : 5 ∣ W' := ⟨W₅, hW₅⟩
  have hdiv : W' / 5 = W₅ := by rw [hW₅, Nat.mul_div_cancel_left _ (by norm_num)]
  have hW₅pos : 0 < W₅ := by omega
  have hset : (Finset.range (2 * W')).filter
        (fun x => x % 10 = a ∧ badCond5 (2 * W') x)
      = (Finset.range (2 * W₅)).filter (fun x => x % 10 = a)
        ∪ (Finset.range (2 * W')).filter
          (fun x => x % 10 = a ∧ 2 * W' - 2 * W₅ < x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro ⟨hxlt, hxa, hxbad⟩
      rw [badCond5_two_mul_iff h5 hxlt, hdiv] at hxbad
      rcases hxbad with h | h
      · exact Or.inl ⟨h, hxa⟩
      · exact Or.inr ⟨hxlt, hxa, h⟩
    · rintro (⟨hxlt, hxa⟩ | ⟨hxlt, hxa, hxhi⟩)
      · refine ⟨by omega, hxa, ?_⟩
        rw [badCond5_two_mul_iff h5 (by omega), hdiv]
        exact Or.inl hxlt
      · refine ⟨hxlt, hxa, ?_⟩
        rw [badCond5_two_mul_iff h5 hxlt, hdiv]
        exact Or.inr hxhi
  have hC : ((Finset.range (2 * W')).filter
        (fun x => x % 10 = a ∧ badCond5 (2 * W') x)).card
      = fcnt (2 * W₅) a
        + ((Finset.range (2 * W')).filter
            (fun x => x % 10 = a ∧ 2 * W' - 2 * W₅ < x)).card := by
    rw [hset, Finset.card_union_of_disjoint]
    · rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range] at hx1 hx2
      omega
  have hhigh : ((Finset.range (2 * W')).filter
        (fun x => x % 10 = a ∧ 2 * W' - 2 * W₅ < x)).card
      = ((Finset.range (2 * W₅)).filter
          (fun y => y % 10 = (10 - a) % 10 ∧ y ≠ 0)).card := by
    refine Finset.card_bij (i := fun x _ => 2 * W' - x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
      obtain ⟨hxlt, hxa, hxhi⟩ := hx
      refine ⟨by omega, ?_, by omega⟩
      have h1 : ((2 * W' - x) + x) % 10 = 0 := by
        rw [Nat.sub_add_cancel (by omega : x ≤ 2 * W'), hW₅]
        omega
      have h2 : ((2 * W' - x) + x) % 10
          = ((2 * W' - x) % 10 + x % 10) % 10 := by
        rw [Nat.add_mod]
      rw [h1, hxa] at h2
      have hlt : (2 * W' - x) % 10 < 10 := Nat.mod_lt _ (by norm_num)
      omega
    · intro x₁ hx₁ x₂ hx₂ h
      simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy
      obtain ⟨hylt, hyb, hyne⟩ := hy
      refine ⟨2 * W' - y, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, by omega⟩
      have h1 : ((2 * W' - y) + y) % 10 = 0 := by
        rw [Nat.sub_add_cancel (by omega : y ≤ 2 * W'), hW₅]
        omega
      have h2 : ((2 * W' - y) + y) % 10
          = ((2 * W' - y) % 10 + y % 10) % 10 := by
        rw [Nat.add_mod]
      rw [h1, hyb] at h2
      have hlt : (2 * W' - y) % 10 < 10 := Nat.mod_lt _ (by norm_num)
      omega
  have hwin : ((Finset.range (2 * W₅)).filter
        (fun y => y % 10 = (10 - a) % 10 ∧ y ≠ 0)).card
      + (if a = 0 then 1 else 0) = fcnt (2 * W₅) ((10 - a) % 10) := by
    by_cases ha0 : a = 0
    · have hb : (10 - a) % 10 = 0 := by rw [ha0]
      have hmem : 0 ∈ (Finset.range (2 * W₅)).filter (fun y => y % 10 = 0) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by norm_num⟩
      have hcard : 0 < ((Finset.range (2 * W₅)).filter
          (fun y => y % 10 = 0)).card :=
        Finset.card_pos.mpr ⟨0, hmem⟩
      rw [if_pos ha0, hb]
      unfold fcnt
      rw [← Finset.filter_filter, Finset.filter_ne',
        Finset.card_erase_of_mem hmem]
      omega
    · have hb : (10 - a) % 10 ≠ 0 := by
        have h1 : (10 - a) % 10 = 10 - a := Nat.mod_eq_of_lt (by omega)
        omega
      have h0mem : (0 : ℕ) ∉ (Finset.range (2 * W₅)).filter
          (fun y => y % 10 = (10 - a) % 10) := by
        intro hmem
        rw [Finset.mem_filter] at hmem
        have h2 : (0 : ℕ) % 10 = (10 - a) % 10 := hmem.2
        simp only [Nat.zero_mod] at h2
        exact hb h2.symm
      rw [if_neg ha0]
      unfold fcnt
      rw [← Finset.filter_filter, Finset.filter_ne',
        Finset.erase_eq_self.mpr h0mem]
      omega
  rw [hdiv]
  omega

/-- **陪集公式 + 反射分解**：`pcnt` 用两窗口纯剩余计数表达。 -/
theorem pcnt_eq_reflect {W' v' : ℕ} (h5 : 5 ∣ W') (hW' : 0 < W')
    (hcop : Nat.Coprime v' W') {c : ℕ} (hc : c < 5) :
    pcnt W' v' c + (if ((2 * c + 1) * v') % 10 = 0 then 1 else 0)
      = fcnt (2 * (W' / 5)) (((2 * c + 1) * v') % 10)
        + fcnt (2 * (W' / 5)) ((10 - ((2 * c + 1) * v') % 10) % 10) := by
  rw [pcnt_eq_coset h5 hcop hc]
  exact coset_card_reflect h5 hW' (Nat.mod_lt _ (by norm_num))

/-- 五情形有限核查：同奇偶的两陪集代表 `a₁, a₂ < 10`、`s ∈ {0,2,4,6,8}`
时窗口指示和 `G(a, s) = [a<s] + [(−a)%10<s]` 满足
`G(a₁,s) + [a₂=0] ≤ G(a₂,s) + [a₁=0] + 1`（500 格逐案）。 -/
theorem G_le {a₁ a₂ : ℕ} (h1 : a₁ < 10) (h2 : a₂ < 10) (hp : a₁ % 2 = a₂ % 2)
    {s : ℕ} (hs : s = 0 ∨ s = 2 ∨ s = 4 ∨ s = 6 ∨ s = 8) :
    (if a₁ < s then 1 else 0) + (if (10 - a₁) % 10 < s then 1 else 0)
      + (if a₂ = 0 then 1 else 0)
    ≤ (if a₂ < s then 1 else 0) + (if (10 - a₂) % 10 < s then 1 else 0)
      + (if a₁ = 0 then 1 else 0) + 1 := by
  interval_cases a₁ <;> interval_cases a₂ <;>
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> first | omega | decide

/-- **散布 ≤ 1**：任意两类的图样类计数差至多 1。 -/
theorem pcnt_le_succ {W' v' : ℕ} (h5 : 5 ∣ W') (hW' : 0 < W')
    (hcop : Nat.Coprime v' W') {c₁ c₂ : ℕ} (hc₁ : c₁ < 5) (hc₂ : c₂ < 5) :
    pcnt W' v' c₁ ≤ pcnt W' v' c₂ + 1 := by
  obtain ⟨W₅, hW₅⟩ := h5
  have h5 : 5 ∣ W' := ⟨W₅, hW₅⟩
  have hdiv : W' / 5 = W₅ := by rw [hW₅, Nat.mul_div_cancel_left _ (by norm_num)]
  have hpar : ((2 * c₁ + 1) * v') % 10 % 2 = ((2 * c₂ + 1) * v') % 10 % 2 := by
    have e : ∀ c : ℕ, ((2 * c + 1) * v') % 10 % 2 = v' % 2 := by
      intro c
      have e1 : ((2 * c + 1) * v') % 10 % 2 = ((2 * c + 1) * v') % 2 :=
        Nat.mod_mod_of_dvd _ (by norm_num : 2 ∣ 10)
      have e2 : (2 * c + 1) * v' = v' + 2 * (c * v') := by ring
      rw [e1, e2, Nat.add_mul_mod_self_left]
    rw [e c₁, e c₂]
  have hr₁ := pcnt_eq_reflect h5 hW' hcop hc₁
  have hr₂ := pcnt_eq_reflect h5 hW' hcop hc₂
  have hN : 2 * (W' / 5) = 10 * (W₅ / 5) + 2 * (W₅ % 5) := by
    rw [hdiv]
    have h := Nat.div_add_mod W₅ 5
    omega
  rw [hN, fcnt_eq (by omega : 2 * (W₅ % 5) ≤ 10) (Nat.mod_lt _ (by norm_num)),
    fcnt_eq (by omega : 2 * (W₅ % 5) ≤ 10) (Nat.mod_lt _ (by norm_num))] at hr₁
  rw [hN, fcnt_eq (by omega : 2 * (W₅ % 5) ≤ 10) (Nat.mod_lt _ (by norm_num)),
    fcnt_eq (by omega : 2 * (W₅ % 5) ≤ 10) (Nat.mod_lt _ (by norm_num))] at hr₂
  have hG := G_le (a₁ := ((2 * c₁ + 1) * v') % 10)
    (a₂ := ((2 * c₂ + 1) * v') % 10) (Nat.mod_lt _ (by norm_num))
    (Nat.mod_lt _ (by norm_num)) hpar (s := 2 * (W₅ % 5)) (by omega)
  omega

/-- **带界 ≤ 4（L1 落地）**：`5 ∣ W'`、`W' > 0`、`gcd(v', W') = 1`、
`c < 5` 时 `|5·pcnt(c) − B5| ≤ 4`（双边 ≤ 形式）。 -/
theorem pattern_class_band {W' v' : ℕ} (h5 : 5 ∣ W') (hW' : 0 < W')
    (hcop : Nat.Coprime v' W') {c : ℕ} (hc : c < 5) :
    5 * pcnt W' v' c ≤ (Bpat5 W' v').card + 4
    ∧ (Bpat5 W' v').card ≤ 5 * pcnt W' v' c + 4 := by
  have hsum := bpat5_card_eq_sum_pcnt W' v'
  have hif : ∑ c' ∈ Finset.range 5, (if c' = c then (0 : ℕ) else 1) = 4 := by
    have h1 : ∑ c' ∈ Finset.range 5, (if c' = c then (0 : ℕ) else 1)
        = ((Finset.range 5).filter (fun c' => c' ≠ c)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro c' _
      by_cases h : c' = c <;> simp [h]
    rw [h1, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_range.mpr hc),
      Finset.card_range]
  constructor
  · have hspread : ∀ c' ∈ Finset.range 5,
        pcnt W' v' c ≤ pcnt W' v' c' + (if c' = c then 0 else 1) := by
      intro c' hc'
      rw [Finset.mem_range] at hc'
      by_cases hcc : c' = c
      · rw [if_pos hcc, hcc, Nat.add_zero]
      · rw [if_neg hcc]
        exact pcnt_le_succ h5 hW' hcop hc hc'
    have e1 : 5 * pcnt W' v' c
        = ∑ c' ∈ Finset.range 5, pcnt W' v' c := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [e1]
    calc ∑ c' ∈ Finset.range 5, pcnt W' v' c
        ≤ ∑ c' ∈ Finset.range 5,
            (pcnt W' v' c' + (if c' = c then 0 else 1)) :=
          Finset.sum_le_sum hspread
      _ = (Bpat5 W' v').card + 4 := by
          rw [Finset.sum_add_distrib, ← hsum, hif]
  · have hspread : ∀ c' ∈ Finset.range 5,
        pcnt W' v' c' ≤ pcnt W' v' c + (if c' = c then 0 else 1) := by
      intro c' hc'
      rw [Finset.mem_range] at hc'
      by_cases hcc : c' = c
      · rw [if_pos hcc, hcc, Nat.add_zero]
      · rw [if_neg hcc]
        exact pcnt_le_succ h5 hW' hcop hc' hc
    have e1 : 5 * pcnt W' v' c
        = ∑ c' ∈ Finset.range 5, pcnt W' v' c := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hsum]
    calc ∑ c' ∈ Finset.range 5, pcnt W' v' c'
        ≤ ∑ c' ∈ Finset.range 5,
            (pcnt W' v' c + (if c' = c then 0 else 1)) :=
          Finset.sum_le_sum hspread
      _ = 5 * pcnt W' v' c + 4 := by
          rw [Finset.sum_add_distrib, ← e1, hif]

end LonelyRunner
