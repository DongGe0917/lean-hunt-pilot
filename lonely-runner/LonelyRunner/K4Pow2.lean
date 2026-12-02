/-
# Lonely Runner — k=4 支 (iii)：V2 族的 2 进估值筛关闭（里程碑 32）

对应进展-32.md。支 (iii) P-C 残余的最后一族
`V2 = {W₀ = 2^a · s : a ≥ 4, s 奇, 5 ∣ s}`：
奇截面机器（K4Sect/K4Descent）在 p = 2 处结构性失效
（截面点 `(p(2r+1)−1)/2` 非整、classP 2 W = ∅，见进展-32 §1），
全偶半化在原始构型上空真（§2）。本文件改用失败方程上的
**2 进估值筛**（纯算术）：层 `2^a` 上每杀手的贡献
`gcd(v, 2^a) · e5Of (2^a) v` 由 F14 分类表按
`β = v₂(W')`（`W' = 2^a / gcd = 2^β`）完全钉死——
β ≤ 3 时贡献是「大值」`∈ {3·2^a, −2^(a+1), 2^(a−1)}`，
β ≥ 4 时 `|贡献| ≤ 2^(a−2)`。失败方程 `Σ = −2^a` 经
大/小计数（`pow2_arith`，omega 核查）迫使三杀手皆大值，
故 βᵢ ≤ 3、`gcd` 皆偶、杀手皆偶，与原始性矛盾。
装配：纯 2 幂层 `no_primitive_disjoint_cover_pow2` +
奇下降（M30）得 `no_primitive_disjoint_cover_pow2_mul_odd`
（一切奇数倍，含 V2 族）。假设 (ii) 未使用。
-/

import LonelyRunner.K4Descent
import LonelyRunner.K4Main

namespace LonelyRunner

open Finset

/-- **F14 奇表推论**：`v'` 奇时 `|e5Of W v| ≤ 4`
（奇表十种取值 `∈ {0, −2, −4, 4, 2}` 直接读出）。 -/
theorem e5Of_abs_le_four_of_odd {W v : ℕ} (hW : 0 < W)
    (hv : Odd (v / v.gcd W)) : |e5Of W v| ≤ 4 := by
  have ht := e5Of_odd_table hW hv
  rcases ht with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num

/-- **2 进贡献分类（单杀手）**：层 `W = 2^a`（`a ≥ 4`），
记 `W' = W / gcd(v, W) = 2^β`。则 `β ≤ a`、`gcd(v, W) = 2^(a−β)`，
且贡献 `X = gcd(v, W) · e5Of W v` 满足：`β ≤ 3` 时
`X ∈ {3·2^a, −2^(a+1), 2^(a−1)}`；`β ≥ 4` 时 `|X| ≤ 2^(a−2)`。 -/
theorem pow2_killer_cases {a : ℕ} (ha : 4 ≤ a) (v : ℕ) :
    ∃ β : ℕ, β ≤ a ∧ (2^a) / v.gcd (2^a) = 2^β ∧ v.gcd (2^a) = 2^(a - β) ∧
      ((β ≤ 3 ∧ ((v.gcd (2^a) : ℤ) * e5Of (2^a) v = 3 * (2:ℤ)^a
          ∨ (v.gcd (2^a) : ℤ) * e5Of (2^a) v = -(2:ℤ)^(a + 1)
          ∨ (v.gcd (2^a) : ℤ) * e5Of (2^a) v = (2:ℤ)^(a - 1)))
       ∨ (4 ≤ β ∧ |(v.gcd (2^a) : ℤ) * e5Of (2^a) v| ≤ (2:ℤ)^(a - 2))) := by
  have hW : 0 < (2:ℕ)^a := pow_pos (by norm_num) a
  have hgpos : 0 < v.gcd (2^a) := Nat.gcd_pos_of_pos_right v hW
  have hmul0 : v.gcd (2^a) * ((2^a) / v.gcd (2^a)) = 2^a :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v (2^a))
  have hW'dvd : (2^a) / v.gcd (2^a) ∣ 2^a :=
    ⟨v.gcd (2^a), by rw [Nat.mul_comm]; exact hmul0.symm⟩
  obtain ⟨β, hβle, hW'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hW'dvd
  rw [hW'] at hmul0
  have hpow : (2:ℕ)^(a - β) * 2^β = 2^a := by
    rw [← pow_add, Nat.sub_add_cancel hβle]
  have hg : v.gcd (2^a) = 2^(a - β) :=
    mul_right_cancel₀ (pow_ne_zero β (by norm_num)) (hmul0.trans hpow.symm)
  have hcop : Nat.Coprime (v / v.gcd (2^a)) (2^β) := by
    have h := Nat.coprime_div_gcd_div_gcd (n := 2^a) (m := v) hgpos
    rwa [hW'] at h
  have hv'odd : 1 ≤ β → Odd (v / v.gcd (2^a)) := by
    intro hβ1
    rcases Nat.even_or_odd (v / v.gcd (2^a)) with hev | hodd
    · exfalso
      have h2gcd : 2 ∣ Nat.gcd (v / v.gcd (2^a)) (2^β) :=
        Nat.dvd_gcd (even_iff_two_dvd.mp hev) (dvd_pow (dvd_refl 2) (by omega))
      have h1 : Nat.gcd (v / v.gcd (2^a)) (2^β) = 1 := hcop
      rw [h1] at h2gcd
      exact (by decide : ¬ (2:ℕ) ∣ 1) h2gcd
    · exact hodd
  refine ⟨β, hβle, hW', hg, ?_⟩
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 ∨ 4 ≤ β)
    with rfl | rfl | rfl | rfl | hβ4
  · -- β = 0：W' = 1，g = 2^a；按 v' 奇偶用 F14 两表
    left
    refine ⟨by norm_num, ?_⟩
    rw [Nat.sub_zero] at hg
    rcases Nat.even_or_odd (v / v.gcd (2^a)) with hev | hodd
    · have ht := e5Of_even_table hW hev
      rw [hW'] at ht
      have he : e5Of (2^a) v = 3 := by omega
      exact Or.inl (by rw [hg, he]; push_cast; ring)
    · have ht := e5Of_odd_table hW hodd
      rw [hW'] at ht
      have he : e5Of (2^a) v = -2 := by omega
      refine Or.inr (Or.inl ?_)
      rw [hg, he]; push_cast; rw [pow_succ]; ring
  · -- β = 1：W' = 2，e = −4，g = 2^(a−1)，X = −2^(a+1)
    left
    refine ⟨by norm_num, ?_⟩
    have ht := e5Of_odd_table hW (hv'odd (by norm_num))
    rw [hW'] at ht
    have he : e5Of (2^a) v = -4 := by omega
    refine Or.inr (Or.inl ?_)
    have h2 : (2:ℤ)^(a + 1) = (2:ℤ)^(a - 1) * 4 := by
      have e : a + 1 = (a - 1) + 2 := by omega
      rw [e, pow_add]; norm_num
    rw [hg, he]; push_cast; rw [h2]; ring
  · -- β = 2：W' = 4，e = 2，g = 2^(a−2)，X = 2^(a−1)
    left
    refine ⟨by norm_num, ?_⟩
    have ht := e5Of_odd_table hW (hv'odd (by norm_num))
    rw [hW'] at ht
    have he : e5Of (2^a) v = 2 := by omega
    refine Or.inr (Or.inr ?_)
    rw [hg, he]; push_cast
    rw [show a - 1 = (a - 2) + 1 by omega, pow_succ]
  · -- β = 3：W' = 8，e = 4，g = 2^(a−3)，X = 2^(a−1)
    left
    refine ⟨by norm_num, ?_⟩
    have ht := e5Of_odd_table hW (hv'odd (by norm_num))
    rw [hW'] at ht
    have he : e5Of (2^a) v = 4 := by omega
    refine Or.inr (Or.inr ?_)
    rw [hg, he]; push_cast
    rw [show a - 1 = (a - 3) + 2 by omega, pow_add]; norm_num
  · -- β ≥ 4：|e| ≤ 4（F14 奇表），g = 2^(a−β) ≤ 2^(a−4)，|X| ≤ 2^(a−2)
    right
    refine ⟨hβ4, ?_⟩
    have he4 : |e5Of (2^a) v| ≤ 4 := e5Of_abs_le_four_of_odd hW (hv'odd (by omega))
    have hgcast : ((v.gcd (2^a) : ℕ) : ℤ) = (2:ℤ)^(a - β) := by exact_mod_cast hg
    calc |(v.gcd (2^a) : ℤ) * e5Of (2^a) v|
        = (v.gcd (2^a) : ℤ) * |e5Of (2^a) v| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (2:ℤ)^(a - β) * 4 := by
          rw [hgcast]
          exact mul_le_mul_of_nonneg_left he4 (by positivity)
      _ ≤ (2:ℤ)^(a - 4) * 4 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (2:ℤ)^(a - 2) := by
          rw [show a - 2 = (a - 4) + 2 by omega, pow_add]; norm_num

/-- **2 进算术分类引理**：三项之和 `= −2^a`（`a ≥ 4`），每项或为
大值 `∈ {3·2^a, −2^(a+1), 2^(a−1)}`、或 `|·| ≤ 2^(a−2)`，
则三项全是大值。以 `P = 2^(a−3)` 为单位的大/小计数，
全程线性、由 `omega` 核查。 -/
theorem pow2_arith {a : ℕ} (ha : 4 ≤ a) {x y z : ℤ}
    (hsum : x + y + z = -((2:ℤ)^a))
    (hx : x = 3 * (2:ℤ)^a ∨ x = -(2:ℤ)^(a + 1) ∨ x = (2:ℤ)^(a - 1)
      ∨ |x| ≤ (2:ℤ)^(a - 2))
    (hy : y = 3 * (2:ℤ)^a ∨ y = -(2:ℤ)^(a + 1) ∨ y = (2:ℤ)^(a - 1)
      ∨ |y| ≤ (2:ℤ)^(a - 2))
    (hz : z = 3 * (2:ℤ)^a ∨ z = -(2:ℤ)^(a + 1) ∨ z = (2:ℤ)^(a - 1)
      ∨ |z| ≤ (2:ℤ)^(a - 2)) :
    (x = 3 * (2:ℤ)^a ∨ x = -(2:ℤ)^(a + 1) ∨ x = (2:ℤ)^(a - 1))
    ∧ (y = 3 * (2:ℤ)^a ∨ y = -(2:ℤ)^(a + 1) ∨ y = (2:ℤ)^(a - 1))
    ∧ (z = 3 * (2:ℤ)^a ∨ z = -(2:ℤ)^(a + 1) ∨ z = (2:ℤ)^(a - 1)) := by
  have hP : (0:ℤ) < (2:ℤ)^(a - 3) := by positivity
  have e1 : (2:ℤ)^a = 8 * (2:ℤ)^(a - 3) := by
    have h : (2:ℤ)^((a - 3) + 3) = (2:ℤ)^(a - 3) * (2:ℤ)^3 := pow_add _ _ _
    rw [show (a - 3) + 3 = a by omega] at h
    rw [h]; ring
  have e2 : (2:ℤ)^(a + 1) = 16 * (2:ℤ)^(a - 3) := by
    have h : (2:ℤ)^((a - 3) + 4) = (2:ℤ)^(a - 3) * (2:ℤ)^4 := pow_add _ _ _
    rw [show (a - 3) + 4 = a + 1 by omega] at h
    rw [h]; ring
  have e3 : (2:ℤ)^(a - 1) = 4 * (2:ℤ)^(a - 3) := by
    have h : (2:ℤ)^((a - 3) + 2) = (2:ℤ)^(a - 3) * (2:ℤ)^2 := pow_add _ _ _
    rw [show (a - 3) + 2 = a - 1 by omega] at h
    rw [h]; ring
  have e4 : (2:ℤ)^(a - 2) = 2 * (2:ℤ)^(a - 3) := by
    have h : (2:ℤ)^((a - 3) + 1) = (2:ℤ)^(a - 3) * (2:ℤ)^1 := pow_add _ _ _
    rw [show (a - 3) + 1 = a - 2 by omega] at h
    rw [h]; ring
  rcases hx with h | h | h | h <;> rcases hy with h' | h' | h' | h'
    <;> rcases hz with h'' | h'' | h'' | h''
    <;> (try simp only [abs_le] at h h' h'')
    <;> first | omega | exact ⟨by tauto, by tauto, by tauto⟩

/-- **纯 2 幂层（`a ≥ 4`）**：`W₀ = 2^a` 无原始不交覆盖。
估值筛迫使每杀手 `β ≤ 3`，故 `gcd(vᵢ, 2^a)` 皆偶、
杀手皆偶，与原始性矛盾。 -/
theorem no_primitive_disjoint_cover_pow2 {a : ℕ} (ha : 4 ≤ a) {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2^a) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2^a) v₀ ∩ BadF5 (2^a) v₁).card = 0)
    (h02 : (BadF5 (2^a) v₀ ∩ BadF5 (2^a) v₂).card = 0)
    (h12 : (BadF5 (2^a) v₁ ∩ BadF5 (2^a) v₂).card = 0)
    (hcover : BadF5 (2^a) v₀ ∪ BadF5 (2^a) v₁ ∪ BadF5 (2^a) v₂
      = Finset.range (2^a)) :
    False := by
  have hW : 0 < (2:ℕ)^a := pow_pos (by norm_num) a
  have hsum : (v₀.gcd (2^a) : ℤ) * e5Of (2^a) v₀
      + (v₁.gcd (2^a) : ℤ) * e5Of (2^a) v₁
      + (v₂.gcd (2^a) : ℤ) * e5Of (2^a) v₂ = -((2:ℤ)^a) := by
    have h := sum_e5Of_eq_of_disjoint_cover hW h01 h02 h12 hcover
    push_cast at h
    exact h
  obtain ⟨β₀, _, _, hg₀, hcase₀⟩ := pow2_killer_cases ha v₀
  obtain ⟨β₁, _, _, hg₁, hcase₁⟩ := pow2_killer_cases ha v₁
  obtain ⟨β₂, _, _, hg₂, hcase₂⟩ := pow2_killer_cases ha v₂
  -- 每杀手的四路析取（大值三选一 或 小值）
  have hX0 : (v₀.gcd (2^a) : ℤ) * e5Of (2^a) v₀ = 3 * (2:ℤ)^a
      ∨ (v₀.gcd (2^a) : ℤ) * e5Of (2^a) v₀ = -(2:ℤ)^(a + 1)
      ∨ (v₀.gcd (2^a) : ℤ) * e5Of (2^a) v₀ = (2:ℤ)^(a - 1)
      ∨ |(v₀.gcd (2^a) : ℤ) * e5Of (2^a) v₀| ≤ (2:ℤ)^(a - 2) := by
    rcases hcase₀ with ⟨-, hb⟩ | ⟨-, hs⟩
    · rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr hs))
  have hX1 : (v₁.gcd (2^a) : ℤ) * e5Of (2^a) v₁ = 3 * (2:ℤ)^a
      ∨ (v₁.gcd (2^a) : ℤ) * e5Of (2^a) v₁ = -(2:ℤ)^(a + 1)
      ∨ (v₁.gcd (2^a) : ℤ) * e5Of (2^a) v₁ = (2:ℤ)^(a - 1)
      ∨ |(v₁.gcd (2^a) : ℤ) * e5Of (2^a) v₁| ≤ (2:ℤ)^(a - 2) := by
    rcases hcase₁ with ⟨-, hb⟩ | ⟨-, hs⟩
    · rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr hs))
  have hX2 : (v₂.gcd (2^a) : ℤ) * e5Of (2^a) v₂ = 3 * (2:ℤ)^a
      ∨ (v₂.gcd (2^a) : ℤ) * e5Of (2^a) v₂ = -(2:ℤ)^(a + 1)
      ∨ (v₂.gcd (2^a) : ℤ) * e5Of (2^a) v₂ = (2:ℤ)^(a - 1)
      ∨ |(v₂.gcd (2^a) : ℤ) * e5Of (2^a) v₂| ≤ (2:ℤ)^(a - 2) := by
    rcases hcase₂ with ⟨-, hb⟩ | ⟨-, hs⟩
    · rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr hs))
  obtain ⟨hb0, hb1, hb2⟩ := pow2_arith ha hsum hX0 hX1 hX2
  -- 大值的模长下界：≥ 2^(a−1) > 2^(a−2)，故小值支不可能，βᵢ ≤ 3
  have hP2 : (0:ℤ) < (2:ℤ)^(a - 2) := by positivity
  have r1 : (2:ℤ)^(a - 1) = 2 * (2:ℤ)^(a - 2) := by
    have h : (2:ℤ)^((a - 2) + 1) = (2:ℤ)^(a - 2) * (2:ℤ)^1 := pow_add _ _ _
    rw [show (a - 2) + 1 = a - 1 by omega] at h
    rw [h]; ring
  have hge : ∀ X : ℤ, (X = 3 * (2:ℤ)^a ∨ X = -(2:ℤ)^(a + 1)
      ∨ X = (2:ℤ)^(a - 1)) → (2:ℤ)^(a - 1) ≤ |X| := by
    intro X hX
    have r2 : (2:ℤ)^a = 4 * (2:ℤ)^(a - 2) := by
      have h : (2:ℤ)^((a - 2) + 2) = (2:ℤ)^(a - 2) * (2:ℤ)^2 := pow_add _ _ _
      rw [show (a - 2) + 2 = a by omega] at h
      rw [h]; ring
    have r3 : (2:ℤ)^(a + 1) = 8 * (2:ℤ)^(a - 2) := by
      have h : (2:ℤ)^((a - 2) + 3) = (2:ℤ)^(a - 2) * (2:ℤ)^3 := pow_add _ _ _
      rw [show (a - 2) + 3 = a + 1 by omega] at h
      rw [h]; ring
    rcases hX with h | h | h
    · have habs : |3 * (4 * (2:ℤ)^(a - 2))| = 3 * (4 * (2:ℤ)^(a - 2)) :=
        abs_of_nonneg (by positivity)
      rw [h, r2, habs, r1]; omega
    · have habs : |-(8 * (2:ℤ)^(a - 2))| = 8 * (2:ℤ)^(a - 2) := by
        rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [h, r3, habs, r1]; omega
    · rw [h]; exact le_abs_self _
  have hβ0 : β₀ ≤ 3 := by
    rcases hcase₀ with ⟨h, -⟩ | ⟨-, hs⟩
    · exact h
    · have h1 := hge _ hb0
      omega
  have hβ1 : β₁ ≤ 3 := by
    rcases hcase₁ with ⟨h, -⟩ | ⟨-, hs⟩
    · exact h
    · have h1 := hge _ hb1
      omega
  have hβ2 : β₂ ≤ 3 := by
    rcases hcase₂ with ⟨h, -⟩ | ⟨-, hs⟩
    · exact h
    · have h1 := hge _ hb2
      omega
  -- βᵢ ≤ 3 且 a ≥ 4 ⟹ gcd 皆偶 ⟹ 杀手皆偶 ⟹ 2 ∣ 原始 gcd = 1，矛盾
  have h2v0 : 2 ∣ v₀ :=
    dvd_trans (by rw [hg₀]; exact dvd_pow (dvd_refl 2) (by omega))
      (Nat.gcd_dvd_left v₀ (2^a))
  have h2v1 : 2 ∣ v₁ :=
    dvd_trans (by rw [hg₁]; exact dvd_pow (dvd_refl 2) (by omega))
      (Nat.gcd_dvd_left v₁ (2^a))
  have h2v2 : 2 ∣ v₂ :=
    dvd_trans (by rw [hg₂]; exact dvd_pow (dvd_refl 2) (by omega))
      (Nat.gcd_dvd_left v₂ (2^a))
  have h2 : 2 ∣ Nat.gcd (2^a) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) :=
    Nat.dvd_gcd (dvd_pow (dvd_refl 2) (by omega))
      (Nat.dvd_gcd h2v0 (Nat.dvd_gcd h2v1 h2v2))
  rw [hprim] at h2
  exact (by decide : ¬ (2:ℕ) ∣ 1) h2

/-- **组装推论（`2^a` 的奇数倍，`a ≥ 4`）**：`W₀ = 2^a · d`
（`d` 任意奇数）无原始不交覆盖——奇下降（M30）到纯 2 幂层
后由估值筛关闭。特别地包含 V2 族（`d = s`，`5 ∣ s`）。 -/
theorem no_primitive_disjoint_cover_pow2_mul_odd {a d : ℕ} (ha : 4 ≤ a)
    (hd : Odd d) (hd0 : 0 < d) {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2^a * d) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2^a * d) v₀ ∩ BadF5 (2^a * d) v₁).card = 0)
    (h02 : (BadF5 (2^a * d) v₀ ∩ BadF5 (2^a * d) v₂).card = 0)
    (h12 : (BadF5 (2^a * d) v₁ ∩ BadF5 (2^a * d) v₂).card = 0)
    (hcover : BadF5 (2^a * d) v₀ ∪ BadF5 (2^a * d) v₁
      ∪ BadF5 (2^a * d) v₂ = Finset.range (2^a * d)) :
    False := by
  have h := primitive_disjoint_cover_descent_odd (2^a * d) d
    (Nat.mul_pos (pow_pos (by norm_num) a) hd0) hd (dvd_mul_left d (2^a))
    hprim h01 h02 h12 hcover
  have hdiv : (2^a * d) / d = 2^a := by
    rw [Nat.mul_comm (2^a) d]; exact Nat.mul_div_cancel_left (2^a) hd0
  rw [hdiv] at h
  exact no_primitive_disjoint_cover_pow2 ha h.1 h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2

/-- **V2 族（支 (iii) P-C 残余的逐字形状）**：`W₀ = 2^a · s`，
`a ≥ 4`、`s` 奇、`5 ∣ s`，无原始不交覆盖。
是 `no_primitive_disjoint_cover_pow2_mul_odd` 的特例。 -/
theorem no_primitive_disjoint_cover_pow2_mul_odd_five {a s : ℕ} (ha : 4 ≤ a)
    (hs : Odd s) (hs0 : 0 < s) (_h5s : 5 ∣ s) {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2^a * s) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2^a * s) v₀ ∩ BadF5 (2^a * s) v₁).card = 0)
    (h02 : (BadF5 (2^a * s) v₀ ∩ BadF5 (2^a * s) v₂).card = 0)
    (h12 : (BadF5 (2^a * s) v₁ ∩ BadF5 (2^a * s) v₂).card = 0)
    (hcover : BadF5 (2^a * s) v₀ ∪ BadF5 (2^a * s) v₁
      ∪ BadF5 (2^a * s) v₂ = Finset.range (2^a * s)) :
    False :=
  no_primitive_disjoint_cover_pow2_mul_odd ha hs hs0 hprim h01 h02 h12 hcover

end LonelyRunner
