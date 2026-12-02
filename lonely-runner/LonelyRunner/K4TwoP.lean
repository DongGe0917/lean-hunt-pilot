/-
# Lonely Runner — k=4 原始不交覆盖层 2p 与 P-C 的 2P 族（里程碑 31）

对应进展-31.md §3：P-C 的 a = 1 残余族（W₀ = 2s、5 ∣ s、s 无
{7, 15, 25} 因子）的下降原子是层 2p（p ≥ 11 素数）：一般成员
经奇下降落到 10p、再落到 2p。本文件关闭层 2p 的全部素数：

- `p ≥ 31`：纯算术关闭。失败方程 `Σ gᵢeᵢ = −2p` 中
  `gᵢ ∈ {1, 2, p, 2p}`；`p ∤ gᵢ` 的项 `|gᵢeᵢ| ≤ 10`，三项和
  被 p 整除且绝对值 ≤ 30 < p 故为 0；`p ∣ gᵢ` 的项由 F14 表
  钉死（`g = p → e = −4`；`g = 2p → e ∈ {−2, 3}`），其和
  ∈ {−4p, 6p} 的组合永不等于 −2p，除非三项全被 p 整除——
  与原始性矛盾（`two_mul_prime_arith`）。
- `p ∈ {11, 13, 17, 19, 23, 29}`：K4Close2pSmall 逐层类型关闭。

再以奇下降组装层 10p（`no_primitive_disjoint_cover_ten_mul_prime`）
与 2P 全族（`no_primitive_disjoint_cover_two_mul_of_five_prime_dvd`：
W₀ = 2s、5p ∣ s、p ≥ 11 素数 ⟹ 无原始不交覆盖）。
-/

import LonelyRunner.K4Descent
import LonelyRunner.K4Close2pSmall

namespace LonelyRunner

/-- 层 `2p`（p 素数）杀手的 gcd 只有四种取值。 -/
theorem gcd_two_mul_prime_mem {p v : ℕ} (hp : p.Prime) :
    Nat.gcd v (2 * p) = 1 ∨ Nat.gcd v (2 * p) = 2
    ∨ Nat.gcd v (2 * p) = p ∨ Nat.gcd v (2 * p) = 2 * p := by
  set d := Nat.gcd v (2 * p) with hd
  have hdvd : d ∣ 2 * p := Nat.gcd_dvd_right v (2 * p)
  have hdpos : 0 < d :=
    Nat.gcd_pos_of_pos_right v (Nat.mul_pos (by norm_num) hp.pos)
  by_cases hpd : p ∣ d
  · have h2 : d / p ∣ 2 := by
      have e : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have h3 : p * (d / p) ∣ p * 2 := by
        rw [e, Nat.mul_comm p 2]
        exact hdvd
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos h3
    have h2cases : d / p = 1 ∨ d / p = 2 := by
      have hle : d / p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hpos : 0 < d / p :=
        Nat.div_pos (Nat.le_of_dvd hdpos hpd) hp.pos
      omega
    rcases h2cases with h | h
    · right; right; left
      have e : d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
      rw [e, h, Nat.mul_one]
    · right; right; right
      have e : d = p * (d / p) := (Nat.mul_div_cancel' hpd).symm
      rw [e, h, Nat.mul_comm]
  · have hcop : Nat.Coprime d p := by
      have h := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right d p)
      rcases h with h | h
      · exact h
      · exfalso
        exact hpd (h ▸ Nat.gcd_dvd_left d p)
    have h2 : d ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
    have hdcases : d = 1 ∨ d = 2 := by
      have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      omega
    rcases hdcases with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- `gcd v (2p) = p` 时 `e5Of (2p) v = −4`（F14 奇表：W' = 2）。 -/
theorem e5Of_two_mul_prime_eq_of_gcd_eq_p {p v : ℕ} (hp : p.Prime)
    (hg : Nat.gcd v (2 * p) = p) : e5Of (2 * p) v = -4 := by
  have hW : 0 < 2 * p := Nat.mul_pos (by norm_num) hp.pos
  have hW' : (2 * p) / Nat.gcd v (2 * p) = 2 := by
    rw [hg, Nat.mul_comm 2 p]
    exact Nat.mul_div_cancel_left 2 hp.pos
  have hodd : Odd (v / Nat.gcd v (2 * p)) := by
    have hcop : Nat.Coprime (v / Nat.gcd v (2 * p))
        ((2 * p) / Nat.gcd v (2 * p)) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v hW)
    rw [hW'] at hcop
    rcases Nat.even_or_odd (v / Nat.gcd v (2 * p)) with hev | hod
    · exfalso
      obtain ⟨k, hk⟩ := hev
      have h2v : 2 ∣ v / Nat.gcd v (2 * p) := ⟨k, by rw [hk]; ring⟩
      have h2g : 2 ∣ Nat.gcd (v / Nat.gcd v (2 * p)) 2 :=
        Nat.dvd_gcd h2v (dvd_refl 2)
      rw [hcop] at h2g
      norm_num at h2g
    · exact hod
  rcases e5Of_odd_table hW hodd with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    | ⟨h1, h2⟩) <;> rw [hW'] at h1 <;> norm_num at h1
  exact h2

/-- `gcd v (2p) = 2p` 时 `e5Of (2p) v ∈ {−2, 3}`（F14 表：W' = 1）。 -/
theorem e5Of_two_mul_prime_of_gcd_eq_two_mul {p v : ℕ} (hp : p.Prime)
    (hg : Nat.gcd v (2 * p) = 2 * p) :
    e5Of (2 * p) v = -2 ∨ e5Of (2 * p) v = 3 := by
  have hW : 0 < 2 * p := Nat.mul_pos (by norm_num) hp.pos
  have hW' : (2 * p) / Nat.gcd v (2 * p) = 1 := by
    rw [hg]
    exact Nat.div_self (Nat.mul_pos (by norm_num) hp.pos)
  rcases Nat.even_or_odd (v / Nat.gcd v (2 * p)) with hev | hodd
  · rcases e5Of_even_table hW hev with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [hW'] at h1 <;> norm_num at h1
    exact Or.inr h2
  · rcases e5Of_odd_table hW hodd with (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      | ⟨h1, h2⟩) <;> rw [hW'] at h1 <;> norm_num at h1
    exact Or.inl h2

/-- **2p 层算术引理**（p ≥ 31）：`gᵢ ∈ {1, 2, P, 2P}`、
`eᵢ ∈ [−5, 4]`、`gᵢ = P → eᵢ = −4`、`gᵢ = 2P → eᵢ ∈ {−2, 3}`
与失败方程 `Σ gᵢeᵢ = −2P` 联立无解，除非三 `gᵢ` 全被 P
整除（由原始性在应用点排除）。`P ∤ gᵢ` 的项和被 P 整除、
绝对值 ≤ 30 < P 故为 0；`P ∣ gᵢ` 的项 `gᵢeᵢ ∈ {−4P, 6P}`，
逐一枚举「大项个数」0/1/2 均与 −2P 矛盾。 -/
theorem two_mul_prime_arith {P : ℤ} (hP : 31 ≤ P)
    {g₀ g₁ g₂ e₀ e₁ e₂ : ℤ}
    (hg₀ : g₀ = 1 ∨ g₀ = 2 ∨ g₀ = P ∨ g₀ = 2 * P)
    (hg₁ : g₁ = 1 ∨ g₁ = 2 ∨ g₁ = P ∨ g₁ = 2 * P)
    (hg₂ : g₂ = 1 ∨ g₂ = 2 ∨ g₂ = P ∨ g₂ = 2 * P)
    (he₀ : -5 ≤ e₀ ∧ e₀ ≤ 4) (he₁ : -5 ≤ e₁ ∧ e₁ ≤ 4)
    (he₂ : -5 ≤ e₂ ∧ e₂ ≤ 4)
    (hep₀ : g₀ = P → e₀ = -4) (hep₁ : g₁ = P → e₁ = -4)
    (hep₂ : g₂ = P → e₂ = -4)
    (he2₀ : g₀ = 2 * P → e₀ = -2 ∨ e₀ = 3)
    (he2₁ : g₁ = 2 * P → e₁ = -2 ∨ e₁ = 3)
    (he2₂ : g₂ = 2 * P → e₂ = -2 ∨ e₂ = 3)
    (hge : g₀ * e₀ + g₁ * e₁ + g₂ * e₂ = -2 * P)
    (hnotall : ¬ ((g₀ = P ∨ g₀ = 2 * P) ∧ (g₁ = P ∨ g₁ = 2 * P)
      ∧ (g₂ = P ∨ g₂ = 2 * P))) :
    False := by
  have hX₀ : g₀ = P ∨ g₀ = 2 * P → g₀ * e₀ = -4 * P ∨ g₀ * e₀ = 6 * P := by
    rintro (h | h)
    · left; rw [h, hep₀ h]; ring
    · rcases he2₀ h with he | he
      · left; rw [h, he]; ring
      · right; rw [h, he]; ring
  have hX₁ : g₁ = P ∨ g₁ = 2 * P → g₁ * e₁ = -4 * P ∨ g₁ * e₁ = 6 * P := by
    rintro (h | h)
    · left; rw [h, hep₁ h]; ring
    · rcases he2₁ h with he | he
      · left; rw [h, he]; ring
      · right; rw [h, he]; ring
  have hX₂ : g₂ = P ∨ g₂ = 2 * P → g₂ * e₂ = -4 * P ∨ g₂ * e₂ = 6 * P := by
    rintro (h | h)
    · left; rw [h, hep₂ h]; ring
    · rcases he2₂ h with he | he
      · left; rw [h, he]; ring
      · right; rw [h, he]; ring
  have hS₀ : ¬ (g₀ = P ∨ g₀ = 2 * P) → -10 ≤ g₀ * e₀ ∧ g₀ * e₀ ≤ 8 := by
    intro hnb
    have h12 : g₀ = 1 ∨ g₀ = 2 := by
      rcases hg₀ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (Or.inl h) hnb
      · exact absurd (Or.inr h) hnb
    rcases h12 with h | h
    · rw [h, Int.one_mul]; omega
    · rw [h]; constructor <;> linarith [he₀.1, he₀.2]
  have hS₁ : ¬ (g₁ = P ∨ g₁ = 2 * P) → -10 ≤ g₁ * e₁ ∧ g₁ * e₁ ≤ 8 := by
    intro hnb
    have h12 : g₁ = 1 ∨ g₁ = 2 := by
      rcases hg₁ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (Or.inl h) hnb
      · exact absurd (Or.inr h) hnb
    rcases h12 with h | h
    · rw [h, Int.one_mul]; omega
    · rw [h]; constructor <;> linarith [he₁.1, he₁.2]
  have hS₂ : ¬ (g₂ = P ∨ g₂ = 2 * P) → -10 ≤ g₂ * e₂ ∧ g₂ * e₂ ≤ 8 := by
    intro hnb
    have h12 : g₂ = 1 ∨ g₂ = 2 := by
      rcases hg₂ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (Or.inl h) hnb
      · exact absurd (Or.inr h) hnb
    rcases h12 with h | h
    · rw [h, Int.one_mul]; omega
    · rw [h]; constructor <;> linarith [he₂.1, he₂.2]
  by_cases hB₀ : g₀ = P ∨ g₀ = 2 * P <;>
    by_cases hB₁ : g₁ = P ∨ g₁ = 2 * P <;>
    by_cases hB₂ : g₂ = P ∨ g₂ = 2 * P
  · exact hnotall ⟨hB₀, hB₁, hB₂⟩
  · rcases hX₀ hB₀ with h0 | h0 <;> rcases hX₁ hB₁ with h1 | h1 <;>
      have h2 := hS₂ hB₂ <;> omega
  · rcases hX₀ hB₀ with h0 | h0 <;> rcases hX₂ hB₂ with h2 | h2 <;>
      have h1 := hS₁ hB₁ <;> omega
  · rcases hX₀ hB₀ with h0 | h0 <;>
      have h1 := hS₁ hB₁ <;> have h2 := hS₂ hB₂ <;> omega
  · rcases hX₁ hB₁ with h1 | h1 <;> rcases hX₂ hB₂ with h2 | h2 <;>
      have h0 := hS₀ hB₀ <;> omega
  · rcases hX₁ hB₁ with h1 | h1 <;>
      have h0 := hS₀ hB₀ <;> have h2 := hS₂ hB₂ <;> omega
  · rcases hX₂ hB₂ with h2 | h2 <;>
      have h0 := hS₀ hB₀ <;> have h1 := hS₁ hB₁ <;> omega
  · have h0 := hS₀ hB₀
    have h1 := hS₁ hB₁
    have h2 := hS₂ hB₂
    omega

/-- **层 2p 关闭（p ≥ 31）**：原始不交覆盖不存在。 -/
theorem no_primitive_disjoint_cover_two_mul_prime_ge31 {p : ℕ}
    (hp : p.Prime) (hp31 : 31 ≤ p) {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2 * p) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2 * p) v₀ ∩ BadF5 (2 * p) v₁).card = 0)
    (h02 : (BadF5 (2 * p) v₀ ∩ BadF5 (2 * p) v₂).card = 0)
    (h12 : (BadF5 (2 * p) v₁ ∩ BadF5 (2 * p) v₂).card = 0)
    (hcover : BadF5 (2 * p) v₀ ∪ BadF5 (2 * p) v₁ ∪ BadF5 (2 * p) v₂
      = Finset.range (2 * p)) :
    False := by
  have hW : 0 < 2 * p := Nat.mul_pos (by norm_num) hp.pos
  have hge := sum_e5Of_eq_of_disjoint_cover hW h01 h02 h12 hcover
  have hge' := hge
  push_cast at hge'
  have hg0z : (Nat.gcd v₀ (2 * p) : ℤ) = 1 ∨ (Nat.gcd v₀ (2 * p) : ℤ) = 2
      ∨ (Nat.gcd v₀ (2 * p) : ℤ) = (p : ℤ)
      ∨ (Nat.gcd v₀ (2 * p) : ℤ) = 2 * (p : ℤ) := by
    rcases gcd_two_mul_prime_mem hp (v := v₀) with h | h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
  have hg1z : (Nat.gcd v₁ (2 * p) : ℤ) = 1 ∨ (Nat.gcd v₁ (2 * p) : ℤ) = 2
      ∨ (Nat.gcd v₁ (2 * p) : ℤ) = (p : ℤ)
      ∨ (Nat.gcd v₁ (2 * p) : ℤ) = 2 * (p : ℤ) := by
    rcases gcd_two_mul_prime_mem hp (v := v₁) with h | h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
  have hg2z : (Nat.gcd v₂ (2 * p) : ℤ) = 1 ∨ (Nat.gcd v₂ (2 * p) : ℤ) = 2
      ∨ (Nat.gcd v₂ (2 * p) : ℤ) = (p : ℤ)
      ∨ (Nat.gcd v₂ (2 * p) : ℤ) = 2 * (p : ℤ) := by
    rcases gcd_two_mul_prime_mem hp (v := v₂) with h | h | h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (Or.inl (by exact_mod_cast h))
    · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h)))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h)))
  have hep0 : (Nat.gcd v₀ (2 * p) : ℤ) = (p : ℤ) → e5Of (2 * p) v₀ = -4 := by
    intro hz
    have h : Nat.gcd v₀ (2 * p) = p := by exact_mod_cast hz
    exact e5Of_two_mul_prime_eq_of_gcd_eq_p hp h
  have hep1 : (Nat.gcd v₁ (2 * p) : ℤ) = (p : ℤ) → e5Of (2 * p) v₁ = -4 := by
    intro hz
    have h : Nat.gcd v₁ (2 * p) = p := by exact_mod_cast hz
    exact e5Of_two_mul_prime_eq_of_gcd_eq_p hp h
  have hep2 : (Nat.gcd v₂ (2 * p) : ℤ) = (p : ℤ) → e5Of (2 * p) v₂ = -4 := by
    intro hz
    have h : Nat.gcd v₂ (2 * p) = p := by exact_mod_cast hz
    exact e5Of_two_mul_prime_eq_of_gcd_eq_p hp h
  have he20 : (Nat.gcd v₀ (2 * p) : ℤ) = 2 * (p : ℤ)
      → e5Of (2 * p) v₀ = -2 ∨ e5Of (2 * p) v₀ = 3 := by
    intro hz
    have h : Nat.gcd v₀ (2 * p) = 2 * p := by exact_mod_cast hz
    exact e5Of_two_mul_prime_of_gcd_eq_two_mul hp h
  have he21 : (Nat.gcd v₁ (2 * p) : ℤ) = 2 * (p : ℤ)
      → e5Of (2 * p) v₁ = -2 ∨ e5Of (2 * p) v₁ = 3 := by
    intro hz
    have h : Nat.gcd v₁ (2 * p) = 2 * p := by exact_mod_cast hz
    exact e5Of_two_mul_prime_of_gcd_eq_two_mul hp h
  have he22 : (Nat.gcd v₂ (2 * p) : ℤ) = 2 * (p : ℤ)
      → e5Of (2 * p) v₂ = -2 ∨ e5Of (2 * p) v₂ = 3 := by
    intro hz
    have h : Nat.gcd v₂ (2 * p) = 2 * p := by exact_mod_cast hz
    exact e5Of_two_mul_prime_of_gcd_eq_two_mul hp h
  have hnotall : ¬ ((Nat.gcd v₀ (2 * p) = p ∨ Nat.gcd v₀ (2 * p) = 2 * p)
      ∧ (Nat.gcd v₁ (2 * p) = p ∨ Nat.gcd v₁ (2 * p) = 2 * p)
      ∧ (Nat.gcd v₂ (2 * p) = p ∨ Nat.gcd v₂ (2 * p) = 2 * p)) := by
    rintro ⟨h0, h1, h2⟩
    have hpv : ∀ v : ℕ, (Nat.gcd v (2 * p) = p ∨ Nat.gcd v (2 * p) = 2 * p)
        → p ∣ v := by
      intro v hv
      have hdvd : Nat.gcd v (2 * p) ∣ v := Nat.gcd_dvd_left v (2 * p)
      rcases hv with h | h
      · rwa [h] at hdvd
      · exact dvd_trans ⟨2, by ring⟩ (h ▸ hdvd)
    have hdvd1 : p ∣ Nat.gcd (2 * p) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) :=
      Nat.dvd_gcd ⟨2, by ring⟩
        (Nat.dvd_gcd (hpv v₀ h0) (Nat.dvd_gcd (hpv v₁ h1) (hpv v₂ h2)))
    rw [hprim] at hdvd1
    have hp1 : p = 1 := Nat.dvd_one.mp hdvd1
    have := hp.two_le
    omega
  have hnotallz : ¬ (((Nat.gcd v₀ (2 * p) : ℤ) = (p : ℤ)
        ∨ (Nat.gcd v₀ (2 * p) : ℤ) = 2 * (p : ℤ))
      ∧ ((Nat.gcd v₁ (2 * p) : ℤ) = (p : ℤ)
        ∨ (Nat.gcd v₁ (2 * p) : ℤ) = 2 * (p : ℤ))
      ∧ ((Nat.gcd v₂ (2 * p) : ℤ) = (p : ℤ)
        ∨ (Nat.gcd v₂ (2 * p) : ℤ) = 2 * (p : ℤ))) := by
    intro hz
    apply hnotall
    refine ⟨?_, ?_, ?_⟩
    · rcases hz.1 with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    · rcases hz.2.1 with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    · rcases hz.2.2 with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
  exact two_mul_prime_arith (by exact_mod_cast hp31) hg0z hg1z hg2z
    (e5Of_bounds hW) (e5Of_bounds hW) (e5Of_bounds hW)
    hep0 hep1 hep2 he20 he21 he22 hge' hnotallz

/-- **层 2p 关闭（全部素数 p ≥ 11）**：p ≥ 31 走算术引理，
小素数逐层类型关闭（K4Close2pSmall）。 -/
theorem no_primitive_disjoint_cover_two_mul_prime {p : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2 * p) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2 * p) v₀ ∩ BadF5 (2 * p) v₁).card = 0)
    (h02 : (BadF5 (2 * p) v₀ ∩ BadF5 (2 * p) v₂).card = 0)
    (h12 : (BadF5 (2 * p) v₁ ∩ BadF5 (2 * p) v₂).card = 0)
    (hcover : BadF5 (2 * p) v₀ ∪ BadF5 (2 * p) v₁ ∪ BadF5 (2 * p) v₂
      = Finset.range (2 * p)) :
    False := by
  by_cases h31 : 31 ≤ p
  · exact no_primitive_disjoint_cover_two_mul_prime_ge31 hp h31
      hprim h01 h02 h12 hcover
  · have hp30 : p ≤ 30 := by omega
    interval_cases p <;> first
      | exact absurd hp (by decide)
      | exact no_primitive_disjoint_cover_22 hprim h01 h02 h12 hcover
      | exact no_primitive_disjoint_cover_26 hprim h01 h02 h12 hcover
      | exact no_primitive_disjoint_cover_34 hprim h01 h02 h12 hcover
      | exact no_primitive_disjoint_cover_38 hprim h01 h02 h12 hcover
      | exact no_primitive_disjoint_cover_46 hprim h01 h02 h12 hcover
      | exact no_primitive_disjoint_cover_58 hprim h01 h02 h12 hcover

/-- **层 10p 关闭（p ≥ 11 素数）**：奇下降（d = 5）落到层 2p。 -/
theorem no_primitive_disjoint_cover_ten_mul_prime {p : ℕ} (hp : p.Prime)
    (hp11 : 11 ≤ p) {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (10 * p) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (10 * p) v₀ ∩ BadF5 (10 * p) v₁).card = 0)
    (h02 : (BadF5 (10 * p) v₀ ∩ BadF5 (10 * p) v₂).card = 0)
    (h12 : (BadF5 (10 * p) v₁ ∩ BadF5 (10 * p) v₂).card = 0)
    (hcover : BadF5 (10 * p) v₀ ∪ BadF5 (10 * p) v₁ ∪ BadF5 (10 * p) v₂
      = Finset.range (10 * p)) :
    False := by
  have h := primitive_disjoint_cover_descent_odd (10 * p) 5
    (Nat.mul_pos (by norm_num) hp.pos) ⟨2, rfl⟩ ⟨2 * p, by ring⟩
    hprim h01 h02 h12 hcover
  have hdiv : (10 * p) / 5 = 2 * p := by
    have h1 : (10 * p) = 5 * (2 * p) := by ring
    conv_lhs => rw [h1]
    exact Nat.mul_div_cancel_left (2 * p) (by norm_num)
  rw [hdiv] at h
  exact no_primitive_disjoint_cover_two_mul_prime hp hp11
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **P-C 的 2P 全族**：W₀ = 2s（s 奇正）、存在素数 p ≥ 11 使
`5p ∣ s` ⟹ 无原始不交覆盖。奇下降（d = s/(5p)）落到层 10p。
（M30 登记的 2P 族——s 无 {7, 15, 25} 因子且 s ≠ 5——的每个
成员都满足此假设：s/5 > 1 的素因子不能是 3（否则 15 ∣ s）、
5（否则 25 ∣ s）、7（否则 7 ∣ s），故必有素因子 ≥ 11。） -/
theorem no_primitive_disjoint_cover_two_mul_of_five_prime_dvd {s p : ℕ}
    (hs0 : 0 < s) (hs : Odd s) (hp : p.Prime) (hp11 : 11 ≤ p)
    (h5p : 5 * p ∣ s) {v₀ v₁ v₂ : ℕ}
    (hprim : Nat.gcd (2 * s) (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 (2 * s) v₀ ∩ BadF5 (2 * s) v₁).card = 0)
    (h02 : (BadF5 (2 * s) v₀ ∩ BadF5 (2 * s) v₂).card = 0)
    (h12 : (BadF5 (2 * s) v₁ ∩ BadF5 (2 * s) v₂).card = 0)
    (hcover : BadF5 (2 * s) v₀ ∪ BadF5 (2 * s) v₁ ∪ BadF5 (2 * s) v₂
      = Finset.range (2 * s)) :
    False := by
  obtain ⟨k, hk⟩ := h5p
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, Nat.mul_zero] at hk
      omega
    · exact h
  have hkodd : Odd k := by
    have hs' := hs
    rw [hk] at hs'
    exact (Nat.odd_mul.mp hs').2
  have hWeq : 2 * s = (10 * p) * k := by rw [hk]; ring
  rw [hWeq] at hprim h01 h02 h12 hcover
  have h := primitive_disjoint_cover_descent_odd ((10 * p) * k) k
    (Nat.mul_pos (Nat.mul_pos (by norm_num) hp.pos) hk0) hkodd
    (dvd_mul_left k (10 * p)) hprim h01 h02 h12 hcover
  have hdiv : ((10 * p) * k) / k = 10 * p := by
    rw [Nat.mul_comm (10 * p) k]
    exact Nat.mul_div_cancel_left (10 * p) hk0
  rw [hdiv] at h
  exact no_primitive_disjoint_cover_ten_mul_prime hp hp11
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

end LonelyRunner
