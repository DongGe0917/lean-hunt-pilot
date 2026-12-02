/-
# Lonely Runner — k=4 支 (iii)：K4-4c-P-C 一般组装（里程碑 33）

M30–M32 已逐族关闭 P-C：奇下降机器（K4Descent）、素数层一致界、
decide 层 {9,11,13,14,20,25,35}、15/30 奇数倍族、a=3 族（40·奇数）、
a=1∧25∣s 族（50·奇数）、2P 族、V2 族（2^a·奇数，a ≥ 4）。
本文件把全部族定理接线为一条组装定理 `pc_assembled`：

  原始不交覆盖 ∧ 5 ∣ W₀ ⟹ W₀ = 5 ∨ W₀ = 10。

组装方式：写 W₀ = 2^a · s（s 奇），5 ∣ W₀ 迫 5 ∣ s，按 a 分工：
- a ≥ 4：`no_primitive_disjoint_cover_pow2_mul_odd`（M32）；
- a = 3：s = 5t ⟹ W₀ = 40t，`no_primitive_disjoint_cover_40_mul_odd`（M31）；
- a = 2：W₀ = 20t，下降到层 20（M30 decide）；
- a = 1：25∣s ⟹ 50t 族（M31）；7∣s ⟹ 下降到层 14（M30）；
  3∣s ⟹ 30t 族（M30）；余下 s/5 有素因子 p ≥ 11 ⟹ 2P 族（M31）；
  s = 5 ⟹ W₀ = 10（结论右支）；
- a = 0：3∣s ⟹ 15t 族（M30）；余下按 s/5 的素因子 p 分工：
  p = 5 ⟹ 下降到层 25、p = 7 ⟹ 下降到层 35、p ≥ 11 ⟹ 下降到
  素数层 p（11/13 decide、p > 15 素数界）；s = 5 ⟹ 结论左支。

`branch_iii_pc` 再经 `disjoint_cover_primitive_descent`（M21）
把组装定理接到主定理支 (iii) 的约化锚 W/d₀ 上：
不交覆盖 ∧ 5 ∣ (W/d₀) ⟹ W/d₀ ∈ {5, 10}。
假设 (ii) 全程未使用。
-/

import LonelyRunner.K4Disj
import LonelyRunner.K4Descent
import LonelyRunner.K4Close40C
import LonelyRunner.K4Close50C
import LonelyRunner.K4TwoP
import LonelyRunner.K4Pow2
import LonelyRunner.K4Close11
import LonelyRunner.K4Close13
import LonelyRunner.K4Close14
import LonelyRunner.K4Close20
import LonelyRunner.K4Close25
import LonelyRunner.K4Close35

namespace LonelyRunner

/-- **通用下降接线**：`W₀ = L * t`（`t` 奇）时，`W₀` 层的原始
不交覆盖包下降到 `L` 层（`primitive_disjoint_cover_descent_odd`
的定层包装）。 -/
theorem prim_descent_to_layer {W₀ L t v₀ v₁ v₂ : ℕ} (hW : W₀ = L * t)
    (ht : Odd t) (ht0 : 0 < t) (hL0 : 0 < L)
    (hprim : Nat.gcd W₀ (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 W₀ v₀ ∩ BadF5 W₀ v₁).card = 0)
    (h02 : (BadF5 W₀ v₀ ∩ BadF5 W₀ v₂).card = 0)
    (h12 : (BadF5 W₀ v₁ ∩ BadF5 W₀ v₂).card = 0)
    (hcover : BadF5 W₀ v₀ ∪ BadF5 W₀ v₁ ∪ BadF5 W₀ v₂
      = Finset.range W₀) :
    Nat.gcd L (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1
    ∧ (BadF5 L v₀ ∩ BadF5 L v₁).card = 0
    ∧ (BadF5 L v₀ ∩ BadF5 L v₂).card = 0
    ∧ (BadF5 L v₁ ∩ BadF5 L v₂).card = 0
    ∧ BadF5 L v₀ ∪ BadF5 L v₁ ∪ BadF5 L v₂ = Finset.range L := by
  subst hW
  have h := primitive_disjoint_cover_descent_odd (L * t) t
    (Nat.mul_pos hL0 ht0) ht (dvd_mul_left t L) hprim h01 h02 h12 hcover
  have hdiv : (L * t) / t = L := by
    rw [Nat.mul_comm L t]; exact Nat.mul_div_cancel_left L ht0
  rwa [hdiv] at h

/-- **K4-4c-P-C（组装定理）**：原始不交覆盖 ∧ `5 ∣ W₀`
⟹ `W₀ = 5 ∨ W₀ = 10`。M30–M32 全部族定理的接线组装，
分工见文件头。 -/
theorem pc_assembled {W₀ v₀ v₁ v₂ : ℕ} (hW : 0 < W₀) (h5 : 5 ∣ W₀)
    (hprim : Nat.gcd W₀ (Nat.gcd v₀ (Nat.gcd v₁ v₂)) = 1)
    (h01 : (BadF5 W₀ v₀ ∩ BadF5 W₀ v₁).card = 0)
    (h02 : (BadF5 W₀ v₀ ∩ BadF5 W₀ v₂).card = 0)
    (h12 : (BadF5 W₀ v₁ ∩ BadF5 W₀ v₂).card = 0)
    (hcover : BadF5 W₀ v₀ ∪ BadF5 W₀ v₁ ∪ BadF5 W₀ v₂
      = Finset.range W₀) :
    W₀ = 5 ∨ W₀ = 10 := by
  obtain ⟨a, s, hsodd, hseq⟩ :=
    Nat.exists_eq_two_pow_mul_odd (show W₀ ≠ 0 by omega)
  subst hseq
  have hs0 : 0 < s := by obtain ⟨u, hu⟩ := hsodd; omega
  have h5s : 5 ∣ s := by
    have h5' : 5 ∣ 2 ^ a * s := h5
    rcases ((by decide : Nat.Prime 5).dvd_mul.mp h5') with h | h
    · exfalso
      have h52 : (5 : ℕ) ∣ 2 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h
      norm_num at h52
    · exact h
  rcases Nat.lt_or_ge a 4 with ha | ha
  · interval_cases a
    · -- a = 0：W₀ = s 奇，5 ∣ s
      simp only [pow_zero, one_mul] at hprim h01 h02 h12 hcover ⊢
      by_cases h3 : 3 ∣ s
      · -- 15 ∣ s ⟹ 15t 族
        have h15 : 15 ∣ s :=
          (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5s
        obtain ⟨t, ht⟩ := h15
        have htodd : Odd t := by
          have h := hsodd; rw [ht] at h; exact (Nat.odd_mul.mp h).2
        have ht0 : 0 < t := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · rw [h0] at ht; simp at ht; omega
          · exact h0
        rw [ht] at hprim h01 h02 h12 hcover
        exact (no_primitive_disjoint_cover_15_mul_odd htodd ht0
          hprim h01 h02 h12 hcover).elim
      · -- ¬ 3 ∣ s：按 s/5 的素因子分工
        by_cases hm1 : s / 5 = 1
        · have hs5 : s = 5 := by
            have h := Nat.mul_div_cancel' h5s; rw [hm1] at h; omega
          exact Or.inl hs5
        · obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
          have hpdvd_s : p ∣ s := dvd_trans hpdvd
            ⟨5, by rw [mul_comm]; exact (Nat.mul_div_cancel' h5s).symm⟩
          have hp2 : p ≠ 2 := by
            rintro h; subst h
            obtain ⟨u, hu⟩ := hsodd
            obtain ⟨w, hw⟩ := hpdvd_s
            omega
          have hp3 : p ≠ 3 := by
            rintro h; subst h; exact h3 hpdvd_s
          by_cases hp5 : p = 5
          · -- 25 ∣ s ⟹ 下降到层 25
            subst hp5
            obtain ⟨t, ht⟩ := hpdvd
            have hseq : s = 25 * t := by
              rw [← Nat.mul_div_cancel' h5s, ht]; ring
            have hs5odd : Odd (s / 5) := by
              have h := hsodd
              rw [← Nat.mul_div_cancel' h5s] at h
              exact (Nat.odd_mul.mp h).2
            have htodd : Odd t := by
              rw [ht] at hs5odd; exact (Nat.odd_mul.mp hs5odd).2
            have ht0 : 0 < t := by
              rcases Nat.eq_zero_or_pos t with h0 | h0
              · rw [h0] at hseq; simp at hseq; omega
              · exact h0
            obtain ⟨hp', h1, h2, h3', hc⟩ := prim_descent_to_layer hseq
              htodd ht0 (by norm_num) hprim h01 h02 h12 hcover
            exact (no_primitive_disjoint_cover_25 hp' h1 h2 h3' hc).elim
          · by_cases hp7 : p = 7
            · -- 35 ∣ s ⟹ 下降到层 35
              subst hp7
              obtain ⟨t, ht⟩ := hpdvd
              have hseq : s = 35 * t := by
                rw [← Nat.mul_div_cancel' h5s, ht]; ring
              have hs5odd : Odd (s / 5) := by
                have h := hsodd
                rw [← Nat.mul_div_cancel' h5s] at h
                exact (Nat.odd_mul.mp h).2
              have htodd : Odd t := by
                rw [ht] at hs5odd; exact (Nat.odd_mul.mp hs5odd).2
              have ht0 : 0 < t := by
                rcases Nat.eq_zero_or_pos t with h0 | h0
                · rw [h0] at hseq; simp at hseq; omega
                · exact h0
              obtain ⟨hp', h1, h2, h3', hc⟩ := prim_descent_to_layer hseq
                htodd ht0 (by norm_num) hprim h01 h02 h12 hcover
              exact (no_primitive_disjoint_cover_35 hp' h1 h2 h3' hc).elim
            · -- p ≥ 11 ⟹ 下降到素数层 p
              have hp11 : 11 ≤ p := by
                by_contra hcon
                have hlt : p < 11 := lt_of_not_ge hcon
                have hp2le : 2 ≤ p := hpprime.two_le
                interval_cases p
                · exact hp2 rfl
                · exact hp3 rfl
                · exact ((by decide : ¬ Nat.Prime 4) hpprime).elim
                · exact hp5 rfl
                · exact ((by decide : ¬ Nat.Prime 6) hpprime).elim
                · exact hp7 rfl
                · exact ((by decide : ¬ Nat.Prime 8) hpprime).elim
                · exact ((by decide : ¬ Nat.Prime 9) hpprime).elim
                · exact ((by decide : ¬ Nat.Prime 10) hpprime).elim
              obtain ⟨t, ht⟩ := hpdvd_s
              have htodd : Odd t := by
                have h := hsodd; rw [ht] at h
                exact (Nat.odd_mul.mp h).2
              have ht0 : 0 < t := by
                rcases Nat.eq_zero_or_pos t with h0 | h0
                · rw [h0] at ht; simp at ht; omega
                · exact h0
              obtain ⟨hp', h1, h2, h3', hc⟩ := prim_descent_to_layer ht
                htodd ht0 hpprime.pos hprim h01 h02 h12 hcover
              have hcases : p = 11 ∨ p = 13 ∨ 15 < p := by
                rcases (by omega : p ≤ 15 ∨ 15 < p) with h | h
                · interval_cases p
                  · exact Or.inl rfl
                  · exact ((by decide : ¬ Nat.Prime 12) hpprime).elim
                  · exact Or.inr (Or.inl rfl)
                  · exact ((by decide : ¬ Nat.Prime 14) hpprime).elim
                  · exact ((by decide : ¬ Nat.Prime 15) hpprime).elim
                · exact Or.inr (Or.inr h)
              rcases hcases with rfl | rfl | hp15
              · exact (no_primitive_disjoint_cover_11 hp' h1 h2 h3' hc).elim
              · exact (no_primitive_disjoint_cover_13 hp' h1 h2 h3' hc).elim
              · exact (no_primitive_disjoint_cover_prime hpprime hp15
                  hp' h1 h2 h3' hc).elim
    · -- a = 1：W₀ = 2s
      have hlay1 : 2 ^ 1 * s = 2 * s := by ring
      rw [hlay1] at hprim h01 h02 h12 hcover ⊢
      by_cases h25 : 25 ∣ s
      · -- 50t 族
        obtain ⟨t, ht⟩ := h25
        have htodd : Odd t := by
          have h := hsodd; rw [ht] at h; exact (Nat.odd_mul.mp h).2
        have ht0 : 0 < t := by
          rcases Nat.eq_zero_or_pos t with h0 | h0
          · rw [h0] at ht; simp at ht; omega
          · exact h0
        have hlay : 2 * s = 50 * t := by rw [ht]; ring
        rw [hlay] at hprim h01 h02 h12 hcover
        exact (no_primitive_disjoint_cover_50_mul_odd htodd ht0
          hprim h01 h02 h12 hcover).elim
      · by_cases h7 : 7 ∣ s
        · -- 下降到层 14
          obtain ⟨u, hu⟩ := h7
          have huodd : Odd u := by
            have h := hsodd; rw [hu] at h; exact (Nat.odd_mul.mp h).2
          have hu0 : 0 < u := by
            rcases Nat.eq_zero_or_pos u with h0 | h0
            · rw [h0] at hu; simp at hu; omega
            · exact h0
          have hlay : 2 * s = 14 * u := by rw [hu]; ring
          obtain ⟨hp', h1, h2, h3', hc⟩ := prim_descent_to_layer hlay
            huodd hu0 (by norm_num) hprim h01 h02 h12 hcover
          exact (no_primitive_disjoint_cover_14 hp' h1 h2 h3' hc).elim
        · by_cases h3 : 3 ∣ s
          · -- 30t 族
            have h15 : 15 ∣ s :=
              (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5s
            obtain ⟨t, ht⟩ := h15
            have htodd : Odd t := by
              have h := hsodd; rw [ht] at h; exact (Nat.odd_mul.mp h).2
            have ht0 : 0 < t := by
              rcases Nat.eq_zero_or_pos t with h0 | h0
              · rw [h0] at ht; simp at ht; omega
              · exact h0
            have hlay : 2 * s = 30 * t := by rw [ht]; ring
            rw [hlay] at hprim h01 h02 h12 hcover
            exact (no_primitive_disjoint_cover_30_mul_odd htodd ht0
              hprim h01 h02 h12 hcover).elim
          · -- 2P 族（或 s = 5 ⟹ W₀ = 10）
            by_cases hm1 : s / 5 = 1
            · have hs5 : s = 5 := by
                have h := Nat.mul_div_cancel' h5s; rw [hm1] at h; omega
              exact Or.inr (by omega)
            · obtain ⟨p, hpprime, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
              have hpdvd_s : p ∣ s := dvd_trans hpdvd
                ⟨5, by rw [mul_comm]; exact (Nat.mul_div_cancel' h5s).symm⟩
              have hp2 : p ≠ 2 := by
                rintro h; subst h
                obtain ⟨u, hu⟩ := hsodd
                obtain ⟨w, hw⟩ := hpdvd_s
                omega
              have hp3 : p ≠ 3 := by
                rintro h; subst h; exact h3 hpdvd_s
              have hp5 : p ≠ 5 := by
                rintro h; subst h
                have h25' : 25 ∣ s := by
                  obtain ⟨c, hc⟩ := hpdvd
                  exact ⟨c, by rw [← Nat.mul_div_cancel' h5s, hc]; ring⟩
                exact h25 h25'
              have hp7 : p ≠ 7 := by
                rintro h; subst h; exact h7 hpdvd_s
              have hp11 : 11 ≤ p := by
                by_contra hcon
                have hlt : p < 11 := lt_of_not_ge hcon
                have hp2le : 2 ≤ p := hpprime.two_le
                interval_cases p
                · exact hp2 rfl
                · exact hp3 rfl
                · exact ((by decide : ¬ Nat.Prime 4) hpprime).elim
                · exact hp5 rfl
                · exact ((by decide : ¬ Nat.Prime 6) hpprime).elim
                · exact hp7 rfl
                · exact ((by decide : ¬ Nat.Prime 8) hpprime).elim
                · exact ((by decide : ¬ Nat.Prime 9) hpprime).elim
                · exact ((by decide : ¬ Nat.Prime 10) hpprime).elim
              have hcop : Nat.Coprime 5 p := by
                rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)]
                intro h5p
                rcases (Nat.dvd_prime hpprime).mp h5p with h | h
                · norm_num at h
                · exact hp5 h.symm
              have h5p : 5 * p ∣ s :=
                hcop.mul_dvd_of_dvd_of_dvd h5s hpdvd_s
              exact (no_primitive_disjoint_cover_two_mul_of_five_prime_dvd
                hs0 hsodd hpprime hp11 h5p hprim h01 h02 h12 hcover).elim
    · -- a = 2：W₀ = 4s = 20t，下降到层 20
      obtain ⟨t, ht⟩ := h5s
      have htodd : Odd t := by
        have h := hsodd; rw [ht] at h; exact (Nat.odd_mul.mp h).2
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0] at ht; simp at ht; omega
        · exact h0
      have hlay : 2 ^ 2 * s = 20 * t := by rw [ht]; ring
      obtain ⟨hp', h1, h2, h3', hc⟩ := prim_descent_to_layer hlay
        htodd ht0 (by norm_num) hprim h01 h02 h12 hcover
      exact (no_primitive_disjoint_cover_20 hp' h1 h2 h3' hc).elim
    · -- a = 3：W₀ = 8s = 40t，40t 族
      obtain ⟨t, ht⟩ := h5s
      have htodd : Odd t := by
        have h := hsodd; rw [ht] at h; exact (Nat.odd_mul.mp h).2
      have ht0 : 0 < t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0] at ht; simp at ht; omega
        · exact h0
      have hlay : 2 ^ 3 * s = 40 * t := by rw [ht]; ring
      rw [hlay] at hprim h01 h02 h12 hcover
      exact (no_primitive_disjoint_cover_40_mul_odd htodd ht0
        hprim h01 h02 h12 hcover).elim
  · -- a ≥ 4：2 幂族（M32 估值筛）
    exact (no_primitive_disjoint_cover_pow2_mul_odd ha hsodd hs0
      hprim h01 h02 h12 hcover).elim

/-- **支 (iii) 的 P-C 接线（核心层）**：不交覆盖 ∧
`5 ∣ (W / d₀)` ⟹ `W / d₀ ∈ {5, 10}`，其中
`d₀ = gcd(W, v₀, v₁, v₂)`。经原始下降（M21）把约化构型
送入组装定理 `pc_assembled`。这是 v14 新增析取支
(iii-d)「`5 ∣ (W/d₀)`」在核心层放电的桥引理。 -/
theorem branch_iii_pc {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (h01 : (BadF5 W v₀ ∩ BadF5 W v₁).card = 0)
    (h02 : (BadF5 W v₀ ∩ BadF5 W v₂).card = 0)
    (h12 : (BadF5 W v₁ ∩ BadF5 W v₂).card = 0)
    (hcover : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂
      = Finset.range W)
    (h5 : 5 ∣ W / Nat.gcd W (v₀.gcd (v₁.gcd v₂))) :
    W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)) = 5
      ∨ W / Nat.gcd W (v₀.gcd (v₁.gcd v₂)) = 10 := by
  obtain ⟨hc, hq1, hq2, hq3, hprim⟩ :=
    disjoint_cover_primitive_descent hW hcover h01 h02 h12
  exact pc_assembled
    (Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hW))
    h5 hprim hq1 hq2 hq3 hc

end LonelyRunner
