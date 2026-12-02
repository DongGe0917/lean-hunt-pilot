/-
# K4Bad2 — 2-FC 层 F2 坏集的 mod 4（里程碑 29：K4-1d-B 关闭，偶 W 版）

M28 的 K4-1d-B 陈述（2-FC 覆盖 + 整体 `gcd = 1` ⟹ `4 ∣ |Bad₂|`）
**缺 `Even W` 假设**：奇 W 反例已由探针实测
（`W = 75`、FC 对 `(25, 50)`、F2 杀手 `9`、整体 gcd `= 1`、
`|Bad₂| = 30`，见进展-29 §3）——该陈述须加偶性，记此勘误。

偶 W 版证明：`|Bad₂| ≡ g₂ · e₂ (mod 4)`（`badF5_card_sub_mod_four`
+ `2W ≡ 0 (mod 4)`）。设 `4 ∤ g₂ e₂`，查 `e5Of` 两表：

* `v'₂` 奇：`e₂ ∈ {0, ±4}` 直接给 `4 ∣ g₂ e₂`；`e₂ = ±2` 迫
  `g₂` 奇，`W'₂ % 10 ∈ {1, 9}` 迫 `W` 奇（矛盾），
  `% 10 ∈ {4, 6}` 由 `gcd (g₂, 10) = 1`（`g₂` 奇 + `5 ∤ g₂`）
  与 `10 ∣ W` 迫 `10 ∣ W'₂`（矛盾）；
* `v'₂` 偶：`e₂` 奇迫 `g₂ % 4 ≠ 0`；`g₂` 奇迫 `W` 奇（矛盾）；
  余下坏类型 `g₂ % 4 = 2` 联动分类定理：`W % 4 = 2` 且
  `5 ∣ W` 给 `W % 20 = 10`，分类迫 `W'₀ = W'₁ ∈ {3, 4, 8}`，
  `4 ∣ W'₀` 与 `W % 4 = 2` 矛盾 ⟹ `W'₀ = 3`，于是
  `g₀ = g₁ = W / 3` 为偶（`3 g₀ = W ≡ 10 (mod 20)`），
  FC 杀手皆偶、F2 杀手亦偶（`2 ∣ g₂`），与整体 `gcd = 1` 冲突。

假设 (ii) 全程未使用。
-/

import LonelyRunner.K4Main
import LonelyRunner.K4TwoFC
import LonelyRunner.K4Classif

namespace LonelyRunner

/-- **K4-1d-B 关闭（偶 W 版）**：偶 `W`、2-FC 覆盖、整体
公因子皆 `≤ 1` 时 `4 ∣ |BadF5 W v₂|`。 -/
theorem bad2_card_four_dvd_of_even {W v₀ v₁ v₂ : ℕ} (hW : 0 < W)
    (hEven : Even W)
    (hcov : BadF5 W v₀ ∪ BadF5 W v₁ ∪ BadF5 W v₂ = Finset.range W)
    (hfc0 : 5 ∣ v₀.gcd W) (hfc1 : 5 ∣ v₁.gcd W) (h2 : ¬ 5 ∣ v₂.gcd W)
    (hv₀ : 0 < v₀ ∧ v₀ < W) (hv₁ : 0 < v₁ ∧ v₁ < W)
    (hgcd : ∀ d : ℕ, d ∣ v₀ → d ∣ v₁ → d ∣ v₂ → d ∣ W → d ≤ 1) :
    4 ∣ (BadF5 W v₂).card := by
  classical
  have h5W : 5 ∣ W := dvd_trans hfc0 (Nat.gcd_dvd_right v₀ W)
  have hshadow := badF5_card_sub_mod_four (W := W) (v := v₂) hW
  have h2W : (4 : ℤ) ∣ 2 * (W : ℤ) := by
    obtain ⟨k, hk⟩ := hEven
    exact ⟨k, by rw [hk]; push_cast; ring⟩
  suffices hsuff : (4 : ℤ) ∣ (v₂.gcd W : ℤ) * e5Of W v₂ by
    have hcard : (4 : ℤ) ∣ ((BadF5 W v₂).card : ℤ) := by
      have hsum : ((BadF5 W v₂).card : ℤ)
          = (((BadF5 W v₂).card : ℤ)
            - (2 * (W : ℤ) + (v₂.gcd W : ℤ) * e5Of W v₂))
            + (2 * (W : ℤ) + (v₂.gcd W : ℤ) * e5Of W v₂) := by ring
      rw [hsum]
      exact Int.dvd_add hshadow (by rw [add_comm]; exact Int.dvd_add hsuff h2W)
    exact_mod_cast hcard
  by_contra hcon
  -- 辅助：两侧皆奇则 `W` 奇，与偶性矛盾
  have hWodd_contra : Odd (v₂.gcd W) → Odd (W / v₂.gcd W) → False := by
    intro ho1 ho2
    have hoddW : Odd W := by
      have e := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)
      rw [← e]
      exact Nat.odd_mul.mpr ⟨ho1, ho2⟩
    obtain ⟨a, ha⟩ := hEven
    obtain ⟨b, hb⟩ := hoddW
    omega
  -- 辅助：`e₂ = ±2` 时 `g₂` 奇
  have hg2odd_of : e5Of W v₂ = 2 ∨ e5Of W v₂ = -2 → Odd (v₂.gcd W) := by
    intro he
    rcases Nat.even_or_odd (v₂.gcd W) with hev | hodd
    · exfalso
      obtain ⟨k, hk⟩ := hev
      apply hcon
      have hcast : ((v₂.gcd W : ℕ) : ℤ) = 2 * (k : ℤ) := by
        rw [hk]; push_cast; ring
      rcases he with h | h
      · exact ⟨(k : ℤ), by rw [h, hcast]; ring⟩
      · exact ⟨-(k : ℤ), by rw [h, hcast]; ring⟩
    · exact hodd
  -- 辅助：`4 ∤ g₂`
  have hg2n4 : ¬ 4 ∣ v₂.gcd W := by
    intro h4
    apply hcon
    obtain ⟨k, hk⟩ := h4
    have hcast : ((v₂.gcd W : ℕ) : ℤ) = 4 * (k : ℤ) := by
      exact_mod_cast hk
    exact ⟨(k : ℤ) * e5Of W v₂, by rw [hcast]; ring⟩
  rcases Nat.even_or_odd (v₂ / v₂.gcd W) with hev | hodd
  · -- `v'₂` 偶支
    have htable := e5Of_even_table hW hev
    have hW2'odd : Odd (W / v₂.gcd W) := by
      rcases htable with h | h | h | h | h <;>
        exact Nat.odd_iff.mpr (by omega)
    have hg2mod : v₂.gcd W % 4 = 1 ∨ v₂.gcd W % 4 = 2
        ∨ v₂.gcd W % 4 = 3 := by
      have hne : v₂.gcd W % 4 ≠ 0 :=
        fun hz => hg2n4 (Nat.dvd_of_mod_eq_zero hz)
      omega
    rcases hg2mod with hm | hm | hm
    · exact hWodd_contra (Nat.odd_iff.mpr (by omega)) hW2'odd
    · -- 坏类型 `g₂ % 4 = 2`：分类联动
      have hW4 : W % 4 = 2 := by
        have hg2e : v₂.gcd W = 2 * (v₂.gcd W / 2) := by
          have h := Nat.div_add_mod (v₂.gcd W) 2
          have h2m : v₂.gcd W % 2 = 0 := by omega
          omega
        have huodd : Odd (v₂.gcd W / 2) := by
          have h := Nat.div_add_mod (v₂.gcd W) 4
          rw [hm] at h
          have h2 := Nat.div_add_mod (v₂.gcd W) 2
          have h2m : v₂.gcd W % 2 = 0 := by omega
          rw [h2m] at h2
          have hval : v₂.gcd W / 2 = 2 * (v₂.gcd W / 4) + 1 := by omega
          exact ⟨v₂.gcd W / 4, hval⟩
        obtain ⟨t, ht⟩ : ∃ t, v₂.gcd W / 2 * (W / v₂.gcd W) = 2 * t + 1 :=
          Nat.odd_mul.mpr ⟨huodd, hW2'odd⟩
        have hWeq : W = v₂.gcd W * (W / v₂.gcd W) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)).symm
        have hWval : W = 2 * (2 * t + 1) := by
          have step : W = (2 * (v₂.gcd W / 2)) * (W / v₂.gcd W) := by
            rw [← hg2e]; exact hWeq
          calc W = (2 * (v₂.gcd W / 2)) * (W / v₂.gcd W) := step
          _ = 2 * (v₂.gcd W / 2 * (W / v₂.gcd W)) := by ring
          _ = 2 * (2 * t + 1) := by rw [ht]
        omega
      have hW20 : W % 20 = 10 := by omega
      obtain ⟨hWeq', hW'mem, -⟩ :=
        two_fc_classif hW h5W hcov hfc0 hfc1 h2 hv₀ hv₁
      have hW'3 : W / v₀.gcd W = 3 := by
        rcases hW'mem with h | h | h
        · exact h
        · exfalso
          have h4W : 4 ∣ W := ⟨v₀.gcd W, by
            calc W = (v₀.gcd W) * (W / v₀.gcd W) :=
                (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
            _ = (v₀.gcd W) * 4 := by rw [h]
            _ = 4 * (v₀.gcd W) := by ring⟩
          have hz : W % 4 = 0 := Nat.mod_eq_zero_of_dvd h4W
          omega
        · exfalso
          have h4W : 4 ∣ W := ⟨2 * v₀.gcd W, by
            calc W = (v₀.gcd W) * (W / v₀.gcd W) :=
                (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
            _ = (v₀.gcd W) * 8 := by rw [h]
            _ = 4 * (2 * v₀.gcd W) := by ring⟩
          have hz : W % 4 = 0 := Nat.mod_eq_zero_of_dvd h4W
          omega
      have hg0even : Even (v₀.gcd W) := by
        have h3g : 3 * v₀.gcd W = W := by
          have e := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)
          rw [hW'3, Nat.mul_comm] at e
          exact e
        rcases Nat.even_or_odd (v₀.gcd W) with he | ho
        · exact he
        · exfalso
          obtain ⟨b, hb⟩ := ho
          obtain ⟨a, ha⟩ := hEven
          omega
      have hg1even : Even (v₁.gcd W) := by
        have h3g : 3 * v₁.gcd W = W := by
          have e := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)
          have hW1'3 : W / v₁.gcd W = 3 := by rw [← hWeq']; exact hW'3
          rw [hW1'3, Nat.mul_comm] at e
          exact e
        rcases Nat.even_or_odd (v₁.gcd W) with he | ho
        · exact he
        · exfalso
          obtain ⟨b, hb⟩ := ho
          obtain ⟨a, ha⟩ := hEven
          omega
      have hdvd0 : 2 ∣ v₀ :=
        dvd_trans hg0even.two_dvd (Nat.gcd_dvd_left v₀ W)
      have hdvd1 : 2 ∣ v₁ :=
        dvd_trans hg1even.two_dvd (Nat.gcd_dvd_left v₁ W)
      have hdvd2 : 2 ∣ v₂ :=
        dvd_trans (Nat.dvd_of_mod_eq_zero (by omega : v₂.gcd W % 2 = 0))
          (Nat.gcd_dvd_left v₂ W)
      have hdvdW : 2 ∣ W := hEven.two_dvd
      have hle := hgcd 2 hdvd0 hdvd1 hdvd2 hdvdW
      omega
    · exact hWodd_contra (Nat.odd_iff.mpr (by omega)) hW2'odd
  · -- `v'₂` 奇支
    have htable := e5Of_odd_table hW hodd
    have key : (e5Of W v₂ = 2 ∨ e5Of W v₂ = -2)
        ∧ ((W / v₂.gcd W) % 10 = 1 ∨ (W / v₂.gcd W) % 10 = 4
          ∨ (W / v₂.gcd W) % 10 = 6 ∨ (W / v₂.gcd W) % 10 = 9) := by
      rcases htable with h | h | h | h | h | h | h | h | h | h
      · exact absurd ⟨0, by rw [h.2]; ring⟩ hcon
      · exact ⟨Or.inr h.2, Or.inl h.1⟩
      · exact absurd ⟨-(v₂.gcd W : ℤ), by rw [h.2]; ring⟩ hcon
      · exact absurd ⟨(v₂.gcd W : ℤ), by rw [h.2]; ring⟩ hcon
      · exact ⟨Or.inl h.2, Or.inr (Or.inl h.1)⟩
      · exact absurd ⟨0, by rw [h.2]; ring⟩ hcon
      · exact ⟨Or.inr h.2, Or.inr (Or.inr (Or.inl h.1))⟩
      · exact absurd ⟨-(v₂.gcd W : ℤ), by rw [h.2]; ring⟩ hcon
      · exact absurd ⟨(v₂.gcd W : ℤ), by rw [h.2]; ring⟩ hcon
      · exact ⟨Or.inl h.2, Or.inr (Or.inr (Or.inr h.1))⟩
    have hg2odd : Odd (v₂.gcd W) := hg2odd_of key.1
    -- `gcd (g₂, 10) = 1`（`% 10 ∈ {4, 6}` 两案共用）
    have hcop10 : Nat.Coprime (v₂.gcd W) 10 := by
      have hdiv10 : ∀ g : ℕ, g < 11 → g ∣ 10
          → g = 1 ∨ g = 2 ∨ g = 5 ∨ g = 10 := by decide
      have hgcd10 : Nat.gcd (v₂.gcd W) 10 = 1 := by
        have h1 : Nat.gcd (v₂.gcd W) 10 ∣ 10 := Nat.gcd_dvd_right _ _
        have h2le : Nat.gcd (v₂.gcd W) 10 < 11 :=
          lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) h1) (by norm_num)
        rcases hdiv10 _ h2le h1 with h | h | h | h
        · exact h
        · exfalso
          have hd2 : 2 ∣ v₂.gcd W := h ▸ Nat.gcd_dvd_left _ _
          obtain ⟨k, hk⟩ := hd2
          obtain ⟨b, hb⟩ := hg2odd
          omega
        · exfalso
          exact h2 (h ▸ Nat.gcd_dvd_left _ _)
        · exfalso
          have hd10 : 10 ∣ v₂.gcd W := h ▸ Nat.gcd_dvd_left _ _
          obtain ⟨k, hk⟩ := hd10
          exact h2 ⟨2 * k, by rw [hk]; ring⟩
      exact hgcd10
    have h10W2' : (W / v₂.gcd W) % 10 = 0 → False := by
      intro hz
      rcases key.2 with hr | hr | hr | hr <;> omega
    rcases key.2 with hr | hr | hr | hr
    · exact hWodd_contra hg2odd (Nat.odd_iff.mpr (by omega))
    · exfalso
      apply h10W2'
      have h10W : 10 ∣ W :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) hEven.two_dvd h5W
      have e : (v₂.gcd W) * (W / v₂.gcd W) = W :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)
      have h10prod : 10 ∣ (v₂.gcd W) * (W / v₂.gcd W) := by
        rw [e]; exact h10W
      have h10 : 10 ∣ W / v₂.gcd W :=
        hcop10.symm.dvd_of_dvd_mul_left h10prod
      exact Nat.mod_eq_zero_of_dvd h10
    · exfalso
      apply h10W2'
      have h10W : 10 ∣ W :=
        Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 5) hEven.two_dvd h5W
      have e : (v₂.gcd W) * (W / v₂.gcd W) = W :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)
      have h10prod : 10 ∣ (v₂.gcd W) * (W / v₂.gcd W) := by
        rw [e]; exact h10W
      have h10 : 10 ∣ W / v₂.gcd W :=
        hcop10.symm.dvd_of_dvd_mul_left h10prod
      exact Nat.mod_eq_zero_of_dvd h10
    · exact hWodd_contra hg2odd (Nat.odd_iff.mpr (by omega))

end LonelyRunner
