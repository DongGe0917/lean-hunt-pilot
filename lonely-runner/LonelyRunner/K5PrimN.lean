/-
# K5PrimN — 里程碑 47：N 族本原性排除

N 族（无载体、非零乘积和 `Σ pᵢ = -2W`）在本原性口径下为空：
任何满足 N 族面（`0 < W`、`6 ∣ W`、不交失败、N 严格不等式组）
的构型，其四名杀手速度连同锚 `W` 必有公因子 `2` 或 `3`，
从而与装配层的整体 gcd 链 `= 1` 矛盾，`h2_5` 在 N 分支放电。

注意（M45 逐字口径）：`K5RescueN'` 本身**不**空——见证
`(2,10,14,12)@W=18` 满足其面（极大性 ✓、裕量 8）；本文件关闭的
只是「N 面 + 本原性」组合，装配 gcd 假设在 `h2_5` 层现成可用。

证明骨架（纸面全证见 `进展-47.md` §3）：
型分布 (a₂, a₃)（a_d = 不被 d 整除的杀手数）：
轨道引理给出 a₃ ≥ 2 ⟹ a₃ = 4、a₂ ≥ 3 ⟹ a₂ = 4；
剩余型多重集 {DDDD, CDDD, BDDD, ADDD, BCDD, BBDD, BBCD, ABDD}
逐个被乘积算术（`killer_profile` 四模析取 + `n_arith_kill`）杀死。
-/

import LonelyRunner.K5RescueAudit
import Mathlib.Tactic.IntervalCases

namespace LonelyRunner

/-! ## 区域引理（BadF6 层：模数 `12c`，坏弧半径 `2c`）

`W = 6c` 时 BadF6 的模数为 `2W = 12c`，坏条件
`6 * min r (12c - r) < 12c` 即 `min r (12c - r) < 2c`。
圆平移 `W/3`（点坐标 `+4c`）与 `W/2`（点坐标 `+6c`）在剩余量
坐标的平移量为 `4c·v`、`6c·v`；`3 ∤ v` 时前者 `≡ ±4c`，
`2 ∤ v` 时后者 `≡ 6c`——三种平移都把坏弧送到与原弧不交处。 -/

/-- **区域引理**：坏弧与其 `4c` / `6c` / `8c` 平移像不交。 -/
theorem badZone12 {c A s : ℕ} (hc : 0 < c)
    (hs : s = 4 * c ∨ s = 6 * c ∨ s = 8 * c)
    (h1 : 6 * min (A % (12 * c)) (12 * c - A % (12 * c)) < 12 * c)
    (h2 : 6 * min ((A + s) % (12 * c)) (12 * c - (A + s) % (12 * c))
      < 12 * c) : False := by
  have hM : 0 < 12 * c := by omega
  have hr : A % (12 * c) < 12 * c := Nat.mod_lt _ hM
  have hmod : (A + s) % (12 * c) = (A % (12 * c) + s) % (12 * c) := by
    have hslt : s % (12 * c) = s :=
      Nat.mod_eq_of_lt (by rcases hs with rfl | rfl | rfl <;> omega)
    rw [Nat.add_mod, hslt]
  rw [hmod] at h2
  have hsplit : (A % (12 * c) + s) % (12 * c)
      = if A % (12 * c) + s < 12 * c then A % (12 * c) + s
        else A % (12 * c) + s - 12 * c := by
    by_cases hlt : A % (12 * c) + s < 12 * c
    · rw [if_pos hlt]
      exact Nat.mod_eq_of_lt hlt
    · rw [if_neg hlt]
      have hlt2 : A % (12 * c) + s < 2 * (12 * c) := by
        rcases hs with rfl | rfl | rfl <;> omega
      calc (A % (12 * c) + s) % (12 * c)
          = ((A % (12 * c) + s) - 12 * c) % (12 * c) :=
            Nat.mod_eq_sub_mod (by omega)
        _ = A % (12 * c) + s - 12 * c :=
            Nat.mod_eq_of_lt (by omega)
  rw [hsplit] at h2
  rcases hs with rfl | rfl | rfl <;> split at h2 <;> omega


/-! ## 输运恒等式：平移点的剩余量 -/

/-- τ 输运：点 `m ↦ (m + 2c) % 6c` 使剩余量增加 `4c·v`（mod `12c`）。 -/
theorem residue_shift_tau {c v m : ℕ} (hm : m < 6 * c) :
    ((2 * ((m + 2 * c) % (6 * c)) + 1) * v) % (12 * c)
      = ((2 * m + 1) * v + 4 * c * v) % (12 * c) := by
  by_cases hlt : m + 2 * c < 6 * c
  · rw [Nat.mod_eq_of_lt hlt]
    congr 1
    ring
  · have hτ : (m + 2 * c) % (6 * c) = m + 2 * c - 6 * c := by
      rw [Nat.mod_eq_sub_mod (by omega : 6 * c ≤ m + 2 * c)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hτ]
    have e2 : ((2 * m + 1) * v + 4 * c * v) % (12 * c)
        = ((2 * (m + 2 * c - 6 * c) + 1) * v) % (12 * c) := by
      have e1 : (2 * m + 1) * v + 4 * c * v
          = (2 * (m + 2 * c - 6 * c) + 1) * v + (12 * c) * v := by
        have hlin : 2 * (m + 2 * c - 6 * c) + 1 + 12 * c
            = 2 * m + 1 + 4 * c := by omega
        calc (2 * m + 1) * v + 4 * c * v = ((2 * m + 1) + 4 * c) * v := by ring
          _ = (2 * (m + 2 * c - 6 * c) + 1 + 12 * c) * v := by rw [hlin]
          _ = (2 * (m + 2 * c - 6 * c) + 1) * v + (12 * c) * v := by ring
      rw [e1, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    exact e2.symm

/-- ρ 输运：点 `m ↦ (m + 3c) % 6c` 使剩余量增加 `6c·v`（mod `12c`）。 -/
theorem residue_shift_rho {c v m : ℕ} (hm : m < 6 * c) :
    ((2 * ((m + 3 * c) % (6 * c)) + 1) * v) % (12 * c)
      = ((2 * m + 1) * v + 6 * c * v) % (12 * c) := by
  by_cases hlt : m + 3 * c < 6 * c
  · rw [Nat.mod_eq_of_lt hlt]
    congr 1
    ring
  · have hρ : (m + 3 * c) % (6 * c) = m + 3 * c - 6 * c := by
      rw [Nat.mod_eq_sub_mod (by omega : 6 * c ≤ m + 3 * c)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hρ]
    have e2 : ((2 * m + 1) * v + 6 * c * v) % (12 * c)
        = ((2 * (m + 3 * c - 6 * c) + 1) * v) % (12 * c) := by
      have e1 : (2 * m + 1) * v + 6 * c * v
          = (2 * (m + 3 * c - 6 * c) + 1) * v + (12 * c) * v := by
        have hlin : 2 * (m + 3 * c - 6 * c) + 1 + 12 * c
            = 2 * m + 1 + 6 * c := by omega
        calc (2 * m + 1) * v + 6 * c * v = ((2 * m + 1) + 6 * c) * v := by ring
          _ = (2 * (m + 3 * c - 6 * c) + 1 + 12 * c) * v := by rw [hlin]
          _ = (2 * (m + 3 * c - 6 * c) + 1) * v + (12 * c) * v := by ring
      rw [e1, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    exact e2.symm

/-! ## 桥引理：平移量 mod 12c 的归约 -/

/-- `4c·v` 的桥：只依赖 `v % 3`。 -/
theorem bridge4 {c v A : ℕ} :
    (A + 4 * c * v) % (12 * c) = (A + 4 * c * (v % 3)) % (12 * c) := by
  have e : 4 * c * v = 4 * c * (v % 3) + (12 * c) * (v / 3) := by
    conv_lhs => rw [show v = 3 * (v / 3) + v % 3 from (Nat.div_add_mod v 3).symm]
    ring
  rw [show A + 4 * c * v = (A + 4 * c * (v % 3)) + (12 * c) * (v / 3) by
    rw [e]; ring, Nat.add_mul_mod_self_left]

/-- `8c·v` 的桥：只依赖 `v % 3`。 -/
theorem bridge8 {c v A : ℕ} :
    (A + 8 * c * v) % (12 * c) = (A + 8 * c * (v % 3)) % (12 * c) := by
  have e : 8 * c * v = 8 * c * (v % 3) + (12 * c) * (2 * (v / 3)) := by
    conv_lhs => rw [show v = 3 * (v / 3) + v % 3 from (Nat.div_add_mod v 3).symm]
    ring
  rw [show A + 8 * c * v = (A + 8 * c * (v % 3)) + (12 * c) * (2 * (v / 3)) by
    rw [e]; ring, Nat.add_mul_mod_self_left]

/-- `6c·v`（`v` 奇）的桥：归约到 `6c`。 -/
theorem bridge6 {c v A : ℕ} (hodd : v % 2 = 1) :
    (A + 6 * c * v) % (12 * c) = (A + 6 * c) % (12 * c) := by
  have e : 6 * c * v = 6 * c + (12 * c) * (v / 2) := by
    conv_lhs => rw [show v = 2 * (v / 2) + v % 2 from (Nat.div_add_mod v 2).symm,
      hodd]
    ring
  rw [show A + 6 * c * v = (A + 6 * c) + (12 * c) * (v / 2) by
    rw [e]; ring, Nat.add_mul_mod_self_left]

/-! ## 不变性与区域排除（BadF6 层） -/

/-- τ 不变性：`3 ∣ v` 时坏集在平移 `2c` 下不变。 -/
theorem mem_badF6_tau {c v m : ℕ} (hc : 0 < c) (h3 : 3 ∣ v)
    (hm : m < 6 * c) :
    (m + 2 * c) % (6 * c) ∈ BadF6 (6 * c) v ↔ m ∈ BadF6 (6 * c) v := by
  have h2W : 2 * (6 * c) = 12 * c := by ring
  rw [mem_badF6, mem_badF6, h2W]
  obtain ⟨t, ht⟩ := h3
  have e : ∀ X : ℕ, (X + 4 * c * v) % (12 * c) = X % (12 * c) := by
    intro X
    have e1 : X + 4 * c * v = X + (12 * c) * t := by
      have : 4 * c * v = (12 * c) * t := by rw [ht]; ring
      rw [this]
    rw [e1, Nat.add_mul_mod_self_left]
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨hm, ?_⟩
    rw [residue_shift_tau hm, e] at hb
    exact hb
  · rintro ⟨-, hb⟩
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [residue_shift_tau hm, e]
    exact hb

/-- τ 区域排除：`3 ∤ v` 时坏点平移 `2c` 后不坏。 -/
theorem not_mem_badF6_tau {c v m : ℕ} (hc : 0 < c) (h3 : ¬ 3 ∣ v)
    (hm : m ∈ BadF6 (6 * c) v) :
    (m + 2 * c) % (6 * c) ∉ BadF6 (6 * c) v := by
  have h2W : 2 * (6 * c) = 12 * c := by ring
  intro hbad
  rw [mem_badF6, h2W] at hm
  rw [mem_badF6, h2W] at hbad
  obtain ⟨hmW, hb1⟩ := hm
  obtain ⟨-, hb2⟩ := hbad
  rw [residue_shift_tau hmW, bridge4] at hb2
  have hv3 : v % 3 = 1 ∨ v % 3 = 2 := by
    have hlt : v % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne : v % 3 ≠ 0 := by
      intro hz
      exact h3 (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hzone : 4 * c * (v % 3) = 4 * c ∨ 4 * c * (v % 3) = 6 * c
      ∨ 4 * c * (v % 3) = 8 * c := by
    rcases hv3 with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr (Or.inr (by rw [h]; ring))
  have hb1' : 6 * min (((2 * m + 1) * v) % (12 * c))
      (12 * c - ((2 * m + 1) * v) % (12 * c)) < 12 * c := hb1
  have hb2' : 6 * min (((2 * m + 1) * v + 4 * c * (v % 3)) % (12 * c))
      (12 * c - ((2 * m + 1) * v + 4 * c * (v % 3)) % (12 * c)) < 12 * c := hb2
  exact badZone12 hc hzone hb1' hb2'

/-- ρ 不变性：`2 ∣ v` 时坏集在平移 `3c` 下不变。 -/
theorem mem_badF6_rho {c v m : ℕ} (hc : 0 < c) (h2 : 2 ∣ v)
    (hm : m < 6 * c) :
    (m + 3 * c) % (6 * c) ∈ BadF6 (6 * c) v ↔ m ∈ BadF6 (6 * c) v := by
  have h2W : 2 * (6 * c) = 12 * c := by ring
  rw [mem_badF6, mem_badF6, h2W]
  obtain ⟨t, ht⟩ := h2
  have e : ∀ X : ℕ, (X + 6 * c * v) % (12 * c) = X % (12 * c) := by
    intro X
    have e1 : X + 6 * c * v = X + (12 * c) * t := by
      have : 6 * c * v = (12 * c) * t := by rw [ht]; ring
      rw [this]
    rw [e1, Nat.add_mul_mod_self_left]
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨hm, ?_⟩
    rw [residue_shift_rho hm, e] at hb
    exact hb
  · rintro ⟨-, hb⟩
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [residue_shift_rho hm, e]
    exact hb

/-- ρ 区域排除：`2 ∤ v` 时坏点平移 `3c` 后不坏。 -/
theorem not_mem_badF6_rho {c v m : ℕ} (hc : 0 < c) (h2 : ¬ 2 ∣ v)
    (hm : m ∈ BadF6 (6 * c) v) :
    (m + 3 * c) % (6 * c) ∉ BadF6 (6 * c) v := by
  have h2W : 2 * (6 * c) = 12 * c := by ring
  intro hbad
  rw [mem_badF6, h2W] at hm
  rw [mem_badF6, h2W] at hbad
  obtain ⟨hmW, hb1⟩ := hm
  obtain ⟨-, hb2⟩ := hbad
  rw [residue_shift_rho hmW] at hb2
  have hodd : v % 2 = 1 := by
    have hlt : v % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have hne : v % 2 ≠ 0 := by
      intro hz
      exact h2 (Nat.dvd_of_mod_eq_zero hz)
    omega
  rw [bridge6 hodd] at hb2
  have hb1' : 6 * min (((2 * m + 1) * v) % (12 * c))
      (12 * c - ((2 * m + 1) * v) % (12 * c)) < 12 * c := hb1
  have hb2' : 6 * min (((2 * m + 1) * v + 6 * c) % (12 * c))
      (12 * c - ((2 * m + 1) * v + 6 * c) % (12 * c)) < 12 * c := hb2
  exact badZone12 hc (Or.inr (Or.inl rfl)) hb1' hb2'


/-- 通用回拉：`(X % n + Y) % n = (X + Y) % n`。 -/
theorem mod_pullback {n X Y : ℕ} : (X % n + Y) % n = (X + Y) % n := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- τ² 区域排除：`3 ∤ v` 时坏点平移 `4c`（两次 τ）后仍不坏。 -/
theorem not_mem_badF6_tau2 {c v m : ℕ} (hc : 0 < c) (h3 : ¬ 3 ∣ v)
    (hm : m ∈ BadF6 (6 * c) v) :
    ((m + 2 * c) % (6 * c) + 2 * c) % (6 * c) ∉ BadF6 (6 * c) v := by
  have h2W : 2 * (6 * c) = 12 * c := by ring
  intro hbad
  rw [mem_badF6, h2W] at hm
  rw [mem_badF6, h2W] at hbad
  obtain ⟨hmW, hb1⟩ := hm
  obtain ⟨-, hb2⟩ := hbad
  have hτW : (m + 2 * c) % (6 * c) < 6 * c := Nat.mod_lt _ (by omega)
  have step1 := residue_shift_tau (c := c) (v := v)
    (m := (m + 2 * c) % (6 * c)) hτW
  rw [step1] at hb2
  have pullback : ∀ X Y : ℕ, (X % (12 * c) + Y) % (12 * c) = (X + Y) % (12 * c) :=
    fun X Y => mod_pullback
  rw [← pullback, residue_shift_tau hmW, pullback] at hb2
  have hres : ((2 * m + 1) * v + 4 * c * v + 4 * c * v) % (12 * c)
      = ((2 * m + 1) * v + 8 * c * v) % (12 * c) := by
    congr 1
    ring
  rw [hres, bridge8] at hb2
  have hv3 : v % 3 = 1 ∨ v % 3 = 2 := by
    have hlt : v % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne : v % 3 ≠ 0 := by
      intro hz
      exact h3 (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hb1' : 6 * min (((2 * m + 1) * v) % (12 * c))
      (12 * c - ((2 * m + 1) * v) % (12 * c)) < 12 * c := hb1
  rcases hv3 with h | h
  · have hb2' : 6 * min (((2 * m + 1) * v + 8 * c * (v % 3)) % (12 * c))
        (12 * c - ((2 * m + 1) * v + 8 * c * (v % 3)) % (12 * c)) < 12 * c := hb2
    exact badZone12 hc (Or.inr (Or.inr (by simp [h]))) hb1' hb2'
  · have e16 : ((2 * m + 1) * v + 8 * c * (v % 3)) % (12 * c)
        = ((2 * m + 1) * v + 4 * c) % (12 * c) := by
      rw [h]
      rw [show (2 * m + 1) * v + 8 * c * 2
          = ((2 * m + 1) * v + 4 * c) + (12 * c) * 1 by ring,
        Nat.add_mul_mod_self_left]
    rw [e16] at hb2
    have hb2' : 6 * min (((2 * m + 1) * v + 4 * c) % (12 * c))
        (12 * c - ((2 * m + 1) * v + 4 * c) % (12 * c)) < 12 * c := hb2
    exact badZone12 hc (Or.inl rfl) hb1' hb2'

/-! ## 轨道事实（角色形式） -/

/-- **G 轨道事实**：两名 `3 ∣` 杀手 + 一名 `¬3 ∣` 杀手不可能
（第四名任意）。轨道 `{m, τm, τ²m}` 强制出矛盾。 -/
theorem orbit_G_role {c va vb vj vl : ℕ} (hc : 0 < c)
    (hfail : BadF6 (6 * c) va ∪ BadF6 (6 * c) vb ∪ BadF6 (6 * c) vj
      ∪ BadF6 (6 * c) vl = Finset.range (6 * c))
    (haj : (BadF6 (6 * c) va ∩ BadF6 (6 * c) vj).card = 0)
    (hbj : (BadF6 (6 * c) vb ∩ BadF6 (6 * c) vj).card = 0)
    (hjl : (BadF6 (6 * c) vj ∩ BadF6 (6 * c) vl).card = 0)
    (hBj : (BadF6 (6 * c) vj).Nonempty)
    (h3a : 3 ∣ va) (h3b : 3 ∣ vb) (h3j : ¬ 3 ∣ vj) : False := by
  obtain ⟨m, hm⟩ := hBj
  have hmW : m < 6 * c := (mem_badF6.mp hm).1
  have hτW : (m + 2 * c) % (6 * c) < 6 * c := Nat.mod_lt _ (by omega)
  have hτj : (m + 2 * c) % (6 * c) ∉ BadF6 (6 * c) vj :=
    not_mem_badF6_tau hc h3j hm
  have hτa : (m + 2 * c) % (6 * c) ∉ BadF6 (6 * c) va := by
    intro hτa
    have hma : m ∈ BadF6 (6 * c) va := (mem_badF6_tau hc h3a hmW).mp hτa
    have hne : (BadF6 (6 * c) va ∩ BadF6 (6 * c) vj).Nonempty :=
      ⟨m, Finset.mem_inter.mpr ⟨hma, hm⟩⟩
    have hpos := Finset.card_pos.mpr hne
    omega
  have hτb : (m + 2 * c) % (6 * c) ∉ BadF6 (6 * c) vb := by
    intro hτb
    have hmb : m ∈ BadF6 (6 * c) vb := (mem_badF6_tau hc h3b hmW).mp hτb
    have hne : (BadF6 (6 * c) vb ∩ BadF6 (6 * c) vj).Nonempty :=
      ⟨m, Finset.mem_inter.mpr ⟨hmb, hm⟩⟩
    have hpos := Finset.card_pos.mpr hne
    omega
  have hτcover : (m + 2 * c) % (6 * c) ∈ BadF6 (6 * c) va ∪ BadF6 (6 * c) vb
      ∪ BadF6 (6 * c) vj ∪ BadF6 (6 * c) vl := by
    rw [hfail]
    exact Finset.mem_range.mpr hτW
  have hτl : (m + 2 * c) % (6 * c) ∈ BadF6 (6 * c) vl := by
    rcases Finset.mem_union.mp hτcover with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact absurd h hτa
        · exact absurd h hτb
      · exact absurd h hτj
    · exact h
  by_cases h3l : 3 ∣ vl
  · have hτ2l : ((m + 2 * c) % (6 * c) + 2 * c) % (6 * c) ∈ BadF6 (6 * c) vl :=
      (mem_badF6_tau hc h3l hτW).mpr hτl
    have hτ3l : (((m + 2 * c) % (6 * c) + 2 * c) % (6 * c) + 2 * c) % (6 * c)
        ∈ BadF6 (6 * c) vl :=
      (mem_badF6_tau hc h3l (Nat.mod_lt _ (by omega))).mpr hτ2l
    have hτ3eq : (((m + 2 * c) % (6 * c) + 2 * c) % (6 * c) + 2 * c) % (6 * c)
        = m := by
      have p1 : (((m + 2 * c) % (6 * c) + 2 * c) % (6 * c) + 2 * c) % (6 * c)
          = ((m + 2 * c) % (6 * c) + 4 * c) % (6 * c) := by
        rw [mod_pullback]
        congr 1
        ring
      have p2 : ((m + 2 * c) % (6 * c) + 4 * c) % (6 * c) = m := by
        rw [mod_pullback,
          show (m + 2 * c) + 4 * c = m + (6 * c) * 1 by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmW]
      rw [p1, p2]
    rw [hτ3eq] at hτ3l
    have hne : (BadF6 (6 * c) vj ∩ BadF6 (6 * c) vl).Nonempty :=
      ⟨m, Finset.mem_inter.mpr ⟨hm, hτ3l⟩⟩
    have hpos := Finset.card_pos.mpr hne
    omega
  · have hτ2j : ((m + 2 * c) % (6 * c) + 2 * c) % (6 * c)
        ∉ BadF6 (6 * c) vj :=
      not_mem_badF6_tau2 hc h3j hm
    have hτ2a : ((m + 2 * c) % (6 * c) + 2 * c) % (6 * c)
        ∉ BadF6 (6 * c) va := by
      intro h2a
      have h1a : (m + 2 * c) % (6 * c) ∈ BadF6 (6 * c) va :=
        (mem_badF6_tau hc h3a hτW).mp h2a
      exact hτa h1a
    have hτ2b : ((m + 2 * c) % (6 * c) + 2 * c) % (6 * c)
        ∉ BadF6 (6 * c) vb := by
      intro h2b
      have h1b : (m + 2 * c) % (6 * c) ∈ BadF6 (6 * c) vb :=
        (mem_badF6_tau hc h3b hτW).mp h2b
      exact hτb h1b
    have hτ2l : ((m + 2 * c) % (6 * c) + 2 * c) % (6 * c)
        ∉ BadF6 (6 * c) vl :=
      not_mem_badF6_tau hc h3l hτl
    have hτ2cover : ((m + 2 * c) % (6 * c) + 2 * c) % (6 * c)
        ∈ BadF6 (6 * c) va ∪ BadF6 (6 * c) vb ∪ BadF6 (6 * c) vj
          ∪ BadF6 (6 * c) vl := by
      rw [hfail]
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    rcases Finset.mem_union.mp hτ2cover with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact hτ2a h
        · exact hτ2b h
      · exact hτ2j h
    · exact hτ2l h

/-- **H 轨道事实**：三名 `2 ∣` 杀手 + 一名 `¬2 ∣` 杀手不可能。
单步 ρ 平移即强制出矛盾。 -/
theorem orbit_H_role {c va vb vj vl : ℕ} (hc : 0 < c)
    (hfail : BadF6 (6 * c) va ∪ BadF6 (6 * c) vb ∪ BadF6 (6 * c) vj
      ∪ BadF6 (6 * c) vl = Finset.range (6 * c))
    (hal : (BadF6 (6 * c) va ∩ BadF6 (6 * c) vl).card = 0)
    (hbl : (BadF6 (6 * c) vb ∩ BadF6 (6 * c) vl).card = 0)
    (hjl : (BadF6 (6 * c) vj ∩ BadF6 (6 * c) vl).card = 0)
    (hBl : (BadF6 (6 * c) vl).Nonempty)
    (h2a : 2 ∣ va) (h2b : 2 ∣ vb) (h2j : 2 ∣ vj) (h2l : ¬ 2 ∣ vl) : False := by
  obtain ⟨m, hm⟩ := hBl
  have hmW : m < 6 * c := (mem_badF6.mp hm).1
  have hρW : (m + 3 * c) % (6 * c) < 6 * c := Nat.mod_lt _ (by omega)
  have hρl : (m + 3 * c) % (6 * c) ∉ BadF6 (6 * c) vl :=
    not_mem_badF6_rho hc h2l hm
  have hρa : (m + 3 * c) % (6 * c) ∉ BadF6 (6 * c) va := by
    intro hρa
    have hma : m ∈ BadF6 (6 * c) va := (mem_badF6_rho hc h2a hmW).mp hρa
    have hne : (BadF6 (6 * c) va ∩ BadF6 (6 * c) vl).Nonempty :=
      ⟨m, Finset.mem_inter.mpr ⟨hma, hm⟩⟩
    have hpos := Finset.card_pos.mpr hne
    omega
  have hρb : (m + 3 * c) % (6 * c) ∉ BadF6 (6 * c) vb := by
    intro hρb
    have hmb : m ∈ BadF6 (6 * c) vb := (mem_badF6_rho hc h2b hmW).mp hρb
    have hne : (BadF6 (6 * c) vb ∩ BadF6 (6 * c) vl).Nonempty :=
      ⟨m, Finset.mem_inter.mpr ⟨hmb, hm⟩⟩
    have hpos := Finset.card_pos.mpr hne
    omega
  have hρj : (m + 3 * c) % (6 * c) ∉ BadF6 (6 * c) vj := by
    intro hρj
    have hmj : m ∈ BadF6 (6 * c) vj := (mem_badF6_rho hc h2j hmW).mp hρj
    have hne : (BadF6 (6 * c) vj ∩ BadF6 (6 * c) vl).Nonempty :=
      ⟨m, Finset.mem_inter.mpr ⟨hmj, hm⟩⟩
    have hpos := Finset.card_pos.mpr hne
    omega
  have hρcover : (m + 3 * c) % (6 * c) ∈ BadF6 (6 * c) va ∪ BadF6 (6 * c) vb
      ∪ BadF6 (6 * c) vj ∪ BadF6 (6 * c) vl := by
    rw [hfail]
    exact Finset.mem_range.mpr hρW
  rcases Finset.mem_union.mp hρcover with h | h
  · rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hρa h
      · exact hρb h
    · exact hρj h
  · exact hρl h



/-! ## 型剖面：单杀手 divisibility 助手 -/

/-- `W' % 6 ∈ {2, 4}` 且 `6 ∣ g·W'` ⟹ `3 ∣ g`。 -/
theorem three_dvd_g_of_mod_two_or_four {g W' : ℕ} (h6 : 6 ∣ g * W')
    (hmod : W' % 6 = 2 ∨ W' % 6 = 4) : 3 ∣ g := by
  have h3 : 3 ∣ g * W' := dvd_trans (by norm_num) h6
  have hW' : W' = 2 * (W' / 2) := by omega
  rw [hW'] at h3
  have h3' : 3 ∣ (g * (W' / 2)) * 2 := by
    have e : g * (2 * (W' / 2)) = (g * (W' / 2)) * 2 := by ring
    rwa [e] at h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3' with h | h
  · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h
    · exact h
    · exfalso
      have hne : ¬ 3 ∣ (W' / 2) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      exact hne h
  · norm_num at h

/-- `W' % 6 = 3` 且 `6 ∣ g·W'` ⟹ `2 ∣ g`。 -/
theorem two_dvd_g_of_mod_three {g W' : ℕ} (h6 : 6 ∣ g * W')
    (hmod : W' % 6 = 3) : 2 ∣ g := by
  have h2 : 2 ∣ g * W' := dvd_trans (by norm_num) h6
  have hW' : W' = 3 * (W' / 3) := by omega
  rw [hW'] at h2
  have h2' : 2 ∣ (g * (W' / 3)) * 3 := by
    have e : g * (3 * (W' / 3)) = (g * (W' / 3)) * 3 := by ring
    rwa [e] at h2
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2' with h | h
  · rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
    · exact h
    · exfalso
      have hne : ¬ 2 ∣ (W' / 3) := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      exact hne h
  · norm_num at h

/-- `W' % 6 ∈ {1, 5}` 且 `6 ∣ g·W'` ⟹ `6 ∣ g`。 -/
theorem six_dvd_g_of_coprime_mod {g W' : ℕ} (h6 : 6 ∣ g * W')
    (hmod : W' % 6 = 1 ∨ W' % 6 = 5) : 6 ∣ g := by
  have h2 : 2 ∣ g * W' := dvd_trans (by norm_num) h6
  have h3 : 3 ∣ g * W' := dvd_trans (by norm_num) h6
  have h2g : 2 ∣ g := by
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
    · exact h
    · exfalso
      have hne : ¬ 2 ∣ W' := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      exact hne h
  have h3g : 3 ∣ g := by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
    · exact h
    · exfalso
      have hne : ¬ 3 ∣ W' := by
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      exact hne h
  obtain ⟨a, ha⟩ := h2g
  obtain ⟨b, hb⟩ := h3g
  have h3a : 3 ∣ a := by
    have h3a' : 3 ∣ 2 * a := ⟨b, by omega⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3a' with h | h
    · norm_num at h
    · exact h
  obtain ⟨t, ht⟩ := h3a
  exact ⟨t, by omega⟩

/-! ## 型剖面：四类型引理 -/

/-- **D 型剖面**：`¬2∣v ∧ ¬3∣v` ⟹ 乘积为 0。 -/
theorem profile_D {W v : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v) :
    (v.gcd W : ℤ) * e6Of W v = 0 := by
  have hgW' : v.gcd W * (W / v.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
  have h6g : 6 ∣ v.gcd W * (W / v.gcd W) := by rw [hgW']; exact h6W
  have hveq : v = v.gcd W * (v / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)).symm
  have h2v' : 2 ∣ (v / v.gcd W) → 2 ∣ v := fun h => by
    rw [hveq]
    exact dvd_mul_of_dvd_right h _
  have h3g : ¬ 3 ∣ v.gcd W :=
    fun h => h3 (dvd_trans h (Nat.gcd_dvd_left v W))
  have h2g : ¬ 2 ∣ v.gcd W :=
    fun h => h2 (dvd_trans h (Nat.gcd_dvd_left v W))
  rcases killer_cells hW with ⟨h1, he⟩ | ⟨h1, -, he⟩ | ⟨h1, hpar, he⟩ |
    ⟨h1, he⟩ | ⟨h1, -, he⟩ | ⟨h1, -, he⟩ | ⟨h1, he⟩ | ⟨h1, -, he⟩ |
    ⟨h1, hpar, he⟩
  · rw [he, mul_zero]
  · exfalso
    have h6 := six_dvd_g_of_coprime_mod h6g (Or.inl h1)
    exact h2g (dvd_trans (by norm_num) h6)
  · exfalso
    exact h2 (h2v' (even_iff_two_dvd.mp hpar))
  · exfalso
    exact h3g (three_dvd_g_of_mod_two_or_four h6g (Or.inl h1))
  · exfalso
    exact h2g (two_dvd_g_of_mod_three h6g h1)
  · rw [he, mul_zero]
  · exfalso
    exact h3g (three_dvd_g_of_mod_two_or_four h6g (Or.inr h1))
  · exfalso
    have h6 := six_dvd_g_of_coprime_mod h6g (Or.inr h1)
    exact h2g (dvd_trans (by norm_num) h6)
  · exfalso
    exact h2 (h2v' (even_iff_two_dvd.mp hpar))

/-- **B 型剖面**：`2∣v ∧ ¬3∣v` ⟹ 乘积为 0 或 `-6g` 型
（`W' % 6 = 3` 且 `2 ∣ g`）。 -/
theorem profile_B {W v : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (h2 : 2 ∣ v) (h3 : ¬ 3 ∣ v) :
    (v.gcd W : ℤ) * e6Of W v = 0
    ∨ ((v.gcd W : ℤ) * e6Of W v = -6 * (v.gcd W : ℤ)
      ∧ (W / v.gcd W) % 6 = 3 ∧ 2 ∣ v.gcd W) := by
  have hgW' : v.gcd W * (W / v.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
  have h6g : 6 ∣ v.gcd W * (W / v.gcd W) := by rw [hgW']; exact h6W
  have h3g : ¬ 3 ∣ v.gcd W :=
    fun h => h3 (dvd_trans h (Nat.gcd_dvd_left v W))
  rcases killer_cells hW with ⟨h1, he⟩ | ⟨h1, -, he⟩ | ⟨h1, -, he⟩ |
    ⟨h1, he⟩ | ⟨h1, -, he⟩ | ⟨h1, -, he⟩ | ⟨h1, he⟩ | ⟨h1, -, he⟩ |
    ⟨h1, -, he⟩
  · exact Or.inl (by rw [he, mul_zero])
  · exfalso
    have h6 := six_dvd_g_of_coprime_mod h6g (Or.inl h1)
    exact h3g (dvd_trans (by norm_num) h6)
  · exfalso
    have h6 := six_dvd_g_of_coprime_mod h6g (Or.inl h1)
    exact h3g (dvd_trans (by norm_num) h6)
  · exfalso
    exact h3g (three_dvd_g_of_mod_two_or_four h6g (Or.inl h1))
  · exact Or.inr ⟨by rw [he]; ring, h1, two_dvd_g_of_mod_three h6g h1⟩
  · exact Or.inl (by rw [he, mul_zero])
  · exfalso
    exact h3g (three_dvd_g_of_mod_two_or_four h6g (Or.inr h1))
  · exfalso
    have h6 := six_dvd_g_of_coprime_mod h6g (Or.inr h1)
    exact h3g (dvd_trans (by norm_num) h6)
  · exfalso
    have h6 := six_dvd_g_of_coprime_mod h6g (Or.inr h1)
    exact h3g (dvd_trans (by norm_num) h6)

/-- **C 型剖面**：`¬2∣v ∧ 3∣v` ⟹ 乘积为 0、`-4g` 型
（`W' % 6 = 2`）或 `4g` 型（`W' % 6 = 4`）。 -/
theorem profile_C {W v : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (h2 : ¬ 2 ∣ v) (h3 : 3 ∣ v) :
    (v.gcd W : ℤ) * e6Of W v = 0
    ∨ ((v.gcd W : ℤ) * e6Of W v = -4 * (v.gcd W : ℤ)
      ∧ (W / v.gcd W) % 6 = 2)
    ∨ ((v.gcd W : ℤ) * e6Of W v = 4 * (v.gcd W : ℤ)
      ∧ (W / v.gcd W) % 6 = 4) := by
  have hgW' : v.gcd W * (W / v.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
  have h6g : 6 ∣ v.gcd W * (W / v.gcd W) := by rw [hgW']; exact h6W
  have hveq : v = v.gcd W * (v / v.gcd W) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)).symm
  have h2v' : 2 ∣ (v / v.gcd W) → 2 ∣ v := fun h => by
    rw [hveq]
    exact dvd_mul_of_dvd_right h _
  have h2g : ¬ 2 ∣ v.gcd W :=
    fun h => h2 (dvd_trans h (Nat.gcd_dvd_left v W))
  rcases killer_cells hW with ⟨h1, he⟩ | ⟨h1, -, he⟩ | ⟨h1, hpar, he⟩ |
    ⟨h1, he⟩ | ⟨h1, -, he⟩ | ⟨h1, -, he⟩ | ⟨h1, he⟩ | ⟨h1, -, he⟩ |
    ⟨h1, hpar, he⟩
  · exact Or.inl (by rw [he, mul_zero])
  · exfalso
    have h6 := six_dvd_g_of_coprime_mod h6g (Or.inl h1)
    exact h2g (dvd_trans (by norm_num) h6)
  · exfalso
    exact h2 (h2v' (even_iff_two_dvd.mp hpar))
  · exact Or.inr (Or.inl ⟨by rw [he]; ring, h1⟩)
  · exfalso
    exact h2g (two_dvd_g_of_mod_three h6g h1)
  · exact Or.inl (by rw [he, mul_zero])
  · exact Or.inr (Or.inr ⟨by rw [he]; ring, h1⟩)
  · exfalso
    have h6 := six_dvd_g_of_coprime_mod h6g (Or.inr h1)
    exact h2g (dvd_trans (by norm_num) h6)
  · exfalso
    exact h2 (h2v' (even_iff_two_dvd.mp hpar))

/-- **A 型剖面**：`killer_cells` 的 `(W' % 6, e)` 投影（九模式）。 -/
theorem profile_A {W v : ℕ} (hW : 0 < W) :
    ((W / v.gcd W) % 6 = 0 ∧ e6Of W v = 0)
    ∨ ((W / v.gcd W) % 6 = 1 ∧ e6Of W v = -2)
    ∨ ((W / v.gcd W) % 6 = 1 ∧ e6Of W v = 4)
    ∨ ((W / v.gcd W) % 6 = 2 ∧ e6Of W v = -4)
    ∨ ((W / v.gcd W) % 6 = 3 ∧ e6Of W v = -6)
    ∨ ((W / v.gcd W) % 6 = 3 ∧ e6Of W v = 0)
    ∨ ((W / v.gcd W) % 6 = 4 ∧ e6Of W v = 4)
    ∨ ((W / v.gcd W) % 6 = 5 ∧ e6Of W v = 2)
    ∨ ((W / v.gcd W) % 6 = 5 ∧ e6Of W v = -4) := by
  rcases killer_cells hW with ⟨h1, he⟩ | ⟨h1, -, he⟩ | ⟨h1, -, he⟩ |
    ⟨h1, he⟩ | ⟨h1, -, he⟩ | ⟨h1, -, he⟩ | ⟨h1, he⟩ | ⟨h1, -, he⟩ |
    ⟨h1, -, he⟩
  · exact Or.inl ⟨h1, he⟩
  · exact Or.inr (Or.inl ⟨h1, he⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, he⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, he⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, he⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, he⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, he⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, he⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, he⟩)))))))



/-! ## 算术击杀：助手 -/

/-- `g * W' = W > 0` ⟹ `0 < g`。 -/
theorem pos_g_of {W g W' : ℕ} (hW : 0 < W) (hII : g * W' = W) : 0 < g := by
  by_contra h
  have hg0 : g = 0 := by omega
  rw [hg0, zero_mul] at hII
  omega

/-- `t * g < W = g * W'` ⟹ `t < W'`（乘法消去）。 -/
theorem W'_gt_of_mul_lt {W g W' t : ℕ} (hg : 0 < g) (hII : g * W' = W)
    (h : (t : ℤ) * (g : ℤ) < (W : ℤ)) : t < W' := by
  by_contra hc
  push_neg at hc
  have hle : g * W' ≤ g * t := Nat.mul_le_mul_left g hc
  have hleZ : (g : ℤ) * (W' : ℤ) ≤ (g : ℤ) * (t : ℤ) := by exact_mod_cast hle
  have e : (g : ℤ) * (W' : ℤ) = (W : ℤ) := by exact_mod_cast hII
  rw [mul_comm (t : ℤ) (g : ℤ)] at h
  omega

/-! ## 算术击杀：BB 对（两名 B 负乘积） -/

/-- **BB 击杀**：两名 B 负乘积杀手乘积和 `-2W` 不可能
（`(W'₁-3)(W'₂-3) = 9` 与 `W'ᵢ ≥ 9` 矛盾）。 -/
theorem bb_kill {W g₁ g₂ W₁' W₂' : ℕ} (hW : 0 < W) {p₁ p₂ : ℤ}
    (hsum : p₁ + p₂ = -2 * (W : ℤ))
    (hmode₁ : p₁ = -6 * (g₁ : ℤ)) (hmode₂ : p₂ = -6 * (g₂ : ℤ))
    (hII₁ : g₁ * W₁' = W) (hII₂ : g₂ * W₂' = W)
    (hm₁ : W₁' % 6 = 3) (hm₂ : W₂' % 6 = 3)
    (hN₁ : -2 * (W : ℤ) < p₁)
    (hN₂ : -2 * (W : ℤ) < p₂) : False := by
  subst hmode₁
  subst hmode₂
  have hg₁ : 0 < g₁ := pos_g_of hW hII₁
  have hg₂ : 0 < g₂ := pos_g_of hW hII₂
  have hW₁' : 9 ≤ W₁' := by
    have hgt : 3 < W₁' := W'_gt_of_mul_lt hg₁ hII₁ (by omega)
    omega
  have hW₂' : 9 ≤ W₂' := by
    have hgt : 3 < W₂' := W'_gt_of_mul_lt hg₂ hII₂ (by omega)
    omega
  have hII₁z : (g₁ : ℤ) * (W₁' : ℤ) = (W : ℤ) := by exact_mod_cast hII₁
  have hII₂z : (g₂ : ℤ) * (W₂' : ℤ) = (W : ℤ) := by exact_mod_cast hII₂
  have e1 : (g₁ : ℤ) * ((W₁' : ℤ) - 3) = 3 * (g₂ : ℤ) := by
    have e0 : (g₁ : ℤ) * ((W₁' : ℤ) - 3)
        = (g₁ : ℤ) * (W₁' : ℤ) - 3 * (g₁ : ℤ) := by ring
    omega
  have e2 : (g₂ : ℤ) * ((W₂' : ℤ) - 3) = 3 * (g₁ : ℤ) := by
    have e0 : (g₂ : ℤ) * ((W₂' : ℤ) - 3)
        = (g₂ : ℤ) * (W₂' : ℤ) - 3 * (g₂ : ℤ) := by ring
    omega
  have hprod : ((W₁' : ℤ) - 3) * ((W₂' : ℤ) - 3) = 9 := by
    apply mul_left_cancel₀ (show (g₁ : ℤ) ≠ 0 by exact_mod_cast (ne_of_gt hg₁))
    calc (g₁ : ℤ) * (((W₁' : ℤ) - 3) * ((W₂' : ℤ) - 3))
        = ((g₁ : ℤ) * ((W₁' : ℤ) - 3)) * ((W₂' : ℤ) - 3) := by ring
      _ = (3 * (g₂ : ℤ)) * ((W₂' : ℤ) - 3) := by rw [e1]
      _ = 3 * ((g₂ : ℤ) * ((W₂' : ℤ) - 3)) := by ring
      _ = 3 * (3 * (g₁ : ℤ)) := by rw [e2]
      _ = (g₁ : ℤ) * 9 := by ring
  have h6a : (6 : ℤ) ≤ (W₁' : ℤ) - 3 := by
    have h9 : (9 : ℤ) ≤ (W₁' : ℤ) := by exact_mod_cast hW₁'
    omega
  have h6b : (6 : ℤ) ≤ (W₂' : ℤ) - 3 := by
    have h9 : (9 : ℤ) ≤ (W₂' : ℤ) := by exact_mod_cast hW₂'
    omega
  have hge : (6 : ℤ) * 6 ≤ ((W₁' : ℤ) - 3) * ((W₂' : ℤ) - 3) :=
    mul_le_mul h6a h6b (by omega) (by omega)
  omega

/-! ## 算术击杀：BC 对（B 负 + C 任意模式） -/

/-- **BC 击杀**：一名 B 负乘积杀手与一名 C 杀手乘积和 `-2W` 不可能
（C 零 → B 成载体；C 负 → 奇偶矛盾；C 正 → 符号矛盾）。 -/
theorem bc_kill {W gB gC WB' WC' : ℕ} (hW : 0 < W) {pB pC : ℤ}
    (hsum : pB + pC = -2 * (W : ℤ))
    (hmodeB : pB = -6 * (gB : ℤ))
    (hIIB : gB * WB' = W) (hIIC : gC * WC' = W)
    (hmB : WB' % 6 = 3) (h2gB : 2 ∣ gB) (h2gC : ¬ 2 ∣ gC)
    (hNB : -2 * (W : ℤ) < pB)
    (hNC : -2 * (W : ℤ) < pC)
    (hmodeC : pC = 0
      ∨ (pC = -4 * (gC : ℤ) ∧ WC' % 6 = 2)
      ∨ (pC = 4 * (gC : ℤ) ∧ WC' % 6 = 4)) : False := by
  subst hmodeB
  have hgB : 0 < gB := pos_g_of hW hIIB
  have hgC : 0 < gC := pos_g_of hW hIIC
  have hWB' : 9 ≤ WB' := by
    have hgt : 3 < WB' := W'_gt_of_mul_lt hgB hIIB (by omega)
    omega
  have hIIBz : (gB : ℤ) * (WB' : ℤ) = (W : ℤ) := by exact_mod_cast hIIB
  rcases hmodeC with h0 | ⟨hneg, hmC⟩ | ⟨hpos, hmC⟩
  · omega
  · have e : 2 * (gC : ℤ) = (gB : ℤ) * ((WB' : ℤ) - 3) := by
      have e0 : (gB : ℤ) * ((WB' : ℤ) - 3)
          = (gB : ℤ) * (WB' : ℤ) - 3 * (gB : ℤ) := by ring
      omega
    have hsub : ((WB' - 3 : ℕ) : ℤ) = (WB' : ℤ) - 3 := by
      rw [Int.ofNat_sub (by omega : 3 ≤ WB')]
      norm_num
    have eN : 2 * gC = gB * (WB' - 3) := by
      have e' : (2 * (gC : ℤ)) = (gB : ℤ) * ((WB' - 3 : ℕ) : ℤ) := by
        rw [hsub]
        exact e
      exact_mod_cast e'
    obtain ⟨t, ht⟩ := h2gB
    obtain ⟨s, hs⟩ : 2 ∣ (WB' - 3) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have h2gC' : 2 ∣ gC := by
      refine ⟨t * s, ?_⟩
      have eN2 : gB * (WB' - 3) = 2 * (2 * (t * s)) := by
        rw [ht, hs]
        ring
      omega
    exact h2gC h2gC'
  · have h9 : (gB : ℤ) * 9 ≤ (gB : ℤ) * (WB' : ℤ) :=
      mul_le_mul_of_nonneg_left (show (9 : ℤ) ≤ (WB' : ℤ) by exact_mod_cast hWB')
        (show (0 : ℤ) ≤ (gB : ℤ) by positivity)
    omega



/-! ## 算术击杀：BBCD（两 B 负 + C 负 / C 正） -/

/-- **BBCD 负击杀**：`6g₁ + 6g₂ + 4gC = 2W` 与
`9g₁, 9g₂, 8gC ≤ W` 矛盾（总和 `≤ 11W/6 < 2W`）。 -/
theorem bbcd_neg_kill {W g₁ g₂ gC W₁' W₂' WC' : ℕ} (hW : 0 < W)
    {p₁ p₂ pC : ℤ}
    (hsum : p₁ + p₂ + pC = -2 * (W : ℤ))
    (hmode₁ : p₁ = -6 * (g₁ : ℤ)) (hmode₂ : p₂ = -6 * (g₂ : ℤ))
    (hmodeC : pC = -4 * (gC : ℤ))
    (hII₁ : g₁ * W₁' = W) (hII₂ : g₂ * W₂' = W) (hIIC : gC * WC' = W)
    (hm₁ : W₁' % 6 = 3) (hm₂ : W₂' % 6 = 3) (hmC : WC' % 6 = 2)
    (hN₁ : -2 * (W : ℤ) < p₁)
    (hN₂ : -2 * (W : ℤ) < p₂)
    (hNC : -2 * (W : ℤ) < pC) : False := by
  subst hmode₁
  subst hmode₂
  subst hmodeC
  have hg₁ : 0 < g₁ := pos_g_of hW hII₁
  have hg₂ : 0 < g₂ := pos_g_of hW hII₂
  have hgC : 0 < gC := pos_g_of hW hIIC
  have hW₁' : 9 ≤ W₁' := by
    have hgt : 3 < W₁' := W'_gt_of_mul_lt hg₁ hII₁ (by omega)
    omega
  have hW₂' : 9 ≤ W₂' := by
    have hgt : 3 < W₂' := W'_gt_of_mul_lt hg₂ hII₂ (by omega)
    omega
  have hWC' : 8 ≤ WC' := by
    have hgt : 2 < WC' := W'_gt_of_mul_lt hgC hIIC (by omega)
    omega
  have h9₁ : (g₁ : ℤ) * 9 ≤ (g₁ : ℤ) * (W₁' : ℤ) :=
    mul_le_mul_of_nonneg_left (show (9 : ℤ) ≤ (W₁' : ℤ) by exact_mod_cast hW₁')
      (show (0 : ℤ) ≤ (g₁ : ℤ) by positivity)
  have h9₂ : (g₂ : ℤ) * 9 ≤ (g₂ : ℤ) * (W₂' : ℤ) :=
    mul_le_mul_of_nonneg_left (show (9 : ℤ) ≤ (W₂' : ℤ) by exact_mod_cast hW₂')
      (show (0 : ℤ) ≤ (g₂ : ℤ) by positivity)
  have h8C : (gC : ℤ) * 8 ≤ (gC : ℤ) * (WC' : ℤ) :=
    mul_le_mul_of_nonneg_left (show (8 : ℤ) ≤ (WC' : ℤ) by exact_mod_cast hWC')
      (show (0 : ℤ) ≤ (gC : ℤ) by positivity)
  have hII₁z : (g₁ : ℤ) * (W₁' : ℤ) = (W : ℤ) := by exact_mod_cast hII₁
  have hII₂z : (g₂ : ℤ) * (W₂' : ℤ) = (W : ℤ) := by exact_mod_cast hII₂
  have hIICz : (gC : ℤ) * (WC' : ℤ) = (W : ℤ) := by exact_mod_cast hIIC
  omega

/-- **BBCD 正击杀**：`6g₁ + 6g₂ = 2W + 4gC` 与 `9g₁, 9g₂ ≤ W`
矛盾（左 `≤ 4W/3 < 2W ≤` 右）。 -/
theorem bbcd_pos_kill {W g₁ g₂ gC W₁' W₂' WC' : ℕ} (hW : 0 < W)
    {p₁ p₂ pC : ℤ}
    (hsum : p₁ + p₂ + pC = -2 * (W : ℤ))
    (hmode₁ : p₁ = -6 * (g₁ : ℤ)) (hmode₂ : p₂ = -6 * (g₂ : ℤ))
    (hmodeC : pC = 4 * (gC : ℤ))
    (hII₁ : g₁ * W₁' = W) (hII₂ : g₂ * W₂' = W) (hIIC : gC * WC' = W)
    (hm₁ : W₁' % 6 = 3) (hm₂ : W₂' % 6 = 3)
    (hN₁ : -2 * (W : ℤ) < p₁)
    (hN₂ : -2 * (W : ℤ) < p₂) : False := by
  subst hmode₁
  subst hmode₂
  subst hmodeC
  have hg₁ : 0 < g₁ := pos_g_of hW hII₁
  have hg₂ : 0 < g₂ := pos_g_of hW hII₂
  have hgC : 0 < gC := pos_g_of hW hIIC
  have hW₁' : 9 ≤ W₁' := by
    have hgt : 3 < W₁' := W'_gt_of_mul_lt hg₁ hII₁ (by omega)
    omega
  have hW₂' : 9 ≤ W₂' := by
    have hgt : 3 < W₂' := W'_gt_of_mul_lt hg₂ hII₂ (by omega)
    omega
  have h9₁ : (g₁ : ℤ) * 9 ≤ (g₁ : ℤ) * (W₁' : ℤ) :=
    mul_le_mul_of_nonneg_left (show (9 : ℤ) ≤ (W₁' : ℤ) by exact_mod_cast hW₁')
      (show (0 : ℤ) ≤ (g₁ : ℤ) by positivity)
  have h9₂ : (g₂ : ℤ) * 9 ≤ (g₂ : ℤ) * (W₂' : ℤ) :=
    mul_le_mul_of_nonneg_left (show (9 : ℤ) ≤ (W₂' : ℤ) by exact_mod_cast hW₂')
      (show (0 : ℤ) ≤ (g₂ : ℤ) by positivity)
  have hII₁z : (g₁ : ℤ) * (W₁' : ℤ) = (W : ℤ) := by exact_mod_cast hII₁
  have hII₂z : (g₂ : ℤ) * (W₂' : ℤ) = (W : ℤ) := by exact_mod_cast hII₂
  omega

/-! ## 算术击杀：AB 对（A 任意模式 + B 负） -/

/-- **AB 击杀**：一名 A 型杀手与一名 B 负乘积杀手乘积和 `-2W` 不可能。
由 `9g_B ≤ W` 得界 `9(e_A + 2W'_A) ≤ 6W'_A`，九模式中六个直接矛盾；
余下 `(1,-2)`、`(2,-4)`、`(3,-6)` 使恒等式 `(K)` 退化为 `6g_B = 0`。 -/
theorem ab_kill {W gA gB WA' WB' : ℕ} (hW : 0 < W) {eA pB : ℤ}
    (hsum : (gA : ℤ) * eA + pB = -2 * (W : ℤ))
    (hmodeB : pB = -6 * (gB : ℤ))
    (hIIA : gA * WA' = W) (hIIB : gB * WB' = W)
    (hmB : WB' % 6 = 3)
    (hNB : -2 * (W : ℤ) < pB)
    (hA : ((WA' % 6 = 0 ∧ eA = 0)
      ∨ (WA' % 6 = 1 ∧ eA = -2)
      ∨ (WA' % 6 = 1 ∧ eA = 4)
      ∨ (WA' % 6 = 2 ∧ eA = -4)
      ∨ (WA' % 6 = 3 ∧ eA = -6)
      ∨ (WA' % 6 = 3 ∧ eA = 0)
      ∨ (WA' % 6 = 4 ∧ eA = 4)
      ∨ (WA' % 6 = 5 ∧ eA = 2)
      ∨ (WA' % 6 = 5 ∧ eA = -4))) : False := by
  subst hmodeB
  have hgA : 0 < gA := pos_g_of hW hIIA
  have hgB : 0 < gB := pos_g_of hW hIIB
  have hWB' : 9 ≤ WB' := by
    have hgt : 3 < WB' := W'_gt_of_mul_lt hgB hIIB (by omega)
    omega
  have hIIAz : (gA : ℤ) * (WA' : ℤ) = (W : ℤ) := by exact_mod_cast hIIA
  have hIIBz : (gB : ℤ) * (WB' : ℤ) = (W : ℤ) := by exact_mod_cast hIIB
  have hK : (gA : ℤ) * (eA + 2 * (WA' : ℤ)) = 6 * (gB : ℤ) := by
    have e0 : (gA : ℤ) * (eA + 2 * (WA' : ℤ))
        = (gA : ℤ) * eA + 2 * ((gA : ℤ) * (WA' : ℤ)) := by ring
    omega
  have h9B : (gB : ℤ) * 9 ≤ (gB : ℤ) * (WB' : ℤ) :=
    mul_le_mul_of_nonneg_left (show (9 : ℤ) ≤ (WB' : ℤ) by exact_mod_cast hWB')
      (show (0 : ℤ) ≤ (gB : ℤ) by positivity)
  have hb : (gA : ℤ) * (9 * (eA + 2 * (WA' : ℤ)))
      ≤ (gA : ℤ) * (6 * (WA' : ℤ)) := by
    have e1 : (gA : ℤ) * (9 * (eA + 2 * (WA' : ℤ))) = 54 * (gB : ℤ) := by
      have e0 : (gA : ℤ) * (9 * (eA + 2 * (WA' : ℤ)))
          = 9 * ((gA : ℤ) * (eA + 2 * (WA' : ℤ))) := by ring
      rw [e0]
      omega
    have e2 : (gA : ℤ) * (6 * (WA' : ℤ)) = 6 * (W : ℤ) := by
      have e0 : (gA : ℤ) * (6 * (WA' : ℤ))
          = 6 * ((gA : ℤ) * (WA' : ℤ)) := by ring
      rw [e0, hIIAz]
    rw [e1, e2]
    omega
  have hb' : 9 * (eA + 2 * (WA' : ℤ)) ≤ 6 * (WA' : ℤ) := by
    by_contra hc
    push_neg at hc
    have hlt : (gA : ℤ) * (6 * (WA' : ℤ))
        < (gA : ℤ) * (9 * (eA + 2 * (WA' : ℤ))) :=
      mul_lt_mul_of_pos_left hc (by exact_mod_cast hgA)
    omega
  have hWA'pos : 0 < WA' := by
    have hIIA' : WA' * gA = W := by
      rw [mul_comm]
      exact hIIA
    exact pos_g_of hW hIIA'
  rcases hA with ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨hr, he⟩ |
    ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨hr, he⟩ | ⟨hr, he⟩
  · omega
  · have hKv : (WA' : ℤ) = 1 := by
      exact_mod_cast (show WA' = 1 by omega)
    rw [hKv, he] at hK
    norm_num at hK
    omega
  · omega
  · have hKv : (WA' : ℤ) = 2 := by
      exact_mod_cast (show WA' = 2 by omega)
    rw [hKv, he] at hK
    norm_num at hK
    omega
  · have hKv : (WA' : ℤ) = 3 := by
      exact_mod_cast (show WA' = 3 by omega)
    rw [hKv, he] at hK
    norm_num at hK
    omega
  · omega
  · omega
  · omega
  · omega



/-! ## 装配 gcd 链 → 本原性假设面 -/

/-- `Finset.univ.gcd w = 1` 给出本原性假设面：任一同时整除
五个速度（锚 + 四杀手，下标合起来是全体 `Fin 5`）的 `d ≤ 1`。
装配侧在锚点构型处以 `Fin 5` 的指标置换事实提供 `hperm`。 -/
theorem prim_face_of_univ_gcd {w : Fin 5 → ℕ} (hgcd : Finset.univ.gcd w = 1)
    {iW i0 i1 i2 i3 : Fin 5}
    (hperm : ∀ i : Fin 5, i = iW ∨ i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3)
    {d : ℕ} (hW : d ∣ w iW) (h0 : d ∣ w i0) (h1 : d ∣ w i1)
    (h2 : d ∣ w i2) (h3 : d ∣ w i3) : d ≤ 1 := by
  have hd : d ∣ Finset.univ.gcd w := by
    apply Finset.dvd_gcd
    intro i _
    rcases hperm i with rfl | rfl | rfl | rfl | rfl
    · exact hW
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  rw [hgcd] at hd
  exact Nat.le_of_dvd (by norm_num) hd

/-! ## N 族本原性排除：稀疏核心

假设面：乘积和 `-2W`、四乘积皆 `> -2W`（N 面）、至多一名杀手
被 3 整除（六对排除）、H 型四杀手蕴涵（至多两名被 2 整除，
已由轨道引理预先实例化）、本原性。结论 `False`。
证明：对 `(3∣vᵢ)`、`(2∣vᵢ)` 全分情形，剪枝后 55 个存活叶
按类型逐叶以剖面 + 算术击杀关闭。 -/

theorem n_type_exclusion_sparse {W v₀ v₁ v₂ v₃ : ℕ}
    (hW : 0 < W) (h6W : 6 ∣ W)
    (hsum : (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁
      + (v₂.gcd W : ℤ) * e6Of W v₂ + (v₃.gcd W : ℤ) * e6Of W v₃
      = -2 * (W : ℤ))
    (hN0 : -2 * (W : ℤ) < (v₀.gcd W : ℤ) * e6Of W v₀)
    (hN1 : -2 * (W : ℤ) < (v₁.gcd W : ℤ) * e6Of W v₁)
    (hN2 : -2 * (W : ℤ) < (v₂.gcd W : ℤ) * e6Of W v₂)
    (hN3 : -2 * (W : ℤ) < (v₃.gcd W : ℤ) * e6Of W v₃)
    (hp01 : ¬ (3 ∣ v₀ ∧ 3 ∣ v₁)) (hp02 : ¬ (3 ∣ v₀ ∧ 3 ∣ v₂))
    (hp03 : ¬ (3 ∣ v₀ ∧ 3 ∣ v₃)) (hp12 : ¬ (3 ∣ v₁ ∧ 3 ∣ v₂))
    (hp13 : ¬ (3 ∣ v₁ ∧ 3 ∣ v₃)) (hp23 : ¬ (3 ∣ v₂ ∧ 3 ∣ v₃))
    (hH0 : (2 ∣ v₁ ∧ 2 ∣ v₂ ∧ 2 ∣ v₃ ∧ ¬ 2 ∣ v₀) → False)
    (hH1 : (2 ∣ v₀ ∧ 2 ∣ v₂ ∧ 2 ∣ v₃ ∧ ¬ 2 ∣ v₁) → False)
    (hH2 : (2 ∣ v₀ ∧ 2 ∣ v₁ ∧ 2 ∣ v₃ ∧ ¬ 2 ∣ v₂) → False)
    (hH3 : (2 ∣ v₀ ∧ 2 ∣ v₁ ∧ 2 ∣ v₂ ∧ ¬ 2 ∣ v₃) → False)
    (hprim : ∀ d : ℕ, d ∣ W → d ∣ v₀ → d ∣ v₁ → d ∣ v₂ → d ∣ v₃ → d ≤ 1) :
    False := by
  have hII0 : v₀.gcd W * (W / v₀.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)
  have hII1 : v₁.gcd W * (W / v₁.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W)
  have hII2 : v₂.gcd W * (W / v₂.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)
  have hII3 : v₃.gcd W * (W / v₃.gcd W) = W :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right v₃ W)
  by_cases h30 : 3 ∣ v₀ <;> by_cases h31 : 3 ∣ v₁ <;>
    by_cases h32 : 3 ∣ v₂ <;> by_cases h33 : 3 ∣ v₃ <;>
    by_cases h20 : 2 ∣ v₀ <;> by_cases h21 : 2 ∣ v₁ <;>
    by_cases h22 : 2 ∣ v₂ <;> by_cases h23 : 2 ∣ v₃ <;>
    first
      | exact hp01 ⟨h30, h31⟩
      | exact hp02 ⟨h30, h32⟩
      | exact hp03 ⟨h30, h33⟩
      | exact hp12 ⟨h31, h32⟩
      | exact hp13 ⟨h31, h33⟩
      | exact hp23 ⟨h32, h33⟩
      | exact absurd (hprim 2 (dvd_trans (by norm_num) h6W) h20 h21 h22 h23)
          (by norm_num)
      | exact hH0 ⟨h21, h22, h23, h20⟩
      | exact hH1 ⟨h20, h22, h23, h21⟩
      | exact hH2 ⟨h20, h21, h23, h22⟩
      | exact hH3 ⟨h20, h21, h22, h23⟩
      | skip
  -- T1（3∣v₀）：叶 1 ABDD(A0,B1)
  · have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    have hpb1 := profile_B hW h6W h21 h31
    rcases hpb1 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII0 hII1 hmj hN1 (profile_A hW)
  -- T1：叶 2 ABDD(A0,B2)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD3 := profile_D hW h6W h23 h33
    have hpb2 := profile_B hW h6W h22 h32
    rcases hpb2 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII0 hII2 hmj hN2 (profile_A hW)
  -- T1：叶 3 ABDD(A0,B3)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpb3 := profile_B hW h6W h23 h33
    rcases hpb3 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII0 hII3 hmj hN3 (profile_A hW)
  -- T1：叶 4 ADDD
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    omega
  -- T1：叶 5 BBCD(C0,B1,B2)
  · have hpD3 := profile_D hW h6W h23 h33
    have hpb1 := profile_B hW h6W h21 h31
    have hpb2 := profile_B hW h6W h22 h32
    have hpc0 := profile_C hW h6W h20 h30
    have h2g0 : ¬ 2 ∣ v₀.gcd W :=
      fun h => h20 (dvd_trans h (Nat.gcd_dvd_left v₀ W))
    rcases hpb1 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb2 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII2 hII0 hmk h2gk h2g0 hN2 hN0 hpc0
    · rcases hpb2 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII1 hII0 hmj h2gj h2g0 hN1 hN0 hpc0
      · rcases hpc0 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII1 hII2 hmj hmk hN1 hN2
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII1 hII2 hII0 hmj hmk hmi hN1 hN2 hN0
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII1 hII2 hII0 hmj hmk hN1 hN2
  -- T1：叶 6 BBCD(C0,B1,B3)
  · have hpD2 := profile_D hW h6W h22 h32
    have hpb1 := profile_B hW h6W h21 h31
    have hpb3 := profile_B hW h6W h23 h33
    have hpc0 := profile_C hW h6W h20 h30
    have h2g0 : ¬ 2 ∣ v₀.gcd W :=
      fun h => h20 (dvd_trans h (Nat.gcd_dvd_left v₀ W))
    rcases hpb1 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII3 hII0 hmk h2gk h2g0 hN3 hN0 hpc0
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII1 hII0 hmj h2gj h2g0 hN1 hN0 hpc0
      · rcases hpc0 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII1 hII3 hmj hmk hN1 hN3
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII1 hII3 hII0 hmj hmk hmi hN1 hN3 hN0
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII1 hII3 hII0 hmj hmk hN1 hN3
  -- T1：叶 7 BCDD(C0,B1)
  · have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    have hpb1 := profile_B hW h6W h21 h31
    have hpc0 := profile_C hW h6W h20 h30
    have h2g0 : ¬ 2 ∣ v₀.gcd W :=
      fun h => h20 (dvd_trans h (Nat.gcd_dvd_left v₀ W))
    rcases hpb1 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII1 hII0 hmj h2gj h2g0 hN1 hN0 hpc0
  -- T1：叶 8 BBCD(C0,B2,B3)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpb2 := profile_B hW h6W h22 h32
    have hpb3 := profile_B hW h6W h23 h33
    have hpc0 := profile_C hW h6W h20 h30
    have h2g0 : ¬ 2 ∣ v₀.gcd W :=
      fun h => h20 (dvd_trans h (Nat.gcd_dvd_left v₀ W))
    rcases hpb2 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII3 hII0 hmk h2gk h2g0 hN3 hN0 hpc0
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII2 hII0 hmj h2gj h2g0 hN2 hN0 hpc0
      · rcases hpc0 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII2 hII3 hmj hmk hN2 hN3
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII2 hII3 hII0 hmj hmk hmi hN2 hN3 hN0
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII2 hII3 hII0 hmj hmk hN2 hN3
  -- T1：叶 9 BCDD(C0,B2)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD3 := profile_D hW h6W h23 h33
    have hpb2 := profile_B hW h6W h22 h32
    have hpc0 := profile_C hW h6W h20 h30
    have h2g0 : ¬ 2 ∣ v₀.gcd W :=
      fun h => h20 (dvd_trans h (Nat.gcd_dvd_left v₀ W))
    rcases hpb2 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII2 hII0 hmj h2gj h2g0 hN2 hN0 hpc0
  -- T1：叶 10 BCDD(C0,B3)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpb3 := profile_B hW h6W h23 h33
    have hpc0 := profile_C hW h6W h20 h30
    have h2g0 : ¬ 2 ∣ v₀.gcd W :=
      fun h => h20 (dvd_trans h (Nat.gcd_dvd_left v₀ W))
    rcases hpb3 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII3 hII0 hmj h2gj h2g0 hN3 hN0 hpc0
  -- T1：叶 11 CDDD
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    omega
  -- T2（3∣v₁）：叶 1 ABDD(A1,B0)
  · have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    have hpb0 := profile_B hW h6W h20 h30
    rcases hpb0 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII1 hII0 hmj hN0 (profile_A hW)
  -- T2：叶 2 BBCD(C1,B0,B2)
  · have hpD3 := profile_D hW h6W h23 h33
    have hpb0 := profile_B hW h6W h20 h30
    have hpb2 := profile_B hW h6W h22 h32
    have hpc1 := profile_C hW h6W h21 h31
    have h2g1 : ¬ 2 ∣ v₁.gcd W :=
      fun h => h21 (dvd_trans h (Nat.gcd_dvd_left v₁ W))
    rcases hpb0 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb2 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII2 hII1 hmk h2gk h2g1 hN2 hN1 hpc1
    · rcases hpb2 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII0 hII1 hmj h2gj h2g1 hN0 hN1 hpc1
      · rcases hpc1 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII0 hII2 hmj hmk hN0 hN2
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII0 hII2 hII1 hmj hmk hmi hN0 hN2 hN1
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII0 hII2 hII1 hmj hmk hN0 hN2
  -- T2：叶 3 BBCD(C1,B0,B3)
  · have hpD2 := profile_D hW h6W h22 h32
    have hpb0 := profile_B hW h6W h20 h30
    have hpb3 := profile_B hW h6W h23 h33
    have hpc1 := profile_C hW h6W h21 h31
    have h2g1 : ¬ 2 ∣ v₁.gcd W :=
      fun h => h21 (dvd_trans h (Nat.gcd_dvd_left v₁ W))
    rcases hpb0 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII3 hII1 hmk h2gk h2g1 hN3 hN1 hpc1
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII0 hII1 hmj h2gj h2g1 hN0 hN1 hpc1
      · rcases hpc1 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII0 hII3 hmj hmk hN0 hN3
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII0 hII3 hII1 hmj hmk hmi hN0 hN3 hN1
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII0 hII3 hII1 hmj hmk hN0 hN3
  -- T2：叶 4 BCDD(C1,B0)
  · have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    have hpb0 := profile_B hW h6W h20 h30
    have hpc1 := profile_C hW h6W h21 h31
    have h2g1 : ¬ 2 ∣ v₁.gcd W :=
      fun h => h21 (dvd_trans h (Nat.gcd_dvd_left v₁ W))
    rcases hpb0 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII0 hII1 hmj h2gj h2g1 hN0 hN1 hpc1
  -- T2：叶 5 ABDD(A1,B2)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD3 := profile_D hW h6W h23 h33
    have hpb2 := profile_B hW h6W h22 h32
    rcases hpb2 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII1 hII2 hmj hN2 (profile_A hW)
  -- T2：叶 6 ABDD(A1,B3)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD2 := profile_D hW h6W h22 h32
    have hpb3 := profile_B hW h6W h23 h33
    rcases hpb3 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII1 hII3 hmj hN3 (profile_A hW)
  -- T2：叶 7 ADDD
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    omega
  -- T2：叶 8 BBCD(C1,B2,B3)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpb2 := profile_B hW h6W h22 h32
    have hpb3 := profile_B hW h6W h23 h33
    have hpc1 := profile_C hW h6W h21 h31
    have h2g1 : ¬ 2 ∣ v₁.gcd W :=
      fun h => h21 (dvd_trans h (Nat.gcd_dvd_left v₁ W))
    rcases hpb2 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII3 hII1 hmk h2gk h2g1 hN3 hN1 hpc1
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII2 hII1 hmj h2gj h2g1 hN2 hN1 hpc1
      · rcases hpc1 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII2 hII3 hmj hmk hN2 hN3
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII2 hII3 hII1 hmj hmk hmi hN2 hN3 hN1
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII2 hII3 hII1 hmj hmk hN2 hN3
  -- T2：叶 9 BCDD(C1,B2)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD3 := profile_D hW h6W h23 h33
    have hpb2 := profile_B hW h6W h22 h32
    have hpc1 := profile_C hW h6W h21 h31
    have h2g1 : ¬ 2 ∣ v₁.gcd W :=
      fun h => h21 (dvd_trans h (Nat.gcd_dvd_left v₁ W))
    rcases hpb2 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII2 hII1 hmj h2gj h2g1 hN2 hN1 hpc1
  -- T2：叶 10 BCDD(C1,B3)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD2 := profile_D hW h6W h22 h32
    have hpb3 := profile_B hW h6W h23 h33
    have hpc1 := profile_C hW h6W h21 h31
    have h2g1 : ¬ 2 ∣ v₁.gcd W :=
      fun h => h21 (dvd_trans h (Nat.gcd_dvd_left v₁ W))
    rcases hpb3 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII3 hII1 hmj h2gj h2g1 hN3 hN1 hpc1
  -- T2：叶 11 CDDD
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    omega
  -- T3（3∣v₂）：叶 1 BBCD(C2,B0,B1)
  · have hpD3 := profile_D hW h6W h23 h33
    have hpb0 := profile_B hW h6W h20 h30
    have hpb1 := profile_B hW h6W h21 h31
    have hpc2 := profile_C hW h6W h22 h32
    have h2g2 : ¬ 2 ∣ v₂.gcd W :=
      fun h => h22 (dvd_trans h (Nat.gcd_dvd_left v₂ W))
    rcases hpb0 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb1 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII1 hII2 hmk h2gk h2g2 hN1 hN2 hpc2
    · rcases hpb1 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII0 hII2 hmj h2gj h2g2 hN0 hN2 hpc2
      · rcases hpc2 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII0 hII1 hmj hmk hN0 hN1
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII0 hII1 hII2 hmj hmk hmi hN0 hN1 hN2
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII0 hII1 hII2 hmj hmk hN0 hN1
  -- T3：叶 2 ABDD(A2,B0)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD3 := profile_D hW h6W h23 h33
    have hpb0 := profile_B hW h6W h20 h30
    rcases hpb0 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII2 hII0 hmj hN0 (profile_A hW)
  -- T3：叶 3 BBCD(C2,B0,B3)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpb0 := profile_B hW h6W h20 h30
    have hpb3 := profile_B hW h6W h23 h33
    have hpc2 := profile_C hW h6W h22 h32
    have h2g2 : ¬ 2 ∣ v₂.gcd W :=
      fun h => h22 (dvd_trans h (Nat.gcd_dvd_left v₂ W))
    rcases hpb0 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII3 hII2 hmk h2gk h2g2 hN3 hN2 hpc2
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII0 hII2 hmj h2gj h2g2 hN0 hN2 hpc2
      · rcases hpc2 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII0 hII3 hmj hmk hN0 hN3
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII0 hII3 hII2 hmj hmk hmi hN0 hN3 hN2
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII0 hII3 hII2 hmj hmk hN0 hN3
  -- T3：叶 4 BCDD(C2,B0)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD3 := profile_D hW h6W h23 h33
    have hpb0 := profile_B hW h6W h20 h30
    have hpc2 := profile_C hW h6W h22 h32
    have h2g2 : ¬ 2 ∣ v₂.gcd W :=
      fun h => h22 (dvd_trans h (Nat.gcd_dvd_left v₂ W))
    rcases hpb0 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII0 hII2 hmj h2gj h2g2 hN0 hN2 hpc2
  -- T3：叶 5 ABDD(A2,B1)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD3 := profile_D hW h6W h23 h33
    have hpb1 := profile_B hW h6W h21 h31
    rcases hpb1 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII2 hII1 hmj hN1 (profile_A hW)
  -- T3：叶 6 BBCD(C2,B1,B3)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpb1 := profile_B hW h6W h21 h31
    have hpb3 := profile_B hW h6W h23 h33
    have hpc2 := profile_C hW h6W h22 h32
    have h2g2 : ¬ 2 ∣ v₂.gcd W :=
      fun h => h22 (dvd_trans h (Nat.gcd_dvd_left v₂ W))
    rcases hpb1 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII3 hII2 hmk h2gk h2g2 hN3 hN2 hpc2
    · rcases hpb3 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII1 hII2 hmj h2gj h2g2 hN1 hN2 hpc2
      · rcases hpc2 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII1 hII3 hmj hmk hN1 hN3
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII1 hII3 hII2 hmj hmk hmi hN1 hN3 hN2
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII1 hII3 hII2 hmj hmk hN1 hN3
  -- T3：叶 7 BCDD(C2,B1)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD3 := profile_D hW h6W h23 h33
    have hpb1 := profile_B hW h6W h21 h31
    have hpc2 := profile_C hW h6W h22 h32
    have h2g2 : ¬ 2 ∣ v₂.gcd W :=
      fun h => h22 (dvd_trans h (Nat.gcd_dvd_left v₂ W))
    rcases hpb1 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII1 hII2 hmj h2gj h2g2 hN1 hN2 hpc2
  -- T3：叶 8 ABDD(A2,B3)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpb3 := profile_B hW h6W h23 h33
    rcases hpb3 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII2 hII3 hmj hN3 (profile_A hW)
  -- T3：叶 9 ADDD
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpD3 := profile_D hW h6W h23 h33
    omega
  -- T3：叶 10 BCDD(C2,B3)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpb3 := profile_B hW h6W h23 h33
    have hpc2 := profile_C hW h6W h22 h32
    have h2g2 : ¬ 2 ∣ v₂.gcd W :=
      fun h => h22 (dvd_trans h (Nat.gcd_dvd_left v₂ W))
    rcases hpb3 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII3 hII2 hmj h2gj h2g2 hN3 hN2 hpc2
  -- T3：叶 11 CDDD
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpD3 := profile_D hW h6W h23 h33
    omega
  -- T4（3∣v₃）：叶 1 BBCD(C3,B0,B1)
  · have hpD2 := profile_D hW h6W h22 h32
    have hpb0 := profile_B hW h6W h20 h30
    have hpb1 := profile_B hW h6W h21 h31
    have hpc3 := profile_C hW h6W h23 h33
    have h2g3 : ¬ 2 ∣ v₃.gcd W :=
      fun h => h23 (dvd_trans h (Nat.gcd_dvd_left v₃ W))
    rcases hpb0 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb1 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII1 hII3 hmk h2gk h2g3 hN1 hN3 hpc3
    · rcases hpb1 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII0 hII3 hmj h2gj h2g3 hN0 hN3 hpc3
      · rcases hpc3 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII0 hII1 hmj hmk hN0 hN1
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII0 hII1 hII3 hmj hmk hmi hN0 hN1 hN3
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII0 hII1 hII3 hmj hmk hN0 hN1
  -- T4：叶 2 BBCD(C3,B0,B2)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpb0 := profile_B hW h6W h20 h30
    have hpb2 := profile_B hW h6W h22 h32
    have hpc3 := profile_C hW h6W h23 h33
    have h2g3 : ¬ 2 ∣ v₃.gcd W :=
      fun h => h23 (dvd_trans h (Nat.gcd_dvd_left v₃ W))
    rcases hpb0 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb2 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII2 hII3 hmk h2gk h2g3 hN2 hN3 hpc3
    · rcases hpb2 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII0 hII3 hmj h2gj h2g3 hN0 hN3 hpc3
      · rcases hpc3 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII0 hII2 hmj hmk hN0 hN2
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII0 hII2 hII3 hmj hmk hmi hN0 hN2 hN3
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII0 hII2 hII3 hmj hmk hN0 hN2
  -- T4：叶 3 ABDD(A3,B0)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpb0 := profile_B hW h6W h20 h30
    rcases hpb0 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII3 hII0 hmj hN0 (profile_A hW)
  -- T4：叶 4 BCDD(C3,B0)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpb0 := profile_B hW h6W h20 h30
    have hpc3 := profile_C hW h6W h23 h33
    have h2g3 : ¬ 2 ∣ v₃.gcd W :=
      fun h => h23 (dvd_trans h (Nat.gcd_dvd_left v₃ W))
    rcases hpb0 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII0 hII3 hmj h2gj h2g3 hN0 hN3 hpc3
  -- T4：叶 5 BBCD(C3,B1,B2)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpb1 := profile_B hW h6W h21 h31
    have hpb2 := profile_B hW h6W h22 h32
    have hpc3 := profile_C hW h6W h23 h33
    have h2g3 : ¬ 2 ∣ v₃.gcd W :=
      fun h => h23 (dvd_trans h (Nat.gcd_dvd_left v₃ W))
    rcases hpb1 with hj | ⟨hj, hmj, h2gj⟩
    · rcases hpb2 with hk | ⟨hk, hmk, h2gk⟩
      · omega
      · exact bc_kill hW (by omega) hk hII2 hII3 hmk h2gk h2g3 hN2 hN3 hpc3
    · rcases hpb2 with hk | ⟨hk, hmk, h2gk⟩
      · exact bc_kill hW (by omega) hj hII1 hII3 hmj h2gj h2g3 hN1 hN3 hpc3
      · rcases hpc3 with hci | ⟨hci, hmi⟩ | ⟨hci, hmi⟩
        · exact bb_kill hW (by omega) hj hk hII1 hII2 hmj hmk hN1 hN2
        · exact bbcd_neg_kill hW (by omega) hj hk hci hII1 hII2 hII3 hmj hmk hmi hN1 hN2 hN3
        · exact bbcd_pos_kill hW (by omega) hj hk hci hII1 hII2 hII3 hmj hmk hN1 hN2
  -- T4：叶 6 ABDD(A3,B1)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD2 := profile_D hW h6W h22 h32
    have hpb1 := profile_B hW h6W h21 h31
    rcases hpb1 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII3 hII1 hmj hN1 (profile_A hW)
  -- T4：叶 7 BCDD(C3,B1)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD2 := profile_D hW h6W h22 h32
    have hpb1 := profile_B hW h6W h21 h31
    have hpc3 := profile_C hW h6W h23 h33
    have h2g3 : ¬ 2 ∣ v₃.gcd W :=
      fun h => h23 (dvd_trans h (Nat.gcd_dvd_left v₃ W))
    rcases hpb1 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII1 hII3 hmj h2gj h2g3 hN1 hN3 hpc3
  -- T4：叶 8 ABDD(A3,B2)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpb2 := profile_B hW h6W h22 h32
    rcases hpb2 with hj | ⟨hj, hmj, -⟩
    · omega
    · exact ab_kill hW (by omega) hj hII3 hII2 hmj hN2 (profile_A hW)
  -- T4：叶 9 BCDD(C3,B2)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpb2 := profile_B hW h6W h22 h32
    have hpc3 := profile_C hW h6W h23 h33
    have h2g3 : ¬ 2 ∣ v₃.gcd W :=
      fun h => h23 (dvd_trans h (Nat.gcd_dvd_left v₃ W))
    rcases hpb2 with hj | ⟨hj, hmj, h2gj⟩
    · omega
    · exact bc_kill hW (by omega) hj hII2 hII3 hmj h2gj h2g3 hN2 hN3 hpc3
  -- T4：叶 10 ADDD
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    omega
  -- T4：叶 11 CDDD
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    omega
  -- T0（无 3∣）：叶 1 BBDD(B0,B1)
  · have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    have hpb0 := profile_B hW h6W h20 h30
    have hpb1 := profile_B hW h6W h21 h31
    rcases hpb0 with hj | ⟨hj, hmj, -⟩
    · rcases hpb1 with hk | ⟨hk, -, -⟩ <;> omega
    · rcases hpb1 with hk | ⟨hk, hmk, -⟩
      · omega
      · exact bb_kill hW (by omega) hj hk hII0 hII1 hmj hmk hN0 hN1
  -- T0：叶 2 BBDD(B0,B2)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD3 := profile_D hW h6W h23 h33
    have hpb0 := profile_B hW h6W h20 h30
    have hpb2 := profile_B hW h6W h22 h32
    rcases hpb0 with hj | ⟨hj, hmj, -⟩
    · rcases hpb2 with hk | ⟨hk, -, -⟩ <;> omega
    · rcases hpb2 with hk | ⟨hk, hmk, -⟩
      · omega
      · exact bb_kill hW (by omega) hj hk hII0 hII2 hmj hmk hN0 hN2
  -- T0：叶 3 BBDD(B0,B3)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpb0 := profile_B hW h6W h20 h30
    have hpb3 := profile_B hW h6W h23 h33
    rcases hpb0 with hj | ⟨hj, hmj, -⟩
    · rcases hpb3 with hk | ⟨hk, -, -⟩ <;> omega
    · rcases hpb3 with hk | ⟨hk, hmk, -⟩
      · omega
      · exact bb_kill hW (by omega) hj hk hII0 hII3 hmj hmk hN0 hN3
  -- T0：叶 4 BDDD(B0)
  · have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    have hpb0 := profile_B hW h6W h20 h30
    rcases hpb0 with hj | ⟨hj, -, -⟩ <;> omega
  -- T0：叶 5 BBDD(B1,B2)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD3 := profile_D hW h6W h23 h33
    have hpb1 := profile_B hW h6W h21 h31
    have hpb2 := profile_B hW h6W h22 h32
    rcases hpb1 with hj | ⟨hj, hmj, -⟩
    · rcases hpb2 with hk | ⟨hk, -, -⟩ <;> omega
    · rcases hpb2 with hk | ⟨hk, hmk, -⟩
      · omega
      · exact bb_kill hW (by omega) hj hk hII1 hII2 hmj hmk hN1 hN2
  -- T0：叶 6 BBDD(B1,B3)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD2 := profile_D hW h6W h22 h32
    have hpb1 := profile_B hW h6W h21 h31
    have hpb3 := profile_B hW h6W h23 h33
    rcases hpb1 with hj | ⟨hj, hmj, -⟩
    · rcases hpb3 with hk | ⟨hk, -, -⟩ <;> omega
    · rcases hpb3 with hk | ⟨hk, hmk, -⟩
      · omega
      · exact bb_kill hW (by omega) hj hk hII1 hII3 hmj hmk hN1 hN3
  -- T0：叶 7 BDDD(B1)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    have hpb1 := profile_B hW h6W h21 h31
    rcases hpb1 with hj | ⟨hj, -, -⟩ <;> omega
  -- T0：叶 8 BBDD(B2,B3)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpb2 := profile_B hW h6W h22 h32
    have hpb3 := profile_B hW h6W h23 h33
    rcases hpb2 with hj | ⟨hj, hmj, -⟩
    · rcases hpb3 with hk | ⟨hk, -, -⟩ <;> omega
    · rcases hpb3 with hk | ⟨hk, hmk, -⟩
      · omega
      · exact bb_kill hW (by omega) hj hk hII2 hII3 hmj hmk hN2 hN3
  -- T0：叶 9 BDDD(B2)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpD3 := profile_D hW h6W h23 h33
    have hpb2 := profile_B hW h6W h22 h32
    rcases hpb2 with hj | ⟨hj, -, -⟩ <;> omega
  -- T0：叶 10 BDDD(B3)
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpb3 := profile_B hW h6W h23 h33
    rcases hpb3 with hj | ⟨hj, -, -⟩ <;> omega
  -- T0：叶 11 DDDD
  · have hpD0 := profile_D hW h6W h20 h30
    have hpD1 := profile_D hW h6W h21 h31
    have hpD2 := profile_D hW h6W h22 h32
    have hpD3 := profile_D hW h6W h23 h33
    omega



/-! ## N 族本原性排除：主定理

**定理（N' 本原性排除）**：N 族假设面（不交失败、四乘积皆
`> -2W`）与本原性（五速度公因子 `≤ 1`）不相容。
证明结构：`W = 6c`；四杀手 BadF6 皆非空（空集给出载体乘积，
与 N 面矛盾）；H 蕴涵由 `orbit_H_role` 预实例化；对 `(3∣vᵢ)`
分情形——全被 3 整除由本原性关、恰两名以上被 3 整除由
`orbit_G_role` 关、至多一名被 3 整除时六对排除成立，
进入稀疏核心 `n_type_exclusion_sparse`。
注：`K5RescueN'` 本身（无本原性假设）**仍未关闭**——见
进展-47 §4 的逐字说明。 -/

theorem n_type_primitivity_exclusion {W v₀ v₁ v₂ v₃ : ℕ}
    (hW : 0 < W) (h6W : 6 ∣ W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0)
    (hN0 : -2 * (W : ℤ) < (v₀.gcd W : ℤ) * e6Of W v₀)
    (hN1 : -2 * (W : ℤ) < (v₁.gcd W : ℤ) * e6Of W v₁)
    (hN2 : -2 * (W : ℤ) < (v₂.gcd W : ℤ) * e6Of W v₂)
    (hN3 : -2 * (W : ℤ) < (v₃.gcd W : ℤ) * e6Of W v₃)
    (hprim : ∀ d : ℕ, d ∣ W → d ∣ v₀ → d ∣ v₁ → d ∣ v₂ → d ∣ v₃ → d ≤ 1) :
    False := by
  obtain ⟨c, rfl⟩ := h6W
  have hc : 0 < c := by omega
  have h6W' : 6 ∣ 6 * c := ⟨c, rfl⟩
  have hsum := sum_e6Of_eq_neg_two_mul_of_disjoint_fail hW hfail
    h01 h02 h03 h12 h13 h23
  have hne : ∀ {v : ℕ},
      -2 * ((6 * c : ℕ) : ℤ) < (v.gcd (6 * c) : ℤ) * e6Of (6 * c) v →
      (BadF6 (6 * c) v).Nonempty := by
    intro v hv
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hcard : (BadF6 (6 * c) v).card = 0 := by rw [hne, Finset.card_empty]
    have h6 := six_mul_badF6_card (v := v) (show 0 < 6 * c by omega)
    rw [hcard] at h6
    push_cast at h6
    omega
  have hB0 : (BadF6 (6 * c) v₀).Nonempty := hne hN0
  have hB1 : (BadF6 (6 * c) v₁).Nonempty := hne hN1
  have hB2 : (BadF6 (6 * c) v₂).Nonempty := hne hN2
  have hB3 : (BadF6 (6 * c) v₃).Nonempty := hne hN3
  have pH0 : BadF6 (6 * c) v₁ ∪ BadF6 (6 * c) v₂ ∪ BadF6 (6 * c) v₃
      ∪ BadF6 (6 * c) v₀ = Finset.range (6 * c) := by
    rw [← hfail]
    ext x
    simp only [Finset.mem_union]
    tauto
  have pH1 : BadF6 (6 * c) v₀ ∪ BadF6 (6 * c) v₂ ∪ BadF6 (6 * c) v₃
      ∪ BadF6 (6 * c) v₁ = Finset.range (6 * c) := by
    rw [← hfail]
    ext x
    simp only [Finset.mem_union]
    tauto
  have pH2 : BadF6 (6 * c) v₀ ∪ BadF6 (6 * c) v₁ ∪ BadF6 (6 * c) v₃
      ∪ BadF6 (6 * c) v₂ = Finset.range (6 * c) := by
    rw [← hfail]
    ext x
    simp only [Finset.mem_union]
    tauto
  have pG5 : BadF6 (6 * c) v₀ ∪ BadF6 (6 * c) v₂ ∪ BadF6 (6 * c) v₁
      ∪ BadF6 (6 * c) v₃ = Finset.range (6 * c) := by
    rw [← hfail]
    ext x
    simp only [Finset.mem_union]
    tauto
  have pG7 : BadF6 (6 * c) v₀ ∪ BadF6 (6 * c) v₃ ∪ BadF6 (6 * c) v₁
      ∪ BadF6 (6 * c) v₂ = Finset.range (6 * c) := by
    rw [← hfail]
    ext x
    simp only [Finset.mem_union]
    tauto
  have pG9 : BadF6 (6 * c) v₁ ∪ BadF6 (6 * c) v₂ ∪ BadF6 (6 * c) v₀
      ∪ BadF6 (6 * c) v₃ = Finset.range (6 * c) := by
    rw [← hfail]
    ext x
    simp only [Finset.mem_union]
    tauto
  have pG11 : BadF6 (6 * c) v₁ ∪ BadF6 (6 * c) v₃ ∪ BadF6 (6 * c) v₀
      ∪ BadF6 (6 * c) v₂ = Finset.range (6 * c) := by
    rw [← hfail]
    ext x
    simp only [Finset.mem_union]
    tauto
  have pG13 : BadF6 (6 * c) v₂ ∪ BadF6 (6 * c) v₃ ∪ BadF6 (6 * c) v₀
      ∪ BadF6 (6 * c) v₁ = Finset.range (6 * c) := by
    rw [← hfail]
    ext x
    simp only [Finset.mem_union]
    tauto
  have hH0 : (2 ∣ v₁ ∧ 2 ∣ v₂ ∧ 2 ∣ v₃ ∧ ¬ 2 ∣ v₀) → False := fun h =>
    orbit_H_role hc pH0 (by rw [Finset.inter_comm]; exact h01)
      (by rw [Finset.inter_comm]; exact h02)
      (by rw [Finset.inter_comm]; exact h03) hB0 h.1 h.2.1 h.2.2.1 h.2.2.2
  have hH1 : (2 ∣ v₀ ∧ 2 ∣ v₂ ∧ 2 ∣ v₃ ∧ ¬ 2 ∣ v₁) → False := fun h =>
    orbit_H_role hc pH1 h01 (by rw [Finset.inter_comm]; exact h12)
      (by rw [Finset.inter_comm]; exact h13) hB1 h.1 h.2.1 h.2.2.1 h.2.2.2
  have hH2 : (2 ∣ v₀ ∧ 2 ∣ v₁ ∧ 2 ∣ v₃ ∧ ¬ 2 ∣ v₂) → False := fun h =>
    orbit_H_role hc pH2 h02 h12 (by rw [Finset.inter_comm]; exact h23)
      hB2 h.1 h.2.1 h.2.2.1 h.2.2.2
  have hH3 : (2 ∣ v₀ ∧ 2 ∣ v₁ ∧ 2 ∣ v₂ ∧ ¬ 2 ∣ v₃) → False := fun h =>
    orbit_H_role hc hfail h03 h13 h23 hB3 h.1 h.2.1 h.2.2.1 h.2.2.2
  by_cases h30 : 3 ∣ v₀ <;> by_cases h31 : 3 ∣ v₁ <;>
    by_cases h32 : 3 ∣ v₂ <;> by_cases h33 : 3 ∣ v₃
  · exact absurd (hprim 3 ⟨2 * c, by ring⟩ h30 h31 h32 h33) (by norm_num)
  · exact orbit_G_role hc pH2 h03 h13
      (by rw [Finset.inter_comm]; exact h23) hB3 h30 h31 h33
  · exact orbit_G_role hc hfail h02 h12 h23 hB2 h30 h31 h32
  · exact orbit_G_role hc pH2 h03 h13
      (by rw [Finset.inter_comm]; exact h23) hB3 h30 h31 h33
  · exact orbit_G_role hc pG5 h01
      (by rw [Finset.inter_comm]; exact h12) h13 hB1 h30 h32 h31
  · exact orbit_G_role hc pG5 h01
      (by rw [Finset.inter_comm]; exact h12) h13 hB1 h30 h32 h31
  · exact orbit_G_role hc pG7 h01
      (by rw [Finset.inter_comm]; exact h13) h12 hB1 h30 h33 h31
  · exact n_type_exclusion_sparse hW h6W' hsum hN0 hN1 hN2 hN3
      (fun h => h31 h.2) (fun h => h32 h.2) (fun h => h33 h.2)
      (fun h => h31 h.1) (fun h => h31 h.1) (fun h => h32 h.1)
      hH0 hH1 hH2 hH3 hprim
  · exact orbit_G_role hc pG9
      (by rw [Finset.inter_comm]; exact h01)
      (by rw [Finset.inter_comm]; exact h02) h03 hB0 h31 h32 h30
  · exact orbit_G_role hc pG9
      (by rw [Finset.inter_comm]; exact h01)
      (by rw [Finset.inter_comm]; exact h02) h03 hB0 h31 h32 h30
  · exact orbit_G_role hc pG11
      (by rw [Finset.inter_comm]; exact h01)
      (by rw [Finset.inter_comm]; exact h03) h02 hB0 h31 h33 h30
  · exact n_type_exclusion_sparse hW h6W' hsum hN0 hN1 hN2 hN3
      (fun h => h30 h.1) (fun h => h30 h.1) (fun h => h30 h.1)
      (fun h => h32 h.2) (fun h => h33 h.2) (fun h => h32 h.1)
      hH0 hH1 hH2 hH3 hprim
  · exact orbit_G_role hc pG13
      (by rw [Finset.inter_comm]; exact h02)
      (by rw [Finset.inter_comm]; exact h03) h01 hB0 h32 h33 h30
  · exact n_type_exclusion_sparse hW h6W' hsum hN0 hN1 hN2 hN3
      (fun h => h30 h.1) (fun h => h30 h.1) (fun h => h30 h.1)
      (fun h => h31 h.1) (fun h => h31 h.1) (fun h => h33 h.2)
      hH0 hH1 hH2 hH3 hprim
  · exact n_type_exclusion_sparse hW h6W' hsum hN0 hN1 hN2 hN3
      (fun h => h30 h.1) (fun h => h30 h.1) (fun h => h30 h.1)
      (fun h => h31 h.1) (fun h => h31 h.1) (fun h => h32 h.1)
      hH0 hH1 hH2 hH3 hprim
  · exact n_type_exclusion_sparse hW h6W' hsum hN0 hN1 hN2 hN3
      (fun h => h30 h.1) (fun h => h30 h.1) (fun h => h30 h.1)
      (fun h => h31 h.1) (fun h => h31 h.1) (fun h => h32 h.1)
      hH0 hH1 hH2 hH3 hprim

/-- **N 型放电（本原性口径，已无条件）**：N 型不交失败构型在
`6 ∣ W` + 正性 + 锚极大性 + 本原性下不存在
（`n_type_primitivity_exclusion` 的假设面为空），故孤独时刻
空虚成立——与 `t_type_lonely_of_maximal` 同款，区别是本族
用的额外假设是装配自带的本原性而非极大性。 -/
theorem n_type_lonely_of_primitivity
    {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < W) (hmax1 : 6 ∣ v₁ → v₁ < W)
    (hmax2 : 6 ∣ v₂ → v₂ < W) (hmax3 : 6 ∣ v₃ → v₃ < W)
    (hfail : BadF6 W v₀ ∪ BadF6 W v₁ ∪ BadF6 W v₂ ∪ BadF6 W v₃
      = Finset.range W)
    (h01 : (BadF6 W v₀ ∩ BadF6 W v₁).card = 0)
    (h02 : (BadF6 W v₀ ∩ BadF6 W v₂).card = 0)
    (h03 : (BadF6 W v₀ ∩ BadF6 W v₃).card = 0)
    (h12 : (BadF6 W v₁ ∩ BadF6 W v₂).card = 0)
    (h13 : (BadF6 W v₁ ∩ BadF6 W v₃).card = 0)
    (h23 : (BadF6 W v₂ ∩ BadF6 W v₃).card = 0)
    (hp0 : -2 * (W : ℤ) < (v₀.gcd W : ℤ) * e6Of W v₀)
    (hp1 : -2 * (W : ℤ) < (v₁.gcd W : ℤ) * e6Of W v₁)
    (hp2 : -2 * (W : ℤ) < (v₂.gcd W : ℤ) * e6Of W v₂)
    (hp3 : -2 * (W : ℤ) < (v₃.gcd W : ℤ) * e6Of W v₃)
    (hprim : ∀ d : ℕ, d ∣ W → d ∣ v₀ → d ∣ v₁ → d ∣ v₂ → d ∣ v₃ → d ≤ 1) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * (W : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₀ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₁ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₂ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) ∧
      dist ((t * (v₃ : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 : ℕ) : ℝ) :=
  (n_type_primitivity_exclusion hW h6W hfail h01 h02 h03 h12 h13 h23
    hp0 hp1 hp2 hp3 hprim).elim

end LonelyRunner
