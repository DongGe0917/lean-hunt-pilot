/-
# Lonely Runner — k=5 果实 9：D' 钉 W + W=12 有限核查放电（里程碑 47）

对应进展-47.md §2/§6。M45 修正版残差 `K5RescueD'` 在本文件**无条件证明**
（`K5RescueD'_holds`），路线：

- **型式钉 W**（`d_type_form`）：D 族面（双载体 + 双正乘积）下，
  载体由 `ge6Of_eq_neg_two_mul_cases` 钉 `W' ∈ {1,2,3}`，`W' = 1` 被
  极大性（`gcd_ne_W_of_maximal`）排除；正乘积由 `ge6Of_pos_cases`
  给 `(e, W'%6) ∈ {(4,1),(4,4),(2,5)}`，比方程
  `e₂·W'₃ + e₃·W'₂ = 2·W'₂·W'₃`（由 `Σp = −2W` 与载体乘积读出）
  逐案解得唯一解 `W'₂ = W'₃ = 4, e₂ = e₃ = 4`。于是 `4 ∣ W ∧ 6 ∣ W`，
  `12 ∣ W`，且每个 `gᵢ ∈ {W/2, W/3, W/4}` 都被 `k := W/12` 整除，
  从而 `k ∣ vᵢ`——一切 D' 构型都是 W=12 构型的 ×k 提升。
- **缩放引理**：`badF6_restrict_mul`（BadF6 在低块上的限制）、
  `badG6_union_card_mul`（G6 并集基数在提升下恰乘 k，经
  `card_filter_preimage_mod` 纤维计数）。
- **W=12 有限核查**（`checkD12`）：载体型式剩余类（mod 72，
  `W' ∈ {2,3}` 且乘积 `−24`，12 类）× 正乘积型式剩余类
  （`W' = 4` 且乘积 `12`，12 类）的全部有序四元组中，凡
  BadF6 划分 `range 12` 者 G6 并集基数 `< 60`（探针
  `probe_m47` 同口径：划分构型 10,368 例、最小裕量 6）。
  内核 `decide` 判定，与 `check6` 同口径。
- **装配**：D' 面构型 → 型式钉 W → 基构型（W=12）划分与乘积 →
  剩余类落入型式表 → 核查给基并集界 → 缩放回任意 W。
-/

import LonelyRunner.K5RescueAudit
import Mathlib.Tactic.IntervalCases

namespace LonelyRunner

open Finset

/-! ## 工具：数值核（badCond6 / min 条件的乘 k 等价） -/

/-- **badCond6 乘 k 等价**：坏条件在 `(M, r) ↦ (kM, kr)` 下不变。 -/
theorem mul_badCond6_iff {k M r : ℕ} (hk : 0 < k) (hr : r ≤ M) :
    badCond6 (k * M) (k * r) ↔ badCond6 M r := by
  unfold badCond6
  have hsub : k * M - k * r = k * (M - r) :=
    (Nat.mul_sub_left_distrib k _ _).symm
  rw [hsub, ← mul_min]
  have e : k * (6 * min r (M - r)) = 6 * (k * min r (M - r)) := by ring
  constructor
  · intro h
    apply (Nat.mul_lt_mul_left hk).mp
    rw [e]
    exact h
  · intro h
    rw [← e]
    exact (Nat.mul_lt_mul_left hk).mpr h

/-- **min 距离条件乘 k 等价**（badG6 的数值核）。 -/
theorem mul_min_lt_iff {k M r b : ℕ} (hk : 0 < k) (hr : r ≤ M) :
    (min (k * r) (k * M - k * r) < k * b ↔ min r (M - r) < b) := by
  have hsub : k * M - k * r = k * (M - r) :=
    (Nat.mul_sub_left_distrib k _ _).symm
  rw [hsub, ← mul_min]
  exact Nat.mul_lt_mul_left hk

/-! ## 工具：gcd / e6Of / BadF6 / badG6 的 mod 不变性 -/

/-- `gcd (v % n) m = gcd v m`（`m ∣ n` 时）。 -/
theorem gcd_mod_of_dvd {v m n : ℕ} (h : m ∣ n) : (v % n).gcd m = v.gcd m := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have h1 : (v % n).gcd m ∣ v % n := Nat.gcd_dvd_left _ _
      have h2 : (v % n).gcd m ∣ m := Nat.gcd_dvd_right _ _
      have h3 : (v % n).gcd m ∣ n := dvd_trans h2 h
      have h4 : (v % n).gcd m ∣ n * (v / n) := dvd_trans h3 ⟨v / n, rfl⟩
      have h7 : (v % n).gcd m ∣ n * (v / n) + v % n := Nat.dvd_add h4 h1
      rwa [Nat.div_add_mod] at h7
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · have h1 : v.gcd m ∣ v := Nat.gcd_dvd_left _ _
      have h2 : v.gcd m ∣ m := Nat.gcd_dvd_right _ _
      have h3 : v.gcd m ∣ n := dvd_trans h2 h
      have h4 : v.gcd m ∣ n * (v / n) := dvd_trans h3 ⟨v / n, rfl⟩
      have h6 : v % n = v - n * (v / n) := by
        have h5 := Nat.div_add_mod v n
        omega
      rw [h6]
      exact Nat.dvd_sub h1 h4
    · exact Nat.gcd_dvd_right _ _

/-- `Bset6 W' x` 只依赖 `x % (6 * W')`（因 `2W' ∣ 6W'`）。 -/
theorem bset6_mod {W' x : ℕ} : Bset6 W' (x % (6 * W')) = Bset6 W' x := by
  ext σ
  simp only [mem_Bset6]
  have hmod : (σ * (x % (6 * W'))) % (2 * W') = (σ * x) % (2 * W') := by
    have e1 : (x % (6 * W')) % (2 * W') = x % (2 * W') :=
      Nat.mod_mod_of_dvd x (show 2 * W' ∣ 6 * W' from ⟨3, by ring⟩)
    have e2 : (σ * ((x % (6 * W')) % (2 * W'))) % (2 * W')
        = (σ * (x % (6 * W'))) % (2 * W') :=
      (Nat.mod_modEq (x % (6 * W')) (2 * W')).mul_left σ
    rw [← e2, e1]
    exact (Nat.mod_modEq x (2 * W')).mul_left σ
  rw [hmod]

/-- **`e6Of` 的 mod 不变性**：`e6Of W (v % (6W)) = e6Of W v`。 -/
theorem e6Of_mod {W v : ℕ} (hW : 0 < W) : e6Of W (v % (6 * W)) = e6Of W v := by
  have hg : (v % (6 * W)).gcd W = v.gcd W :=
    gcd_mod_of_dvd (Dvd.intro 6 (by ring))
  set g := v.gcd W with hgdef
  set W' := W / g with hW'def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right v hW
  have hWeq : W = g * W' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)).symm
  have hveq : v = g * (v / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left v W)).symm
  have hdiv : (v % (6 * W)) / g = (v / g) % (6 * W') := by
    have e1 : 6 * W = g * (6 * W') := by rw [hWeq]; ring
    have e2 : v % (6 * W) = g * ((v / g) % (6 * W')) := by
      conv_lhs => rw [e1, hveq]
      exact Nat.mul_mod_mul_left _ _ _
    rw [e2]
    exact Nat.mul_div_right _ hgpos
  unfold e6Of
  rw [hg, hdiv, bset6_mod]

/-- **`BadF6` 的 mod 不变性**：`BadF6 W (v % (2W)) = BadF6 W v`。 -/
theorem badF6_mod {W v : ℕ} : BadF6 W (v % (2 * W)) = BadF6 W v := by
  ext m
  simp only [mem_badF6]
  have hmod : ∀ x : ℕ, ((2 * m + 1) * (x % (2 * W))) % (2 * W)
      = ((2 * m + 1) * x) % (2 * W) := by
    intro x
    exact (Nat.mod_modEq x _).mul_left _
  rw [hmod]

/-- **`badG6` 的 mod 不变性**：`badG6 W (v % (6W)) = badG6 W v`。 -/
theorem badG6_mod {W v : ℕ} : badG6 W (v % (6 * W)) = badG6 W v := by
  ext u
  simp only [mem_badG6]
  have hmod : ∀ x : ℕ, (u * (x % (6 * W))) % (6 * W) = (u * x) % (6 * W) := by
    intro x
    exact (Nat.mod_modEq x _).mul_left _
  rw [hmod]

/-! ## 工具：提升的限制与缩放 -/

/-- **BadF6 限制引理**：低块指标 `m < W₀` 在提升 `(k·W₀, k·v)`
与基 `(W₀, v)` 处的坏性一致。 -/
theorem badF6_restrict_mul {k W₀ v m : ℕ} (hk : 0 < k) (hW₀ : 0 < W₀)
    (hm : m < W₀) :
    (m ∈ BadF6 (k * W₀) (k * v) ↔ m ∈ BadF6 W₀ v) := by
  rw [mem_badF6, mem_badF6]
  have hres : ((2 * m + 1) * (k * v)) % (2 * (k * W₀))
      = k * (((2 * m + 1) * v) % (2 * W₀)) := by
    have e1 : (2 * m + 1) * (k * v) = k * ((2 * m + 1) * v) := by ring
    have e2 : 2 * (k * W₀) = k * (2 * W₀) := by ring
    rw [e1, e2, Nat.mul_mod_mul_left]
  have hrlt : ((2 * m + 1) * v) % (2 * W₀) < 2 * W₀ :=
    Nat.mod_lt _ (by omega)
  have e2 : 2 * (k * W₀) = k * (2 * W₀) := by ring
  constructor
  · rintro ⟨-, hb⟩
    refine ⟨hm, ?_⟩
    rw [hres, e2] at hb
    exact (mul_badCond6_iff hk (le_of_lt hrlt)).mp hb
  · rintro ⟨-, hb⟩
    refine ⟨lt_of_lt_of_le hm (Nat.le_mul_of_pos_left W₀ hk), ?_⟩
    rw [hres, e2]
    exact (mul_badCond6_iff hk (le_of_lt hrlt)).mpr hb

/-- **badG6 预像刻画**：`u ∈ badG6 (k·W₀) (k·v)` 当且仅当
`u < 6·(k·W₀)` 且 `u % (6·W₀) ∈ badG6 W₀ v`。 -/
theorem badG6_preimage {k W₀ v u : ℕ} (hk : 0 < k) (hW₀ : 0 < W₀) :
    (u ∈ badG6 (k * W₀) (k * v)
      ↔ u < 6 * (k * W₀) ∧ u % (6 * W₀) ∈ badG6 W₀ v) := by
  rw [mem_badG6, mem_badG6]
  have hmod6 : (6 ∣ u ↔ 6 ∣ u % (6 * W₀)) := by
    have h : u % (6 * W₀) % 6 = u % 6 :=
      Nat.mod_mod_of_dvd u (show 6 ∣ 6 * W₀ from ⟨W₀, rfl⟩)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h]
  have hres : (u * (k * v)) % (6 * (k * W₀))
      = k * (((u % (6 * W₀)) * v) % (6 * W₀)) := by
    have e1 : u * (k * v) = k * (u * v) := by ring
    have e2 : 6 * (k * W₀) = k * (6 * W₀) := by ring
    have e4 : (u * v) % (6 * W₀) = ((u % (6 * W₀)) * v) % (6 * W₀) :=
      ((Nat.mod_modEq u _).mul_right v).symm
    rw [e1, e2, Nat.mul_mod_mul_left, e4]
  have hrlt : ((u % (6 * W₀)) * v) % (6 * W₀) < 6 * W₀ :=
    Nat.mod_lt _ (by omega)
  have e2 : 6 * (k * W₀) = k * (6 * W₀) := by ring
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ⟨Nat.mod_lt _ (by omega), fun hd => h2 (hmod6.mpr hd), ?_⟩⟩
    rw [hres, e2] at h3
    exact (mul_min_lt_iff hk (le_of_lt hrlt)).mp h3
  · rintro ⟨h1, -, h2, h3⟩
    refine ⟨h1, fun hd => h2 (hmod6.mp hd), ?_⟩
    rw [hres, e2]
    exact (mul_min_lt_iff hk (le_of_lt hrlt)).mpr h3

/-- **纤维计数（预像版）**：`[0, k·n)` 中 `% n` 落入 `s ⊆ [0, n)`
的元素恰 `k · |s|` 个。 -/
theorem card_filter_preimage_mod (s : Finset ℕ) {n k : ℕ}
    (hn : 0 < n) (hs : ∀ x ∈ s, x < n) :
    ((Finset.range (k * n)).filter (fun u => u % n ∈ s)).card = k * s.card := by
  have hset : (Finset.range (k * n)).filter (fun u => u % n ∈ s)
      = (Finset.range k).biUnion (fun j => s.image (fun x => j * n + x)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨hu, hum⟩
      refine ⟨u / n, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm k n] at hu), u % n,
        hum, ?_⟩
      rw [Nat.mul_comm (u / n) n]
      exact Nat.div_add_mod u n
    · rintro ⟨j, hj, x, hx, rfl⟩
      have hxn : x < n := hs x hx
      have e : (j * n + x) % n = x := by
        rw [Nat.add_comm (j * n) x, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt hxn
      refine ⟨?_, by rwa [e]⟩
      calc j * n + x < j * n + n := by omega
        _ = (j + 1) * n := by ring
        _ ≤ k * n := Nat.mul_le_mul_right n (by omega)
  rw [hset, Finset.card_biUnion]
  · have himg : ∀ j : ℕ, (s.image (fun x => j * n + x)).card = s.card := by
      intro j
      apply Finset.card_image_iff.mpr
      intro a _ b _ hab
      have hab' : j * n + a = j * n + b := hab
      omega
    rw [Finset.sum_congr rfl (fun j _ => himg j),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro j _ j' _ hjj
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨x₂, hx₂, hxx⟩ := Finset.mem_image.mp hx2
    have hxx' : j' * n + x₂ = j * n + x₁ := hxx
    have h1 : x₁ < n := hs x₁ hx₁
    have h2 : x₂ < n := hs x₂ hx₂
    have e1 : (j * n + x₁) % n = x₁ := by
      rw [Nat.add_comm (j * n) x₁, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt h1
    have e2 : (j' * n + x₂) % n = x₂ := by
      rw [Nat.add_comm (j' * n) x₂, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt h2
    have ex : x₁ = x₂ := by rw [← e1, ← e2, hxx']
    have ej : j * n = j' * n := by omega
    exact hjj (mul_right_cancel₀ (ne_of_gt hn) ej)

/-- **G6 并集基数缩放**：四杀手同时提升 `(W₀, vᵢ) ↦ (k·W₀, k·vᵢ)`
时，badG6 并集基数恰乘 `k`。 -/
theorem badG6_union_card_mul {k W₀ v₀ v₁ v₂ v₃ : ℕ} (hk : 0 < k) (hW₀ : 0 < W₀) :
    (badG6 (k * W₀) (k * v₀) ∪ badG6 (k * W₀) (k * v₁)
      ∪ badG6 (k * W₀) (k * v₂) ∪ badG6 (k * W₀) (k * v₃)).card
    = k * (badG6 W₀ v₀ ∪ badG6 W₀ v₁ ∪ badG6 W₀ v₂ ∪ badG6 W₀ v₃).card := by
  have hset : badG6 (k * W₀) (k * v₀) ∪ badG6 (k * W₀) (k * v₁)
        ∪ badG6 (k * W₀) (k * v₂) ∪ badG6 (k * W₀) (k * v₃)
      = (Finset.range (6 * (k * W₀))).filter
          (fun u => u % (6 * W₀) ∈ badG6 W₀ v₀ ∪ badG6 W₀ v₁
            ∪ badG6 W₀ v₂ ∪ badG6 W₀ v₃) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (((h | h) | h) | h)
      · exact ⟨(badG6_preimage hk hW₀).mp h |>.1,
          Or.inl (Or.inl (Or.inl ((badG6_preimage hk hW₀).mp h).2))⟩
      · exact ⟨(badG6_preimage hk hW₀).mp h |>.1,
          Or.inl (Or.inl (Or.inr ((badG6_preimage hk hW₀).mp h).2))⟩
      · exact ⟨(badG6_preimage hk hW₀).mp h |>.1,
          Or.inl (Or.inr ((badG6_preimage hk hW₀).mp h).2)⟩
      · exact ⟨(badG6_preimage hk hW₀).mp h |>.1,
          Or.inr ((badG6_preimage hk hW₀).mp h).2⟩
    · rintro ⟨hu, (((h | h) | h) | h)⟩
      · exact Or.inl (Or.inl (Or.inl ((badG6_preimage hk hW₀).mpr ⟨hu, h⟩)))
      · exact Or.inl (Or.inl (Or.inr ((badG6_preimage hk hW₀).mpr ⟨hu, h⟩)))
      · exact Or.inl (Or.inr ((badG6_preimage hk hW₀).mpr ⟨hu, h⟩))
      · exact Or.inr ((badG6_preimage hk hW₀).mpr ⟨hu, h⟩)
  rw [hset]
  have hrw : 6 * (k * W₀) = k * (6 * W₀) := by ring
  rw [hrw]
  exact card_filter_preimage_mod _ (by omega) (fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp h with h | h <;> exact (mem_badG6.mp h).1
      · exact (mem_badG6.mp h).1
    · exact (mem_badG6.mp h).1)

/-! ## 型式钉 W：比方程的三个 ℤ 辅助引理 -/

/-- **混合比方程无解**：`2x + 4y = 2xy`、`1 ≤ x`、`5 ≤ y` 不可能
（D 型式中 `(e, e') = (4, 2)` 与 `(2, 4)` 两案的公共形状）。 -/
theorem mixed24_impossible (x y : ℤ) (hx : 1 ≤ x) (hy : 5 ≤ y)
    (h : 2 * x + 4 * y = 2 * x * y) : False := by
  have hxy : x * (y - 1) = 2 * y := by
    have h2 : 2 * (x * (y - 1)) = 2 * (2 * y) := by
      calc 2 * (x * (y - 1)) = 2 * x * y - 2 * x := by ring
        _ = (2 * x + 4 * y) - 2 * x := by rw [← h]
        _ = 2 * (2 * y) := by ring
    exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) h2
  have hx2 : x ≤ 2 := by
    by_contra hcon
    push_neg at hcon
    have hge : 3 * (y - 1) ≤ x * (y - 1) :=
      mul_le_mul_of_nonneg_right (by omega : (3 : ℤ) ≤ x) (by omega)
    omega
  interval_cases x
  · omega
  · omega

/-- **(2,2) 比方程**：`A + B = A·B`、`1 ≤ A`、`1 ≤ B` ⟹ `A = B = 2`。 -/
theorem eq22_cases (A B : ℤ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : A + B = A * B) : A = 2 ∧ B = 2 := by
  have hfac : (A - 1) * (B - 1) = 1 := by
    calc (A - 1) * (B - 1) = A * B - A - B + 1 := by ring
      _ = (A + B) - A - B + 1 := by rw [← h]
      _ = 1 := by ring
  have hu : IsUnit (A - 1) := IsUnit.of_mul_eq_one _ hfac
  rcases Int.isUnit_iff.mp hu with h1 | h1
  · have hA2 : A = 2 := by omega
    refine ⟨hA2, ?_⟩
    rw [hA2] at h
    omega
  · exfalso
    omega

/-- **(4,4) 比方程**：`4A + 4B = 2AB`、`1 ≤ A`、`1 ≤ B` ⟹
`(A, B) ∈ {(3,6), (4,4), (6,3)}`。 -/
theorem eq44_cases (A B : ℤ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : 4 * A + 4 * B = 2 * A * B) :
    (A = 3 ∧ B = 6) ∨ (A = 4 ∧ B = 4) ∨ (A = 6 ∧ B = 3) := by
  have hfac : (A - 2) * (B - 2) = 4 := by
    have h2 : 2 * ((A - 2) * (B - 2)) = 2 * 4 := by
      calc 2 * ((A - 2) * (B - 2)) = 2 * A * B - 4 * A - 4 * B + 8 := by ring
        _ = (4 * A + 4 * B) - 4 * A - 4 * B + 8 := by rw [← h]
        _ = 2 * 4 := by ring
    exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) h2
  have hne : A - 2 ≠ 0 := by
    rintro hz
    rw [hz] at hfac
    norm_num at hfac
  have hsgn : (0 < A - 2 ∧ 0 < B - 2) ∨ (A - 2 < 0 ∧ B - 2 < 0) := by
    rcases lt_trichotomy (B - 2) 0 with hb | hb | hb
    · refine Or.inr ⟨?_, hb⟩
      by_contra hcon
      push_neg at hcon
      have hle : (A - 2) * (B - 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcon (le_of_lt hb)
      omega
    · rw [hb] at hfac
      simp at hfac
    · refine Or.inl ⟨?_, hb⟩
      by_contra hcon
      push_neg at hcon
      rcases eq_or_lt_of_le hcon with hz | hlt
      · exact hne hz
      · have hle : (A - 2) * (B - 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt hlt) (le_of_lt hb)
        omega
  rcases hsgn with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hAle : A ≤ 6 := by
      have h1 : (A - 2) * 1 ≤ (A - 2) * (B - 2) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have hBle : B ≤ 6 := by
      have h1 : (B - 2) * 1 ≤ (B - 2) * (A - 2) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [mul_comm (B - 2) (A - 2)] at h1
      omega
    interval_cases A <;> interval_cases B <;> first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | (exfalso; norm_num at hfac)
  · have hA1 : A = 1 := by omega
    have hB1 : B = 1 := by omega
    rw [hA1, hB1] at hfac
    norm_num at hfac

/-! ## 型式钉 W（主定理） -/

/-- **D 型式钉 W**：D 族面（指标 0、1 载体，2、3 正乘积）下，
载体 `W' ∈ {2,3}`（`W' = 1` 被极大性排除），正乘积杀手被比方程
钉死 `W' = 4 ∧ e = 4`，且 `W = 12k`、`k` 整除四名速度——
一切 D' 构型都是 W=12 构型的 ×k 提升。 -/
theorem d_type_form {W v₀ v₁ v₂ v₃ : ℕ} (hW : 0 < W) (h6W : 6 ∣ W)
    (hv0 : 0 < v₀) (hv1 : 0 < v₁) (hv2 : 0 < v₂) (hv3 : 0 < v₃)
    (hmax0 : 6 ∣ v₀ → v₀ < W) (hmax1 : 6 ∣ v₁ → v₁ < W)
    (hmax2 : 6 ∣ v₂ → v₂ < W) (hmax3 : 6 ∣ v₃ → v₃ < W)
    (hp0 : (v₀.gcd W : ℤ) * e6Of W v₀ = -2 * (W : ℤ))
    (hp1 : (v₁.gcd W : ℤ) * e6Of W v₁ = -2 * (W : ℤ))
    (hp2 : 0 < (v₂.gcd W : ℤ) * e6Of W v₂)
    (hp3 : 0 < (v₃.gcd W : ℤ) * e6Of W v₃)
    (hsum : (v₀.gcd W : ℤ) * e6Of W v₀ + (v₁.gcd W : ℤ) * e6Of W v₁
      + (v₂.gcd W : ℤ) * e6Of W v₂ + (v₃.gcd W : ℤ) * e6Of W v₃
      = -2 * (W : ℤ)) :
    ∃ k : ℕ, 0 < k ∧ W = 12 * k ∧ k ∣ v₀ ∧ k ∣ v₁ ∧ k ∣ v₂ ∧ k ∣ v₃
      ∧ W / v₂.gcd W = 4 ∧ e6Of W v₂ = 4
      ∧ W / v₃.gcd W = 4 ∧ e6Of W v₃ = 4
      ∧ (W / v₀.gcd W = 2 ∨ W / v₀.gcd W = 3)
      ∧ (W / v₁.gcd W = 2 ∨ W / v₁.gcd W = 3) := by
  have hcar : ∀ {v : ℕ}, 0 < v → (6 ∣ v → v < W) →
      (v.gcd W : ℤ) * e6Of W v = -2 * (W : ℤ) →
      (W / v.gcd W = 2 ∨ W / v.gcd W = 3) := by
    intro v hv hmax hp
    rcases ge6Of_eq_neg_two_mul_cases hW hp with ⟨h1, -, -⟩ | ⟨h2, -⟩ | ⟨h3, -, -⟩
    · exfalso
      have hg : v.gcd W = W := by
        have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right v W)
        rw [h1] at h
        omega
      exact gcd_ne_W_of_maximal hW h6W hv hmax hg
    · exact Or.inl h2
    · exact Or.inr h3
  have hcar0 := hcar hv0 hmax0 hp0
  have hcar1 := hcar hv1 hmax1 hp1
  have h23 : (v₂.gcd W : ℤ) * e6Of W v₂ + (v₃.gcd W : ℤ) * e6Of W v₃
      = 2 * (W : ℤ) := by omega
  have key2 : ((v₂.gcd W : ℤ) * e6Of W v₂) * ((W / v₂.gcd W : ℕ) : ℤ)
      = e6Of W v₂ * (W : ℤ) := by
    have hgi : (W : ℤ) = (v₂.gcd W : ℤ) * ((W / v₂.gcd W : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)).symm
    calc ((v₂.gcd W : ℤ) * e6Of W v₂) * ((W / v₂.gcd W : ℕ) : ℤ)
        = e6Of W v₂ * ((v₂.gcd W : ℤ) * ((W / v₂.gcd W : ℕ) : ℤ)) := by ring
      _ = e6Of W v₂ * (W : ℤ) := by rw [← hgi]
  have key3 : ((v₃.gcd W : ℤ) * e6Of W v₃) * ((W / v₃.gcd W : ℕ) : ℤ)
      = e6Of W v₃ * (W : ℤ) := by
    have hgi : (W : ℤ) = (v₃.gcd W : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₃ W)).symm
    calc ((v₃.gcd W : ℤ) * e6Of W v₃) * ((W / v₃.gcd W : ℕ) : ℤ)
        = e6Of W v₃ * ((v₃.gcd W : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ)) := by ring
      _ = e6Of W v₃ * (W : ℤ) := by rw [← hgi]
  have hEqW : (W : ℤ) * (e6Of W v₂ * ((W / v₃.gcd W : ℕ) : ℤ)
        + e6Of W v₃ * ((W / v₂.gcd W : ℕ) : ℤ))
      = (W : ℤ) * (2 * ((W / v₂.gcd W : ℕ) : ℤ)
        * ((W / v₃.gcd W : ℕ) : ℤ)) := by
    calc (W : ℤ) * (e6Of W v₂ * ((W / v₃.gcd W : ℕ) : ℤ)
          + e6Of W v₃ * ((W / v₂.gcd W : ℕ) : ℤ))
        = (e6Of W v₂ * (W : ℤ)) * ((W / v₃.gcd W : ℕ) : ℤ)
          + (e6Of W v₃ * (W : ℤ)) * ((W / v₂.gcd W : ℕ) : ℤ) := by ring
      _ = ((v₂.gcd W : ℤ) * e6Of W v₂ * ((W / v₂.gcd W : ℕ) : ℤ))
            * ((W / v₃.gcd W : ℕ) : ℤ)
          + ((v₃.gcd W : ℤ) * e6Of W v₃ * ((W / v₃.gcd W : ℕ) : ℤ))
            * ((W / v₂.gcd W : ℕ) : ℤ) := by rw [← key2, ← key3]
      _ = ((v₂.gcd W : ℤ) * e6Of W v₂ + (v₃.gcd W : ℤ) * e6Of W v₃)
            * (((W / v₂.gcd W : ℕ) : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ)) := by ring
      _ = (2 * (W : ℤ))
            * (((W / v₂.gcd W : ℕ) : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ)) := by
          rw [h23]
      _ = (W : ℤ) * (2 * ((W / v₂.gcd W : ℕ) : ℤ)
            * ((W / v₃.gcd W : ℕ) : ℤ)) := by ring
  have hEq : e6Of W v₂ * ((W / v₃.gcd W : ℕ) : ℤ)
        + e6Of W v₃ * ((W / v₂.gcd W : ℕ) : ℤ)
      = 2 * ((W / v₂.gcd W : ℕ) : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ) :=
    mul_left_cancel₀ (show (W : ℤ) ≠ 0 by exact_mod_cast (ne_of_gt hW)) hEqW
  have hW'2pos : 0 < W / v₂.gcd W :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v₂ W))
      (Nat.gcd_pos_of_pos_right v₂ hW)
  have hW'3pos : 0 < W / v₃.gcd W :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right v₃ W))
      (Nat.gcd_pos_of_pos_right v₃ hW)
  -- 比方程四案
  have hform : W / v₂.gcd W = 4 ∧ e6Of W v₂ = 4
      ∧ W / v₃.gcd W = 4 ∧ e6Of W v₃ = 4 := by
    rcases ge6Of_pos_cases hW hp2 with ⟨he2, hmod2⟩ | ⟨he2, hmod2⟩ <;>
    rcases ge6Of_pos_cases hW hp3 with ⟨he3, hmod3⟩ | ⟨he3, hmod3⟩
    · -- (4, 4)
      rw [he2, he3] at hEq
      have hA1 : (1 : ℤ) ≤ ((W / v₂.gcd W : ℕ) : ℤ) := by exact_mod_cast hW'2pos
      have hB1 : (1 : ℤ) ≤ ((W / v₃.gcd W : ℕ) : ℤ) := by exact_mod_cast hW'3pos
      have h44 : 4 * ((W / v₂.gcd W : ℕ) : ℤ) + 4 * ((W / v₃.gcd W : ℕ) : ℤ)
          = 2 * ((W / v₂.gcd W : ℕ) : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ) := by
        linarith [hEq]
      rcases eq44_cases _ _ hA1 hB1 h44 with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exfalso
        have e2' : W / v₂.gcd W = 3 := by exact_mod_cast hA
        omega
      · have e2' : W / v₂.gcd W = 4 := by exact_mod_cast hA
        have e3' : W / v₃.gcd W = 4 := by exact_mod_cast hB
        exact ⟨e2', he2, e3', he3⟩
      · exfalso
        have e2' : W / v₂.gcd W = 6 := by exact_mod_cast hA
        omega
    · -- (4, 2)
      rw [he2, he3] at hEq
      have hA1 : (1 : ℤ) ≤ ((W / v₂.gcd W : ℕ) : ℤ) := by exact_mod_cast hW'2pos
      have hB5 : (5 : ℤ) ≤ ((W / v₃.gcd W : ℕ) : ℤ) := by
        have h5 : 5 ≤ W / v₃.gcd W := by omega
        exact_mod_cast h5
      have hm : 2 * ((W / v₂.gcd W : ℕ) : ℤ) + 4 * ((W / v₃.gcd W : ℕ) : ℤ)
          = 2 * ((W / v₂.gcd W : ℕ) : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ) := by
        linarith [hEq]
      exact False.elim (mixed24_impossible _ _ hA1 hB5 hm)
    · -- (2, 4)
      rw [he2, he3] at hEq
      have hA1 : (1 : ℤ) ≤ ((W / v₃.gcd W : ℕ) : ℤ) := by exact_mod_cast hW'3pos
      have hB5 : (5 : ℤ) ≤ ((W / v₂.gcd W : ℕ) : ℤ) := by
        have h5 : 5 ≤ W / v₂.gcd W := by omega
        exact_mod_cast h5
      have hm : 2 * ((W / v₃.gcd W : ℕ) : ℤ) + 4 * ((W / v₂.gcd W : ℕ) : ℤ)
          = 2 * ((W / v₃.gcd W : ℕ) : ℤ) * ((W / v₂.gcd W : ℕ) : ℤ) := by
        linarith [hEq]
      exact False.elim (mixed24_impossible _ _ hA1 hB5 hm)
    · -- (2, 2)
      rw [he2, he3] at hEq
      have hA1 : (1 : ℤ) ≤ ((W / v₂.gcd W : ℕ) : ℤ) := by exact_mod_cast hW'2pos
      have hB1 : (1 : ℤ) ≤ ((W / v₃.gcd W : ℕ) : ℤ) := by exact_mod_cast hW'3pos
      have h22 : ((W / v₂.gcd W : ℕ) : ℤ) + ((W / v₃.gcd W : ℕ) : ℤ)
          = ((W / v₂.gcd W : ℕ) : ℤ) * ((W / v₃.gcd W : ℕ) : ℤ) := by
        linarith [hEq]
      obtain ⟨hA, -⟩ := eq22_cases _ _ hA1 hB1 h22
      exfalso
      have e2' : W / v₂.gcd W = 2 := by exact_mod_cast hA
      omega
  obtain ⟨hW'2, he2', hW'3, he3'⟩ := hform
  -- 12 ∣ W 与 k 整除四速度
  have h4W : 4 ∣ W := by
    have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W)
    rw [hW'2] at h
    exact ⟨v₂.gcd W, by omega⟩
  obtain ⟨c, hc⟩ := h6W
  have h2c : 2 ∣ c := by
    have h46 : (4 : ℕ) ∣ 6 * c := hc ▸ h4W
    obtain ⟨d, hd⟩ := h46
    have h32 : 2 ∣ 3 * c := ⟨d, by omega⟩
    rcases (Nat.prime_two.dvd_mul).mp h32 with h | h
    · norm_num at h
    · exact h
  obtain ⟨k, hk⟩ := h2c
  have hWk : W = 12 * k := by rw [hc, hk]; ring
  have hkpos : 0 < k := by omega
  have hkdvd : ∀ {v : ℕ} {w' : ℕ}, v.gcd W * w' = W → w' = 2 ∨ w' = 3 ∨ w' = 4 →
      k ∣ v := by
    intro v w' hg hw'
    have hkg : k ∣ v.gcd W := by
      rcases hw' with rfl | rfl | rfl
      · exact ⟨6, by omega⟩
      · exact ⟨4, by omega⟩
      · exact ⟨3, by omega⟩
    exact dvd_trans hkg (Nat.gcd_dvd_left v W)
  have hkv0 : k ∣ v₀ := hkdvd (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W))
    (hcar0.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have hkv1 : k ∣ v₁ := hkdvd (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₁ W))
    (hcar1.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have hkv2 : k ∣ v₂ := hkdvd (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₂ W))
    (by rw [hW'2]; exact Or.inr (Or.inr rfl))
  have hkv3 : k ∣ v₃ := hkdvd (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₃ W))
    (by rw [hW'3]; exact Or.inr (Or.inr rfl))
  exact ⟨k, hkpos, hWk, hkv0, hkv1, hkv2, hkv3, hW'2, he2', hW'3, he3',
    hcar0, hcar1⟩

/-! ## W = 12 有限核查 -/

/-- D 核查划分谓词：四剩余类在 W=12 处 BadF6 划分 `range 12`。 -/
def dPart12 (a0 a1 a2 a3 : ℕ) : Bool :=
  decide (BadF6 12 a0 ∪ BadF6 12 a1 ∪ BadF6 12 a2 ∪ BadF6 12 a3 = Finset.range 12
    ∧ (BadF6 12 a0 ∩ BadF6 12 a1).card = 0
    ∧ (BadF6 12 a0 ∩ BadF6 12 a2).card = 0
    ∧ (BadF6 12 a0 ∩ BadF6 12 a3).card = 0
    ∧ (BadF6 12 a1 ∩ BadF6 12 a2).card = 0
    ∧ (BadF6 12 a1 ∩ BadF6 12 a3).card = 0
    ∧ (BadF6 12 a2 ∩ BadF6 12 a3).card = 0)

/-- D 核查好性：划分成立时 G6 并集基数 `< 60`。 -/
def dGood12 (a0 a1 a2 a3 : ℕ) : Bool :=
  !dPart12 a0 a1 a2 a3
    || decide ((badG6 12 a0 ∪ badG6 12 a1 ∪ badG6 12 a2 ∪ badG6 12 a3).card < 60)

/-- 载体型式剩余类（mod 72）：`W' ∈ {2,3}` 且乘积 `−24`（共 12 类）。 -/
def resCar12 : List ℕ :=
  (List.range 72).filter (fun r => decide ((r.gcd 12 : ℤ) * e6Of 12 r = -24
    ∧ (12 / r.gcd 12 = 2 ∨ 12 / r.gcd 12 = 3)))

/-- 正乘积型式剩余类（mod 72）：`W' = 4` 且乘积 `12`（共 12 类）。 -/
def resPos12 : List ℕ :=
  (List.range 72).filter (fun r => decide ((r.gcd 12 : ℤ) * e6Of 12 r = 12
    ∧ 12 / r.gcd 12 = 4))

/-- **W=12 D 型式有限核查**：型式剩余类的全部有序四元组中，
凡 BadF6 划分者 G6 并集基数 `< 60`（探针 `probe_m47` 同口径：
划分构型 10,368 例、最小裕量 6）。内核 `decide` 判定。 -/
def checkD12 : Bool :=
  resCar12.all (fun a0 => resCar12.all (fun a1 => resPos12.all (fun a2 =>
    resPos12.all (fun a3 => dGood12 a0 a1 a2 a3))))

set_option maxHeartbeats 0 in
theorem checkD12_eq : checkD12 = true := by decide

theorem mem_resCar12 {v : ℕ} (hW' : 12 / v.gcd 12 = 2 ∨ 12 / v.gcd 12 = 3)
    (hp : (v.gcd 12 : ℤ) * e6Of 12 v = -24) : v % 72 ∈ resCar12 := by
  rw [resCar12, List.mem_filter]
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
  simp only [decide_eq_true_eq]
  have hg : (v % 72).gcd 12 = v.gcd 12 := gcd_mod_of_dvd (by norm_num)
  have he : e6Of 12 (v % 72) = e6Of 12 v := e6Of_mod (by norm_num)
  rw [hg, he]
  exact ⟨hp, hW'⟩

theorem mem_resPos12 {v : ℕ} (hW' : 12 / v.gcd 12 = 4)
    (hp : (v.gcd 12 : ℤ) * e6Of 12 v = 12) : v % 72 ∈ resPos12 := by
  rw [resPos12, List.mem_filter]
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
  simp only [decide_eq_true_eq]
  have hg : (v % 72).gcd 12 = v.gcd 12 := gcd_mod_of_dvd (by norm_num)
  have he : e6Of 12 (v % 72) = e6Of 12 v := e6Of_mod (by norm_num)
  rw [hg, he]
  exact ⟨hp, hW'⟩

/-- 核查应用：型式剩余类 + 划分 ⟹ 并集界。 -/
theorem union_card_lt_of_checkD12 {a0 a1 a2 a3 : ℕ}
    (h0 : a0 ∈ resCar12) (h1 : a1 ∈ resCar12)
    (h2 : a2 ∈ resPos12) (h3 : a3 ∈ resPos12)
    (hpart : BadF6 12 a0 ∪ BadF6 12 a1 ∪ BadF6 12 a2 ∪ BadF6 12 a3
        = Finset.range 12
      ∧ (BadF6 12 a0 ∩ BadF6 12 a1).card = 0
      ∧ (BadF6 12 a0 ∩ BadF6 12 a2).card = 0
      ∧ (BadF6 12 a0 ∩ BadF6 12 a3).card = 0
      ∧ (BadF6 12 a1 ∩ BadF6 12 a2).card = 0
      ∧ (BadF6 12 a1 ∩ BadF6 12 a3).card = 0
      ∧ (BadF6 12 a2 ∩ BadF6 12 a3).card = 0) :
    (badG6 12 a0 ∪ badG6 12 a1 ∪ badG6 12 a2 ∪ badG6 12 a3).card < 60 := by
  have h : checkD12 = true := checkD12_eq
  unfold checkD12 at h
  rw [List.all_eq_true] at h
  specialize h a0 h0
  rw [List.all_eq_true] at h
  specialize h a1 h1
  rw [List.all_eq_true] at h
  specialize h a2 h2
  rw [List.all_eq_true] at h
  specialize h a3 h3
  have hp12 : dPart12 a0 a1 a2 a3 = true := by
    unfold dPart12
    rw [decide_eq_true_eq]
    exact hpart
  unfold dGood12 at h
  rw [hp12] at h
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
  exact h

/-! ## 装配：`K5RescueD'` 无条件成立 -/

/-- **D' 放电完成（无条件）**：D 型不交失败构型在装配口径
（`6 ∣ W` + 正性 + 锚极大性）下满足 G6 并集界。路线：
型式钉 W（`d_type_form`）→ 基构型 W=12（限制引理）→
型式核查（`checkD12`）→ 基数缩放（`badG6_union_card_mul`）。 -/
theorem K5RescueD'_holds : K5RescueD' := by
  intro W v₀ v₁ v₂ v₃ hW h6W hv0 hv1 hv2 hv3 hmax0 hmax1 hmax2 hmax3
    hfail h01 h02 h03 h12 h13 h23 hp0 hp1 hp2 hp3
  have hsum := sum_e6Of_eq_neg_two_mul_of_disjoint_fail hW hfail
    h01 h02 h03 h12 h13 h23
  obtain ⟨k, hkpos, hWk, hkv0, hkv1, hkv2, hkv3, hW'2, he2', hW'3, he3',
    hcar0, hcar1⟩ := d_type_form hW h6W hv0 hv1 hv2 hv3
    hmax0 hmax1 hmax2 hmax3 hp0 hp1 hp2 hp3 hsum
  -- 基构型数据（W=12，速度 vᵢ / k）
  have hbase : ∀ {v : ℕ}, k ∣ v →
      v.gcd W = k * (v / k).gcd 12
      ∧ W / v.gcd W = 12 / (v / k).gcd 12
      ∧ e6Of 12 (v / k) = e6Of W v := by
    intro v hkv
    have hgcd_eq : v.gcd W = k * (v / k).gcd 12 := by
      conv_lhs => rw [show v = k * (v / k) from (Nat.mul_div_cancel' hkv).symm,
        show W = k * 12 from by rw [hWk]; ring]
      exact Nat.gcd_mul_left k (v / k) 12
    have hW'eq : W / v.gcd W = 12 / (v / k).gcd 12 := by
      rw [hgcd_eq, show W = k * 12 from by rw [hWk]; ring]
      exact Nat.mul_div_mul_left 12 ((v / k).gcd 12) hkpos
    have hv'eq : v / v.gcd W = (v / k) / (v / k).gcd 12 := by
      rw [hgcd_eq]
      nth_rewrite 1 [show v = k * (v / k) from (Nat.mul_div_cancel' hkv).symm]
      exact Nat.mul_div_mul_left _ _ hkpos
    refine ⟨hgcd_eq, hW'eq, ?_⟩
    unfold e6Of
    rw [← hW'eq, ← hv'eq]
  -- 载体基乘积 = −24
  have pbase_car : ∀ {v : ℕ}, k ∣ v →
      (v.gcd W : ℤ) * e6Of W v = -2 * (W : ℤ) →
      ((v / k).gcd 12 : ℤ) * e6Of 12 (v / k) = -24 := by
    intro v hkv hp
    obtain ⟨hgcd_eq, -, he6⟩ := hbase hkv
    apply mul_left_cancel₀ (show (k : ℤ) ≠ 0 by exact_mod_cast (ne_of_gt hkpos))
    have e1 : (k : ℤ) * (((v / k).gcd 12 : ℤ) * e6Of 12 (v / k))
        = (v.gcd W : ℤ) * e6Of W v := by
      rw [he6]
      have hg : (v.gcd W : ℤ) = (k : ℤ) * ((v / k).gcd 12 : ℤ) := by
        exact_mod_cast hgcd_eq
      rw [hg]
      ring
    rw [e1, hp]
    have hWcast : (W : ℤ) = 12 * (k : ℤ) := by exact_mod_cast hWk
    rw [hWcast]
    ring
  -- 正乘积基乘积 = 12
  have pbase_pos : ∀ {v : ℕ}, k ∣ v → W / v.gcd W = 4 → e6Of W v = 4 →
      ((v / k).gcd 12 : ℤ) * e6Of 12 (v / k) = 12 := by
    intro v hkv hW' he
    obtain ⟨-, hW'eq, he6⟩ := hbase hkv
    have hγ : (v / k).gcd 12 = 3 := by
      have h := Nat.mul_div_cancel' (Nat.gcd_dvd_right (v / k) 12)
      rw [← hW'eq, hW'] at h
      omega
    rw [he6, he, hγ]
    norm_num
  -- 基划分（限制引理）
  have hmem : ∀ (v : ℕ), k ∣ v → ∀ m : ℕ, m < 12 →
      (m ∈ BadF6 12 (v / k) ↔ m ∈ BadF6 W v) := by
    intro v hkv m hm
    have e1 : W = k * 12 := by rw [hWk]; ring
    have e2 : v = k * (v / k) := (Nat.mul_div_cancel' hkv).symm
    conv_rhs => rw [e1, e2]
    exact (badF6_restrict_mul hkpos (by norm_num) hm).symm
  have hunion : BadF6 12 (v₀ / k) ∪ BadF6 12 (v₁ / k)
      ∪ BadF6 12 (v₂ / k) ∪ BadF6 12 (v₃ / k) = Finset.range 12 := by
    ext m
    simp only [Finset.mem_union, Finset.mem_range]
    constructor
    · rintro (((h | h) | h) | h)
      · exact (mem_badF6.mp h).1
      · exact (mem_badF6.mp h).1
      · exact (mem_badF6.mp h).1
      · exact (mem_badF6.mp h).1
    · intro hm
      have hmW : m ∈ Finset.range W := Finset.mem_range.mpr (by omega)
      rw [← hfail] at hmW
      rcases Finset.mem_union.mp hmW with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (Or.inl (Or.inl ((hmem v₀ hkv0 m hm).mpr h)))
          · exact Or.inl (Or.inl (Or.inr ((hmem v₁ hkv1 m hm).mpr h)))
        · exact Or.inl (Or.inr ((hmem v₂ hkv2 m hm).mpr h))
      · exact Or.inr ((hmem v₃ hkv3 m hm).mpr h)
  have hinter : ∀ {a b : ℕ}, k ∣ a → k ∣ b →
      (BadF6 W a ∩ BadF6 W b).card = 0 →
      (BadF6 12 (a / k) ∩ BadF6 12 (b / k)).card = 0 := by
    intro a b hka hkb hab
    have hsub : BadF6 12 (a / k) ∩ BadF6 12 (b / k)
        ⊆ BadF6 W a ∩ BadF6 W b := by
      intro m hm
      simp only [Finset.mem_inter] at hm ⊢
      have hm12 : m < 12 := (mem_badF6.mp hm.1).1
      exact ⟨(hmem a hka m hm12).mp hm.1, (hmem b hkb m hm12).mp hm.2⟩
    have hle := Finset.card_le_card hsub
    omega
  -- 剩余类成员资格
  have hcmem0 : (v₀ / k) % 72 ∈ resCar12 := by
    apply mem_resCar12 _ (pbase_car hkv0 hp0)
    rw [← (hbase hkv0).2.1]
    exact hcar0
  have hcmem1 : (v₁ / k) % 72 ∈ resCar12 := by
    apply mem_resCar12 _ (pbase_car hkv1 hp1)
    rw [← (hbase hkv1).2.1]
    exact hcar1
  have hpmem2 : (v₂ / k) % 72 ∈ resPos12 := by
    apply mem_resPos12 _ (pbase_pos hkv2 hW'2 he2')
    rw [← (hbase hkv2).2.1]
    exact hW'2
  have hpmem3 : (v₃ / k) % 72 ∈ resPos12 := by
    apply mem_resPos12 _ (pbase_pos hkv3 hW'3 he3')
    rw [← (hbase hkv3).2.1]
    exact hW'3
  -- 划分转移到剩余类
  have hBad : ∀ v : ℕ, BadF6 12 (v % 72) = BadF6 12 v := by
    intro v
    have e1 : BadF6 12 ((v % 72) % (2 * 12)) = BadF6 12 (v % 72) := badF6_mod
    have e2 : BadF6 12 (v % (2 * 12)) = BadF6 12 v := badF6_mod
    have hmod : (v % 72) % (2 * 12) = v % (2 * 12) :=
      Nat.mod_mod_of_dvd v (by norm_num)
    rw [hmod] at e1
    exact e1.symm.trans e2
  have hpart : BadF6 12 ((v₀ / k) % 72) ∪ BadF6 12 ((v₁ / k) % 72)
        ∪ BadF6 12 ((v₂ / k) % 72) ∪ BadF6 12 ((v₃ / k) % 72)
        = Finset.range 12
      ∧ (BadF6 12 ((v₀ / k) % 72) ∩ BadF6 12 ((v₁ / k) % 72)).card = 0
      ∧ (BadF6 12 ((v₀ / k) % 72) ∩ BadF6 12 ((v₂ / k) % 72)).card = 0
      ∧ (BadF6 12 ((v₀ / k) % 72) ∩ BadF6 12 ((v₃ / k) % 72)).card = 0
      ∧ (BadF6 12 ((v₁ / k) % 72) ∩ BadF6 12 ((v₂ / k) % 72)).card = 0
      ∧ (BadF6 12 ((v₁ / k) % 72) ∩ BadF6 12 ((v₃ / k) % 72)).card = 0
      ∧ (BadF6 12 ((v₂ / k) % 72) ∩ BadF6 12 ((v₃ / k) % 72)).card = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hBad, hBad, hBad, hBad]
      exact hunion
    · rw [hBad, hBad]
      exact hinter hkv0 hkv1 h01
    · rw [hBad, hBad]
      exact hinter hkv0 hkv2 h02
    · rw [hBad, hBad]
      exact hinter hkv0 hkv3 h03
    · rw [hBad, hBad]
      exact hinter hkv1 hkv2 h12
    · rw [hBad, hBad]
      exact hinter hkv1 hkv3 h13
    · rw [hBad, hBad]
      exact hinter hkv2 hkv3 h23
  have hlt := union_card_lt_of_checkD12 hcmem0 hcmem1 hpmem2 hpmem3 hpart
  -- 并集基数缩放回 W
  have hG6 : ∀ v : ℕ, badG6 12 (v % 72) = badG6 12 v := by
    intro v
    have h72 : (72 : ℕ) = 6 * 12 := rfl
    rw [h72]
    exact badG6_mod
  rw [hG6, hG6, hG6, hG6] at hlt
  have hscale : (badG6 W v₀ ∪ badG6 W v₁ ∪ badG6 W v₂ ∪ badG6 W v₃).card
      = k * (badG6 12 (v₀ / k) ∪ badG6 12 (v₁ / k)
        ∪ badG6 12 (v₂ / k) ∪ badG6 12 (v₃ / k)).card := by
    have e1 : W = k * 12 := by rw [hWk]; ring
    have e0 : v₀ = k * (v₀ / k) := (Nat.mul_div_cancel' hkv0).symm
    have e1' : v₁ = k * (v₁ / k) := (Nat.mul_div_cancel' hkv1).symm
    have e2' : v₂ = k * (v₂ / k) := (Nat.mul_div_cancel' hkv2).symm
    have e3' : v₃ = k * (v₃ / k) := (Nat.mul_div_cancel' hkv3).symm
    conv_lhs => rw [e1, e0, e1', e2', e3']
    exact badG6_union_card_mul hkpos (by norm_num)
  unfold K5UnionBound
  rw [hscale]
  have hlt' : k * (badG6 12 (v₀ / k) ∪ badG6 12 (v₁ / k)
      ∪ badG6 12 (v₂ / k) ∪ badG6 12 (v₃ / k)).card < k * 60 :=
    (Nat.mul_lt_mul_left hkpos).mpr hlt
  omega

end LonelyRunner
