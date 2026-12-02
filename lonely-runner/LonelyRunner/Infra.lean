/-
# Lonely Runner — 基础设施层（里程碑 2）

进展-01.md §2.1 中 A 层剩余项的落地，全部已证、无 sorry：

- **A2 周期性封装**：整数速度下 `t ↦ dist((t * v : UnitAddCircle), 0)` 以任意整数
  平移为周期，以及结论谓词的周期性与分数部分约化。证法：经 A1
  （`dist_zero_eq_abs_sub_round`）化为 `|x - round x|`，再用 `round_add_intCast`。
- **A3 离散化桥（对径候选族版）**：在候选时刻 `t = u / (2W)` 处，圆距离有精确的
  整数公式 `dist = min (r, 2W - r) / (2W)`，其中 `r = (u * v) % (2W)`；由此
  `dist ≥ 1/N` 等价于纯自然数不等式 `N * min (r, 2W - r) ≥ 2W`（可 `decide` 的桥）。
  锚速度在奇数 `u` 处恰在对径点（距离 1/2）也由此读出。
- **A4 gcd API 封装**：`Finset.gcd` 的整除方向在本工程记号下的薄封装，供滤过论证调用。
-/

import LonelyRunner.Statement
import Mathlib.Algebra.Order.Round

namespace LonelyRunner

/-- A4（封装）：整体 gcd 整除每个速度。`Finset.gcd_dvd` 在本工程记号下的直读形式。 -/
theorem gcd_dvd_speed (w : Fin k → ℕ) (i : Fin k) :
    Finset.univ.gcd w ∣ w i :=
  Finset.gcd_dvd (Finset.mem_univ i)

/-- A4（封装）：被每个速度整除的数整除整体 gcd。`Finset.dvd_gcd` 的直读形式。 -/
theorem dvd_gcd_of_forall_dvd (w : Fin k → ℕ) {d : ℕ} (h : ∀ i, d ∣ w i) :
    d ∣ Finset.univ.gcd w :=
  Finset.dvd_gcd (fun i _ => h i)

/-- A4（封装，滤过用法）：若 `p` 整除整体 gcd，则 `p` 整除每个速度。
与 `hgcd : Finset.univ.gcd w = 1` 合用即得「无素数同时整除全部速度」。 -/
theorem dvd_speed_of_dvd_gcd (w : Fin k → ℕ) {p : ℕ} (hp : p ∣ Finset.univ.gcd w)
    (i : Fin k) : p ∣ w i :=
  hp.trans (gcd_dvd_speed w i)

/-- A2（整数平移不变性）：整数速度 `v` 下，时刻平移任意整数 `n` 不改变圆距离。
经 A1 化为 `|x - round x|` 后由 `round_add_intCast` 读出。 -/
theorem dist_add_intCast_mul (t : ℝ) (v : ℕ) (n : ℤ) :
    dist (((t + n) * (v : ℝ) : ℝ) : UnitAddCircle) 0
      = dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  rw [dist_zero_eq_abs_sub_round, dist_zero_eq_abs_sub_round]
  have h1 : (t + (n : ℝ)) * (v : ℝ)
      = t * (v : ℝ) + ((n * (v : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [h1, round_add_intCast]
  congr 1
  push_cast
  ring

/-- A2（周期 1）：结论谓词中出现的每个圆距离都以 1 为周期。 -/
theorem dist_add_one_mul (t : ℝ) (v : ℕ) :
    dist (((t + 1) * (v : ℝ) : ℝ) : UnitAddCircle) 0
      = dist ((t * (v : ℝ) : ℝ) : UnitAddCircle) 0 := by
  have h := dist_add_intCast_mul t v 1
  simpa using h

/-- A2（谓词版周期性）：孤独谓词 `∀ i, dist ((t * w i), 0) ≥ 1/(k+1)` 以 1 为周期。
这是「只需在 `[0, 1)` 中找孤独时刻」的机器可检形式。 -/
theorem lonely_pred_add_one (w : Fin k → ℕ) (t : ℝ) :
    (∀ i : Fin k, dist (((t + 1) * (w i : ℝ) : ℝ) : UnitAddCircle) 0
        ≥ 1 / ((k + 1 : ℕ) : ℝ))
      ↔ ∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0
        ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  constructor
  · intro h i
    rw [← dist_add_one_mul]
    exact h i
  · intro h i
    rw [dist_add_one_mul]
    exact h i

/-- A2（分数部分约化）：孤独谓词在 `t` 处成立当且仅当在 `Int.fract t` 处成立。
与 `lonely_pred_add_one` 合用，把连续结论约化到 `[0, 1)`。 -/
theorem lonely_pred_fract (w : Fin k → ℕ) (t : ℝ) :
    (∀ i : Fin k, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0
        ≥ 1 / ((k + 1 : ℕ) : ℝ))
      ↔ ∀ i : Fin k, dist ((Int.fract t * (w i : ℝ) : ℝ) : UnitAddCircle) 0
        ≥ 1 / ((k + 1 : ℕ) : ℝ) := by
  have key : ∀ i : Fin k,
      dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0
        = dist ((Int.fract t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 := by
    intro i
    have h := dist_add_intCast_mul (Int.fract t) (w i) ⌊t⌋
    rwa [Int.fract_add_floor] at h
  simp only [key]

/-- A3（对径离散化桥，精确公式）：在候选时刻 `t = u / (2W)`（`W ≥ 1`）处，
速度 `v` 的圆距离等于 `min (r, 2W - r) / (2W)`，其中 `r = (u * v) % (2W)`。
证法：A1 + 整数除法 `u * v = (2W) * q + r` + `round` 在 `[0, 1)` 上由
`⌊y + 1/2⌋` 分 `r < W` / `r ≥ W` 两案读出。 -/
theorem dist_candidate_eq (u v W : ℕ) (hW : 0 < W) :
    dist ((((u : ℝ) / ((2 * W : ℕ) : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0
      = ((min ((u * v) % (2 * W)) (2 * W - (u * v) % (2 * W)) : ℕ) : ℝ)
        / ((2 * W : ℕ) : ℝ) := by
  set M : ℕ := 2 * W with hM
  have hMpos : 0 < M := by omega
  set r : ℕ := (u * v) % M with hr
  set q : ℕ := (u * v) / M with hq
  have hdiv : u * v = M * q + r := (Nat.div_add_mod (u * v) M).symm
  have hrM : r < M := Nat.mod_lt _ hMpos
  have hMr : (M : ℝ) ≠ 0 := by positivity
  -- 候选时刻处的位置 x = q + r / M（实数等式）
  have hx : ((u : ℝ) / (M : ℝ)) * (v : ℝ) = (q : ℝ) + (r : ℝ) / (M : ℝ) := by
    have hdivR : ((u * v : ℕ) : ℝ) = (M : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
    rw [div_mul_eq_mul_div, ← Nat.cast_mul, hdivR, add_div,
      mul_div_cancel_left₀ _ hMr]
  -- x - round x = r/M - round (r/M)（整数部分 q 被 round 同步吃掉）
  have hsub : (q : ℝ) + (r : ℝ) / (M : ℝ) - (round ((q : ℝ) + (r : ℝ) / (M : ℝ)) : ℝ)
      = (r : ℝ) / (M : ℝ) - (round ((r : ℝ) / (M : ℝ)) : ℝ) := by
    have h : round ((r : ℝ) / (M : ℝ) + ((q : ℤ) : ℝ))
        = round ((r : ℝ) / (M : ℝ)) + (q : ℤ) := round_add_intCast _ _
    have hqR : ((q : ℤ) : ℝ) = (q : ℝ) := by exact_mod_cast rfl
    conv_lhs => rw [add_comm ((q : ℝ)) ((r : ℝ) / (M : ℝ)), ← hqR]
    rw [h]
    push_cast
    ring
  rw [dist_zero_eq_abs_sub_round, hx, hsub]
  have hr0 : (0 : ℝ) ≤ (r : ℝ) / (M : ℝ) := by positivity
  have hr1 : (r : ℝ) / (M : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (M : ℝ))]
    exact_mod_cast hrM
  have hMW : (M : ℝ) = 2 * (W : ℝ) := by rw [hM]; push_cast; ring
  -- 分两案：r < W（round = 0，min = r）与 r ≥ W（round = 1，min = M - r）
  by_cases hcase : r < W
  · have hrd : round ((r : ℝ) / (M : ℝ)) = 0 := by
      rw [round_eq, Int.floor_eq_iff]
      constructor
      · simp only [Int.cast_zero]
        positivity
      · simp only [Int.cast_zero, zero_add]
        have hr2 : (r : ℝ) / (M : ℝ) < 1 / 2 := by
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
          have hrW : (r : ℝ) < (W : ℝ) := by exact_mod_cast hcase
          linarith
        linarith
    rw [hrd]
    have hmin : min r (M - r) = r := by
      apply Nat.min_eq_left
      omega
    rw [hmin]
    simp only [Int.cast_zero, sub_zero]
    rw [abs_of_nonneg hr0]
  · have hWle : W ≤ r := not_lt.mp hcase
    have hrd : round ((r : ℝ) / (M : ℝ)) = 1 := by
      rw [round_eq, Int.floor_eq_iff]
      constructor
      · have hr2 : (1 : ℝ) / 2 ≤ (r : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
          have hrW : (W : ℝ) ≤ (r : ℝ) := by exact_mod_cast hWle
          linarith
        simp only [Int.cast_one]
        linarith
      · simp only [Int.cast_one]
        linarith
    rw [hrd]
    have hmin : min r (M - r) = M - r := by
      apply Nat.min_eq_right
      omega
    rw [hmin]
    simp only [Int.cast_one]
    have hle : (r : ℝ) / (M : ℝ) ≤ 1 := le_of_lt hr1
    rw [abs_of_nonpos (sub_nonpos.mpr hle), Nat.cast_sub hrM.le, sub_div, div_self hMr]
    ring

/-- A3（桥的判定形式）：候选时刻 `t = u / (2W)` 处 `dist ≥ 1 / N` 当且仅当
纯自然数不等式 `N * min (r, 2W - r) ≥ 2W`（`r = (u * v) % (2W)`）。
右端无实数、无 round，是有限核查可直接 `decide` 的形式。 -/
theorem dist_candidate_ge_iff (u v W N : ℕ) (hW : 0 < W) (hN : 0 < N) :
    dist ((((u : ℝ) / ((2 * W : ℕ) : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / (N : ℝ)
      ↔ N * min ((u * v) % (2 * W)) (2 * W - (u * v) % (2 * W)) ≥ 2 * W := by
  rw [dist_candidate_eq u v W hW]
  have hM : (0 : ℝ) < ((2 * W : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * W)
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [ge_iff_le, div_le_iff₀ hN', div_mul_eq_mul_div, le_div_iff₀ hM]
  constructor
  · intro h
    have h' : ((2 * W : ℕ) : ℝ)
        ≤ ((min ((u * v) % (2 * W)) (2 * W - (u * v) % (2 * W)) : ℕ) : ℝ) * (N : ℝ) := by
      simpa using h
    have h'' : 2 * W ≤ min ((u * v) % (2 * W)) (2 * W - (u * v) % (2 * W)) * N := by
      exact_mod_cast h'
    rwa [mul_comm (min ((u * v) % (2 * W)) (2 * W - (u * v) % (2 * W))) N] at h''
  · intro h
    have h'' : 2 * W ≤ min ((u * v) % (2 * W)) (2 * W - (u * v) % (2 * W)) * N := by
      rwa [mul_comm N (min ((u * v) % (2 * W)) (2 * W - (u * v) % (2 * W)))] at h
    have h' : ((2 * W : ℕ) : ℝ)
        ≤ ((min ((u * v) % (2 * W)) (2 * W - (u * v) % (2 * W)) : ℕ) : ℝ) * (N : ℝ) := by
      exact_mod_cast h''
    simpa using h'

/-- A3（锚的对径点）：奇数 `u` 时，锚速度 `W` 自身在候选时刻 `t = u / (2W)`
恰在对径点：距离为 `1 / 2`。由桥公式读出（`r = W`，`min = W`）。 -/
theorem dist_antipode_anchor (u W : ℕ) (hW : 0 < W) (hu : Odd u) :
    dist ((((u : ℝ) / ((2 * W : ℕ) : ℝ)) * (W : ℝ) : ℝ) : UnitAddCircle) 0 = 1 / 2 := by
  rw [dist_candidate_eq u W W hW]
  obtain ⟨m, hm⟩ := hu
  have hmod : (u * W) % (2 * W) = W := by
    rw [hm]
    have hdecomp : (2 * m + 1) * W = W + (2 * W) * m := by ring
    rw [hdecomp, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hmin : min W (2 * W - W) = W := Nat.min_eq_left (by omega)
  rw [hmin]
  have h2W : ((2 * W : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * W ≠ 0)
  rw [div_eq_iff h2W]
  push_cast
  ring

end LonelyRunner
