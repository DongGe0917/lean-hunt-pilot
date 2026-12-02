/-
# Lonely Runner — k=4 的 G5 网格族救援（里程碑 8，K4-4b / K4-4c 的核查层）

对应进展-08.md：刚性构型（`W = 5` 模态类、`W = 10` 类）的孤独时刻取自
网格族 `G5 = {u/(5W) : u < 5W, 5 ∤ u}`（锚距离 `≥ 1/5` 自动成立）。
杀手在 G5 点的坏性只依赖速度的残差（`W = 5` 时 mod 50、`W = 10` 时 mod 100），
故救援化约为有限核查；核查以 Bool 函数 `g5Good` 写成、由内核 `decide`
判定（不用 `native_decide`，证据等级与全库一致）：

- `check5`：`W = 5`，残差三元组（偶杀手 × ±1 型 × ±3 型）`20 × 10 × 10 = 2000`
  个全有 G5 孤独点（探针 `notes/probe_m8.py` 同口径复核 2000/2000）；
- `check10`：`W = 10`，残差三元组（`e5Of = −5` 杀手 × 两个 0 杀手）
  `20 × 60 × 60 = 72000` 个全有 G5 孤独点（探针同口径 48000+8000 子集先行
  核对、全量由本文件内核判定承接）。

人读层旁注（探针已核、未形式化）：`W = 5` 时每个杀手恰杀 `8` 个 G5 点
（`u ↦ uv mod 25` 是置换、坏剩余类 9 个中仅 `0` 被 `5 ∤ u` 排除），
三杀手并集界 `24 > 20` 不足，起作用的是重叠结构——有限核查承接的正是这层。
-/

import LonelyRunner.K4Main

namespace LonelyRunner

open Finset

/-! ## G5 坏性判定与距离桥 -/

/-- G5 点 `u/(5W)`（以模数 `M = 5W`、阈值参数 `W` 记）对三名速度残差
`a b c` 的好性 Bool 判定：`5 ∤ u`（锚安全）且每名杀手的圆距离 `≥ 1/5`
（整数形式 `W ≤ min ((u·x) % M) (M − (u·x) % M)`）。 -/
def g5Good (M W a b c u : ℕ) : Bool :=
  decide (¬ 5 ∣ u)
    && decide (W ≤ min ((u * a) % M) (M - (u * a) % M))
    && decide (W ≤ min ((u * b) % M) (M - (u * b) % M))
    && decide (W ≤ min ((u * c) % M) (M - (u * c) % M))

theorem g5Good_iff {M W a b c u : ℕ} (h : g5Good M W a b c u = true) :
    ¬ 5 ∣ u ∧ W ≤ min ((u * a) % M) (M - (u * a) % M)
      ∧ W ≤ min ((u * b) % M) (M - (u * b) % M)
      ∧ W ≤ min ((u * c) % M) (M - (u * c) % M) := by
  simp only [g5Good, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem two_mul_mod (x W : ℕ) (hW : 0 < W) :
    (2 * x) % (10 * W) = 2 * (x % (5 * W)) := by
  have key : 2 * x = 2 * (x % (5 * W)) + (10 * W) * (x / (5 * W)) := by
    conv_lhs => rw [← Nat.div_add_mod x (5 * W)]
    ring
  rw [key, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by
    have h := Nat.mod_lt x (show 0 < 5 * W by omega)
    omega)

private theorem min_two_mul (r W : ℕ) :
    min (2 * r) (10 * W - 2 * r) = 2 * min r (5 * W - r) := by
  rcases min_choice r (5 * W - r) with h | h
  · have hle : r ≤ 5 * W - r := by
      have h2 := min_le_right r (5 * W - r)
      omega
    rw [h, min_eq_left (show 2 * r ≤ 10 * W - 2 * r by omega)]
  · have hle : 5 * W - r ≤ r := by
      have h2 := min_le_left r (5 * W - r)
      omega
    rw [h, min_eq_right (show 10 * W - 2 * r ≤ 2 * r by omega)]
    omega

/-- **G5 距离桥**：整数条件 `W ≤ min ((u·v) % 5W) (5W − …)` 给出候选时刻
`t = u/(5W)` 处速度 `v` 的圆距离 `≥ 1/5`（经 A3 桥
`dist_candidate_ge_iff` 以 `(u, W) ↦ (2u, 5W)` 代入读出）。 -/
theorem g5_kill {W v u : ℕ} (hW : 0 < W)
    (h : W ≤ min ((u * v) % (5 * W)) (5 * W - (u * v) % (5 * W))) :
    dist ((((u : ℝ) / ((5 * W : ℕ) : ℝ)) * (v : ℝ) : ℝ) : UnitAddCircle) 0
      ≥ 1 / ((5 : ℕ) : ℝ) := by
  have hcast : ((2 * u : ℕ) : ℝ) / ((2 * (5 * W) : ℕ) : ℝ)
      = (u : ℝ) / ((5 * W : ℕ) : ℝ) := by
    have h1 : ((2 * (5 * W) : ℕ) : ℝ) = 2 * ((5 * W : ℕ) : ℝ) := by push_cast; ring
    have h2 : ((2 * u : ℕ) : ℝ) = 2 * (u : ℝ) := by push_cast; ring
    have h3 : ((5 * W : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show 5 * W ≠ 0 by omega)
    rw [h1, h2, mul_div_mul_left _ _ (show (2 : ℝ) ≠ 0 by norm_num)]
  have hbridge := (dist_candidate_ge_iff (2 * u) v (5 * W) 5 (by omega)
    (by norm_num)).mpr (by
    have e1 : 2 * (5 * W) = 10 * W := by ring
    have e2 : (2 * u) * v = 2 * (u * v) := by ring
    rw [e1, e2, two_mul_mod _ _ hW, min_two_mul]
    omega)
  rwa [hcast] at hbridge

/-! ## W = 5 残差类与有限核查 -/

/-- `W = 5` 偶杀手残差（mod 50：偶且不被 5 整除），20 个。 -/
def resA5 : List ℕ := (List.range 50).filter (fun r => decide (Even r ∧ ¬ 5 ∣ r))

/-- `W = 5` 的 `±1` 型奇杀手残差（`r % 10 ∈ {1, 9}`），10 个。 -/
def resB5 : List ℕ := (List.range 50).filter (fun r => decide (r % 10 = 1 ∨ r % 10 = 9))

/-- `W = 5` 的 `±3` 型奇杀手残差（`r % 10 ∈ {3, 7}`），10 个。 -/
def resC5 : List ℕ := (List.range 50).filter (fun r => decide (r % 10 = 3 ∨ r % 10 = 7))

/-- `W = 5` 有限核查：每个刚性残差三元组都有 G5 孤独点（内核判定）。 -/
def check5 : Bool :=
  resA5.all (fun a => resB5.all (fun b => resC5.all (fun c =>
    (List.range 25).any (g5Good 25 5 a b c))))

set_option maxHeartbeats 0 in
theorem check5_eq : check5 = true := by decide

theorem g5_exists_of_check5 {a b c : ℕ} (ha : a ∈ resA5) (hb : b ∈ resB5)
    (hc : c ∈ resC5) :
    ∃ u : ℕ, u < 25 ∧ ¬ 5 ∣ u ∧ 5 ≤ min ((u * a) % 25) (25 - (u * a) % 25)
      ∧ 5 ≤ min ((u * b) % 25) (25 - (u * b) % 25)
      ∧ 5 ≤ min ((u * c) % 25) (25 - (u * c) % 25) := by
  have h : resA5.all (fun a => resB5.all (fun b => resC5.all (fun c =>
      (List.range 25).any (g5Good 25 5 a b c)))) = true := check5_eq
  rw [List.all_eq_true] at h
  specialize h a ha
  rw [List.all_eq_true] at h
  specialize h b hb
  rw [List.all_eq_true] at h
  specialize h c hc
  rw [List.any_eq_true] at h
  obtain ⟨u, hu, hu2⟩ := h
  rw [List.mem_range] at hu
  have hg := g5Good_iff hu2
  exact ⟨u, hu, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩

/-- 残差转移：`(u·v) % 25` 只依赖 `v % 50`。 -/
private theorem mul_mod25_of_mod50 (u v : ℕ) :
    (u * v) % 25 = (u * (v % 50)) % 25 := by
  have e2 : v % 25 = (v % 50) % 25 :=
    (Nat.mod_mod_of_dvd v (show 25 ∣ 50 by norm_num)).symm
  calc (u * v) % 25 = ((u % 25) * (v % 25)) % 25 := Nat.mul_mod u v 25
    _ = ((u % 25) * ((v % 50) % 25)) % 25 := by rw [e2]
    _ = (u * (v % 50)) % 25 := by rw [← Nat.mul_mod]

/-- **`W = 5` G5 救援（存在形）**：三名杀手残差分属偶 / ±1 / ±3 类时，
`G5` 中有对锚 `5` 与三名杀手同时孤独的时刻。 -/
theorem exists_g5_point5 {x y z : ℕ}
    (hx : x % 50 ∈ resA5) (hy : y % 50 ∈ resB5) (hz : z % 50 ∈ resC5) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((5 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (y : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (z : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  obtain ⟨u, -, hu5, ha, hb, hc⟩ := g5_exists_of_check5 hx hy hz
  refine ⟨(u : ℝ) / ((5 * 5 : ℕ) : ℝ), by positivity, ?_, ?_, ?_, ?_⟩
  · apply g5_kill (show 0 < 5 by norm_num) (v := 5)
    show 5 ≤ min ((u * 5) % 25) (25 - (u * 5) % 25)
    have hmod : (u * 5) % 25 = 5 * (u % 5) := by
      have key : u * 5 = 5 * (u % 5) + 25 * (u / 5) := by
        conv_lhs => rw [← Nat.div_add_mod u 5]
        ring
      rw [key, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        have h := Nat.mod_lt u (show 0 < 5 by norm_num)
        omega)
    rw [hmod]
    have hu5' : u % 5 ≠ 0 := by
      intro h0
      exact hu5 (by omega)
    have hlt : u % 5 < 5 := Nat.mod_lt _ (by norm_num)
    exact le_min (by omega) (by omega)
  · exact g5_kill (show 0 < 5 by norm_num) (by
      show 5 ≤ min ((u * x) % 25) (25 - (u * x) % 25)
      rwa [mul_mod25_of_mod50 u x])
  · exact g5_kill (show 0 < 5 by norm_num) (by
      show 5 ≤ min ((u * y) % 25) (25 - (u * y) % 25)
      rwa [mul_mod25_of_mod50 u y])
  · exact g5_kill (show 0 < 5 by norm_num) (by
      show 5 ≤ min ((u * z) % 25) (25 - (u * z) % 25)
      rwa [mul_mod25_of_mod50 u z])

/-! ## W = 10 残差类与有限核查 -/

/-- `W = 10` 的 `e5Of = −5` 杀手残差（mod 100：`gcd(r, 10) = 2` 且 `r/2` 偶，
即约化 `v'` 偶），20 个。 -/
def resNeg10 : List ℕ := (List.range 100).filter
  (fun r => decide (Nat.gcd r 10 = 2 ∧ Even (r / 2)))

/-- `W = 10` 的 0 杀手残差之一（`gcd(r, 10) = 1`，即 `g = 1`），40 个。 -/
def resA10 : List ℕ := (List.range 100).filter (fun r => decide (Nat.gcd r 10 = 1))

/-- `W = 10` 的 0 杀手残差之二（`gcd(r, 10) = 2` 且 `r/2` 奇，即 `g = 2`、`v'` 奇），
20 个。 -/
def resB10 : List ℕ := (List.range 100).filter
  (fun r => decide (Nat.gcd r 10 = 2 ∧ Odd (r / 2)))

/-- `W = 10` 的 0 杀手残差全集（60 个）。 -/
def resZero10 : List ℕ := resA10 ++ resB10

/-- `W = 10` 有限核查：每个刚性残差三元组都有 G5 孤独点（内核判定，
`20 × 60 × 60 = 72000` 个三元组；含全偶 `(2,2,2)` 型——其在 H2 语境
另被 `gcd = 1` 排除，核查通过使核心定理不必引用该排除）。 -/
def check10 : Bool :=
  resNeg10.all (fun a => resZero10.all (fun b => resZero10.all (fun c =>
    (List.range 50).any (g5Good 50 10 a b c))))

set_option maxHeartbeats 0 in
theorem check10_eq : check10 = true := by decide

theorem g5_exists_of_check10 {a b c : ℕ} (ha : a ∈ resNeg10) (hb : b ∈ resZero10)
    (hc : c ∈ resZero10) :
    ∃ u : ℕ, u < 50 ∧ ¬ 5 ∣ u ∧ 10 ≤ min ((u * a) % 50) (50 - (u * a) % 50)
      ∧ 10 ≤ min ((u * b) % 50) (50 - (u * b) % 50)
      ∧ 10 ≤ min ((u * c) % 50) (50 - (u * c) % 50) := by
  have h : resNeg10.all (fun a => resZero10.all (fun b => resZero10.all (fun c =>
      (List.range 50).any (g5Good 50 10 a b c)))) = true := check10_eq
  rw [List.all_eq_true] at h
  specialize h a ha
  rw [List.all_eq_true] at h
  specialize h b hb
  rw [List.all_eq_true] at h
  specialize h c hc
  rw [List.any_eq_true] at h
  obtain ⟨u, hu, hu2⟩ := h
  rw [List.mem_range] at hu
  have hg := g5Good_iff hu2
  exact ⟨u, hu, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩

/-- 残差转移：`(u·v) % 50` 只依赖 `v % 100`。 -/
private theorem mul_mod50_of_mod100 (u v : ℕ) :
    (u * v) % 50 = (u * (v % 100)) % 50 := by
  calc (u * v) % 50 = ((u % 50) * (v % 50)) % 50 := Nat.mul_mod u v 50
    _ = ((u % 50) * ((v % 100) % 50)) % 50 := by
        rw [Nat.mod_mod_of_dvd v (show 50 ∣ 100 by norm_num)]
    _ = (u * (v % 100)) % 50 := by rw [← Nat.mul_mod]

/-- **`W = 10` G5 救援（存在形）**：`−5` 杀手与两名 0 杀手的残差分属
`resNeg10` / `resZero10` 时，`G5` 中有对锚 `10` 与三名杀手同时孤独的时刻。 -/
theorem exists_g5_point10 {x y z : ℕ}
    (hx : x % 100 ∈ resNeg10) (hy : y % 100 ∈ resZero10) (hz : z % 100 ∈ resZero10) :
    ∃ t : ℝ, t ≥ 0 ∧
      dist ((t * ((10 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (y : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) ∧
      dist ((t * (z : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 : ℕ) : ℝ) := by
  obtain ⟨u, -, hu5, ha, hb, hc⟩ := g5_exists_of_check10 hx hy hz
  refine ⟨(u : ℝ) / ((5 * 10 : ℕ) : ℝ), by positivity, ?_, ?_, ?_, ?_⟩
  · apply g5_kill (show 0 < 10 by norm_num) (v := 10)
    show 10 ≤ min ((u * 10) % 50) (50 - (u * 10) % 50)
    have hmod : (u * 10) % 50 = 10 * (u % 5) := by
      have key : u * 10 = 10 * (u % 5) + 50 * (u / 5) := by
        conv_lhs => rw [← Nat.div_add_mod u 5]
        ring
      rw [key, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by
        have h := Nat.mod_lt u (show 0 < 5 by norm_num)
        omega)
    rw [hmod]
    have hu5' : u % 5 ≠ 0 := by
      intro h0
      exact hu5 (by omega)
    have hlt : u % 5 < 5 := Nat.mod_lt _ (by norm_num)
    exact le_min (by omega) (by omega)
  · exact g5_kill (show 0 < 10 by norm_num) (by
      show 10 ≤ min ((u * x) % 50) (50 - (u * x) % 50)
      rwa [mul_mod50_of_mod100 u x])
  · exact g5_kill (show 0 < 10 by norm_num) (by
      show 10 ≤ min ((u * y) % 50) (50 - (u * y) % 50)
      rwa [mul_mod50_of_mod100 u y])
  · exact g5_kill (show 0 < 10 by norm_num) (by
      show 10 ≤ min ((u * z) % 50) (50 - (u * z) % 50)
      rwa [mul_mod50_of_mod100 u z])

end LonelyRunner
