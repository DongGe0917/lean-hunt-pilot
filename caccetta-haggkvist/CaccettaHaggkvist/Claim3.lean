module

public import CaccettaHaggkvist.Ball
public import CaccettaHaggkvist.Girth
public import CaccettaHaggkvist.Subgraph
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

open Classical

/-!
# Shen 路线：Claim 3（球增长）

Shen 1998 博士论文 §8.1（= 期刊版 [106]）Theorem 8.5 证明中的 Claim 3：

  `1 ≤ i ≤ g−1` 时 `|Nᵢ(u)| ≥ min{1+ik, f(k)} − εᵢ(u)`，

其中 `f(k) = ⌈(n+k+1)/2⌉`，`εᵢ(u) = 1` 若亏点 `u₀ ∈ N_{i−1}(u)` 否则 0。
证明走更强的 Claim 3'（二者居一：`|Nᵢ(u)| ≥ f(k)`，或
`|Nᵢ(u)| ≥ 1+ik+max{0,|Dᵢ(u)|−k}−εᵢ(u)`，`Dᵢ(u)` 为球面）对 `i` 归纳。

本文件已证（零 sorry、公理干净）：
- `f(k)` 的定义与两处存疑的算术定论（见 `进展-01.md` “沈路线 M2”）：
  论文的中间 claim `n − f(k) ≥ k²−2k` 作为一般陈述是**错**的
  （反例 `k=4, n=19`：`f=12`，`n−f=7<8`；精确短差 `⌈(k−2)/2⌉`）；
  正确的无条件界是 `shenF_sub_ge`，`g ≥ 2k` 时原 claim 成立
  （`shenF_sub_ge_of_even_girth`）。
- Claim 3' 的基例 `i=1`（`claim3'_one`）。
- Claim 3' 归纳步的**计数部分**（`claim3'_step`）：由 `i` 层第二分支 +
  二分法 `(A)∨(B)` 推出 `i+1` 层第二分支；`|D_{i+1}| ≥ k` 的情形纯计数，
  不用二分法。
- Claim 3 由 Claim 3' 推出（`claim3_of_claim3'`，纯算术）。

联动界（`linkage_bound`，M2 第五棒，已证）：`χ(G(X)) = |X| + t(G(X),k)
≤ f(k)+k²−2k−1`，以亏估计 `t(G(X),k) ≤ |Dᵢ|·|D_{i+1}| + [u₀∈Dᵢ]` 为假设。
第二棒注记的约 `k` 缺口是假缺口：`|Nᵢ| + |D_{i+1}| = |N_{i+1}| < f(k)` 的联动
使两量不能同时取最大（见 `进展-01.md` M2 第三棒 (b)）。
未证（见 `进展-01.md` M2 第五棒）：亏估计本身（诱导子图出度分析）、二分法
`(A)∨(B)` 的极小性组装（Claim 3 主定理）、k=5 角落。故 Claim 3 主定理暂不合拢。
-/

namespace Digraph

/-- Shen 的 `f(k) = ⌈(n+k+1)/2⌉`，`n` 为顶点数。
自然数上取整写成 `(n+k+2)/2`。 -/
@[expose] public def shenF (n k : ℕ) : ℕ := (n + k + 2) / 2

/-- 归纳假设 `M(k−1)`（`n ≥ (k−1)(g−1)+1`，`g ≥ 2k−1`）实际给出的界：
`n − f(k) ≥ k²−2k−⌈(k−2)/2⌉`。论文声称的 `k²−2k` 在此得不到，
短差恰为 `⌈(k−2)/2⌉`（程序验过 `k ≤ 12`；见 `进展-01.md`）。 -/
public theorem shenF_sub_ge (k n g : ℕ) (hk : 2 ≤ k) (hg : 2 * k - 1 ≤ g)
    (hn : (k - 1) * (g - 1) + 1 ≤ n) :
    k * k - 2 * k - (k - 1) / 2 ≤ n - shenF n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : 2 + m - 1 = m + 1 := by omega
  rw [e] at hn
  have h2 : (m + 1) * (2 * m + 2) ≤ (m + 1) * (g - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : (m + 1) * (2 * m + 2) = 2 * (m * m) + 4 * m + 2 := by ring
  have hn' : 2 * (m * m) + 4 * m + 3 ≤ n := by omega
  have e1 : (2 + m) * (2 + m) = m * m + 4 * m + 4 := by ring
  unfold shenF
  rw [e1]
  omega

/-- `g ≥ 2k` 时论文的 claim 成立：`n − f(k) ≥ k²−2k`。
即原 claim 只在 `g = 2k−1` 的边界情形失效。 -/
public theorem shenF_sub_ge_of_even_girth (k n g : ℕ) (hk : 2 ≤ k)
    (hg : 2 * k ≤ g) (hn : (k - 1) * (g - 1) + 1 ≤ n) :
    k * k - 2 * k ≤ n - shenF n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have e : 2 + m - 1 = m + 1 := by omega
  rw [e] at hn
  have h2 : (m + 1) * (2 * m + 3) ≤ (m + 1) * (g - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : (m + 1) * (2 * m + 3) = 2 * (m * m) + 5 * m + 3 := by ring
  have hn' : 2 * (m * m) + 5 * m + 4 ≤ n := by omega
  have e1 : (2 + m) * (2 + m) = m * m + 4 * m + 4 := by ring
  unfold shenF
  rw [e1]
  omega

/-- 论文的中间 claim 作为一般陈述是错的：`k=4, n=19` 满足
`n ≥ 2k²−4k+3`（`M(k−1)` 给出的下界），但 `n − f(k) = 7 < 8 = k²−2k`。 -/
public theorem shenF_paper_claim_false :
    ¬ ∀ k n : ℕ, 2 ≤ k → 2 * (k * k) - 4 * k + 3 ≤ n →
      k * k - 2 * k ≤ n - shenF n k := by
  intro h
  have h419 := h 4 19 (by norm_num) (by norm_num)
  unfold shenF at h419
  norm_num at h419

variable {V : Type*} [Fintype V] {G : Digraph V}

/-- `εᵢ(u)`：亏点 `u₀` 落在 `N_{i−1}(u)` 内时为 1，否则为 0。
`i=0` 时 `N_{-1}` 按截断减法即 `N₀ = {u}`，与“`u = u₀`”一致。 -/
@[expose] public noncomputable def shenEps (G : Digraph V) (u₀ u : V) (i : ℕ) : ℕ :=
  if u₀ ∈ Ball G u (i - 1) then 1 else 0

/-- `εᵢ(u) ≤ 1`。 -/
public theorem shenEps_le_one (u₀ u : V) (i : ℕ) :
    shenEps G u₀ u i ≤ 1 := by
  unfold shenEps
  split <;> omega

/-- `εᵢ(u)` 关于 `i` 单调不减（球单调）。 -/
public theorem shenEps_mono {u u₀ : V} {i j : ℕ} (hij : i ≤ j) :
    shenEps G u₀ u i ≤ shenEps G u₀ u j := by
  unfold shenEps
  by_cases h : u₀ ∈ Ball G u (i - 1)
  · have hj : u₀ ∈ Ball G u (j - 1) := ball_mono (by omega) h
    simp [h, hj]
  · simp [h]

/-- 长 1 的游走就是一条边。 -/
public theorem walk_one_iff_adj {x y : V} : Walk G x y 1 ↔ G.Adj x y := by
  constructor
  · intro w
    cases w with
    | step h hw =>
      cases hw with
      | refl _ => exact h
  · exact Walk.of_adj

/-- 1 层球：起点自身或出邻点。 -/
public theorem mem_ball_one {x y : V} :
    y ∈ Ball G x 1 ↔ y = x ∨ G.Adj x y := by
  rw [mem_ball]
  constructor
  · rintro ⟨hreach, hdist⟩
    obtain ⟨d, hd, w⟩ := exists_walk_of_dist_le hreach hdist
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · exact Or.inl (Walk.eq_of_length_zero w).symm
    · exact Or.inr ((walk_one_iff_adj).mp w)
  · rintro (rfl | hadj)
    · exact ⟨reachable_refl _, by rw [dist_self]; exact Nat.zero_le 1⟩
    · exact ⟨reachable_of_walk (Walk.of_adj hadj),
        dist_le_of_walk (Walk.of_adj hadj)⟩

/-- 1 层球面：恰为出邻点（且异于起点）。 -/
public theorem mem_sphere_one {x y : V} :
    y ∈ Sphere G x 1 ↔ G.Adj x y ∧ y ≠ x := by
  rw [mem_sphere]
  constructor
  · rintro ⟨hreach, hdist⟩
    have w := exists_walk_dist hreach
    rw [hdist] at w
    refine ⟨(walk_one_iff_adj).mp w, ?_⟩
    intro hyx
    rw [hyx, dist_self] at hdist
    omega
  · rintro ⟨hadj, hyx⟩
    refine ⟨reachable_of_walk (Walk.of_adj hadj), ?_⟩
    have hle := dist_le_of_walk (Walk.of_adj hadj)
    have hne : dist G x y ≠ 0 := by
      intro h0
      exact hyx (eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hadj)) h0).symm
    omega

/-- 1 层球面的基数就是出度（无环时）。 -/
public theorem card_sphere_one {u : V} (hloop : ¬ G.Adj u u) :
    (Sphere G u 1).card = G.outDegree u := by
  have hset : Sphere G u 1 = Finset.univ.filter (fun w => G.Adj u w) := by
    ext y
    simp only [mem_sphere_one, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hadj, -⟩
      exact hadj
    · intro hadj
      refine ⟨hadj, ?_⟩
      intro hy
      exact hloop (hy ▸ hadj)
  rw [hset]
  unfold outDegree
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext y
  simp

/-- 1 层球的基数是 `1 + 出度`（无环时）。 -/
public theorem card_ball_one {u : V} (hloop : ¬ G.Adj u u) :
    (Ball G u 1).card = 1 + G.outDegree u := by
  have hball : Ball G u 1 = insert u (Sphere G u 1) := by
    ext y
    simp only [mem_ball_one, Finset.mem_insert, mem_sphere_one]
    constructor
    · rintro (rfl | hadj)
      · exact Or.inl rfl
      · exact Or.inr ⟨hadj, fun hy => hloop (hy ▸ hadj)⟩
    · rintro (rfl | ⟨hadj, -⟩)
      · exact Or.inl rfl
      · exact Or.inr hadj
  have hnotmem : u ∉ Sphere G u 1 := by
    rw [mem_sphere_one]
    rintro ⟨hadj, -⟩
    exact hloop hadj
  rw [hball, Finset.card_insert_of_notMem hnotmem, card_sphere_one hloop]
  omega

/-- Claim 3' 基例 `i=1`：`|N₁(u)| = 1 + deg⁺(u)`，故第二分支取等号。
约定：`u₀` 为唯一亏点（`deg⁺(u₀) = k−1`，其余点 `≥ k`）。 -/
public theorem claim3'_one {u u₀ : V} (k : ℕ)
    (hloop : ¬ G.Adj u u)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1) :
    1 + 1 * k + max 0 ((Sphere G u 1).card - k) - shenEps G u₀ u 1
      ≤ (Ball G u 1).card := by
  rw [card_ball_one hloop, card_sphere_one hloop]
  unfold shenEps
  simp only [Nat.sub_self, ball_zero, Finset.mem_singleton]
  by_cases hu : u = u₀
  · subst hu
    rw [hdeg0]
    simp only [ite_true]
    omega
  · have hge := hdeg u hu
    have hne : ¬ (u₀ = u) := fun h => hu h.symm
    simp only [hne, ite_false]
    omega

/-- Claim 3' 归纳步的计数部分：由 `i` 层第二分支与二分法
`(A) |D_{i+1}| ≥ k − max{0,|Dᵢ|−k}` 或 `(B) 某 `v ∈ Dᵢ(u)` 有
`deg⁺(v) ≤ |D_{i+1}|`，推出 `i+1` 层第二分支。
`|D_{i+1}| ≥ k` 的情形纯计数，不用二分法；`|D_{i+1}| < k` 时 `(B)` 的
`v ≠ u₀` 不可能（`deg⁺(v) ≥ k` 但 `≤ |D_{i+1}| < k`），只剩 `v = u₀`。
二分法本身（`¬(A)∧¬(B)` 时的极小性矛盾）是卡点，不在本引理内。 -/
public theorem claim3'_step {u u₀ : V} (k i : ℕ) (hi : 1 ≤ i)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hIH : 1 + i * k + max 0 ((Sphere G u i).card - k) - shenEps G u₀ u i
      ≤ (Ball G u i).card)
    (hAB : (Sphere G u (i + 1)).card ≥ k - max 0 ((Sphere G u i).card - k)
      ∨ ∃ v ∈ Sphere G u i, G.outDegree v ≤ (Sphere G u (i + 1)).card) :
    1 + (i + 1) * k + max 0 ((Sphere G u (i + 1)).card - k)
      - shenEps G u₀ u (i + 1) ≤ (Ball G u (i + 1)).card := by
  have hcard : (Ball G u (i + 1)).card
      = (Ball G u i).card + (Sphere G u (i + 1)).card :=
    card_ball_succ u i
  have heps : shenEps G u₀ u i ≤ shenEps G u₀ u (i + 1) :=
    shenEps_mono (by omega)
  have hE1 : shenEps G u₀ u i ≤ 1 := shenEps_le_one _ _ _
  have hE1' : shenEps G u₀ u (i + 1) ≤ 1 := shenEps_le_one _ _ _
  -- omega 把 `(i+1)*k` 与 `i*k` 当成两个无关原子，先化成 `i*k+k` 再喂给它。
  have e2 : (i + 1) * k = i * k + k := by ring
  by_cases hge : k ≤ (Sphere G u (i + 1)).card
  · rw [hcard, e2]
    omega
  · have hlt : (Sphere G u (i + 1)).card < k := by omega
    rcases hAB with hA | ⟨v, hvS, hvdeg⟩
    · rw [hcard, e2]
      omega
    · by_cases hv0 : v = u₀
      · subst hv0
        -- `subst` 消的是 `u₀`（换成 `v`），本分支以下全用 `v`。
        have hmem : v ∈ Ball G u i := by
          rw [mem_sphere] at hvS
          exact (mem_ball).mpr ⟨hvS.1, by omega⟩
        have heps1 : shenEps G v u (i + 1) = 1 := by
          unfold shenEps
          rw [Nat.add_sub_cancel]
          simp [hmem]
        have heps0 : shenEps G v u i = 0 := by
          have hnotmem : v ∉ Ball G u (i - 1) := by
            intro hmem'
            rw [mem_ball] at hmem'
            rw [mem_sphere] at hvS
            omega
          unfold shenEps
          simp [hnotmem]
        have hS : k - 1 ≤ (Sphere G u (i + 1)).card := by
          rw [← hdeg0]
          exact hvdeg
        rw [hcard, heps1, e2]
        omega
      · exfalso
        have hge := hdeg v hv0
        omega

/-- Claim 3 由 Claim 3' 推出（纯算术）：第一分支 `|Nᵢ| ≥ f(k)` 时
`|Nᵢ| ≥ min{1+ik,f(k)} − εᵢ`；第二分支时 `|Nᵢ| ≥ 1+ik − εᵢ ≥ min − εᵢ`。 -/
public theorem claim3_of_claim3' {u u₀ : V} (k i : ℕ)
    (h3' : (Ball G u i).card ≥ shenF (Fintype.card V) k
      ∨ (Ball G u i).card ≥
        1 + i * k + max 0 ((Sphere G u i).card - k) - shenEps G u₀ u i) :
    (Ball G u i).card ≥
      min (1 + i * k) (shenF (Fintype.card V) k) - shenEps G u₀ u i := by
  rcases h3' with h | h <;> omega

/-- 联动界的乘积核心（纯算术）：在 (A) `b ≤ k−1−max{0, a−k}` 下，
`b * (a−1) ≤ (k−1)²`。分三段：`a ≤ 1` 时左为 0；`2 ≤ a ≤ k` 时 `b ≤ k−1`；
`a > k` 时写 `a = k+m`，用平方差 `(k−1−m)*(k+m−1) = (k−1)²−m²`。 -/
public theorem linkage_prod_le {k a b : ℕ} (hk : 2 ≤ k)
    (hA : b ≤ k - 1 - max 0 (a - k)) :
    b * (a - 1) ≤ (k - 1) * (k - 1) := by
  by_cases ha : a ≤ 1
  · have h0 : a - 1 = 0 := by omega
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _
  · by_cases hak : a ≤ k
    · have hb : b ≤ k - 1 := by
        have h0 : max 0 (a - k) = 0 := by omega
        rw [h0] at hA
        omega
      calc b * (a - 1) ≤ (k - 1) * (a - 1) := Nat.mul_le_mul hb le_rfl
        _ ≤ (k - 1) * (k - 1) := Nat.mul_le_mul le_rfl (by omega)
    · obtain ⟨m, rfl, hm⟩ : ∃ m, a = k + m ∧ 1 ≤ m := ⟨a - k, by omega, by omega⟩
      have hm0 : max 0 (k + m - k) = m := by omega
      rw [hm0] at hA
      by_cases hmk : m ≤ k - 1
      · obtain ⟨p, hp⟩ : ∃ p, k - 1 = m + p := ⟨k - 1 - m, by omega⟩
        have e1 : k - 1 - m = p := by omega
        have e2 : k + m - 1 = p + 2 * m := by omega
        have e3 : (k - 1) * (k - 1) = m * m + p * (p + 2 * m) := by
          rw [hp]; ring
        calc b * (k + m - 1) ≤ (k - 1 - m) * (k + m - 1) :=
              Nat.mul_le_mul hA le_rfl
          _ = p * (p + 2 * m) := by rw [e1, e2]
          _ ≤ (k - 1) * (k - 1) := by rw [e3]; exact Nat.le_add_left _ _
      · have hb0 : b = 0 := by omega
        rw [hb0, Nat.zero_mul]
        exact Nat.zero_le _

/-- 联动界的乘积细化（纯算术）：(A) 加上 `b ≤ k−2`（`u₀ ∈ Dᵢ` 时 (B) 所迫）
时，`b * (a−1) + 1 ≤ (k−1)²`。注意 `a > k` 时乘积上界是 `(k−1)²−1` 而非
`(k−2)*(k−1)`（k=5、a=6、b=3 时 `15 > 12` 是反例）。 -/
public theorem linkage_prod_le_u0 {k a b : ℕ} (hk : 2 ≤ k)
    (hA : b ≤ k - 1 - max 0 (a - k)) (hb2 : b ≤ k - 2) :
    b * (a - 1) + 1 ≤ (k - 1) * (k - 1) := by
  have h1 : 1 ≤ (k - 1) * (k - 1) := by
    have h : 1 ≤ k - 1 := by omega
    calc 1 = 1 * 1 := by simp
      _ ≤ (k - 1) * (k - 1) := Nat.mul_le_mul h h
  by_cases ha : a ≤ 1
  · have h0 : a - 1 = 0 := by omega
    rw [h0, Nat.mul_zero]
    omega
  · by_cases hak : a ≤ k
    · have hprod : b * (a - 1) ≤ (k - 2) * (k - 1) :=
        Nat.mul_le_mul hb2 (by omega)
      have e : (k - 1) * (k - 1) = (k - 2) * (k - 1) + (k - 1) := by
        obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
        have h1' : k'' + 2 - 1 = k'' + 1 := by omega
        have h2' : k'' + 2 - 2 = k'' := by omega
        rw [h1', h2']
        ring
      omega
    · obtain ⟨m, rfl, hm⟩ : ∃ m, a = k + m ∧ 1 ≤ m := ⟨a - k, by omega, by omega⟩
      have hm0 : max 0 (k + m - k) = m := by omega
      rw [hm0] at hA
      by_cases hmk : m ≤ k - 1
      · obtain ⟨p, hp⟩ : ∃ p, k - 1 = m + p := ⟨k - 1 - m, by omega⟩
        have e1 : k - 1 - m = p := by omega
        have e2 : k + m - 1 = p + 2 * m := by omega
        have e3 : (k - 1) * (k - 1) = m * m + p * (p + 2 * m) := by
          rw [hp]; ring
        have hprod : b * (k + m - 1) ≤ p * (p + 2 * m) := by
          calc b * (k + m - 1) ≤ (k - 1 - m) * (k + m - 1) :=
                Nat.mul_le_mul hA le_rfl
            _ = p * (p + 2 * m) := by rw [e1, e2]
        have hm2 : 1 ≤ m * m := by
          calc 1 = 1 * 1 := by simp
            _ ≤ m * m := Nat.mul_le_mul hm hm
        omega
      · have hb0 : b = 0 := by omega
        rw [hb0]
        simp only [Nat.zero_mul, Nat.zero_add]
        exact h1

/-- 联动界（M2 第三棒的修补核心）：设 `X = Nᵢ(u) ∖ {u}`，`χ(G(X)) = |X| + t(G(X),k)`。
在二分法假设 (A) 与亏估计 `t(G(X),k) ≤ |Dᵢ|·|D_{i+1}| + [u₀ ∈ Dᵢ]` 下，
`χ(G(X)) ≤ f(k) + k² − 2k − 1`。联动点是 `|Nᵢ| + |D_{i+1}| = |N_{i+1}| < f(k)`：
`|D_{i+1}|` 越大则 `|Nᵢ|`（从而 `|X|`）越小；`u₀ ∈ Dᵢ` 时 (B) 迫使
`|D_{i+1}| ≤ k−2`（`hu0`），恰好省出最后的 1。亏估计本身（诱导子图出度分析）
不在本引理内，见 `进展-01.md` M2 第五棒。 -/
public theorem linkage_bound {u u₀ : V} (k i : ℕ) (hk : 2 ≤ k)
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) k)
    (hA : (Sphere G u (i + 1)).card
      ≤ k - 1 - max 0 ((Sphere G u i).card - k))
    (ht : (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ (Sphere G u i).card * (Sphere G u (i + 1)).card
        + (if u₀ ∈ Sphere G u i then 1 else 0))
    (hu0 : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ k - 2) :
    (Ball G u i \ {u}).card
      + (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ shenF (Fintype.card V) k + k * k - 2 * k - 1 := by
  have hu : u ∈ Ball G u i := by
    rw [mem_ball]
    exact ⟨reachable_refl u, by rw [dist_self]; exact Nat.zero_le i⟩
  have hX : (Ball G u i \ {u}).card = (Ball G u i).card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu]
  have hN1 : 1 ≤ (Ball G u i).card := Finset.one_le_card.mpr ⟨u, hu⟩
  set N := (Ball G u i).card with hNdef
  set a := (Sphere G u i).card with hadef
  set b := (Sphere G u (i + 1)).card with hbdef
  set f := shenF (Fintype.card V) k with hfdef
  set t := (G.inducedSubgraph (Ball G u i \ {u})).deficiency k with htdef
  rw [hX]
  have hab : a * b ≤ b + b * (a - 1) := by
    by_cases ha0 : a = 0
    · rw [ha0]
      simp
    · have ha : 0 < a := Nat.pos_of_ne_zero ha0
      obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have e : a - 1 = a' := by omega
      have e2 : a * b = b * a' + b := by
        rw [ha', Nat.add_mul, Nat.one_mul, Nat.mul_comm a' b]
      rw [e]
      omega
  have e_sq : (k - 1) * (k - 1) + 2 * k = k * k + 1 := by
    obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
    have h1 : k'' + 2 - 1 = k'' + 1 := by omega
    rw [h1]
    ring
  by_cases hu0mem : u₀ ∈ Sphere G u i
  · have hb2 : b ≤ k - 2 := hu0 hu0mem
    have hprod := linkage_prod_le_u0 hk hA hb2
    simp only [hu0mem, ite_true] at ht
    omega
  · have hprod := linkage_prod_le hk hA
    simp only [hu0mem, ite_false] at ht
    omega

/-- 联动界 ε 版（M2 第二十一棒）：亏估计换成 ε-诚实版（修正 `+[u₀∈X]`）后，
结论相应放宽 `+[u₀∈X]`。`u₀∈Dᵢ` 时同旧证明（`hu0` 省 1）；`u₀∈内球` 时
修正为 1、乘积界用不带 `u₀` 的 `linkage_prod_le`，结论多 1；其余情形修正为 0。 -/
public theorem linkage_bound_eps {u u₀ : V} (k i : ℕ) (hk : 2 ≤ k) (hi : 1 ≤ i)
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) k)
    (hA : (Sphere G u (i + 1)).card
      ≤ k - 1 - max 0 ((Sphere G u i).card - k))
    (ht : (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ (Sphere G u i).card * (Sphere G u (i + 1)).card
        + (if u₀ ∈ Ball G u i \ {u} then 1 else 0))
    (hu0 : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ k - 2) :
    (Ball G u i \ {u}).card
      + (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ shenF (Fintype.card V) k + k * k - 2 * k - 1
        + (if u₀ ∈ Ball G u i \ {u} then 1 else 0) := by
  have hu : u ∈ Ball G u i := by
    rw [mem_ball]
    exact ⟨reachable_refl u, by rw [dist_self]; exact Nat.zero_le i⟩
  have hX : (Ball G u i \ {u}).card = (Ball G u i).card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu]
  have hN1 : 1 ≤ (Ball G u i).card := Finset.one_le_card.mpr ⟨u, hu⟩
  set N := (Ball G u i).card with hNdef
  set a := (Sphere G u i).card with hadef
  set b := (Sphere G u (i + 1)).card with hbdef
  set f := shenF (Fintype.card V) k with hfdef
  set t := (G.inducedSubgraph (Ball G u i \ {u})).deficiency k with htdef
  rw [hX]
  have hab : a * b ≤ b + b * (a - 1) := by
    by_cases ha0 : a = 0
    · rw [ha0]
      simp
    · have ha : 0 < a := Nat.pos_of_ne_zero ha0
      obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have e : a - 1 = a' := by omega
      have e2 : a * b = b * a' + b := by
        rw [ha', Nat.add_mul, Nat.one_mul, Nat.mul_comm a' b]
      rw [e]
      omega
  have e_sq : (k - 1) * (k - 1) + 2 * k = k * k + 1 := by
    obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
    have h1 : k'' + 2 - 1 = k'' + 1 := by omega
    rw [h1]
    ring
  have hsub : Sphere G u i ⊆ Ball G u i \ {u} := by
    intro v hv
    rw [mem_sphere] at hv
    rw [Finset.mem_sdiff, mem_ball]
    refine ⟨⟨hv.1, by omega⟩, ?_⟩
    simp only [Finset.mem_singleton]
    intro hvu
    rw [hvu, dist_self] at hv
    omega
  by_cases hu0mem : u₀ ∈ Sphere G u i
  · have hXmem : u₀ ∈ Ball G u i \ {u} := hsub hu0mem
    have hb2 : b ≤ k - 2 := hu0 hu0mem
    have hprod := linkage_prod_le_u0 hk hA hb2
    simp only [hXmem, ite_true] at ht ⊢
    omega
  · have hprod := linkage_prod_le hk hA
    by_cases hXmem : u₀ ∈ Ball G u i \ {u}
    · simp only [hXmem, ite_true] at ht ⊢
      omega
    · simp only [hXmem, ite_false] at ht ⊢
      omega

/-- 联动界 ε 精化版（M2 第二十三棒）：修正项从 `[u₀∈X]` 收窄为
`[u₀∈内球 ∧ u₀≠u]`。`u₀∈Dᵢ` 时 `linkage_prod_le_u0` 已把 `+1` 吸掉
（乘积界 `(k−1)²−1`），故该情形结论不带修正；只剩 `u₀∈内球` 情形修正为 1。
供 χ-强归纳：`ε=0` 与 `ε=1/Dᵢ` 时 `χ(J') ≤ n_H < χ(H)` 严格，`hChi` 可用；
`ε=1/内球` 时 `χ(J') ≤ n_H+1`（k=4 时差 1，见进展-01.md 里程碑 23）。 -/
public theorem linkage_bound_eps_strict {u u₀ : V} (k i : ℕ) (hk : 2 ≤ k) (hi : 1 ≤ i)
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) k)
    (hA : (Sphere G u (i + 1)).card
      ≤ k - 1 - max 0 ((Sphere G u i).card - k))
    (ht : (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ (Sphere G u i).card * (Sphere G u (i + 1)).card
        + (if u₀ ∈ Ball G u i \ {u} then 1 else 0))
    (hu0 : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ k - 2) :
    (Ball G u i \ {u}).card
      + (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ shenF (Fintype.card V) k + k * k - 2 * k - 1
        + (if u₀ ∈ Ball G u (i - 1) ∧ u₀ ≠ u then 1 else 0) := by
  have hu : u ∈ Ball G u i := by
    rw [mem_ball]
    exact ⟨reachable_refl u, by rw [dist_self]; exact Nat.zero_le i⟩
  have hX : (Ball G u i \ {u}).card = (Ball G u i).card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu]
  have hN1 : 1 ≤ (Ball G u i).card := Finset.one_le_card.mpr ⟨u, hu⟩
  set N := (Ball G u i).card with hNdef
  set a := (Sphere G u i).card with hadef
  set b := (Sphere G u (i + 1)).card with hbdef
  set f := shenF (Fintype.card V) k with hfdef
  set t := (G.inducedSubgraph (Ball G u i \ {u})).deficiency k with htdef
  rw [hX]
  have hab : a * b ≤ b + b * (a - 1) := by
    by_cases ha0 : a = 0
    · rw [ha0]
      simp
    · have ha : 0 < a := Nat.pos_of_ne_zero ha0
      obtain ⟨a', ha'⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have e : a - 1 = a' := by omega
      have e2 : a * b = b * a' + b := by
        rw [ha', Nat.add_mul, Nat.one_mul, Nat.mul_comm a' b]
      rw [e]
      omega
  have e_sq : (k - 1) * (k - 1) + 2 * k = k * k + 1 := by
    obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
    have h1 : k'' + 2 - 1 = k'' + 1 := by omega
    rw [h1]
    ring
  have hsub : Sphere G u i ⊆ Ball G u i \ {u} := by
    intro v hv
    rw [mem_sphere] at hv
    rw [Finset.mem_sdiff, mem_ball]
    refine ⟨⟨hv.1, by omega⟩, ?_⟩
    simp only [Finset.mem_singleton]
    intro hvu
    rw [hvu, dist_self] at hv
    omega
  by_cases hu0mem : u₀ ∈ Sphere G u i
  · -- u₀ ∈ Dᵢ：dist = i，故 u₀ ∉ 内球，目标修正为 0；乘积细化吸掉 +1。
    have hXmem : u₀ ∈ Ball G u i \ {u} := hsub hu0mem
    have hb2 : b ≤ k - 2 := hu0 hu0mem
    have hprod := linkage_prod_le_u0 hk hA hb2
    have hnot : ¬ (u₀ ∈ Ball G u (i - 1) ∧ u₀ ≠ u) := by
      rintro ⟨hmem, -⟩
      rw [mem_ball] at hmem
      rw [mem_sphere] at hu0mem
      omega
    simp only [hXmem, ite_true] at ht
    simp only [hnot, ite_false]
    omega
  · have hprod := linkage_prod_le hk hA
    by_cases hXmem : u₀ ∈ Ball G u i \ {u}
    · -- u₀ ∈ 内球（dist < i）：目标修正为 1，与 ht 同款。
      have hinner : u₀ ∈ Ball G u (i - 1) ∧ u₀ ≠ u := by
        rw [Finset.mem_sdiff] at hXmem
        rw [mem_ball] at hXmem
        have hreach : Reachable G u u₀ := hXmem.1.1
        have hle : dist G u u₀ ≤ i := hXmem.1.2
        have hne : u₀ ≠ u := by
          have h2 := hXmem.2
          rwa [Finset.mem_singleton] at h2
        have hdist : dist G u u₀ ≠ i := by
          intro h
          exact hu0mem (mem_sphere.mpr ⟨hreach, h⟩)
        refine ⟨mem_ball.mpr ⟨hreach, by omega⟩, hne⟩
      simp only [hXmem, ite_true] at ht
      rw [if_pos hinner]
      omega
    · -- u₀ ∉ X：内球修正为 0。
      have hnot : ¬ (u₀ ∈ Ball G u (i - 1) ∧ u₀ ≠ u) := by
        rintro ⟨hmem, hne⟩
        have hsub' : Ball G u (i - 1) ⊆ Ball G u i :=
          ball_mono (G := G) (by omega)
        exact hXmem (Finset.mem_sdiff.mpr ⟨hsub' hmem, by
          simp only [Finset.mem_singleton]; exact hne⟩)
      simp only [hXmem, ite_false] at ht
      simp only [hnot, ite_false]
      omega

/-- 内层点无亏（filter-card 形式）：`v ∈ N_{i-1}(u) ∩ X` 时，`v` 落在 `X` 内的出邻数
仍 `≥ k`。`v` 的出邻都在 `Nᵢ` 内（`dist` 至多 +1）且不是 `u`（`hnoarc`），故全落在
`X` 内；`v ≠ u₀`（`hu0`，或 `v ≠ u = u₀` 的情形）。 -/
public theorem deficiency_induced_inner {u u₀ : V} (k i : ℕ) (hi : 1 ≤ i)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hu0 : u₀ ∉ Ball G u (i - 1) ∨ u₀ = u)
    {v : V} (hv : v ∈ Ball G u i \ {u}) (hvi : v ∈ Ball G u (i - 1)) :
    k ≤ (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card := by
  have hv0 : v ≠ u₀ := by
    rcases hu0 with h | h
    · intro hvu
      rw [hvu] at hvi
      exact h hvi
    · intro hvu
      have hne : v ∉ ({u} : Finset V) := (Finset.mem_sdiff.mp hv).2
      exact hne (Finset.mem_singleton.mpr (hvu.trans h))
  have hsub : Finset.univ.filter (fun w => G.Adj v w)
      ⊆ Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    obtain ⟨-, hAdj⟩ := hw
    refine ⟨Finset.mem_univ w, ?_, hAdj⟩
    rw [mem_ball] at hvi
    have hwreach : Reachable G u w :=
      reachable_trans hvi.1 (reachable_of_walk (Walk.of_adj hAdj))
    have hwle : dist G u w ≤ i := by
      have h := dist_le_succ_of_adj hvi.1 hAdj
      omega
    have hwu : w ≠ u := by
      rintro rfl
      exact hnoarc v hv hAdj
    exact Finset.mem_sdiff.mpr
      ⟨mem_ball.mpr ⟨hwreach, hwle⟩, by simp only [Finset.mem_singleton]; exact hwu⟩
  have hcard := Finset.card_le_card hsub
  rw [← outDegree_eq_card_filter] at hcard
  have hkv := hdeg v hv0
  omega

/-- 球面点亏的上界（filter-card 形式）：`v ∈ Sᵢ(u)` 时，`k` 减去 `v` 落在 `X` 内的出邻数
至多是其到 `D_{i+1}` 的弧数，再加 `v = u₀` 时的 1。`v` 的出邻都在 `Ball (i+1)` 内，
落在 `X` 外的只能在 `D_{i+1}`（且不是 `u`，由 `hnoarc`）。 -/
public theorem deficiency_induced_sphere {u u₀ : V} (k i : ℕ) (hi : 1 ≤ i)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    {v : V} (hv : v ∈ Ball G u i \ {u}) (hvi : v ∈ Sphere G u i) :
    k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card
      ≤ (Sphere G u (i + 1)).card + (if v = u₀ then 1 else 0) := by
  have hsplit : G.outDegree v
      = (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card
        + (Finset.univ.filter (fun w => w ∉ Ball G u i \ {u} ∧ G.Adj v w)).card := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w))
        (Finset.univ.filter (fun w => w ∉ Ball G u i \ {u} ∧ G.Adj v w)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      exact hw2.2.1 hw1.2.1
    have hunion : Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)
        ∪ Finset.univ.filter (fun w => w ∉ Ball G u i \ {u} ∧ G.Adj v w)
        = Finset.univ.filter (fun w => G.Adj v w) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hw : w ∈ Ball G u i \ {u}
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    rw [outDegree_eq_card_filter, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hle : (Finset.univ.filter (fun w => w ∉ Ball G u i \ {u} ∧ G.Adj v w)).card
      ≤ (Sphere G u (i + 1)).card := by
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨-, hwX, hAdj⟩ := hw
    rw [mem_sphere] at hvi ⊢
    refine ⟨reachable_trans hvi.1 (reachable_of_walk (Walk.of_adj hAdj)), ?_⟩
    have hle1 : dist G u w ≤ i + 1 := by
      have h := dist_le_succ_of_adj hvi.1 hAdj
      omega
    by_cases hle2 : dist G u w ≤ i
    · exfalso
      have hwu : w ≠ u := by
        rintro rfl
        exact hnoarc v hv hAdj
      exact hwX (Finset.mem_sdiff.mpr
        ⟨mem_ball.mpr ⟨reachable_trans hvi.1 (reachable_of_walk (Walk.of_adj hAdj)), hle2⟩,
          by simp only [Finset.mem_singleton]; exact hwu⟩)
    · omega
  by_cases hv0 : v = u₀
  · subst hv0
    -- `subst` 消的是 `u₀`（换成 `v`），本分支以下全用 `v`。
    have hif : (if v = v then (1 : ℕ) else 0) = 1 := if_pos rfl
    rw [hdeg0] at hsplit
    rw [hif]
    omega
  · have hkv := hdeg v hv0
    rw [if_neg hv0]
    omega

/-- 亏估计（M2 第六棒）：`X = Nᵢ(u) ∖ {u}` 时 `t(G(X),k) ≤ |Dᵢ|·|D_{i+1}| + [u₀∈Dᵢ]`。
内层点无亏（小引理 1），球面点亏至多到 `D_{i+1}` 的弧数加 `u₀` 的 1（小引理 2），
按球面求和即得。`X` 到 `u` 无弧（`hnoarc`，Claim 3 设定中由 girth 得）；
亏点 `u₀` 不在内层球内（`hu0`；否则它自己在 `G(X)` 内贡献亏 1，组装时须另行处理）。 -/
public theorem deficiency_induced_subgraph_le {u u₀ : V} (k i : ℕ) (hi : 1 ≤ i)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hu0 : u₀ ∉ Ball G u (i - 1) ∨ u₀ = u) :
    (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ (Sphere G u i).card * (Sphere G u (i + 1)).card
        + (if u₀ ∈ Sphere G u i then 1 else 0) := by
  -- 求和转换：`deficiency` 的子类型求和化为 `X` 上的 filter-card 求和。
  have hdef : (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      = ∑ v ∈ Ball G u i \ {u},
        (k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card) := by
    unfold Digraph.deficiency
    calc ∑ a : ↥(Ball G u i \ {u}),
            (k - (G.inducedSubgraph (Ball G u i \ {u})).outDegree a)
        = ∑ a : ↥(Ball G u i \ {u}),
            (k - (Finset.univ.filter
              (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj a.1 w)).card) :=
          Finset.sum_congr rfl (fun a _ =>
            congrArg (fun d => k - d)
              (outDegree_induced_eq (Ball G u i \ {u}) a.2))
      _ = ∑ v ∈ Ball G u i \ {u},
            (k - (Finset.univ.filter
              (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card) :=
          Finset.sum_coe_sort (Ball G u i \ {u})
            (fun v => k - (Finset.univ.filter
              (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card)
  -- 逐点估计。
  have hterm : ∀ v ∈ Ball G u i \ {u},
      (k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card)
        ≤ (if v ∈ Sphere G u i then (Sphere G u (i + 1)).card + (if v = u₀ then 1 else 0)
          else 0) := by
    intro v hv
    by_cases hvi : v ∈ Ball G u (i - 1)
    · have hnot : v ∉ Sphere G u i := by
        rw [mem_sphere]
        rintro ⟨-, hdist⟩
        rw [mem_ball] at hvi
        omega
      have hkF := deficiency_induced_inner k i hi hdeg hnoarc hu0 hv hvi
      simp only [hnot, ite_false]
      omega
    · have hvs : v ∈ Sphere G u i := by
        rw [Finset.mem_sdiff] at hv
        rw [mem_ball] at hv
        rw [mem_sphere]
        refine ⟨hv.1.1, ?_⟩
        by_cases hle : dist G u v ≤ i - 1
        · exfalso
          exact hvi (mem_ball.mpr ⟨hv.1.1, hle⟩)
        · omega
      have hle := deficiency_induced_sphere k i hi hdeg hdeg0 hnoarc hv hvs
      simp only [hvs, ite_true]
      exact hle
  rw [hdef]
  calc ∑ v ∈ Ball G u i \ {u},
          (k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card)
      ≤ ∑ v ∈ Ball G u i \ {u},
          (if v ∈ Sphere G u i then (Sphere G u (i + 1)).card + (if v = u₀ then 1 else 0)
            else 0) :=
        Finset.sum_le_sum hterm
    _ = ∑ v ∈ Sphere G u i,
          ((Sphere G u (i + 1)).card + (if v = u₀ then 1 else 0)) := by
        rw [← Finset.sum_filter]
        congr 1
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right]
        intro v hv
        rw [mem_sphere] at hv
        rw [Finset.mem_sdiff, mem_ball]
        refine ⟨⟨hv.1, by omega⟩, ?_⟩
        simp only [Finset.mem_singleton]
        intro hvu
        rw [hvu, dist_self] at hv
        omega
    _ = (Sphere G u i).card * (Sphere G u (i + 1)).card
          + (if u₀ ∈ Sphere G u i then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq']
        simp

/-- 内层点无亏（`deficiency_induced_inner` 的 hu0-自由版）：`hu0` 在原引理中
只用于推出 `v ≠ u₀`，此处直接取为假设。 -/
public theorem deficiency_induced_inner_ne {u u₀ : V} (k i : ℕ) (hi : 1 ≤ i)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    {v : V} (hv0 : v ≠ u₀) (hv : v ∈ Ball G u i \ {u}) (hvi : v ∈ Ball G u (i - 1)) :
    k ≤ (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card := by
  have hsub : Finset.univ.filter (fun w => G.Adj v w)
      ⊆ Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    obtain ⟨-, hAdj⟩ := hw
    refine ⟨Finset.mem_univ w, ?_, hAdj⟩
    rw [mem_ball] at hvi
    have hwreach : Reachable G u w :=
      reachable_trans hvi.1 (reachable_of_walk (Walk.of_adj hAdj))
    have hwle : dist G u w ≤ i := by
      have h := dist_le_succ_of_adj hvi.1 hAdj
      omega
    have hwu : w ≠ u := by
      rintro rfl
      exact hnoarc v hv hAdj
    exact Finset.mem_sdiff.mpr
      ⟨mem_ball.mpr ⟨hwreach, hwle⟩, by simp only [Finset.mem_singleton]; exact hwu⟩
  have hcard := Finset.card_le_card hsub
  rw [← outDegree_eq_card_filter] at hcard
  have hkv := hdeg v hv0
  omega

/-- 亏点落在内层球内时，它在 `X` 内的亏贡献至多为 1：其出邻距 `u` 至多 `i`
（同内层引理的 `hsub`）且不是 `u`（`hnoarc`），故至少 `k−1` 条出弧落在 `X` 内。 -/
public theorem deficiency_induced_u0_le {u u₀ : V} (k i : ℕ) (hi : 1 ≤ i)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    {v : V} (hv0 : v = u₀) (hv : v ∈ Ball G u i \ {u}) (hvi : v ∈ Ball G u (i - 1)) :
    k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card ≤ 1 := by
  subst hv0
  -- `subst` 消的是 `u₀`（换成 `v`），以下全用 `v`；`hdeg0` 亦已换成 `v` 的形式。
  have hsub : Finset.univ.filter (fun w => G.Adj v w)
      ⊆ Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    obtain ⟨-, hAdj⟩ := hw
    refine ⟨Finset.mem_univ w, ?_, hAdj⟩
    rw [mem_ball] at hvi
    have hwreach : Reachable G u w :=
      reachable_trans hvi.1 (reachable_of_walk (Walk.of_adj hAdj))
    have hwle : dist G u w ≤ i := by
      have h := dist_le_succ_of_adj hvi.1 hAdj
      omega
    have hwu : w ≠ u := by
      rintro rfl
      exact hnoarc v hv hAdj
    exact Finset.mem_sdiff.mpr
      ⟨mem_ball.mpr ⟨hwreach, hwle⟩, by simp only [Finset.mem_singleton]; exact hwu⟩
  have hcard := Finset.card_le_card hsub
  rw [← outDegree_eq_card_filter] at hcard
  omega

/-- ε-诚实亏估计（M2 第二十一棒，消 hu0 的核心）：`X = Nᵢ(u) ∖ {u}` 时
`t(G(X),k) ≤ |Dᵢ|·|D_{i+1}| + [u₀∈X]`，不设 `hu0`。修正项 `[u₀∈X]` 恰为
`shenEps G u₀ u (i+1)` 除去 `u=u₀` 的角落（该角落 u₀∉X，修正为 0）：
内层点 `v≠u₀` 无亏（`deficiency_induced_inner_ne`），`v=u₀` 时贡献至多 1
（`deficiency_induced_u0_le`），球面点同旧估计。 -/
public theorem deficiency_induced_subgraph_le_eps {u u₀ : V} (k i : ℕ) (hi : 1 ≤ i)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u) :
    (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ (Sphere G u i).card * (Sphere G u (i + 1)).card
        + (if u₀ ∈ Ball G u i \ {u} then 1 else 0) := by
  -- 求和转换：同旧估计。
  have hdef : (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      = ∑ v ∈ Ball G u i \ {u},
        (k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card) := by
    unfold Digraph.deficiency
    calc ∑ a : ↥(Ball G u i \ {u}),
            (k - (G.inducedSubgraph (Ball G u i \ {u})).outDegree a)
        = ∑ a : ↥(Ball G u i \ {u}),
            (k - (Finset.univ.filter
              (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj a.1 w)).card) :=
          Finset.sum_congr rfl (fun a _ =>
            congrArg (fun d => k - d)
              (outDegree_induced_eq (Ball G u i \ {u}) a.2))
      _ = ∑ v ∈ Ball G u i \ {u},
            (k - (Finset.univ.filter
              (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card) :=
          Finset.sum_coe_sort (Ball G u i \ {u})
            (fun v => k - (Finset.univ.filter
              (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card)
  -- 逐点估计：球面项与旧估计同形，亏点修正项拆到求和外。
  have hterm : ∀ v ∈ Ball G u i \ {u},
      (k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card)
        ≤ (if v ∈ Sphere G u i then (Sphere G u (i + 1)).card else 0)
          + (if v = u₀ then 1 else 0) := by
    intro v hv
    by_cases hvi : v ∈ Ball G u (i - 1)
    · have hnot : v ∉ Sphere G u i := by
        rw [mem_sphere]
        rintro ⟨-, hdist⟩
        rw [mem_ball] at hvi
        omega
      simp only [hnot, ite_false, Nat.zero_add]
      by_cases hv0 : v = u₀
      · have hle := deficiency_induced_u0_le k i hi hdeg0 hnoarc hv0 hv hvi
        rw [if_pos hv0]
        exact hle
      · have hkF := deficiency_induced_inner_ne k i hi hdeg hnoarc hv0 hv hvi
        rw [if_neg hv0]
        omega
    · have hvs : v ∈ Sphere G u i := by
        rw [Finset.mem_sdiff] at hv
        rw [mem_ball] at hv
        rw [mem_sphere]
        refine ⟨hv.1.1, ?_⟩
        by_cases hle : dist G u v ≤ i - 1
        · exfalso
          exact hvi (mem_ball.mpr ⟨hv.1.1, hle⟩)
        · omega
      have hle := deficiency_induced_sphere k i hi hdeg hdeg0 hnoarc hv hvs
      simp only [hvs, ite_true]
      exact hle
  have hsum1 : ∑ v ∈ Ball G u i \ {u},
      (if v ∈ Sphere G u i then (Sphere G u (i + 1)).card else 0)
      = (Sphere G u i).card * (Sphere G u (i + 1)).card := by
    have hsub : Sphere G u i ⊆ Ball G u i \ {u} := by
      intro v hv
      rw [mem_sphere] at hv
      rw [Finset.mem_sdiff, mem_ball]
      refine ⟨⟨hv.1, by omega⟩, ?_⟩
      simp only [Finset.mem_singleton]
      intro hvu
      rw [hvu, dist_self] at hv
      omega
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub,
      Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  rw [hdef]
  calc ∑ v ∈ Ball G u i \ {u},
          (k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card)
      ≤ ∑ v ∈ Ball G u i \ {u},
          ((if v ∈ Sphere G u i then (Sphere G u (i + 1)).card else 0)
            + (if v = u₀ then 1 else 0)) :=
        Finset.sum_le_sum hterm
    _ = ∑ v ∈ Ball G u i \ {u},
          (if v ∈ Sphere G u i then (Sphere G u (i + 1)).card else 0)
        + ∑ v ∈ Ball G u i \ {u}, (if v = u₀ then 1 else 0) :=
        Finset.sum_add_distrib
    _ = (Sphere G u i).card * (Sphere G u (i + 1)).card
          + (if u₀ ∈ Ball G u i \ {u} then 1 else 0) := by
        rw [hsum1, Finset.sum_ite_eq']

/-- 亏点在 `X` 内时 `t(G(X),k) ≥ 1`（M2 第二十一棒，二分法支 2 的关键）：
`u₀` 在 `X` 内的出邻数至多其全出度 `k−1`（filter 包含），故单项贡献
`k − card_X(u₀) ≥ 1`，其余项非负。 -/
public theorem deficiency_pos_of_mem_ball {u u₀ : V} (k i : ℕ) (hk : 1 ≤ k)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hv : u₀ ∈ Ball G u i \ {u}) :
    1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k := by
  have hdef : (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      = ∑ v ∈ Ball G u i \ {u},
        (k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card) := by
    unfold Digraph.deficiency
    calc ∑ a : ↥(Ball G u i \ {u}),
            (k - (G.inducedSubgraph (Ball G u i \ {u})).outDegree a)
        = ∑ a : ↥(Ball G u i \ {u}),
            (k - (Finset.univ.filter
              (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj a.1 w)).card) :=
          Finset.sum_congr rfl (fun a _ =>
            congrArg (fun d => k - d)
              (outDegree_induced_eq (Ball G u i \ {u}) a.2))
      _ = ∑ v ∈ Ball G u i \ {u},
            (k - (Finset.univ.filter
              (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card) :=
          Finset.sum_coe_sort (Ball G u i \ {u})
            (fun v => k - (Finset.univ.filter
              (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card)
  rw [hdef]
  have hsingle : (k - (Finset.univ.filter
        (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj u₀ w)).card)
      ≤ ∑ v ∈ Ball G u i \ {u},
        (k - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card) :=
    Finset.single_le_sum
      (f := fun v => k - (Finset.univ.filter
        (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card)
      (s := Ball G u i \ {u}) (fun v _ => Nat.zero_le _) hv
  have hle : (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj u₀ w)).card
      ≤ G.outDegree u₀ := by
    rw [outDegree_eq_card_filter]
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ w, hw.2.2⟩
  have hcard : (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj u₀ w)).card
      ≤ k - 1 := hdeg0 ▸ hle
  have hk1 : k - 1 < k := by omega
  have hlt : (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj u₀ w)).card
      < k := Nat.lt_of_le_of_lt hcard hk1
  exact le_trans (Nat.sub_pos_of_lt hlt) hsingle

/-- χ 比较（M2 第七棒步 ①）：`linkage_bound` + 第六棒亏估计 + `shenF_sub_ge`。
`k ≤ 4` 时 `shenF_sub_ge` 的残差 `(k−1)/2 ≤ 1`，故 `n − f(k) ≥ k²−2k−1`，
从而 `χ(G(X)) = |X| + t(G(X),k) ≤ n < n + 1 = χ(G)`（t=1 的情形）。
`hu0b` 是 `linkage_bound` 的 `u₀ ∈ Dᵢ → |D_{i+1}| ≤ k−2` 假设。 -/
public theorem claim3_chi_lt {u u₀ : V} (k i : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hi : 1 ≤ i)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) k)
    (hA : (Sphere G u (i + 1)).card
      ≤ k - 1 - max 0 ((Sphere G u i).card - k))
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hu0 : u₀ ∉ Ball G u (i - 1) ∨ u₀ = u)
    (hu0b : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ k - 2) :
    (Ball G u i \ {u}).card
      + (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ Fintype.card V := by
  have ht := deficiency_induced_subgraph_le k i hi hdeg hdeg0 hnoarc hu0
  have hlink := linkage_bound k i hk hN hA ht hu0b
  have hsub := shenF_sub_ge k (Fintype.card V) G.girth hk hg hn
  -- `omega` 看不见 `(k−1)/2 ≤ 1`（`k*k` 非线性被抽象后 `k ≤ 4` 丢了）
  -- 与 `shenF ≤ n`（需 `n ≥ k+1`，`(k−1)*(g−1)` 亦非线性），先显式备好。
  have hn1 : (k - 1) / 2 ≤ 1 := by omega
  have hnk : k + 1 ≤ Fintype.card V := by
    have h1 : k ≤ (k - 1) * (2 * k - 2) := by
      calc k ≤ 2 * (k - 1) := by omega
        _ = (k - 1) * 2 := by ring
        _ ≤ (k - 1) * (2 * k - 2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (k - 1) * (2 * k - 2) ≤ (k - 1) * (G.girth - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hfn : shenF (Fintype.card V) k ≤ Fintype.card V := by
    unfold shenF
    omega
  omega

/-- χ 比较 ε 版（M2 第二十一棒）：`linkage_bound_eps` + ε-诚实亏估计 +
`shenF_sub_ge`。不设 `hu0`，结论放宽 `+[u₀∈X]`：`n − f ≥ k²−2k−1`
（`shenF_sub_ge` 残差 `(k−1)/2 ≤ 1`，k≤4）恰好抵掉联动界的 `−1`，
修正项原样保留。 -/
public theorem claim3_chi_lt_eps {u u₀ : V} (k i : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hi : 1 ≤ i)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) k)
    (hA : (Sphere G u (i + 1)).card
      ≤ k - 1 - max 0 ((Sphere G u i).card - k))
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hu0b : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ k - 2) :
    (Ball G u i \ {u}).card
      + (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ Fintype.card V + (if u₀ ∈ Ball G u i \ {u} then 1 else 0) := by
  have ht := deficiency_induced_subgraph_le_eps k i hi hdeg hdeg0 hnoarc
  have hlink := linkage_bound_eps k i hk hi hN hA ht hu0b
  have hsub := shenF_sub_ge k (Fintype.card V) G.girth hk hg hn
  have hn1 : (k - 1) / 2 ≤ 1 := by omega
  have hnk : k + 1 ≤ Fintype.card V := by
    have h1 : k ≤ (k - 1) * (2 * k - 2) := by
      calc k ≤ 2 * (k - 1) := by omega
        _ = (k - 1) * 2 := by ring
        _ ≤ (k - 1) * (2 * k - 2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (k - 1) * (2 * k - 2) ≤ (k - 1) * (G.girth - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hfn : shenF (Fintype.card V) k ≤ Fintype.card V := by
    unfold shenF
    omega
  omega

/-- χ 比较 ε 精化版（M2 第二十三棒）：`linkage_bound_eps_strict` + ε-诚实亏估计 +
`shenF_sub_ge`。修正项只剩 `[u₀∈内球 ∧ u₀≠u]`：`u₀∈Dᵢ` 时精化联动界已把 `+1`
吸掉，故该情形 `χ(J') ≤ n`；`u₀∈内球` 时 `χ(J') ≤ n+1`（k=4 时差 1）。
供 χ-强归纳：`hChi` 在 `ε=0` 与 `ε=1/Dᵢ` 情形可用（`χ(J') ≤ n < n+1 = χ(H)`）。 -/
public theorem claim3_chi_lt_eps_strict {u u₀ : V} (k i : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hi : 1 ≤ i)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) k)
    (hA : (Sphere G u (i + 1)).card
      ≤ k - 1 - max 0 ((Sphere G u i).card - k))
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hu0b : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ k - 2) :
    (Ball G u i \ {u}).card
      + (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      ≤ Fintype.card V + (if u₀ ∈ Ball G u (i - 1) ∧ u₀ ≠ u then 1 else 0) := by
  have ht := deficiency_induced_subgraph_le_eps k i hi hdeg hdeg0 hnoarc
  have hlink := linkage_bound_eps_strict k i hk hi hN hA ht hu0b
  have hsub := shenF_sub_ge k (Fintype.card V) G.girth hk hg hn
  have hn1 : (k - 1) / 2 ≤ 1 := by omega
  have hnk : k + 1 ≤ Fintype.card V := by
    have h1 : k ≤ (k - 1) * (2 * k - 2) := by
      calc k ≤ 2 * (k - 1) := by omega
        _ = (k - 1) * 2 := by ring
        _ ≤ (k - 1) * (2 * k - 2) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (k - 1) * (2 * k - 2) ≤ (k - 1) * (G.girth - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hfn : shenF (Fintype.card V) k ≤ Fintype.card V := by
    unfold shenF
    omega
  omega

/-- 球面点到 `X` 外的出弧数至多 `|D_{i+1}|`（`deficiency_induced_sphere`
的未弱化形式：`deg⁺(v) − card_X(v) ≤ |D_{i+1}|`；`k − card_X` 的弱化版
对 `deg⁺(v)` 很大的点推不出 `card_X ≥ 1`，此处须用原式）。
证明复用 `deficiency_induced_sphere` 的 `hsplit`/`hle` 两段。 -/
public theorem outDegree_induced_outside_le {u : V} (i : ℕ)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    {v : V} (hv : v ∈ Ball G u i \ {u}) (hvi : v ∈ Sphere G u i) :
    G.outDegree v
      - (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card
      ≤ (Sphere G u (i + 1)).card := by
  have hsplit : G.outDegree v
      = (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)).card
        + (Finset.univ.filter (fun w => w ∉ Ball G u i \ {u} ∧ G.Adj v w)).card := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w))
        (Finset.univ.filter (fun w => w ∉ Ball G u i \ {u} ∧ G.Adj v w)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter] at hw1 hw2
      exact hw2.2.1 hw1.2.1
    have hunion : Finset.univ.filter (fun w => w ∈ Ball G u i \ {u} ∧ G.Adj v w)
        ∪ Finset.univ.filter (fun w => w ∉ Ball G u i \ {u} ∧ G.Adj v w)
        = Finset.univ.filter (fun w => G.Adj v w) := by
      ext w
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hw : w ∈ Ball G u i \ {u}
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨hw, h⟩
    rw [outDegree_eq_card_filter, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hle : (Finset.univ.filter (fun w => w ∉ Ball G u i \ {u} ∧ G.Adj v w)).card
      ≤ (Sphere G u (i + 1)).card := by
    apply Finset.card_le_card
    intro w hw
    rw [Finset.mem_filter] at hw
    obtain ⟨-, hwX, hAdj⟩ := hw
    rw [mem_sphere] at hvi ⊢
    refine ⟨reachable_trans hvi.1 (reachable_of_walk (Walk.of_adj hAdj)), ?_⟩
    have hle1 : dist G u w ≤ i + 1 := by
      have h := dist_le_succ_of_adj hvi.1 hAdj
      omega
    by_cases hle2 : dist G u w ≤ i
    · exfalso
      have hwu : w ≠ u := by
        rintro rfl
        exact hnoarc v hv hAdj
      exact hwX (Finset.mem_sdiff.mpr
        ⟨mem_ball.mpr ⟨reachable_trans hvi.1 (reachable_of_walk (Walk.of_adj hAdj)), hle2⟩,
          by simp only [Finset.mem_singleton]; exact hwu⟩)
    · omega
  omega

/-- `¬(B)` 下诱导子图 `G(X)` 的最小出度 `≥ 1`（M2 第七棒步 ②）。
内层点走 `deficiency_induced_inner_ne`（`v≠u₀` 时出邻全在 `X` 内，`≥ k ≥ 1`）、
`v=u₀` 时走 `deficiency_induced_u0_le`（`k−card ≤ 1`，`k ≥ 2` 得 `card ≥ 1`）；
球面点走 `outDegree_induced_outside_le` + `¬(B)` 的
`deg⁺(v) ≥ |D_{i+1}| + 1`（出邻至多 `|D_{i+1}|` 条落在 `X` 外，故至少 1 条在内）。
`hu0` 已由 M2 第二十三棒消去（本引理链外、无调用点，签名 `hu0` 换 `hdeg0`）。
供 χ-强归纳时消 `hmin` 用（极小性只对 `δ⁺ ≥ 1` 的图取）。 -/
public theorem claim3_induced_minOutDegree {u u₀ : V} (k i : ℕ) (hk : 2 ≤ k)
    (hi : 1 ≤ i)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hnotB : ∀ v ∈ Sphere G u i, (Sphere G u (i + 1)).card < G.outDegree v)
    (w : ↥(Ball G u i \ {u})) :
    1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).outDegree w := by
  obtain ⟨v, hv⟩ := w
  rw [outDegree_induced_eq (Ball G u i \ {u}) hv]
  by_cases hvi : v ∈ Ball G u (i - 1)
  · by_cases hvu : v = u₀
    · have hkF := deficiency_induced_u0_le k i hi hdeg0 hnoarc hvu hv hvi
      omega
    · have hkF := deficiency_induced_inner_ne k i hi hdeg hnoarc hvu hv hvi
      omega
  · have hvs : v ∈ Sphere G u i := by
      rw [Finset.mem_sdiff] at hv
      rw [mem_ball] at hv
      rw [mem_sphere]
      refine ⟨hv.1.1, ?_⟩
      by_cases hle : dist G u v ≤ i - 1
      · exfalso
        exact hvi (mem_ball.mpr ⟨hv.1.1, hle⟩)
      · omega
    have hout := outDegree_induced_outside_le i hnoarc hv hvs
    have hB := hnotB v hvs
    omega

/-- 极小性引理（M2 第七棒步 ③，k≤4）：在 `|N_{i+1}| < f(k)`（`hN`）与
`hmin`（Theorem 8.5 结论对 `G(X)` 成立的黑箱假设：`t_X=0 → |X| ≥ k(g−1)+1`、
`t_X≥1 → |X| ≥ k(g−1)+2−t_X`，其中 `g` 为 `G` 的 girth）下，二分法 `(A)∨(B)` 成立，
形式与 `claim3'_step` 的 `hAB` 逐字同形，可直接喂给归纳步。
证法：反设 `¬(A)∧¬(B)`；`¬(A)` 给 `linkage_bound_eps` 的 `hA`，
`¬(B)` 在 `u₀` 处给 `hu0b`（`deg⁺(u₀)=k−1` 故 `|D_{i+1}| ≤ k−2`）；
ε 版步 ① 得 `χ(G(X)) ≤ n + [u₀∈X]`，按修正分情况：ε=0 时旧论证
（`hnle`：`n ≤ k(g−1)`，与 `hmin` 两分支皆矛盾）；ε=1 时
`deficiency_pos_of_mem_ball` 给 `t_X ≥ 1`，走 `hmin` 支 2
（`|X|+t_X ≥ k(g−1)+2` vs `χ ≤ n+1 ≤ k(g−1)+1`）。`hu0` 已由 ε
threading 消去（M2 第二十二棒）。
`hmin` 的消去（`δ⁺(G(X)) ≥ 1` 见步 ②，girth 单调待补）留给 Theorem 8.5 组装棒。 -/
public theorem claim3_dichotomy {u u₀ : V} (k i : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hi : 1 ≤ i)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hnle : Fintype.card V ≤ k * (G.girth - 1))
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) k)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hmin : ((G.inducedSubgraph (Ball G u i \ {u})).deficiency k = 0 →
        (Ball G u i \ {u}).card ≥ k * (G.girth - 1) + 1)
      ∧ (1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k →
        (Ball G u i \ {u}).card ≥
          k * (G.girth - 1) + 2 - (G.inducedSubgraph (Ball G u i \ {u})).deficiency k)) :
    (Sphere G u (i + 1)).card ≥ k - max 0 ((Sphere G u i).card - k)
      ∨ ∃ v ∈ Sphere G u i, G.outDegree v ≤ (Sphere G u (i + 1)).card := by
  by_contra hcon
  have hnotA : ¬ ((Sphere G u (i + 1)).card
      ≥ k - max 0 ((Sphere G u i).card - k)) :=
    fun h => hcon (Or.inl h)
  have hnotB : ¬ (∃ v ∈ Sphere G u i,
      G.outDegree v ≤ (Sphere G u (i + 1)).card) :=
    fun h => hcon (Or.inr h)
  -- ¬(A) 给 hA：b < k − max{0, a−k} 即 b ≤ k−1−max{0, a−k}。
  have hA : (Sphere G u (i + 1)).card
      ≤ k - 1 - max 0 ((Sphere G u i).card - k) := by omega
  -- ¬(B) 在 u₀ 处给 hu0b。
  have hu0b : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ k - 2 := by
    intro hu0mem
    have hB : (Sphere G u (i + 1)).card < G.outDegree u₀ := by
      by_contra hlt
      exact hnotB ⟨u₀, hu0mem, Nat.le_of_not_lt hlt⟩
    rw [hdeg0] at hB
    omega
  have hchi := claim3_chi_lt_eps k i hk hk4 hi hg hn hN hA hdeg hdeg0 hnoarc hu0b
  by_cases hmem : u₀ ∈ Ball G u i \ {u}
  · -- ε = 1：t_X ≥ 1，走 hmin 支 2。
    have ht1 : 1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k :=
      deficiency_pos_of_mem_ball k i (by omega) hdeg0 hmem
    have h2 := hmin.2 ht1
    rw [if_pos hmem] at hchi
    omega
  · -- ε = 0：旧论证。
    rw [if_neg hmem] at hchi
    by_cases ht0 : (G.inducedSubgraph (Ball G u i \ {u})).deficiency k = 0
    · have h1 := hmin.1 ht0
      omega
    · have ht1 : 1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k := by omega
      have h2 := hmin.2 ht1
      omega

/-- k=4 内球角落闭合（M2 第二十五棒，M(3) 另路）：二分法语境 + χ 取等
`|X|+t_X = n+1`（`hchieq`，与 `claim3_chi_lt_eps` 的 `≤ n+1` 合起来即取等）
+ M(3) 界 `hM3`（外层 k 归纳，r=3，作用于内球 J'）⟹ False。
数值链：hN 给 `|X| ≤ f−2`（n=19 时 ≤10、n=20 时 ≤11）；χ 取等给 `t_X ≥ 10`；
计数（`deficiency_succ_eq` + `deficiency_le_mul_card_le`）给 `t_X = t(X,3)+m`、
`t_X ≤ 4m`，故 `m ≥ 3`；M(3) 给 `|X|+t(X,3) ≥ 19`（`girth(J')≥7`），于是
`|X|+t_X ≥ 22 > 21 ≥ n+1`，矛盾。`hM3` 与 `hgX` 取为假设——threading 时由顶层
`hM`（r=3）+ `hδX`/`hirrX`/`hgX` 供；本引理不在此调用 `hM`。 -/
public theorem corner_closed_of_M3 {u u₀ : V} (i : ℕ)
    (hi : 1 ≤ i)
    (hg : 2 * 4 - 1 ≤ G.girth)
    (hn : (4 - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) 4)
    (hA : (Sphere G u (i + 1)).card
      ≤ 4 - 1 - max 0 ((Sphere G u i).card - 4))
    (hdeg : ∀ v, v ≠ u₀ → 4 ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = 4 - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hu0b : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ 4 - 2)
    (hinner : u₀ ∈ Ball G u (i - 1) ∧ u₀ ≠ u)
    (hcard : Fintype.card V = 19 ∨ Fintype.card V = 20)
    (hg7 : G.girth = 7)
    (hchieq : Fintype.card V + 1 ≤ (Ball G u i \ {u}).card +
      (G.inducedSubgraph (Ball G u i \ {u})).deficiency 4)
    (hgX : G.girth ≤ (G.inducedSubgraph (Ball G u i \ {u})).girth)
    (hM3 : 3 * ((G.inducedSubgraph (Ball G u i \ {u})).girth - 1) + 1 ≤
      (Ball G u i \ {u}).card + (G.inducedSubgraph (Ball G u i \ {u})).deficiency 3) :
    False := by
  have hu0X : u₀ ∈ Ball G u i \ {u} := by
    refine Finset.mem_sdiff.mpr ⟨?_, by simp only [Finset.mem_singleton]; exact hinner.2⟩
    exact ball_mono (G := G) (by omega : i - 1 ≤ i) hinner.1
  have hchi := claim3_chi_lt_eps 4 i (by omega) (by omega) hi hg hn hN hA hdeg hdeg0
    hnoarc hu0b
  rw [if_pos hu0X] at hchi
  have hu : u ∈ Ball G u i := by
    rw [mem_ball]
    exact ⟨reachable_refl u, by rw [dist_self]; exact Nat.zero_le i⟩
  have hX : (Ball G u i \ {u}).card = (Ball G u i).card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu]
  have hf : shenF (Fintype.card V) 4 = 12 ∨ shenF (Fintype.card V) 4 = 13 := by
    rcases hcard with h | h <;> rw [h] <;> unfold shenF <;> omega
  set J := G.inducedSubgraph (Ball G u i \ {u}) with hJdef
  have hid : J.deficiency 4 = J.deficiency 3 +
      (Finset.univ.filter (fun v : ↥(Ball G u i \ {u}) => J.outDegree v ≤ 3)).card :=
    J.deficiency_succ_eq 4 (by omega)
  have hbd : J.deficiency 4 ≤ 4 *
      (Finset.univ.filter (fun v : ↥(Ball G u i \ {u}) => J.outDegree v ≤ 3)).card :=
    J.deficiency_le_mul_card_le 4 (by omega)
  omega

/-- k=3 内球角落闭合（M2 第二十六棒，M(2) 另路）：`corner_closed_of_M3` 的
k=3 镜像。二十五棒的角落分析只算了 k=4，漏了 k=3、n=9、g=5（联动界 +
χ 取等 + `hn`/`hg` 实得 `n ≤ 2k²−3k`、k∈{3,4}，见进展-01.md 里程碑 26）。
数值链：hN 给 `|X| ≤ f−2 = 5`（`f = shenF 9 3 = 7`）；χ 取等给 `t_X ≥ 5`；
计数给 `t_X = t(X,2)+m`、`t_X ≤ 3m`，故 `m ≥ 2`；M(2) 给 `|X|+t(X,2) ≥ 9`
（`girth(J')≥5`），于是 `|X|+t_X ≥ 11 > 10 = n+1`，矛盾。 -/
public theorem corner_closed_of_M2 {u u₀ : V} (i : ℕ)
    (hi : 1 ≤ i)
    (hg : 2 * 3 - 1 ≤ G.girth)
    (hn : (3 - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) 3)
    (hA : (Sphere G u (i + 1)).card
      ≤ 3 - 1 - max 0 ((Sphere G u i).card - 3))
    (hdeg : ∀ v, v ≠ u₀ → 3 ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = 3 - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hu0b : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ 3 - 2)
    (hinner : u₀ ∈ Ball G u (i - 1) ∧ u₀ ≠ u)
    (hcard : Fintype.card V = 9)
    (hg5 : G.girth = 5)
    (hchieq : Fintype.card V + 1 ≤ (Ball G u i \ {u}).card +
      (G.inducedSubgraph (Ball G u i \ {u})).deficiency 3)
    (hgX : G.girth ≤ (G.inducedSubgraph (Ball G u i \ {u})).girth)
    (hM2 : 2 * ((G.inducedSubgraph (Ball G u i \ {u})).girth - 1) + 1 ≤
      (Ball G u i \ {u}).card + (G.inducedSubgraph (Ball G u i \ {u})).deficiency 2) :
    False := by
  have hu0X : u₀ ∈ Ball G u i \ {u} := by
    refine Finset.mem_sdiff.mpr ⟨?_, by simp only [Finset.mem_singleton]; exact hinner.2⟩
    exact ball_mono (G := G) (by omega : i - 1 ≤ i) hinner.1
  have hchi := claim3_chi_lt_eps 3 i (by omega) (by omega) hi hg hn hN hA hdeg hdeg0
    hnoarc hu0b
  rw [if_pos hu0X] at hchi
  have hu : u ∈ Ball G u i := by
    rw [mem_ball]
    exact ⟨reachable_refl u, by rw [dist_self]; exact Nat.zero_le i⟩
  have hX : (Ball G u i \ {u}).card = (Ball G u i).card - 1 := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hu]
  have hf : shenF (Fintype.card V) 3 = 7 := by
    rw [hcard]; unfold shenF; omega
  set J := G.inducedSubgraph (Ball G u i \ {u}) with hJdef
  have hid : J.deficiency 3 = J.deficiency 2 +
      (Finset.univ.filter (fun v : ↥(Ball G u i \ {u}) => J.outDegree v ≤ 2)).card :=
    J.deficiency_succ_eq 3 (by omega)
  have hbd : J.deficiency 3 ≤ 3 *
      (Finset.univ.filter (fun v : ↥(Ball G u i \ {u}) => J.outDegree v ≤ 2)).card :=
    J.deficiency_le_mul_card_le 3 (by omega)
  omega

/-- 极小性引理 χ 版（M2 第二十三棒，二十六棒收尾）：`claim3_dichotomy` 的 `hmin`
黑箱由 χ-强归纳假设 `hChi` 导出——`ε=0` 与 `ε=1/Dᵢ` 情形精化比较给
`χ(J') ≤ n < n+1 ≤ χ(G)`（`t_G ≥ 1` 由 `hdeg0`），`δ⁺(G(X)) ≥ 1` 由
`claim3_induced_minOutDegree`，girth 单调由 `girth_le_girth_induced`，故 `hChi`
供 two-branch，弱化 girth 得 `hmin`。`ε=1/内球` 情形按 χ 取等与否分情况：
严格时同上走 `hChi`；取等时联动界 + `hn`/`hg` 迫使 k∈{3,4}（k=3：n=9、g=5；
k=4：n∈{19,20}、g=7），分别由 M(2)/M(3) 角落引理（`hMfin` 在 r=k−1 处供）
得 False。残余假设 `hmin_inner` 至此删尽。 -/
public theorem claim3_dichotomy_chi {u u₀ : V} (k i : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hi : 1 ≤ i)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hnle : Fintype.card V ≤ k * (G.girth - 1))
    (hN : (Ball G u i).card + (Sphere G u (i + 1)).card
      < shenF (Fintype.card V) k)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hChi : ∀ (S : Finset V) [Nonempty ↥S],
      (∀ v, 1 ≤ (G.inducedSubgraph S).outDegree v) →
      2 * k - 1 ≤ (G.inducedSubgraph S).girth →
      (∀ v, ¬ (G.inducedSubgraph S).Adj v v) →
      S.card + (G.inducedSubgraph S).deficiency k < Fintype.card V + G.deficiency k →
      ((G.inducedSubgraph S).deficiency k = 0 →
        S.card ≥ k * ((G.inducedSubgraph S).girth - 1) + 1) ∧
      (1 ≤ (G.inducedSubgraph S).deficiency k →
        S.card ≥ k * ((G.inducedSubgraph S).girth - 1) + 2 - (G.inducedSubgraph S).deficiency k))
    (hMfin : ∀ (S : Finset V) [Nonempty ↥S] (r : ℕ),
      1 ≤ r → r < k →
      (∀ a : ↥S, 1 ≤ (G.inducedSubgraph S).outDegree a) →
      2 * r - 1 ≤ (G.inducedSubgraph S).girth →
      r * ((G.inducedSubgraph S).girth - 1) + 1 ≤
        S.card + (G.inducedSubgraph S).deficiency r) :
    (Sphere G u (i + 1)).card ≥ k - max 0 ((Sphere G u i).card - k)
      ∨ ∃ v ∈ Sphere G u i, G.outDegree v ≤ (Sphere G u (i + 1)).card := by
  by_contra hcon
  have hnotA : ¬ ((Sphere G u (i + 1)).card
      ≥ k - max 0 ((Sphere G u i).card - k)) :=
    fun h => hcon (Or.inl h)
  have hnotB : ¬ (∃ v ∈ Sphere G u i,
      G.outDegree v ≤ (Sphere G u (i + 1)).card) :=
    fun h => hcon (Or.inr h)
  have hA : (Sphere G u (i + 1)).card
      ≤ k - 1 - max 0 ((Sphere G u i).card - k) := by omega
  have hu0b : u₀ ∈ Sphere G u i → (Sphere G u (i + 1)).card ≤ k - 2 := by
    intro hu0mem
    have hB : (Sphere G u (i + 1)).card < G.outDegree u₀ := by
      by_contra hlt
      exact hnotB ⟨u₀, hu0mem, Nat.le_of_not_lt hlt⟩
    rw [hdeg0] at hB
    omega
  -- ¬(B) 的逐点形式，供 δ⁺(G(X)) ≥ 1 用。
  have hnotB' : ∀ v ∈ Sphere G u i, (Sphere G u (i + 1)).card < G.outDegree v := by
    intro v hv
    exact Nat.lt_of_not_ge (fun h => hnotB ⟨v, hv, h⟩)
  -- t_G ≥ 1：u₀ 一项即为 1。
  have htG : 1 ≤ G.deficiency k := by
    have h1 : k - G.outDegree u₀ = 1 := by rw [hdeg0]; omega
    calc 1 = k - G.outDegree u₀ := h1.symm
      _ ≤ ∑ v, (k - G.outDegree v) :=
          Finset.single_le_sum (f := fun v => k - G.outDegree v) (s := Finset.univ)
            (fun v _ => Nat.zero_le _) (Finset.mem_univ u₀)
      _ = G.deficiency k := rfl
  -- δ⁺(J') ≥ 1、X 非空、girth 单调、无环：与 hinner 无关，提到 by_cases 之前共用。
  have hδX : ∀ v, 1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).outDegree v :=
    fun v => claim3_induced_minOutDegree k i hk hi hdeg hdeg0 hnoarc hnotB' v
  -- X 非空：u 有出邻 w ∈ X（dist 1 ≤ i，w ≠ u 由无环）。
  have hneX : Nonempty ↥(Ball G u i \ {u}) := by
    have hdeg_u : 1 ≤ G.outDegree u := by
      by_cases huu : u = u₀
      · rw [huu, hdeg0]; omega
      · have h := hdeg u huu; omega
    rw [outDegree_eq_card_filter] at hdeg_u
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega :
      0 < (Finset.univ.filter (fun w => G.Adj u w)).card)
    have hAdj : G.Adj u w := (Finset.mem_filter.mp hw).2
    have hwu : w ≠ u := by
      intro h
      rw [h] at hAdj
      exact hirr u hAdj
    have hwX : w ∈ Ball G u i \ {u} := by
      refine Finset.mem_sdiff.mpr ⟨?_, by simp only [Finset.mem_singleton]; exact hwu⟩
      exact ball_mono (G := G) hi (mem_ball_one.mpr (Or.inr hAdj))
    exact ⟨⟨w, hwX⟩⟩
  haveI := hneX
  have hgX : G.girth ≤ (G.inducedSubgraph (Ball G u i \ {u})).girth := by
    apply girth_le_girth_induced
    obtain ⟨ℓ, hℓ2, -, hcycle⟩ :=
      exists_hasCycleOfLength_of_forall_one_le_outDegree
        (G := G.inducedSubgraph (Ball G u i \ {u}))
        (inducedSubgraph_irrefl hirr) hδX
    exact ⟨ℓ, hℓ2, hcycle⟩
  have hirrX : ∀ v, ¬ (G.inducedSubgraph (Ball G u i \ {u})).Adj v v :=
    fun v => inducedSubgraph_irrefl hirr v
  -- hmin 的通用打法：χ 严格（`|X|+t_X < n+t_G`）时调 hChi 得 two-branch。
  have hmin_from_hChi : (Ball G u i \ {u}).card
        + (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
        < Fintype.card V + G.deficiency k →
      ((G.inducedSubgraph (Ball G u i \ {u})).deficiency k = 0 →
        (Ball G u i \ {u}).card ≥ k * (G.girth - 1) + 1)
      ∧ (1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k →
        (Ball G u i \ {u}).card ≥
          k * (G.girth - 1) + 2 - (G.inducedSubgraph (Ball G u i \ {u})).deficiency k) := by
    intro hlt
    have h2b := hChi (Ball G u i \ {u}) hδX (by omega) hirrX hlt
    constructor
    · intro ht0
      have h1 := h2b.1 ht0
      have hle : k * (G.girth - 1) + 1
          ≤ k * ((G.inducedSubgraph (Ball G u i \ {u})).girth - 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 1
      omega
    · intro ht1
      have h2 := h2b.2 ht1
      have hle : k * (G.girth - 1) + 2
          - (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
          ≤ k * ((G.inducedSubgraph (Ball G u i \ {u})).girth - 1) + 2
          - (G.inducedSubgraph (Ball G u i \ {u})).deficiency k :=
        Nat.sub_le_sub_right
          (Nat.add_le_add_right (Nat.mul_le_mul_left k (by omega)) 2) _
      omega
  -- hmin 的导出：内球时按 χ 取等与否分情况（取等走角落引理得 False），其余走 hChi。
  have hmin : ((G.inducedSubgraph (Ball G u i \ {u})).deficiency k = 0 →
      (Ball G u i \ {u}).card ≥ k * (G.girth - 1) + 1)
    ∧ (1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k →
      (Ball G u i \ {u}).card ≥
        k * (G.girth - 1) + 2 - (G.inducedSubgraph (Ball G u i \ {u})).deficiency k) := by
    by_cases hinner : u₀ ∈ Ball G u (i - 1) ∧ u₀ ≠ u
    · -- 内球：u₀ ∈ X，χ 比较给 `|X|+t_X ≤ n+1`。
      have hu0X : u₀ ∈ Ball G u i \ {u} := by
        refine Finset.mem_sdiff.mpr ⟨?_, by simp only [Finset.mem_singleton]; exact hinner.2⟩
        exact ball_mono (G := G) (by omega : i - 1 ≤ i) hinner.1
      have hchi := claim3_chi_lt_eps k i hk hk4 hi hg hn hN hA hdeg hdeg0 hnoarc hu0b
      rw [if_pos hu0X] at hchi
      by_cases hcheq : Fintype.card V + 1 ≤ (Ball G u i \ {u}).card
          + (G.inducedSubgraph (Ball G u i \ {u})).deficiency k
      · -- χ 取等：联动界 + hn/hg 迫使 k∈{3,4}，角落引理得 False。
        exfalso
        have ht := deficiency_induced_subgraph_le_eps k i hi hdeg hdeg0 hnoarc
        have hlink := linkage_bound_eps k i hk hi hN hA ht hu0b
        rw [if_pos hu0X] at hlink
        have hshen : shenF (Fintype.card V) k = (Fintype.card V + k + 2) / 2 := rfl
        rw [hshen] at hlink
        interval_cases k
        · -- k=2：`n ≤ 2` 与 `n ≥ 3` 矛盾。
          omega
        · -- k=3：n=9、g=5，走 corner_closed_of_M2。
          have hcard : Fintype.card V = 9 := by omega
          have hg5 : G.girth = 5 := by omega
          have hM2 := hMfin (Ball G u i \ {u}) 2 (by omega) (by omega) hδX (by omega)
          exact corner_closed_of_M2 i hi hg hn hN hA hdeg hdeg0 hnoarc hu0b hinner hcard hg5
            hcheq hgX hM2
        · -- k=4：n∈{19,20}、g=7，走 corner_closed_of_M3。
          have hcard : Fintype.card V = 19 ∨ Fintype.card V = 20 := by omega
          have hg7 : G.girth = 7 := by omega
          have hM3 := hMfin (Ball G u i \ {u}) 3 (by omega) (by omega) hδX (by omega)
          exact corner_closed_of_M3 i hi hg hn hN hA hdeg hdeg0 hnoarc hu0b hinner hcard hg7
            hcheq hgX hM3
      · -- χ 严格：`|X|+t_X ≤ n < n+t_G`，hChi 可用。
        apply hmin_from_hChi
        omega
    · -- 非内球：精化比较给 `χ(J') ≤ n`，hChi 可用。
      have hchi := claim3_chi_lt_eps_strict k i hk hk4 hi hg hn hN hA hdeg hdeg0 hnoarc hu0b
      rw [if_neg hinner] at hchi
      apply hmin_from_hChi
      omega
  have hchi := claim3_chi_lt_eps k i hk hk4 hi hg hn hN hA hdeg hdeg0 hnoarc hu0b
  by_cases hmem : u₀ ∈ Ball G u i \ {u}
  · -- ε = 1：t_X ≥ 1，走 hmin 支 2。
    have ht1 : 1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k :=
      deficiency_pos_of_mem_ball k i (by omega) hdeg0 hmem
    have h2 := hmin.2 ht1
    rw [if_pos hmem] at hchi
    omega
  · -- ε = 0：旧论证。
    rw [if_neg hmem] at hchi
    by_cases ht0 : (G.inducedSubgraph (Ball G u i \ {u})).deficiency k = 0
    · have h1 := hmin.1 ht0
      omega
    · have ht1 : 1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k := by omega
      have h2 := hmin.2 ht1
      omega

/-- Claim 3' 对 `i` 的归纳合拢：基例 `claim3'_one`，归纳步分两种情形——
上一层第一分支时由 `ball_mono` 保持；上一层第二分支时，若 `|N_{i+1}| ≥ f(k)`
直接得第一分支，否则 `hN`（由 `card_ball_succ` 化来）经 `hstep` 给二分法，
再调 `claim3'_step` 得 `i+1` 层第二分支。`hstep` 是逐层二分法供给假设，
主定理中由 `claim3_dichotomy` 实例化。 -/
public theorem claim3'_induction {u u₀ : V} (k : ℕ)
    (hloop : ¬ G.Adj u u)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hstep : ∀ i, 1 ≤ i → i + 1 ≤ G.girth - 1 →
      (Ball G u i).card + (Sphere G u (i + 1)).card < shenF (Fintype.card V) k →
      (Sphere G u (i + 1)).card ≥ k - max 0 ((Sphere G u i).card - k)
        ∨ ∃ v ∈ Sphere G u i, G.outDegree v ≤ (Sphere G u (i + 1)).card)
    (i : ℕ) (hi : 1 ≤ i) (hig : i ≤ G.girth - 1) :
    (Ball G u i).card ≥ shenF (Fintype.card V) k
      ∨ (Ball G u i).card ≥
        1 + i * k + max 0 ((Sphere G u i).card - k) - shenEps G u₀ u i := by
  induction i, hi using Nat.le_induction with
  | base => exact Or.inr (claim3'_one k hloop hdeg hdeg0)
  | succ n hn ih =>
    rcases ih (by omega) with hfirst | hsecond
    · left
      have hmono : (Ball G u n).card ≤ (Ball G u (n + 1)).card :=
        Finset.card_le_card (ball_mono (G := G) (by omega))
      omega
    · by_cases hbig : (Ball G u (n + 1)).card ≥ shenF (Fintype.card V) k
      · exact Or.inl hbig
      · right
        have hN : (Ball G u n).card + (Sphere G u (n + 1)).card
            < shenF (Fintype.card V) k := by
          have hcard : (Ball G u (n + 1)).card
              = (Ball G u n).card + (Sphere G u (n + 1)).card :=
            card_ball_succ u n
          omega
        exact claim3'_step k n hn hdeg hdeg0 hsecond (hstep n hn hig hN)

/-- Claim 3（k≤4）：`1 ≤ i ≤ g−1` 时
`|Nᵢ(u)| ≥ min{1+ik, f(k)} − εᵢ(u)`。由 `claim3'_induction`（`hstep` 用
第七棒 `claim3_dichotomy` 实例化）+ `claim3_of_claim3'` 组装。
`hnoarc` / `hmin` 为逐层显式假设：`hmin` 的消去留待 Theorem 8.5
组装（需 girth 单调 + “有限 `δ⁺≥1` 图必有圈” + min-χ 取法）；`hnoarc`
在 `i+1 < g` 时可由本文件末尾的 `noarc_of_girth` 导出；`hu0` 已由 ε
threading 消去（M2 第二十二棒，二分法内 ε=0/1 分情况处理）。 -/
public theorem claim3 {u u₀ : V} (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hnle : Fintype.card V ≤ k * (G.girth - 1))
    (hloop : ¬ G.Adj u u)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ i, 1 ≤ i → i + 1 ≤ G.girth - 1 →
      ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hmin : ∀ i, 1 ≤ i → i ≤ G.girth - 1 →
      (((G.inducedSubgraph (Ball G u i \ {u})).deficiency k = 0 →
        (Ball G u i \ {u}).card ≥ k * (G.girth - 1) + 1)
      ∧ (1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k →
        (Ball G u i \ {u}).card ≥
          k * (G.girth - 1) + 2 - (G.inducedSubgraph (Ball G u i \ {u})).deficiency k)))
    (i : ℕ) (hi : 1 ≤ i) (hig : i ≤ G.girth - 1) :
    (Ball G u i).card ≥
      min (1 + i * k) (shenF (Fintype.card V) k) - shenEps G u₀ u i := by
  apply claim3_of_claim3' k i
  apply claim3'_induction k hloop hdeg hdeg0 _ i hi hig
  intro j hj hjg hN
  exact claim3_dichotomy k j hk hk4 hj hg hn hnle hN hdeg hdeg0
    (hnoarc j hj hjg) (hmin j hj (by omega))

/-- Claim 3 χ 版（M2 第二十四棒，第 3 步；二十六棒：`hmin_inner` 已删，
`hMfin` 供角落分支用）：`claim3` 的 `hmin` 黑箱由 χ-强归纳
假设 `hChi` + 外层归纳 Finset 形 `hMfin` 代替。`hChi` 只在 `ε=0` 与 `ε=1/Dᵢ`
情形由二分法调用（精化比较给 `χ(J') ≤ n < χ(G)`）；`ε=1/内球` 情形二分法内
按 χ 取等分情况（严格走 `hChi`，取等走 M(k−1) 角落引理）。另需全局无环 `hirr`
（二分法 χ 版的签名要求，旧版 `claim3` 只有 `hloop`）。 -/
public theorem claim3_chi {u u₀ : V} (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hnle : Fintype.card V ≤ k * (G.girth - 1))
    (hloop : ¬ G.Adj u u)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ i, 1 ≤ i → i + 1 ≤ G.girth - 1 →
      ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hChi : ∀ (S : Finset V) [Nonempty ↥S],
      (∀ v, 1 ≤ (G.inducedSubgraph S).outDegree v) →
      2 * k - 1 ≤ (G.inducedSubgraph S).girth →
      (∀ v, ¬ (G.inducedSubgraph S).Adj v v) →
      S.card + (G.inducedSubgraph S).deficiency k < Fintype.card V + G.deficiency k →
      ((G.inducedSubgraph S).deficiency k = 0 →
        S.card ≥ k * ((G.inducedSubgraph S).girth - 1) + 1) ∧
      (1 ≤ (G.inducedSubgraph S).deficiency k →
        S.card ≥ k * ((G.inducedSubgraph S).girth - 1) + 2 - (G.inducedSubgraph S).deficiency k))
    (hMfin : ∀ (S : Finset V) [Nonempty ↥S] (r : ℕ),
      1 ≤ r → r < k →
      (∀ a : ↥S, 1 ≤ (G.inducedSubgraph S).outDegree a) →
      2 * r - 1 ≤ (G.inducedSubgraph S).girth →
      r * ((G.inducedSubgraph S).girth - 1) + 1 ≤
        S.card + (G.inducedSubgraph S).deficiency r)
    (i : ℕ) (hi : 1 ≤ i) (hig : i ≤ G.girth - 1) :
    (Ball G u i).card ≥
      min (1 + i * k) (shenF (Fintype.card V) k) - shenEps G u₀ u i := by
  apply claim3_of_claim3' k i
  apply claim3'_induction k hloop hdeg hdeg0 _ i hi hig
  intro j hj hjg hN
  exact claim3_dichotomy_chi k j hk hk4 hj hg hn hnle hN hirr hdeg hdeg0
    (hnoarc j hj hjg) hChi hMfin

/-- `hnoarc` 的 girth 导出（供 Theorem 8.5 组装时消 `claim3` 的 `hnoarc`
假设用）：`i+1 < g` 时，若 `v ∈ Nᵢ(u)`、`v ≠ u` 且有弧 `v → u`，则
`dist` 游走（长 `d ≤ i`，且 `d ≥ 1` 否则 `v = u`）与该弧拼成长 `d+1` 的
闭游走，含圈 `ℓ ≤ d+1 ≤ i+1 < g`，与 girth 定义矛盾。需全局无环 `hirr`
（CH 设定中极小反例无环，组装时另供）。注意本引理只覆盖 `i+1 < g` 的情形，
即归纳中实际用到的层（`j+1 ≤ g−1`）；`i = g−1` 层的 `hnoarc` 在 Claim 3
本身中并不出现。 -/
public theorem noarc_of_girth {u : V} (hirr : ∀ v, ¬ G.Adj v v)
    {i : ℕ} (hi1 : i + 1 < G.girth) {v : V}
    (hv : v ∈ Ball G u i) (hne : v ≠ u) : ¬ G.Adj v u := by
  intro hadj
  rw [mem_ball] at hv
  obtain ⟨hre, hle⟩ := hv
  obtain ⟨d, hdle, hw⟩ := exists_walk_of_dist_le hre hle
  have hd1 : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    exact hne (Walk.eq_of_length_zero hw).symm
  have hclosed : G.HasClosedWalk (d + 1) :=
    closedWalk_of_walk (Walk.trans hw (Walk.of_adj hadj))
  obtain ⟨ℓ, hℓ2, hℓle, hcycle⟩ :=
    closedWalk_contains_cycle hirr (by omega) hclosed
  have hgirth : G.girth ≤ ℓ := G.girth_le_of_hasCycleOfLength hℓ2 hcycle
  omega

/-- `hnoarc` 的 ∀-包装（M2 第十一棒步 2）：`i+1 ≤ g−1` 的层全由 girth 导出；
`i = g−1` 层在链条中并不出现（`claim3'_induction` 的 `hstep` 只用到
`j+1 ≤ g−1` 的层）。 -/
public theorem hnoarc_of_girth (hirr : ∀ v, ¬ G.Adj v v) :
    ∀ u, ∀ i, 1 ≤ i → i + 1 ≤ G.girth - 1 →
      ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u := by
  intro u i _ hi2 v hv
  have hv1 : v ∈ Ball G u i := (Finset.mem_sdiff.mp hv).1
  have hne : v ≠ u := fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_singleton.mpr h)
  exact noarc_of_girth hirr (by omega) hv1 hne

end Digraph
