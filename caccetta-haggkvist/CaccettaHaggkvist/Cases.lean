module

public import CaccettaHaggkvist.Claim4
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

open Classical

/-!
# Shen 路线：Cases 1/2（收尾，f(k) 大小两情形）

Shen 1998 博士论文 §8.1 L5256–L5282（= 期刊版 [106]）Theorem 8.5 证明的收尾：
`f(k) ≥ 1+⌊g/2⌋k`（Case 1）与 `⌊g/2⌋k ≥ f(k) ≥ (⌈g/2⌉−1)k+2`（Case 2，g 偶）
两情形，均得 `n ≥ 1+k(g−1)`。原文核对与论证重建见 `进展-01.md` 的
“M2 第十棒”一节。注意：Cases 1/2 是收尾的 f(k) 大小分情形，不是顶点分裂
（顶点分裂是 Claim 2 的手法，本文件不碰）。

记号：`a = ⌊g/2⌋ = g/2`，`b = ⌈g/2⌉−1 = (g+1)/2−1`，`a+b = g−1`；
`T₁ = min{1+ak, f(k)}`，`T₂ = min{1+bk, f(k)}`，`f(k) = shenF n k`。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V} [Fintype V]

/-- Cases 1/2 引理 1：交集引理。`p+q ≤ g−1` 时前向球与反向球的交集 ⊆ `{u}`
（两段 dist 游走拼闭游走 → 圈 `≤ p+q < g`，与 girth 矛盾）。 -/
public theorem cases_ball_inter {u y : V} (hirr : ∀ v, ¬ G.Adj v v)
    {p q : ℕ} (hpq : p + q ≤ G.girth - 1)
    (hy1 : y ∈ Ball G u p) (hy2 : y ∈ Ball G.reverse u q) : y = u := by
  by_contra hne
  rw [mem_ball] at hy1
  rw [mem_ball_reverse] at hy2
  obtain ⟨hre1, hle1⟩ := hy1
  obtain ⟨hre2, hle2⟩ := hy2
  obtain ⟨d₁, hd₁, hw₁⟩ := exists_walk_of_dist_le hre1 hle1
  obtain ⟨d₂, hd₂, hw₂⟩ := exists_walk_of_dist_le hre2 hle2
  have hd₁pos : 1 ≤ d₁ := by
    rcases Nat.eq_zero_or_pos d₁ with h | h
    · subst h
      exact absurd (Walk.eq_of_length_zero hw₁).symm hne
    · exact h
  have hclosed : G.HasClosedWalk (d₁ + d₂) :=
    closedWalk_of_walk (Walk.trans hw₁ hw₂)
  obtain ⟨ℓ, hℓ2, hℓle, hcycle⟩ :=
    closedWalk_contains_cycle hirr (by omega) hclosed
  have hgirth : G.girth ≤ ℓ := G.girth_le_of_hasCycleOfLength hℓ2 hcycle
  omega

/-- Cases 1/2 引理 2：计数引理。同条件下两球基数和 `≤ n+1`
（并集 `≤ n`、交集 `= {u}`）。 -/
public theorem cases_count {u : V} (hirr : ∀ v, ¬ G.Adj v v)
    {p q : ℕ} (hpq : p + q ≤ G.girth - 1) :
    (Ball G u p).card + (Ball G.reverse u q).card ≤ Fintype.card V + 1 := by
  have hmem_u1 : u ∈ Ball G u p := by
    rw [mem_ball]
    exact ⟨reachable_refl u, by simp [dist_self]⟩
  have hmem_u2 : u ∈ Ball G.reverse u q := by
    rw [mem_ball (G := G.reverse)]
    exact ⟨reachable_refl u, by simp [dist_self]⟩
  have hset : Ball G u p ∩ Ball G.reverse u q = {u} := by
    ext y
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact cases_ball_inter hirr hpq h1 h2
    · intro hy
      subst hy
      exact ⟨hmem_u1, hmem_u2⟩
  have hcard : (Ball G u p ∩ Ball G.reverse u q).card = 1 := by
    rw [hset, Finset.card_singleton]
  have hunion : (Ball G u p ∪ Ball G.reverse u q).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have h := Finset.card_union_add_card_inter (Ball G u p) (Ball G.reverse u q)
  omega

/-- Cases 1/2 引理 3：Case 1 纯算术。`n+1 ≥ T₁+T₂` 且 `f ≥ 1+ak` 时
`n ≥ 1+k(g−1)`。 -/
public theorem cases_case1 {n : ℕ} (k : ℕ) {g : ℕ}
    {a b f T₁ T₂ : ℕ}
    (hab : a + b = g - 1) (hba : b ≤ a)
    (hT₁ : T₁ = min (1 + a * k) f) (hT₂ : T₂ = min (1 + b * k) f)
    (hn1 : n + 1 ≥ T₁ + T₂) (hf : 1 + a * k ≤ f) :
    n ≥ k * (g - 1) + 1 := by
  have hbk : b * k ≤ a * k := Nat.mul_le_mul hba (Nat.le_refl k)
  have hT₁' : T₁ = 1 + a * k := by rw [hT₁]; exact min_eq_left hf
  have hT₂' : T₂ = 1 + b * k := by
    rw [hT₂]; apply min_eq_left; omega
  have hgoal : k * (g - 1) = k * a + k * b := by
    rw [show g - 1 = a + b by omega, Nat.mul_add]
  have hcomm1 : k * a = a * k := Nat.mul_comm _ _
  have hcomm2 : k * b = b * k := Nat.mul_comm _ _
  omega

/-- Cases 1/2 引理 4：Case 2 纯算术。`n+1 ≥ T₁+T₂` 且 `f ≤ ak`、`f ≥ bk+2`、
`2f ≥ n+k+1` 时 `n ≥ 1+k(g−1)`（内含 g 偶的推出）。 -/
public theorem cases_case2 {n : ℕ} (k : ℕ) {g : ℕ}
    {a b f T₁ T₂ : ℕ}
    (ha_def : a = g / 2) (hb_def : b = (g + 1) / 2 - 1)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hab : a + b = g - 1) (hba : b ≤ a)
    (hT₁ : T₁ = min (1 + a * k) f) (hT₂ : T₂ = min (1 + b * k) f)
    (hn1 : n + 1 ≥ T₁ + T₂)
    (hfle : f ≤ a * k) (hfge : b * k + 2 ≤ f)
    (hf2 : n + k + 1 ≤ 2 * f) :
    n ≥ k * (g - 1) + 1 := by
  -- g 必偶：若 g 奇则 a = b，f ≤ ak = bk < bk+2 ≤ f，矛盾
  have hgeven : Even g := by
    rcases Nat.even_or_odd g with hev | hod
    · exact hev
    · obtain ⟨m, hm⟩ := hod
      exfalso
      have hab_eq : a = b := by omega
      have habk : a * k = b * k := by rw [hab_eq]
      omega
  obtain ⟨m, hm⟩ := hgeven
  have hab1 : a = b + 1 := by omega
  have hT₁' : T₁ = f := by
    rw [hT₁]; apply min_eq_right; omega
  have hT₂' : T₂ = 1 + b * k := by
    rw [hT₂]; apply min_eq_left; omega
  have hn_ge : f + b * k ≤ n := by omega
  have hgoal : k * (g - 1) = 2 * (k * b) + k := by
    rw [show g - 1 = a + b by omega, Nat.mul_add, hab1, Nat.mul_add]
    ring
  have hcomm : b * k = k * b := Nat.mul_comm _ _
  omega

/-- Cases 1/2 主定理：调 `claim4` + 计数引理得 `n+1 ≥ T₁+T₂`，按 f(k) 大小
分 Case 1/2，得 `n ≥ 1+k(g−1)`。假设口径转发 `claim4` 全套（`hmin`
不动，留待 Theorem 8.5 组装消去；`hu0` 已由 ε threading 消去）。 -/
public theorem cases_close {u₀ : V} [Nonempty V] (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hnle : Fintype.card V ≤ k * (G.girth - 1))
    (hirr : ∀ v, ¬ G.Adj v v)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ u, ∀ i, 1 ≤ i → i + 1 ≤ G.girth - 1 →
      ∀ v ∈ Ball G u i \ {u}, ¬ G.Adj v u)
    (hmin : ∀ u, ∀ i, 1 ≤ i → i ≤ G.girth - 1 →
      (((G.inducedSubgraph (Ball G u i \ {u})).deficiency k = 0 →
        (Ball G u i \ {u}).card ≥ k * (G.girth - 1) + 1)
      ∧ (1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k →
        (Ball G u i \ {u}).card ≥
          k * (G.girth - 1) + 2 - (G.inducedSubgraph (Ball G u i \ {u})).deficiency k))) :
    Fintype.card V ≥ k * (G.girth - 1) + 1 := by
  set a := G.girth / 2 with ha_def
  set b := (G.girth + 1) / 2 - 1 with hb_def
  set f := shenF (Fintype.card V) k with hf_def
  set T₁ := min (1 + a * k) f with hT₁_def
  set T₂ := min (1 + b * k) f with hT₂_def
  have hg3 : 3 ≤ G.girth := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a + b = G.girth - 1 := by omega
  have hba : b ≤ a := by omega
  have hf2 : Fintype.card V + k + 1 ≤ 2 * f := by
    rw [hf_def]
    unfold shenF
    omega
  obtain ⟨u, hcase⟩ := claim4 k hk hk4 hg hn hnle hirr hdeg hdeg0 hnoarc hmin
  -- 两分支各调一次计数引理，得 n+1 ≥ T₁+T₂
  have hn1 : Fintype.card V + 1 ≥ T₁ + T₂ := by
    rcases hcase with hleft | hright
    · rw [← ha_def, ← hb_def, ← hf_def, ← hT₁_def, ← hT₂_def] at hleft
      have hcount := cases_count (u := u) hirr (p := a) (q := b) (by omega)
      omega
    · rw [← ha_def, ← hb_def, ← hf_def, ← hT₁_def, ← hT₂_def] at hright
      have hcount := cases_count (u := u) hirr (p := a - 1) (q := (G.girth + 1) / 2) (by omega)
      omega
  -- 按 f 大小分情形
  by_cases hf1 : 1 + a * k ≤ f
  · exact cases_case1 k hab hba hT₁_def hT₂_def hn1 hf1
  · have hfle : f ≤ a * k := by omega
    by_cases hf2' : b * k + 2 ≤ f
    · exact cases_case2 k ha_def hb_def ha1 hb1 hab hba hT₁_def hT₂_def hn1 hfle hf2' hf2
    · -- f ≤ bk+1：T₁ = T₂ = f，n+1 ≥ 2f ≥ n+k+1，矛盾
      have hle : f ≤ b * k + 1 := by omega
      have hbk : b * k ≤ a * k := Nat.mul_le_mul hba (Nat.le_refl k)
      have hT₁' : T₁ = f := by rw [hT₁_def]; apply min_eq_right; omega
      have hT₂' : T₂ = f := by rw [hT₂_def]; apply min_eq_right; omega
      omega

/-- Cases 1/2 χ 版（M2 第二十四棒，第 3 步；二十六棒：`hmin_inner` 已删，
改取外层归纳 Finset 形 `hMfin` 下传）：`cases_close` 的 `hmin` 黑箱由
`hChi` + `hMfin` 代替；调 `claim4_chi`。其余证明体逐字相同。 -/
public theorem cases_close_chi {u₀ : V} [Nonempty V] (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hnle : Fintype.card V ≤ k * (G.girth - 1))
    (hirr : ∀ v, ¬ G.Adj v v)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hnoarc : ∀ u, ∀ i, 1 ≤ i → i + 1 ≤ G.girth - 1 →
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
        S.card + (G.inducedSubgraph S).deficiency r) :
    Fintype.card V ≥ k * (G.girth - 1) + 1 := by
  set a := G.girth / 2 with ha_def
  set b := (G.girth + 1) / 2 - 1 with hb_def
  set f := shenF (Fintype.card V) k with hf_def
  set T₁ := min (1 + a * k) f with hT₁_def
  set T₂ := min (1 + b * k) f with hT₂_def
  have hg3 : 3 ≤ G.girth := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a + b = G.girth - 1 := by omega
  have hba : b ≤ a := by omega
  have hf2 : Fintype.card V + k + 1 ≤ 2 * f := by
    rw [hf_def]
    unfold shenF
    omega
  obtain ⟨u, hcase⟩ := claim4_chi k hk hk4 hg hn hnle hirr hdeg hdeg0 hnoarc hChi hMfin
  -- 两分支各调一次计数引理，得 n+1 ≥ T₁+T₂
  have hn1 : Fintype.card V + 1 ≥ T₁ + T₂ := by
    rcases hcase with hleft | hright
    · rw [← ha_def, ← hb_def, ← hf_def, ← hT₁_def, ← hT₂_def] at hleft
      have hcount := cases_count (u := u) hirr (p := a) (q := b) (by omega)
      omega
    · rw [← ha_def, ← hb_def, ← hf_def, ← hT₁_def, ← hT₂_def] at hright
      have hcount := cases_count (u := u) hirr (p := a - 1) (q := (G.girth + 1) / 2) (by omega)
      omega
  -- 按 f 大小分情形
  by_cases hf1 : 1 + a * k ≤ f
  · exact cases_case1 k hab hba hT₁_def hT₂_def hn1 hf1
  · have hfle : f ≤ a * k := by omega
    by_cases hf2' : b * k + 2 ≤ f
    · exact cases_case2 k ha_def hb_def ha1 hb1 hab hba hT₁_def hT₂_def hn1 hfle hf2' hf2
    · -- f ≤ bk+1：T₁ = T₂ = f，n+1 ≥ 2f ≥ n+k+1，矛盾
      have hle : f ≤ b * k + 1 := by omega
      have hbk : b * k ≤ a * k := Nat.mul_le_mul hba (Nat.le_refl k)
      have hT₁' : T₁ = f := by rw [hT₁_def]; apply min_eq_right; omega
      have hT₂' : T₂ = f := by rw [hT₂_def]; apply min_eq_right; omega
      omega

end Digraph
