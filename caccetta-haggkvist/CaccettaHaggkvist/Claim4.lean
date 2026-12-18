module

public import CaccettaHaggkvist.Claim3
public import CaccettaHaggkvist.Reverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

open Classical

/-!
# Shen 路线：Claim 4（双计数）

Shen 1998 博士论文 §8.1（= 期刊版 [106]）Theorem 8.5 证明中的 Claim 4：

  存在 `u` 使 `|N_{⌊g/2⌋}(u)| + |R_{⌈g/2⌉−1}(u)| ≥ T₁+T₂`，或
  `|R_{⌈g/2⌉}(u)| + |N_{⌊g/2⌋−1}(u)| ≥ T₁+T₂`，

其中 `T₁ = min{1+⌊g/2⌋k, f(k)}`，`T₂ = min{1+(⌈g/2⌉−1)k, f(k)}`，
`Nᵢ` 为前向球、`Rᵢ` 为反向球（`Ball G.reverse`）。原文核对与论证重建见
`进展-01.md` 的“M2 第九棒”一节：本棒证明左支（第一分支），从而析取成立；
右支未单独证明——左支已足供收尾用（收尾 WLOG 取第一分支，论文 L5256）。

记号：`a = ⌊g/2⌋ = g/2`，`b = ⌈g/2⌉−1 = (g+1)/2−1`，`a+b = g−1`。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V} [Fintype V]

/-- Claim 4 引理 1：后继点处 ε 消没。`u₀ → u₁` 为弧、`m+1 < g` 时
`u₀ ∉ Ball G u₁ m`（dist 游走 + 该弧拼闭游走 → 圈 `ℓ ≤ m+1 < g`，与 girth 矛盾）。
覆盖 `ε_a(u₁)=0`、`ε_b(u₁)=0`，以及经 `mem_ball_reverse` 的 `u₁ ∉ R_{b−1}(u₀)`。 -/
public theorem claim4_eps_zero_succ {u₀ u₁ : V} (hadj : G.Adj u₀ u₁)
    (hirr : ∀ v, ¬ G.Adj v v) {m : ℕ} (hm : m + 1 < G.girth) :
    u₀ ∉ Ball G u₁ m := by
  intro hmem
  rw [mem_ball] at hmem
  obtain ⟨hre, hle⟩ := hmem
  obtain ⟨d, hdle, hw⟩ := exists_walk_of_dist_le hre hle
  have hclosed : G.HasClosedWalk (d + 1) :=
    closedWalk_of_walk (Walk.trans hw (Walk.of_adj hadj))
  obtain ⟨ℓ, hℓ2, hℓle, hcycle⟩ :=
    closedWalk_contains_cycle hirr (by omega) hclosed
  have hgirth : G.girth ≤ ℓ := G.girth_le_of_hasCycleOfLength hℓ2 hcycle
  omega

/-- Claim 4 引理 2：`u ∈ N_b(u₁)` 时 `ε_a(u)=0`（两段 dist 游走 + 弧拼闭游走
长 `≤ b+(a−1)+1 = a+b = g−1 < g`，与 girth 矛盾）。 -/
public theorem claim4_eps_zero_of_mem_ball {u₀ u₁ : V} (hadj : G.Adj u₀ u₁)
    (hirr : ∀ v, ¬ G.Adj v v) {a b : ℕ} (ha : 1 ≤ a) (hab : a + b = G.girth - 1)
    {u : V} (hu : u ∈ Ball G u₁ b) : u₀ ∉ Ball G u (a - 1) := by
  intro hmem
  rw [mem_ball] at hu hmem
  obtain ⟨hre1, hle1⟩ := hu
  obtain ⟨hre2, hle2⟩ := hmem
  obtain ⟨d₁, hd₁, hw₁⟩ := exists_walk_of_dist_le hre1 hle1
  obtain ⟨d₂, hd₂, hw₂⟩ := exists_walk_of_dist_le hre2 hle2
  have hclosed : G.HasClosedWalk (d₁ + d₂ + 1) :=
    closedWalk_of_walk (Walk.trans (Walk.trans hw₁ hw₂) (Walk.of_adj hadj))
  obtain ⟨ℓ, hℓ2, hℓle, hcycle⟩ :=
    closedWalk_contains_cycle hirr (by omega) hclosed
  have hgirth : G.girth ≤ ℓ := G.girth_le_of_hasCycleOfLength hℓ2 hcycle
  omega

/-- Claim 4（双计数）：存在 `u` 使 `|N_{⌊g/2⌋}(u)| + |R_{⌈g/2⌉−1}(u)| ≥ T₁+T₂`，或
`|R_{⌈g/2⌉}(u)| + |N_{⌊g/2⌋−1}(u)| ≥ T₁+T₂`。本棒证明左支，从而析取成立。
假设口径：转发 `claim3` 的全部假设（`∀ u` 形式）+ 全局无环 `hirr`；
`hmin` 不动，留待 Theorem 8.5 组装消去；`hu0` 已由 ε threading 消去
（M2 第二十二棒）。 -/
public theorem claim4 {u₀ : V} [Nonempty V] (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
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
    ∃ u, (Ball G u (G.girth / 2)).card + (Ball G.reverse u ((G.girth + 1) / 2 - 1)).card
        ≥ min (1 + (G.girth / 2) * k) (shenF (Fintype.card V) k)
          + min (1 + ((G.girth + 1) / 2 - 1) * k) (shenF (Fintype.card V) k)
      ∨ (Ball G.reverse u ((G.girth + 1) / 2)).card + (Ball G u (G.girth / 2 - 1)).card
        ≥ min (1 + (G.girth / 2) * k) (shenF (Fintype.card V) k)
          + min (1 + ((G.girth + 1) / 2 - 1) * k) (shenF (Fintype.card V) k) := by
  set f := shenF (Fintype.card V) k with hf_def
  set a := G.girth / 2 with ha_def
  set b := (G.girth + 1) / 2 - 1 with hb_def
  set T₁ := min (1 + a * k) f with hT₁_def
  set T₂ := min (1 + b * k) f with hT₂_def
  -- 基本算术事实
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hg3 : 3 ≤ G.girth := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hag1 : a + 1 ≤ G.girth - 1 := by omega
  have hbg1 : b + 1 ≤ G.girth - 1 := by omega
  have hab : a + b = G.girth - 1 := by omega
  have hf2 : 2 ≤ f := by
    rw [hf_def]
    unfold shenF
    omega
  have hT₁1 : 1 ≤ T₁ := by omega
  have hbk : 2 ≤ 1 + b * k := by
    have h := Nat.mul_pos hb1 (show 0 < k by omega)
    omega
  have hT₂2 : 2 ≤ T₂ := by omega
  -- Claim 3 的打包应用
  have hclaim3 : ∀ (u : V) (i : ℕ), 1 ≤ i → i + 1 ≤ G.girth - 1 →
      (Ball G u i).card ≥ min (1 + i * k) f - shenEps G u₀ u i := by
    intro u i hi hig
    exact claim3 k hk hk4 hg hn hnle (hirr u) hdeg hdeg0 (hnoarc u) (hmin u) i hi
      (by omega)
  -- 取 u₀ 的后继 u₁
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, G.Adj u₀ u₁ := by
    have hpos : 0 < G.outDegree u₀ := by rw [hdeg0]; omega
    have hne : ({w | G.Adj u₀ w} : Set V).Nonempty := by
      rw [← Set.ncard_pos]
      exact hpos
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, hw⟩
  -- u₁ 处 ε 消没
  have heps_a : shenEps G u₀ u₁ a = 0 := by
    have hne : u₀ ∉ Ball G u₁ (a - 1) :=
      claim4_eps_zero_succ hu₁ hirr (m := a - 1) (by omega)
    unfold shenEps
    rw [if_neg hne]
  have heps_b : shenEps G u₀ u₁ b = 0 := by
    have hne : u₀ ∉ Ball G u₁ (b - 1) :=
      claim4_eps_zero_succ hu₁ hirr (m := b - 1) (by omega)
    unfold shenEps
    rw [if_neg hne]
  -- u₁ 处两球的 Claim 3 下界
  have hNa1 : (Ball G u₁ a).card ≥ T₁ := by
    have h := hclaim3 u₁ a ha1 hag1
    rw [← hT₁_def, heps_a] at h
    simpa using h
  have hNb1 : (Ball G u₁ b).card ≥ T₂ := by
    have h := hclaim3 u₁ b hb1 hbg1
    rw [← hT₂_def, heps_b] at h
    simpa using h
  -- 分情况：|R_b(u₁)| ≥ T₂ 时左支在 u₁ 处直接成立
  by_cases hR : T₂ ≤ (Ball G.reverse u₁ b).card
  · exact ⟨u₁, Or.inl (by omega)⟩
  · push_neg at hR
    -- 否则 |R_b(u₁)| ≤ T₂−1，进平均论证
    -- 逐点下界
    have hlowA : ∀ u, (Ball G u a).card ≥ T₁ - 1 := by
      intro u
      have h := hclaim3 u a ha1 hag1
      rw [← hT₁_def] at h
      have he := shenEps_le_one (G := G) u₀ u a
      omega
    have hlowB : ∀ u, (Ball G u b).card ≥ T₂ - 1 := by
      intro u
      have h := hclaim3 u b hb1 hbg1
      rw [← hT₂_def] at h
      have he := shenEps_le_one (G := G) u₀ u b
      omega
    -- 分划
    set S₁ := Finset.univ.filter (fun u => (Ball G u b).card = T₂ - 1) with hS₁_def
    set S₂ := Finset.univ.filter (fun u => T₂ ≤ (Ball G u b).card) with hS₂_def
    set S₃ := Finset.univ.filter (fun u => (Ball G u a).card = T₁ - 1) with hS₃_def
    set S₄ := Finset.univ.filter (fun u => T₁ ≤ (Ball G u a).card) with hS₄_def
    -- 和的下界
    have hpointA : ∀ u : V, (Ball G u a).card ≥
        (T₁ - 1) + (if T₁ ≤ (Ball G u a).card then 1 else 0) := by
      intro u
      by_cases hc : T₁ ≤ (Ball G u a).card
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        have h := hlowA u
        omega
    have hpointB : ∀ u : V, (Ball G u b).card ≥
        (T₂ - 1) + (if T₂ ≤ (Ball G u b).card then 1 else 0) := by
      intro u
      by_cases hc : T₂ ≤ (Ball G u b).card
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        have h := hlowB u
        omega
    have hsumA : Fintype.card V * T₁ ≤ (∑ u, (Ball G u a).card) + S₃.card := by
      have h1 : (∑ u, (Ball G u a).card) ≥
          ∑ u, ((T₁ - 1) + (if T₁ ≤ (Ball G u a).card then 1 else 0)) :=
        Finset.sum_le_sum (fun u _ => hpointA u)
      have hboole : (∑ u, (if T₁ ≤ (Ball G u a).card then (1 : ℕ) else 0)) = S₄.card := by
        rw [hS₄_def, Finset.card_filter]
      have h2 : (∑ u, ((T₁ - 1) + (if T₁ ≤ (Ball G u a).card then 1 else 0)))
          = Fintype.card V * (T₁ - 1) + S₄.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_id, hboole]
      have h3 : S₃.card + S₄.card = Fintype.card V := by
        have hunion : S₃ ∪ S₄ = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro u
          simp only [hS₃_def, hS₄_def, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have h := hlowA u
          omega
        have hdisj : Disjoint S₃ S₄ := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [hS₃_def, hS₄_def, Finset.mem_filter, Finset.mem_univ,
            true_and] at hu1 hu2
          omega
        have hcu := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ] at hcu
        omega
      have hmul : Fintype.card V * T₁
          = Fintype.card V * (T₁ - 1) + Fintype.card V := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hT₁1]
      rw [h2] at h1
      omega
    have hsumB : Fintype.card V * T₂ ≤ (∑ u, (Ball G u b).card) + S₁.card := by
      have h1 : (∑ u, (Ball G u b).card) ≥
          ∑ u, ((T₂ - 1) + (if T₂ ≤ (Ball G u b).card then 1 else 0)) :=
        Finset.sum_le_sum (fun u _ => hpointB u)
      have hboole : (∑ u, (if T₂ ≤ (Ball G u b).card then (1 : ℕ) else 0)) = S₂.card := by
        rw [hS₂_def, Finset.card_filter]
      have h2 : (∑ u, ((T₂ - 1) + (if T₂ ≤ (Ball G u b).card then 1 else 0)))
          = Fintype.card V * (T₂ - 1) + S₂.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_id, hboole]
      have h3 : S₁.card + S₂.card = Fintype.card V := by
        have hunion : S₁ ∪ S₂ = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro u
          simp only [hS₁_def, hS₂_def, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have h := hlowB u
          omega
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [hS₁_def, hS₂_def, Finset.mem_filter, Finset.mem_univ,
            true_and] at hu1 hu2
          omega
        have hcu := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ] at hcu
        omega
      have hmul : Fintype.card V * T₂
          = Fintype.card V * (T₂ - 1) + Fintype.card V := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega : 1 ≤ T₂)]
      rw [h2] at h1
      omega
    -- 关键界 |S₁| ≤ T₂−2：S₁ ⊆ R_{b−1}(u₀) ⊆ R_b(u₁)∖{u₁}
    have hS1 : S₁.card ≤ T₂ - 2 := by
      have hsub : S₁ ⊆ Ball G.reverse u₀ (b - 1) := by
        intro u hu
        have hu' : (Ball G u b).card = T₂ - 1 := by
          have h := hu
          simp only [hS₁_def, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        have heps : shenEps G u₀ u b = 1 := by
          by_contra hne
          have h0 : shenEps G u₀ u b = 0 := by
            have hle := shenEps_le_one (G := G) u₀ u b
            omega
          have h := hclaim3 u b hb1 hbg1
          rw [← hT₂_def, h0] at h
          simp only [Nat.sub_zero] at h
          omega
        have hmem : u₀ ∈ Ball G u (b - 1) := by
          by_contra hnc
          have h0 : shenEps G u₀ u b = 0 := by
            unfold shenEps
            rw [if_neg hnc]
          omega
        rw [mem_ball_reverse]
        rw [mem_ball] at hmem
        exact hmem
      have hsub2 : Ball G.reverse u₀ (b - 1) ⊆ Ball G.reverse u₁ b := by
        intro v hv
        rw [mem_ball_reverse] at hv ⊢
        obtain ⟨hre, hle⟩ := hv
        have hre1 : Reachable G v u₁ :=
          reachable_trans hre (reachable_of_walk (Walk.of_adj hu₁))
        refine ⟨hre1, ?_⟩
        have htri := dist_triangle hre (reachable_of_walk (Walk.of_adj hu₁))
        have hd01 : dist G u₀ u₁ ≤ 1 := dist_le_of_walk (Walk.of_adj hu₁)
        omega
      have hnotmem : u₁ ∉ Ball G.reverse u₀ (b - 1) := by
        intro hcon
        rw [mem_ball_reverse] at hcon
        have hmem : u₀ ∈ Ball G u₁ (b - 1) := by
          rw [mem_ball]
          exact hcon
        exact claim4_eps_zero_succ hu₁ hirr (m := b - 1) (by omega) hmem
      have hmem1 : u₁ ∈ Ball G.reverse u₁ b := by
        rw [mem_ball_reverse]
        refine ⟨reachable_refl _, ?_⟩
        rw [dist_self]
        omega
      have hlt : (Ball G.reverse u₀ (b - 1)).card < (Ball G.reverse u₁ b).card :=
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub2).mpr ⟨u₁, hmem1, hnotmem⟩)
      have hle1 : S₁.card ≤ (Ball G.reverse u₀ (b - 1)).card := Finset.card_le_card hsub
      omega
    -- 关键界 |S₃| ≤ n−T₂：N_b(u₁) ⊆ S₄
    have hS3 : S₃.card ≤ Fintype.card V - T₂ := by
      have hsub : Ball G u₁ b ⊆ S₄ := by
        intro u hu
        have heps : shenEps G u₀ u a = 0 := by
          have hne : u₀ ∉ Ball G u (a - 1) :=
            claim4_eps_zero_of_mem_ball hu₁ hirr ha1 hab hu
          unfold shenEps
          rw [if_neg hne]
        have h := hclaim3 u a ha1 hag1
        rw [← hT₁_def, heps] at h
        simp only [Nat.sub_zero] at h
        simp only [hS₄_def, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h
      have hdisj : Disjoint S₃ (Ball G u₁ b) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have hu1' : (Ball G u a).card = T₁ - 1 := by
          have h := hu1
          simp only [hS₃_def, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        have hu2' := hsub hu2
        have hu2'' : T₁ ≤ (Ball G u a).card := by
          have h := hu2'
          simp only [hS₄_def, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        omega
      have hunion_le : S₃.card + (Ball G u₁ b).card ≤ Fintype.card V := by
        have h1 := Finset.card_union_of_disjoint hdisj
        have h2 : (S₃ ∪ Ball G u₁ b).card ≤ Fintype.card V := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card (Finset.subset_univ _)
        omega
      omega
    -- 合计 + 双计数 + 整数量化
    have hDC : (∑ u, (Ball G.reverse u b).card) = ∑ u, (Ball G u b).card :=
      sum_card_ball_eq_sum_card_ball_reverse b
    have hsumAB : (∑ u, ((Ball G u a).card + (Ball G u b).card))
        = (∑ u, (Ball G u a).card) + (∑ u, (Ball G u b).card) :=
      Finset.sum_add_distrib
    have hsum : Fintype.card V * (T₁ + T₂) ≤
        (∑ u, ((Ball G u a).card + (Ball G u b).card)) + (S₁.card + S₃.card) := by
      have hmul1 : Fintype.card V * (T₁ + T₂)
          = Fintype.card V * T₁ + Fintype.card V * T₂ := by rw [Nat.mul_add]
      omega
    by_contra hcon
    push_neg at hcon
    have hle : (∑ u, ((Ball G u a).card + (Ball G.reverse u b).card))
        ≤ Fintype.card V * (T₁ + T₂ - 1) := by
      calc (∑ u, ((Ball G u a).card + (Ball G.reverse u b).card))
          ≤ ∑ _u : V, (T₁ + T₂ - 1) :=
            Finset.sum_le_sum (fun u _ => by
              have h := (hcon u).1
              omega)
        _ = Fintype.card V * (T₁ + T₂ - 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    have hsum2 : (∑ u, ((Ball G u a).card + (Ball G.reverse u b).card))
        = (∑ u, ((Ball G u a).card + (Ball G u b).card)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hDC]
    have hPQ : Fintype.card V * (T₁ + T₂ - 1) + Fintype.card V
        = Fintype.card V * (T₁ + T₂) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by omega : 1 ≤ T₁ + T₂)]
    -- T₂ ≤ n：T₂ ≤ f = ⌈(n+k+1)/2⌉ ≤ n（需 k+1 ≤ n，由 hn、hg 得）
    have hkn : k + 1 ≤ Fintype.card V := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have e1 : 2 + m - 1 = m + 1 := by omega
      have e2 : 2 * (2 + m) - 2 = 2 * (m + 1) := by omega
      have h1 : (2 + m - 1) * (2 * (2 + m) - 2) ≤ (2 + m - 1) * (G.girth - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [e1, e2] at h1
      have hX : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self (m + 1)
      have h2 : (m + 1) * (2 * (m + 1)) = 2 * ((m + 1) * (m + 1)) := by ring
      rw [h2] at h1
      have hn' : (m + 1) * (G.girth - 1) + 1 ≤ Fintype.card V := by rwa [e1] at hn
      omega
    have hf_le : f ≤ Fintype.card V := by
      rw [hf_def]
      unfold shenF
      omega
    have hT₂n : T₂ ≤ Fintype.card V := by omega
    omega

/-- Claim 4 χ 版（M2 第二十四棒，第 3 步；二十六棒：`hmin_inner` 已删，
改取外层归纳 Finset 形 `hMfin` 下传）：`claim4` 的 `hmin` 黑箱由 χ-强归纳
假设 `hChi` + `hMfin` 代替；`hclaim3` 改调
`claim3_chi`。其余证明体与 `claim4` 逐字相同。 -/
public theorem claim4_chi {u₀ : V} [Nonempty V] (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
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
    ∃ u, (Ball G u (G.girth / 2)).card + (Ball G.reverse u ((G.girth + 1) / 2 - 1)).card
        ≥ min (1 + (G.girth / 2) * k) (shenF (Fintype.card V) k)
          + min (1 + ((G.girth + 1) / 2 - 1) * k) (shenF (Fintype.card V) k)
      ∨ (Ball G.reverse u ((G.girth + 1) / 2)).card + (Ball G u (G.girth / 2 - 1)).card
        ≥ min (1 + (G.girth / 2) * k) (shenF (Fintype.card V) k)
          + min (1 + ((G.girth + 1) / 2 - 1) * k) (shenF (Fintype.card V) k) := by
  set f := shenF (Fintype.card V) k with hf_def
  set a := G.girth / 2 with ha_def
  set b := (G.girth + 1) / 2 - 1 with hb_def
  set T₁ := min (1 + a * k) f with hT₁_def
  set T₂ := min (1 + b * k) f with hT₂_def
  -- 基本算术事实
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hg3 : 3 ≤ G.girth := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hag1 : a + 1 ≤ G.girth - 1 := by omega
  have hbg1 : b + 1 ≤ G.girth - 1 := by omega
  have hab : a + b = G.girth - 1 := by omega
  have hf2 : 2 ≤ f := by
    rw [hf_def]
    unfold shenF
    omega
  have hT₁1 : 1 ≤ T₁ := by omega
  have hbk : 2 ≤ 1 + b * k := by
    have h := Nat.mul_pos hb1 (show 0 < k by omega)
    omega
  have hT₂2 : 2 ≤ T₂ := by omega
  -- Claim 3 的打包应用
  have hclaim3 : ∀ (u : V) (i : ℕ), 1 ≤ i → i + 1 ≤ G.girth - 1 →
      (Ball G u i).card ≥ min (1 + i * k) f - shenEps G u₀ u i := by
    intro u i hi hig
    exact claim3_chi k hk hk4 hg hn hnle (hirr u) hirr hdeg hdeg0 (hnoarc u) hChi
      hMfin i hi (by omega)
  -- 取 u₀ 的后继 u₁
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, G.Adj u₀ u₁ := by
    have hpos : 0 < G.outDegree u₀ := by rw [hdeg0]; omega
    have hne : ({w | G.Adj u₀ w} : Set V).Nonempty := by
      rw [← Set.ncard_pos]
      exact hpos
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, hw⟩
  -- u₁ 处 ε 消没
  have heps_a : shenEps G u₀ u₁ a = 0 := by
    have hne : u₀ ∉ Ball G u₁ (a - 1) :=
      claim4_eps_zero_succ hu₁ hirr (m := a - 1) (by omega)
    unfold shenEps
    rw [if_neg hne]
  have heps_b : shenEps G u₀ u₁ b = 0 := by
    have hne : u₀ ∉ Ball G u₁ (b - 1) :=
      claim4_eps_zero_succ hu₁ hirr (m := b - 1) (by omega)
    unfold shenEps
    rw [if_neg hne]
  -- u₁ 处两球的 Claim 3 下界
  have hNa1 : (Ball G u₁ a).card ≥ T₁ := by
    have h := hclaim3 u₁ a ha1 hag1
    rw [← hT₁_def, heps_a] at h
    simpa using h
  have hNb1 : (Ball G u₁ b).card ≥ T₂ := by
    have h := hclaim3 u₁ b hb1 hbg1
    rw [← hT₂_def, heps_b] at h
    simpa using h
  -- 分情况：|R_b(u₁)| ≥ T₂ 时左支在 u₁ 处直接成立
  by_cases hR : T₂ ≤ (Ball G.reverse u₁ b).card
  · exact ⟨u₁, Or.inl (by omega)⟩
  · push_neg at hR
    -- 否则 |R_b(u₁)| ≤ T₂−1，进平均论证
    -- 逐点下界
    have hlowA : ∀ u, (Ball G u a).card ≥ T₁ - 1 := by
      intro u
      have h := hclaim3 u a ha1 hag1
      rw [← hT₁_def] at h
      have he := shenEps_le_one (G := G) u₀ u a
      omega
    have hlowB : ∀ u, (Ball G u b).card ≥ T₂ - 1 := by
      intro u
      have h := hclaim3 u b hb1 hbg1
      rw [← hT₂_def] at h
      have he := shenEps_le_one (G := G) u₀ u b
      omega
    -- 分划
    set S₁ := Finset.univ.filter (fun u => (Ball G u b).card = T₂ - 1) with hS₁_def
    set S₂ := Finset.univ.filter (fun u => T₂ ≤ (Ball G u b).card) with hS₂_def
    set S₃ := Finset.univ.filter (fun u => (Ball G u a).card = T₁ - 1) with hS₃_def
    set S₄ := Finset.univ.filter (fun u => T₁ ≤ (Ball G u a).card) with hS₄_def
    -- 和的下界
    have hpointA : ∀ u : V, (Ball G u a).card ≥
        (T₁ - 1) + (if T₁ ≤ (Ball G u a).card then 1 else 0) := by
      intro u
      by_cases hc : T₁ ≤ (Ball G u a).card
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        have h := hlowA u
        omega
    have hpointB : ∀ u : V, (Ball G u b).card ≥
        (T₂ - 1) + (if T₂ ≤ (Ball G u b).card then 1 else 0) := by
      intro u
      by_cases hc : T₂ ≤ (Ball G u b).card
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        have h := hlowB u
        omega
    have hsumA : Fintype.card V * T₁ ≤ (∑ u, (Ball G u a).card) + S₃.card := by
      have h1 : (∑ u, (Ball G u a).card) ≥
          ∑ u, ((T₁ - 1) + (if T₁ ≤ (Ball G u a).card then 1 else 0)) :=
        Finset.sum_le_sum (fun u _ => hpointA u)
      have hboole : (∑ u, (if T₁ ≤ (Ball G u a).card then (1 : ℕ) else 0)) = S₄.card := by
        rw [hS₄_def, Finset.card_filter]
      have h2 : (∑ u, ((T₁ - 1) + (if T₁ ≤ (Ball G u a).card then 1 else 0)))
          = Fintype.card V * (T₁ - 1) + S₄.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_id, hboole]
      have h3 : S₃.card + S₄.card = Fintype.card V := by
        have hunion : S₃ ∪ S₄ = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro u
          simp only [hS₃_def, hS₄_def, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have h := hlowA u
          omega
        have hdisj : Disjoint S₃ S₄ := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [hS₃_def, hS₄_def, Finset.mem_filter, Finset.mem_univ,
            true_and] at hu1 hu2
          omega
        have hcu := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ] at hcu
        omega
      have hmul : Fintype.card V * T₁
          = Fintype.card V * (T₁ - 1) + Fintype.card V := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hT₁1]
      rw [h2] at h1
      omega
    have hsumB : Fintype.card V * T₂ ≤ (∑ u, (Ball G u b).card) + S₁.card := by
      have h1 : (∑ u, (Ball G u b).card) ≥
          ∑ u, ((T₂ - 1) + (if T₂ ≤ (Ball G u b).card then 1 else 0)) :=
        Finset.sum_le_sum (fun u _ => hpointB u)
      have hboole : (∑ u, (if T₂ ≤ (Ball G u b).card then (1 : ℕ) else 0)) = S₂.card := by
        rw [hS₂_def, Finset.card_filter]
      have h2 : (∑ u, ((T₂ - 1) + (if T₂ ≤ (Ball G u b).card then 1 else 0)))
          = Fintype.card V * (T₂ - 1) + S₂.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Nat.cast_id, hboole]
      have h3 : S₁.card + S₂.card = Fintype.card V := by
        have hunion : S₁ ∪ S₂ = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro u
          simp only [hS₁_def, hS₂_def, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have h := hlowB u
          omega
        have hdisj : Disjoint S₁ S₂ := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          simp only [hS₁_def, hS₂_def, Finset.mem_filter, Finset.mem_univ,
            true_and] at hu1 hu2
          omega
        have hcu := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ] at hcu
        omega
      have hmul : Fintype.card V * T₂
          = Fintype.card V * (T₂ - 1) + Fintype.card V := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (by omega : 1 ≤ T₂)]
      rw [h2] at h1
      omega
    -- 关键界 |S₁| ≤ T₂−2：S₁ ⊆ R_{b−1}(u₀) ⊆ R_b(u₁)∖{u₁}
    have hS1 : S₁.card ≤ T₂ - 2 := by
      have hsub : S₁ ⊆ Ball G.reverse u₀ (b - 1) := by
        intro u hu
        have hu' : (Ball G u b).card = T₂ - 1 := by
          have h := hu
          simp only [hS₁_def, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        have heps : shenEps G u₀ u b = 1 := by
          by_contra hne
          have h0 : shenEps G u₀ u b = 0 := by
            have hle := shenEps_le_one (G := G) u₀ u b
            omega
          have h := hclaim3 u b hb1 hbg1
          rw [← hT₂_def, h0] at h
          simp only [Nat.sub_zero] at h
          omega
        have hmem : u₀ ∈ Ball G u (b - 1) := by
          by_contra hnc
          have h0 : shenEps G u₀ u b = 0 := by
            unfold shenEps
            rw [if_neg hnc]
          omega
        rw [mem_ball_reverse]
        rw [mem_ball] at hmem
        exact hmem
      have hsub2 : Ball G.reverse u₀ (b - 1) ⊆ Ball G.reverse u₁ b := by
        intro v hv
        rw [mem_ball_reverse] at hv ⊢
        obtain ⟨hre, hle⟩ := hv
        have hre1 : Reachable G v u₁ :=
          reachable_trans hre (reachable_of_walk (Walk.of_adj hu₁))
        refine ⟨hre1, ?_⟩
        have htri := dist_triangle hre (reachable_of_walk (Walk.of_adj hu₁))
        have hd01 : dist G u₀ u₁ ≤ 1 := dist_le_of_walk (Walk.of_adj hu₁)
        omega
      have hnotmem : u₁ ∉ Ball G.reverse u₀ (b - 1) := by
        intro hcon
        rw [mem_ball_reverse] at hcon
        have hmem : u₀ ∈ Ball G u₁ (b - 1) := by
          rw [mem_ball]
          exact hcon
        exact claim4_eps_zero_succ hu₁ hirr (m := b - 1) (by omega) hmem
      have hmem1 : u₁ ∈ Ball G.reverse u₁ b := by
        rw [mem_ball_reverse]
        refine ⟨reachable_refl _, ?_⟩
        rw [dist_self]
        omega
      have hlt : (Ball G.reverse u₀ (b - 1)).card < (Ball G.reverse u₁ b).card :=
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub2).mpr ⟨u₁, hmem1, hnotmem⟩)
      have hle1 : S₁.card ≤ (Ball G.reverse u₀ (b - 1)).card := Finset.card_le_card hsub
      omega
    -- 关键界 |S₃| ≤ n−T₂：N_b(u₁) ⊆ S₄
    have hS3 : S₃.card ≤ Fintype.card V - T₂ := by
      have hsub : Ball G u₁ b ⊆ S₄ := by
        intro u hu
        have heps : shenEps G u₀ u a = 0 := by
          have hne : u₀ ∉ Ball G u (a - 1) :=
            claim4_eps_zero_of_mem_ball hu₁ hirr ha1 hab hu
          unfold shenEps
          rw [if_neg hne]
        have h := hclaim3 u a ha1 hag1
        rw [← hT₁_def, heps] at h
        simp only [Nat.sub_zero] at h
        simp only [hS₄_def, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h
      have hdisj : Disjoint S₃ (Ball G u₁ b) := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have hu1' : (Ball G u a).card = T₁ - 1 := by
          have h := hu1
          simp only [hS₃_def, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        have hu2' := hsub hu2
        have hu2'' : T₁ ≤ (Ball G u a).card := by
          have h := hu2'
          simp only [hS₄_def, Finset.mem_filter, Finset.mem_univ, true_and] at h
          exact h
        omega
      have hunion_le : S₃.card + (Ball G u₁ b).card ≤ Fintype.card V := by
        have h1 := Finset.card_union_of_disjoint hdisj
        have h2 : (S₃ ∪ Ball G u₁ b).card ≤ Fintype.card V := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card (Finset.subset_univ _)
        omega
      omega
    -- 合计 + 双计数 + 整数量化
    have hDC : (∑ u, (Ball G.reverse u b).card) = ∑ u, (Ball G u b).card :=
      sum_card_ball_eq_sum_card_ball_reverse b
    have hsumAB : (∑ u, ((Ball G u a).card + (Ball G u b).card))
        = (∑ u, (Ball G u a).card) + (∑ u, (Ball G u b).card) :=
      Finset.sum_add_distrib
    have hsum : Fintype.card V * (T₁ + T₂) ≤
        (∑ u, ((Ball G u a).card + (Ball G u b).card)) + (S₁.card + S₃.card) := by
      have hmul1 : Fintype.card V * (T₁ + T₂)
          = Fintype.card V * T₁ + Fintype.card V * T₂ := by rw [Nat.mul_add]
      omega
    by_contra hcon
    push_neg at hcon
    have hle : (∑ u, ((Ball G u a).card + (Ball G.reverse u b).card))
        ≤ Fintype.card V * (T₁ + T₂ - 1) := by
      calc (∑ u, ((Ball G u a).card + (Ball G.reverse u b).card))
          ≤ ∑ _u : V, (T₁ + T₂ - 1) :=
            Finset.sum_le_sum (fun u _ => by
              have h := (hcon u).1
              omega)
        _ = Fintype.card V * (T₁ + T₂ - 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    have hsum2 : (∑ u, ((Ball G u a).card + (Ball G.reverse u b).card))
        = (∑ u, ((Ball G u a).card + (Ball G u b).card)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hDC]
    have hPQ : Fintype.card V * (T₁ + T₂ - 1) + Fintype.card V
        = Fintype.card V * (T₁ + T₂) := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by omega : 1 ≤ T₁ + T₂)]
    -- T₂ ≤ n：T₂ ≤ f = ⌈(n+k+1)/2⌉ ≤ n（需 k+1 ≤ n，由 hn、hg 得）
    have hkn : k + 1 ≤ Fintype.card V := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have e1 : 2 + m - 1 = m + 1 := by omega
      have e2 : 2 * (2 + m) - 2 = 2 * (m + 1) := by omega
      have h1 : (2 + m - 1) * (2 * (2 + m) - 2) ≤ (2 + m - 1) * (G.girth - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [e1, e2] at h1
      have hX : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self (m + 1)
      have h2 : (m + 1) * (2 * (m + 1)) = 2 * ((m + 1) * (m + 1)) := by ring
      rw [h2] at h1
      have hn' : (m + 1) * (G.girth - 1) + 1 ≤ Fintype.card V := by rwa [e1] at hn
      omega
    have hf_le : f ≤ Fintype.card V := by
      rw [hf_def]
      unfold shenF
      omega
    have hT₂n : T₂ ≤ Fintype.card V := by omega
    omega

end Digraph
