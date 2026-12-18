module

public import CaccettaHaggkvist.Cases
public import CaccettaHaggkvist.Claim1
public import CaccettaHaggkvist.Claim2
public import CaccettaHaggkvist.Girth
public import Mathlib.Tactic

open Classical

/-!
# Shen 路线：Theorem 8.5 组装（k≤4）

Shen 2000, Theorem 8.5（加强陈述）：`δ⁺(G) ≥ 1`、`g ≥ 2k−1` 时，
`t(G,k) = 0` 则 `n ≥ k(g−1)+1`；`t(G,k) ≥ 1` 则 `n ≥ k(g−1)+2−t(G,k)`。
论证重建与原文核对见 `进展-01.md` 的“沈路线 M2”各节。

本文件（M2 第十一棒）：
- `shen_theorem85_of_setup`——t=1 核心：唯一亏点 `u₀`（出度 `k−1`，
  其余点 `≥ k`）时调 `cases_close` 得 `n ≥ k(g−1)+1`（`hnoarc` 由
  `hnoarc_of_girth` 供，故 `hnoarc` 不再是组装假设）。
- `shen_theorem85`——完整定理（陈述自 Girth.lean 移入——导入环
  Cases→Claim4→Claim3→Girth 使证明不可能留在 Girth.lean 里；
  加 `(hk : 2 ≤ k)` `(hk4 : k ≤ 4)`；`hδ` 不用，删去）。
  其余缺口打包进一个 Claim-2 黑箱假设 `hred`（见定理注记），
  待 Claim 2 形式化（顶点分裂/删弧）+ 外层 k 归纳（`hn`）+
  `hmin` 消去（χ-强归纳）+ `hu0` 消去（ε 重算）后逐项消去。

本棒不做的事：k=5 角落；Claim 2 形式化；`hmin`/`hu0` 消去；
外层 k 归纳；Corollary 8.6/Theorem 8.1。

M2 第十五棒：`hred` 黑箱已删——`shen_theorem85` 改为显式 `H`/`u₀` 形式；
`hred_graph_of_deficiency_le_one`（`t ≤ 1` 时 Claim 2 组装图部分）+
`deficiency_eq_one_unique`（`t = 1` 唯一亏点）新入本文件。仍剩 `hnH`/
`hu0H`/`hminH` 三个显式假设与 `t ≥ 2` 迭代（待 Claim 1），见进展-01.md
里程碑 15。
-/

namespace Digraph

/-- Theorem 8.5 的 t=1 核心（M2 第十一棒步 3）：唯一亏点 `u₀`（出度 `k−1`，
其余点 `≥ k`）+ `hn` + `hirr` + `hmin` 时，`n ≥ k(g−1)+1`。
证法：反设 `n ≤ k(g−1)`，调 `cases_close`（`hnoarc` 由 `hnoarc_of_girth` 供）。
`hu0` 已由 ε threading 消去（M2 第二十二棒）。 -/
public theorem shen_theorem85_of_setup {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4) (u₀ : V)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
    (hmin : ∀ u, ∀ i, 1 ≤ i → i ≤ G.girth - 1 →
      (((G.inducedSubgraph (Ball G u i \ {u})).deficiency k = 0 →
        (Ball G u i \ {u}).card ≥ k * (G.girth - 1) + 1)
      ∧ (1 ≤ (G.inducedSubgraph (Ball G u i \ {u})).deficiency k →
        (Ball G u i \ {u}).card ≥
          k * (G.girth - 1) + 2 - (G.inducedSubgraph (Ball G u i \ {u})).deficiency k))) :
    Fintype.card V ≥ k * (G.girth - 1) + 1 := by
  by_contra hcon
  push_neg at hcon
  have hnle : Fintype.card V ≤ k * (G.girth - 1) := by omega
  have hnoarc := hnoarc_of_girth (G := G) hirr
  have hclose := cases_close (G := G) (u₀ := u₀) k hk hk4 hg hn hnle hirr hdeg hdeg0
    hnoarc hmin
  omega

/-- 亏量为 1 时唯一亏点存在（M2 第十五棒步 1）：某点出度恰为 `k−1`，
其余点出度都不小于 `k`。证法：和为 1 的非负项必恰一项为 1、其余为 0。 -/
public theorem deficiency_eq_one_unique {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (h : G.deficiency k = 1) :
    ∃ u₀, G.outDegree u₀ = k - 1 ∧ ∀ v, v ≠ u₀ → k ≤ G.outDegree v := by
  unfold Digraph.deficiency at h
  have hne : ∃ a, (k - G.outDegree a) ≠ 0 := by
    by_contra hc
    push_neg at hc
    have h0 : ∑ v, (k - G.outDegree v) = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Nat.zero_le _)]
      intro v _
      exact hc v
    omega
  obtain ⟨a, ha⟩ := hne
  have hsplit : (k - G.outDegree a)
      + ∑ v ∈ Finset.univ.erase a, (k - G.outDegree v) = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun v => k - G.outDegree v)
      (Finset.mem_univ a)]
    exact h
  have hfa : 1 ≤ k - G.outDegree a := Nat.one_le_iff_ne_zero.mpr ha
  have hrest0 : ∑ v ∈ Finset.univ.erase a, (k - G.outDegree v) = 0 := by omega
  refine ⟨a, by omega, ?_⟩
  intro v hv
  have hv0 : (k - G.outDegree v) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Nat.zero_le _)] at hrest0
    exact hrest0 v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  omega

/-- hred 的图部分（M2 第十五棒步 2）：`t ≤ 1` 时 Claim 2 组装出归约图
`H` + 唯一亏点 `u₀`（出度条件、girth 不变、card 关系、无环继承）。
`t = 0` 走 `deleteArcs_t0`；`t = 1` 取 `H = G`，`u₀` 由步骤 1 供。
g-圈由 `hg`（`girth ≥ 2k−1 ≥ 3`）导出。`t ≥ 2` 不在本引理内——
迭代分裂需 Claim 1（k-linked）供每步弧存在，另立一棒。 -/
public theorem hred_graph_of_deficiency_le_one {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (k : ℕ) (hk : 2 ≤ k)
    (hg : 2 * k - 1 ≤ G.girth)
    (hirr : ∀ v, ¬ G.Adj v v)
    (ht : G.deficiency k ≤ 1) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : Digraph W) (u₀ : W),
      (∀ v, v ≠ u₀ → k ≤ H.outDegree v) ∧ H.outDegree u₀ = k - 1
      ∧ H.girth = G.girth
      ∧ (Fintype.card W = Fintype.card V + G.deficiency k - 1
        ∨ (G.deficiency k = 0 ∧ Fintype.card W = Fintype.card V))
      ∧ (∀ v, ¬ H.Adj v v) := by
  have hg2 : 2 ≤ G.girth := by omega
  have hC : G.HasCycleOfLength G.girth := by
    have hne : {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ}.Nonempty := by
      by_contra hcon
      have hempty : {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun _ hx => hcon ⟨_, hx⟩)
      have h0 : G.girth = 0 := by
        unfold Digraph.girth
        rw [hempty, Nat.sInf_empty]
      omega
    exact (Nat.sInf_mem hne).2
  rcases Nat.lt_or_ge (G.deficiency k) 1 with ht0 | ht1
  · have ht0' : G.deficiency k = 0 := by omega
    obtain ⟨G₀, u₀, hirr0, hgirth, -, hdeg0, -, hdeg_ge, -⟩ :=
      deleteArcs_t0 G k hk hirr hC hg2 ht0'
    exact ⟨V, inferInstance, inferInstance, G₀, u₀, hdeg_ge, hdeg0, hgirth,
      Or.inr ⟨ht0', rfl⟩, hirr0⟩
  · have ht1' : G.deficiency k = 1 := by omega
    obtain ⟨u₀, hdeg0, hdeg_ge⟩ := deficiency_eq_one_unique G k ht1'
    exact ⟨V, inferInstance, inferInstance, G, u₀, hdeg_ge, hdeg0, rfl,
      Or.inl (by omega), hirr⟩

/-- 迭代分裂（第十九棒步 2 的归纳核）：亏量为 `t+1` 的图经 `t` 次分裂得
亏量恰为 1 的图，点数 `+t`、girth 不变、无环与 k-linked 均继承、g-圈保留。
每步分裂的弧由 Claim 1 的 `exists_adj_of_isLinked` 供，分裂保 k-linked
由 `isLinked_splitVertex` 供。 -/
public theorem hred_iterate_split (k : ℕ) : ∀ t : ℕ, ∀ (V : Type) [Fintype V]
    [Nonempty V] (G : Digraph V), G.IsLinked k → (∀ v, ¬ G.Adj v v) →
    G.HasCycleOfLength G.girth → 2 ≤ G.girth → G.deficiency k = t + 1 →
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : Digraph W),
      H.girth = G.girth ∧ Fintype.card W = Fintype.card V + t ∧ H.deficiency k = 1 ∧
      (∀ v, ¬ H.Adj v v) ∧ H.IsLinked k ∧ H.HasCycleOfLength H.girth := by
  intro t
  induction t with
  | zero =>
    intro V _ _ G hlink hirr hC hg hdef
    exact ⟨V, inferInstance, inferInstance, G, rfl, by simp, hdef, hirr, hlink, hC⟩
  | succ t ih =>
    intro V _ _ G hlink hirr hC hg hdef
    have hne : ∃ a, G.outDegree a < k := by
      by_contra hcon
      push_neg at hcon
      have h0 : G.deficiency k = 0 := (G.deficiency_eq_zero_iff k).mpr hcon
      omega
    obtain ⟨a, ha⟩ := hne
    obtain ⟨x, y, hxy, hx, hy⟩ := exists_adj_of_isLinked hlink ha
    obtain ⟨hcard1, -, -, hdef1, hirr1⟩ := splitVertex_props G k hx hy
    have hgirth1 : (G.splitVertex x y).girth = G.girth :=
      splitVertex_girth G hxy hirr hC hg
    have hlink1 : (G.splitVertex x y).IsLinked k :=
      isLinked_splitVertex G k hlink hx hy
    have hC1 : (G.splitVertex x y).HasCycleOfLength (G.splitVertex x y).girth := by
      rw [hgirth1]
      obtain ⟨f, hinj, hadj⟩ := hC
      exact ⟨fun i => Sum.inl (f i), Sum.inl_injective.comp hinj,
        fun i => splitVertex_adj_inl_inl.mpr (hadj i)⟩
    have hdef1' : (G.splitVertex x y).deficiency k = t + 1 := by omega
    obtain ⟨W, hFW, hNW, H, hgH, hcardW, hdefH, hirrH, hlinkH, hCH⟩ :=
      ih (V ⊕ Unit) (G.splitVertex x y) hlink1 (hirr1 hirr) hC1
        (by rw [hgirth1]; exact hg) hdef1'
    exact ⟨W, hFW, hNW, H, by rw [hgH, hgirth1], by omega, hdefH, hirrH, hlinkH, hCH⟩

/-- hred 的图部分（第十九棒步 2）：任意亏量 `t` 时 Claim 2 组装出归约图
`H` + 唯一亏点 `u₀`（出度条件、girth 不变、card 关系、无环继承）。
`t = 0` 走 `deleteArcs_t0`；`t ≥ 1` 时迭代分裂至亏量 1（`hred_iterate_split`），
再由 `deficiency_eq_one_unique` 取 `u₀`。 -/
public theorem hred_graph_of_deficiency {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (k : ℕ) (hk : 2 ≤ k)
    (hg : 2 * k - 1 ≤ G.girth)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hlink : G.IsLinked k)
    (hC : G.HasCycleOfLength G.girth) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : Digraph W) (u₀ : W),
      (∀ v, v ≠ u₀ → k ≤ H.outDegree v) ∧ H.outDegree u₀ = k - 1
      ∧ H.girth = G.girth
      ∧ (Fintype.card W = Fintype.card V + G.deficiency k - 1
        ∨ (G.deficiency k = 0 ∧ Fintype.card W = Fintype.card V))
      ∧ (∀ v, ¬ H.Adj v v) := by
  have hg2 : 2 ≤ G.girth := by omega
  rcases Nat.eq_zero_or_pos (G.deficiency k) with ht0 | htpos
  · obtain ⟨G₀, u₀, hirr0, hgirth, -, hdeg0, -, hdeg_ge, -⟩ :=
      deleteArcs_t0 G k hk hirr hC hg2 ht0
    exact ⟨V, inferInstance, inferInstance, G₀, u₀, hdeg_ge, hdeg0, hgirth,
      Or.inr ⟨ht0, rfl⟩, hirr0⟩
  · obtain ⟨t, ht⟩ : ∃ t, G.deficiency k = t + 1 := ⟨G.deficiency k - 1, by omega⟩
    obtain ⟨W, hFW, hNW, H, hgH, hcardW, hdefH, hirrH, -, -⟩ :=
      hred_iterate_split k t V G hlink hirr hC hg2 ht
    obtain ⟨u₀, hdeg0, hdeg_ge⟩ := deficiency_eq_one_unique H k hdefH
    refine ⟨W, hFW, hNW, H, u₀, hdeg_ge, hdeg0, hgH, Or.inl ?_, hirrH⟩
    omega

/-- `hn_H` 条件消去（第十九棒步 3）：归约图上每点出度 ≥ k−1（`u₀` 处恰
`k−1`、其余 ≥ k）⟹ `t(H,k−1) = 0`，全局 M(k−1) 假设（外层 k 归纳供）
即给 `(k−1)*(girth−1)+1 ≤ card W`。`hu0_H`/`hmin_H` 不在本引理内——
前者需 ε 重算，后者需 χ-强归纳。

M2 第二十棒接口对齐：hM 加无环假设 `(∀ v, ¬ J.Adj v v)`（外层归纳的 IH
只对无环图供 M(r)，与 `isLinked_of_counterexample` 的转换核一致），新参
`hirrH` 在应用点供 H 的无环性；证明体除该应用点外零改动。 -/
public theorem hnH_of_outer_induction {W : Type} [Fintype W] [Nonempty W]
    (H : Digraph W) (k : ℕ) (hk : 2 ≤ k)
    (hgH : 2 * k - 1 ≤ H.girth) (u₀ : W)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ H.outDegree v) (hdeg0 : H.outDegree u₀ = k - 1)
    (hirrH : ∀ v, ¬ H.Adj v v)
    (hM : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X) (r : ℕ),
      1 ≤ r → r < k → (∀ v, 1 ≤ J.outDegree v) → (∀ v, ¬ J.Adj v v) →
      2 * r - 1 ≤ J.girth →
      r * (J.girth - 1) + 1 ≤ Fintype.card X + J.deficiency r) :
    (k - 1) * (H.girth - 1) + 1 ≤ Fintype.card W := by
  have hdeg1 : ∀ v, k - 1 ≤ H.outDegree v := by
    intro v
    by_cases hv : v = u₀
    · subst hv
      omega
    · have h := hdeg v hv
      omega
  have hδ : ∀ v, 1 ≤ H.outDegree v := by
    intro v
    have h := hdeg1 v
    omega
  have hdef0 : H.deficiency (k - 1) = 0 :=
    (H.deficiency_eq_zero_iff (k - 1)).mpr hdeg1
  have hM' := hM W H (k - 1) (by omega) (by omega) hδ hirrH (by omega)
  omega

/-- Shen 2000, Theorem 8.5（k≤4 的情形；陈述自 Girth.lean 移入，加
`(hk : 2 ≤ k)` `(hk4 : k ≤ 4)`；`hδ` 不用，删去）。

M2 第十五棒：原 `hred` 存在量词黑箱已删除，归约图 `H` + 唯一亏点 `u₀`
改为显式参数。Claim 2 能供的图部分（出度条件、girth 不变、card 关系、
无环）不再是假设——`t ≤ 1` 时由 `hred_graph_of_deficiency_le_one` 供，
`t ≥ 2` 时由迭代分裂供（待 Claim 1）。仍留作显式假设的两项（Claim 2
供不了）：`hnH`（M(k−1) 界，需外层 k 归纳）、`hminH`（需 χ-强归纳）；
`hu0H` 已由 ε threading 消去（M2 第二十二棒）。两分支由
`shen_theorem85_of_setup` + χ 关系算术得。 -/
public theorem shen_theorem85 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) (k : ℕ)
    (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) (u₀ : W)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ H.outDegree v) (hdeg0 : H.outDegree u₀ = k - 1)
    (hgH : H.girth = G.girth)
    (hnH : (k - 1) * (H.girth - 1) + 1 ≤ Fintype.card W)
    (hirrH : ∀ v, ¬ H.Adj v v)
    (hminH : ∀ u, ∀ i, 1 ≤ i → i ≤ H.girth - 1 →
      (((H.inducedSubgraph (Ball H u i \ {u})).deficiency k = 0 →
        (Ball H u i \ {u}).card ≥ k * (H.girth - 1) + 1)
      ∧ (1 ≤ (H.inducedSubgraph (Ball H u i \ {u})).deficiency k →
        (Ball H u i \ {u}).card ≥
          k * (H.girth - 1) + 2 - (H.inducedSubgraph (Ball H u i \ {u})).deficiency k)))
    (hcard : Fintype.card W = Fintype.card V + G.deficiency k - 1
      ∨ (G.deficiency k = 0 ∧ Fintype.card W = Fintype.card V)) :
    (G.deficiency k = 0 → Fintype.card V ≥ k * (G.girth - 1) + 1) ∧
      (1 ≤ G.deficiency k → Fintype.card V ≥ k * (G.girth - 1) + 2 - G.deficiency k) := by
  have hbound := shen_theorem85_of_setup H k hk hk4 u₀ (by rw [hgH]; exact hg) hnH hirrH
    hdeg hdeg0 hminH
  rw [hgH] at hbound
  constructor
  · intro ht0
    rcases hcard with h | ⟨-, hW⟩
    · have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
    · omega
  · intro ht1
    rcases hcard with h | ⟨ht0, -⟩
    · omega
    · omega

/-- M(k) 的归约组装（M2 第二十棒步 2）：显式归约图 H/u₀ + 归约性质 +
hminH + 一般形归纳假设 hM ⟹ M(k) 对 G。hnH 由 `hnH_of_outer_induction`
（把 M(k−1) 喂给它）供；再调 `shen_theorem85` 两分支，omega 收尾。
`hu0H` 已由 ε threading 消去（M2 第二十二棒）。 -/
public theorem shen_M_of_reduction {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) (u₀ : W)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ H.outDegree v) (hdeg0 : H.outDegree u₀ = k - 1)
    (hgH : H.girth = G.girth)
    (hirrH : ∀ v, ¬ H.Adj v v)
    (hminH : ∀ u, ∀ i, 1 ≤ i → i ≤ H.girth - 1 →
      (((H.inducedSubgraph (Ball H u i \ {u})).deficiency k = 0 →
        (Ball H u i \ {u}).card ≥ k * (H.girth - 1) + 1)
      ∧ (1 ≤ (H.inducedSubgraph (Ball H u i \ {u})).deficiency k →
        (Ball H u i \ {u}).card ≥
          k * (H.girth - 1) + 2 - (H.inducedSubgraph (Ball H u i \ {u})).deficiency k)))
    (hcard : Fintype.card W = Fintype.card V + G.deficiency k - 1
      ∨ (G.deficiency k = 0 ∧ Fintype.card W = Fintype.card V))
    (hM : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X) (r : ℕ),
      1 ≤ r → r < k → (∀ v, 1 ≤ J.outDegree v) → (∀ v, ¬ J.Adj v v) →
      2 * r - 1 ≤ J.girth →
      r * (J.girth - 1) + 1 ≤ Fintype.card X + J.deficiency r) :
    k * (G.girth - 1) + 1 ≤ Fintype.card V + G.deficiency k := by
  have hgH' : 2 * k - 1 ≤ H.girth := by rw [hgH]; exact hg
  have hnH := hnH_of_outer_induction H k hk hgH' u₀ hdeg hdeg0 hirrH hM
  have h85 := shen_theorem85 G k hk hk4 hg W H u₀ hdeg hdeg0 hgH hnH hirrH hminH hcard
  rcases Nat.eq_zero_or_pos (G.deficiency k) with ht0 | htpos
  · have h1 := h85.1 ht0
    omega
  · have h2 := h85.2 htpos
    omega

/-- 一般形归纳假设转 Finset 形（M2 第二十棒步 3 的转换核）：`isLinked_of_counterexample`
要的 hM 只对非空汇 C 用，故转换只须对 `Nonempty ↥S` 的 S 供——这正是
第十八棒接口修正后 hM 的形式（无 Nonempty guard 的原形式在 S=∅ 时恒假）。 -/
public theorem hM_finset_of_hM {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hM : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X) (r : ℕ),
      1 ≤ r → r < k → (∀ v, 1 ≤ J.outDegree v) → (∀ v, ¬ J.Adj v v) →
      2 * r - 1 ≤ J.girth →
      r * (J.girth - 1) + 1 ≤ Fintype.card X + J.deficiency r) :
    ∀ (S : Finset V) [Nonempty ↥S] (r : ℕ),
      1 ≤ r → r < k →
      (∀ a : ↥S, 1 ≤ (G.inducedSubgraph S).outDegree a) →
      2 * r - 1 ≤ (G.inducedSubgraph S).girth →
      r * ((G.inducedSubgraph S).girth - 1) + 1 ≤ S.card + (G.inducedSubgraph S).deficiency r := by
  intro S hS r hr1 hrk hδ' hg'
  haveI := hS
  have h := hM ↥S (G.inducedSubgraph S) r hr1 hrk hδ'
    (fun a => inducedSubgraph_irrefl (S := S) hirr a) hg'
  rwa [Fintype.card_coe] at h

/-- 外层 k 归纳步（M2 第二十棒步 3）：一般形归纳假设 hM（一切 r<k 的 M(r)，带
无环假设）+ 反设 + Claim 1（IsLinked）+ hred 归约图 + 黑箱 hhmin ⟹ M(k)。
`hhu0` 已由 ε threading 消去（M2 第二十二棒：全称 hhu0 为假，hu0 不靠证、
靠 ε 携带——见里程碑 21 判定）。黑箱 hhmin 的全称形式只以前件（出度条件 +
girth 相等 + card 关系 + 无环）约束 H；χ-强归纳棒核定该形式是否足够——
若需加构造性前提（如 H 由 hred 迭代分裂得），相应收紧此处黑箱假设。 -/
public theorem shen_M_step {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hδ : ∀ v, 1 ≤ G.outDegree v)
    (hM : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X) (r : ℕ),
      1 ≤ r → r < k → (∀ v, 1 ≤ J.outDegree v) → (∀ v, ¬ J.Adj v v) →
      2 * r - 1 ≤ J.girth →
      r * (J.girth - 1) + 1 ≤ Fintype.card X + J.deficiency r)
    (hhmin : ∀ (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) (u₀ : W),
      (∀ v, v ≠ u₀ → k ≤ H.outDegree v) → H.outDegree u₀ = k - 1 →
      H.girth = G.girth →
      (Fintype.card W = Fintype.card V + G.deficiency k - 1
        ∨ (G.deficiency k = 0 ∧ Fintype.card W = Fintype.card V)) →
      (∀ v, ¬ H.Adj v v) →
      ∀ u, ∀ i, 1 ≤ i → i ≤ H.girth - 1 →
      (((H.inducedSubgraph (Ball H u i \ {u})).deficiency k = 0 →
        (Ball H u i \ {u}).card ≥ k * (H.girth - 1) + 1)
      ∧ (1 ≤ (H.inducedSubgraph (Ball H u i \ {u})).deficiency k →
        (Ball H u i \ {u}).card ≥
          k * (H.girth - 1) + 2 - (H.inducedSubgraph (Ball H u i \ {u})).deficiency k))) :
    k * (G.girth - 1) + 1 ≤ Fintype.card V + G.deficiency k := by
  by_contra hcon
  push_neg at hcon
  have hcontra : Fintype.card V + G.deficiency k < k * (G.girth - 1) + 2 := by omega
  have hMfin := hM_finset_of_hM G k hirr hM
  have hlink := isLinked_of_counterexample G hk hirr hδ hg hMfin hcontra
  have hC : G.HasCycleOfLength G.girth := by
    have hne : {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ}.Nonempty := by
      by_contra hcon2
      have hempty : {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun _ hx => hcon2 ⟨_, hx⟩)
      have h0 : G.girth = 0 := by
        unfold Digraph.girth
        rw [hempty, Nat.sInf_empty]
      omega
    exact (Nat.sInf_mem hne).2
  obtain ⟨W, hFW, hNW, H, u₀, hdeg, hdeg0, hgH, hcard, hirrH⟩ :=
    hred_graph_of_deficiency G k hk hg hirr hlink hC
  have hminH := @hhmin W hFW hNW H u₀ hdeg hdeg0 hgH hcard hirrH
  have hMk := @shen_M_of_reduction V _ _ G k hk hk4 hg W hFW hNW H u₀ hdeg hdeg0 hgH
    hirrH hminH hcard hM
  omega

/-- 外层 k 强归纳组装（M2 第二十棒步 3）：一切 k ≤ 4 的 M(k)，模黑箱 hhmin。
`hhu0` 已由 ε threading 消去（M2 第二十二棒）。
k=1 基例：`girth_le_card_of_forall_one_le_outDegree` 给 girth ≤ n，即
`1*(g−1)+1 ≤ n + t(G,1)`；k≥2 调 `shen_M_step`，IH 供一般形 hM。 -/
public theorem shen_M_all
    (hhmin : ∀ (k : ℕ), 2 ≤ k → k ≤ 4 → ∀ (V : Type) [Fintype V] [Nonempty V]
      (G : Digraph V) (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) (u₀ : W),
      (∀ v, v ≠ u₀ → k ≤ H.outDegree v) → H.outDegree u₀ = k - 1 →
      H.girth = G.girth →
      (Fintype.card W = Fintype.card V + G.deficiency k - 1
        ∨ (G.deficiency k = 0 ∧ Fintype.card W = Fintype.card V)) →
      (∀ v, ¬ H.Adj v v) →
      ∀ u, ∀ i, 1 ≤ i → i ≤ H.girth - 1 →
      (((H.inducedSubgraph (Ball H u i \ {u})).deficiency k = 0 →
        (Ball H u i \ {u}).card ≥ k * (H.girth - 1) + 1)
      ∧ (1 ≤ (H.inducedSubgraph (Ball H u i \ {u})).deficiency k →
        (Ball H u i \ {u}).card ≥
          k * (H.girth - 1) + 2 - (H.inducedSubgraph (Ball H u i \ {u})).deficiency k))) :
    ∀ (k : ℕ), 1 ≤ k → k ≤ 4 → ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ v, 1 ≤ G.outDegree v) → 2 * k - 1 ≤ G.girth → (∀ v, ¬ G.Adj v v) →
      k * (G.girth - 1) + 1 ≤ Fintype.card V + G.deficiency k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hk4 V _ _ G hδ hg hirr
    rcases Nat.lt_or_ge k 2 with hklt | hk2
    · have hkeq : k = 1 := by omega
      subst hkeq
      have hg1 := girth_le_card_of_forall_one_le_outDegree (G := G) hirr hδ
      have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
    · have hM : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X) (r : ℕ),
          1 ≤ r → r < k → (∀ v, 1 ≤ J.outDegree v) → (∀ v, ¬ J.Adj v v) →
          2 * r - 1 ≤ J.girth →
          r * (J.girth - 1) + 1 ≤ Fintype.card X + J.deficiency r := by
        intro X _ _ J r hr1 hrk hδJ hirrJ hgJ
        exact ih r hrk hr1 (by omega) X J hδJ hgJ hirrJ
      exact shen_M_step G k hk2 hk4 hg hirr hδ hM (hhmin k hk2 hk4 V G)

/-- Theorem 8.5 t=1 核心 χ 版（M2 第二十四棒，第 3 步；二十六棒：`hmin_inner`
已删，改取外层归纳 Finset 形 `hMfin` 下传）：`hmin` 由 `hChi` +
`hMfin` 代替；调 `cases_close_chi`。其余证明体逐字相同。 -/
public theorem shen_theorem85_of_setup_chi {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4) (u₀ : V)
    (hg : 2 * k - 1 ≤ G.girth)
    (hn : (k - 1) * (G.girth - 1) + 1 ≤ Fintype.card V)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1)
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
  by_contra hcon
  push_neg at hcon
  have hnle : Fintype.card V ≤ k * (G.girth - 1) := by omega
  have hnoarc := hnoarc_of_girth (G := G) hirr
  have hclose := cases_close_chi (G := G) (u₀ := u₀) k hk hk4 hg hn hnle hirr hdeg hdeg0
    hnoarc hChi hMfin
  omega

/-- Shen 2000, Theorem 8.5 χ 版（M2 第二十四棒，第 3 步；二十六棒：`hminH_inner`
已删，改取外层归纳 Finset 形 `hMfinH` 下传）：`hminH` 由 `hChiH` +
`hMfinH` 代替；调 `shen_theorem85_of_setup_chi`。其余证明体逐字相同。 -/
public theorem shen_theorem85_chi {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) (k : ℕ)
    (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) (u₀ : W)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ H.outDegree v) (hdeg0 : H.outDegree u₀ = k - 1)
    (hgH : H.girth = G.girth)
    (hnH : (k - 1) * (H.girth - 1) + 1 ≤ Fintype.card W)
    (hirrH : ∀ v, ¬ H.Adj v v)
    (hChiH : ∀ (S : Finset W) [Nonempty ↥S],
      (∀ v, 1 ≤ (H.inducedSubgraph S).outDegree v) →
      2 * k - 1 ≤ (H.inducedSubgraph S).girth →
      (∀ v, ¬ (H.inducedSubgraph S).Adj v v) →
      S.card + (H.inducedSubgraph S).deficiency k < Fintype.card W + H.deficiency k →
      ((H.inducedSubgraph S).deficiency k = 0 →
        S.card ≥ k * ((H.inducedSubgraph S).girth - 1) + 1) ∧
      (1 ≤ (H.inducedSubgraph S).deficiency k →
        S.card ≥ k * ((H.inducedSubgraph S).girth - 1) + 2 - (H.inducedSubgraph S).deficiency k))
    (hMfinH : ∀ (S : Finset W) [Nonempty ↥S] (r : ℕ),
      1 ≤ r → r < k →
      (∀ a : ↥S, 1 ≤ (H.inducedSubgraph S).outDegree a) →
      2 * r - 1 ≤ (H.inducedSubgraph S).girth →
      r * ((H.inducedSubgraph S).girth - 1) + 1 ≤
        S.card + (H.inducedSubgraph S).deficiency r)
    (hcard : Fintype.card W = Fintype.card V + G.deficiency k - 1
      ∨ (G.deficiency k = 0 ∧ Fintype.card W = Fintype.card V)) :
    (G.deficiency k = 0 → Fintype.card V ≥ k * (G.girth - 1) + 1) ∧
      (1 ≤ G.deficiency k → Fintype.card V ≥ k * (G.girth - 1) + 2 - G.deficiency k) := by
  have hbound := shen_theorem85_of_setup_chi H k hk hk4 u₀ (by rw [hgH]; exact hg) hnH hirrH
    hdeg hdeg0 hChiH hMfinH
  rw [hgH] at hbound
  constructor
  · intro ht0
    rcases hcard with h | ⟨-, hW⟩
    · have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
    · omega
  · intro ht1
    rcases hcard with h | ⟨ht0, -⟩
    · omega
    · omega

/-- M(k) 归约组装 χ 版（M2 第二十四棒，第 3 步；二十六棒：`hminH_inner` 已删，
`hMfinH` 由 `hM_finset_of_hM H k hirrH hM` 现供）：`hminH` 由 `hChiH` +
`hMfinH` 代替；调 `shen_theorem85_chi`。其余证明体逐字相同。 -/
public theorem shen_M_of_reduction_chi {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (W : Type) [Fintype W] [Nonempty W] (H : Digraph W) (u₀ : W)
    (hdeg : ∀ v, v ≠ u₀ → k ≤ H.outDegree v) (hdeg0 : H.outDegree u₀ = k - 1)
    (hgH : H.girth = G.girth)
    (hirrH : ∀ v, ¬ H.Adj v v)
    (hChiH : ∀ (S : Finset W) [Nonempty ↥S],
      (∀ v, 1 ≤ (H.inducedSubgraph S).outDegree v) →
      2 * k - 1 ≤ (H.inducedSubgraph S).girth →
      (∀ v, ¬ (H.inducedSubgraph S).Adj v v) →
      S.card + (H.inducedSubgraph S).deficiency k < Fintype.card W + H.deficiency k →
      ((H.inducedSubgraph S).deficiency k = 0 →
        S.card ≥ k * ((H.inducedSubgraph S).girth - 1) + 1) ∧
      (1 ≤ (H.inducedSubgraph S).deficiency k →
        S.card ≥ k * ((H.inducedSubgraph S).girth - 1) + 2 - (H.inducedSubgraph S).deficiency k))
    (hcard : Fintype.card W = Fintype.card V + G.deficiency k - 1
      ∨ (G.deficiency k = 0 ∧ Fintype.card W = Fintype.card V))
    (hM : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X) (r : ℕ),
      1 ≤ r → r < k → (∀ v, 1 ≤ J.outDegree v) → (∀ v, ¬ J.Adj v v) →
      2 * r - 1 ≤ J.girth →
      r * (J.girth - 1) + 1 ≤ Fintype.card X + J.deficiency r) :
    k * (G.girth - 1) + 1 ≤ Fintype.card V + G.deficiency k := by
  have hgH' : 2 * k - 1 ≤ H.girth := by rw [hgH]; exact hg
  have hnH := hnH_of_outer_induction H k hk hgH' u₀ hdeg hdeg0 hirrH hM
  have hMfinH := hM_finset_of_hM H k hirrH hM
  have h85 := shen_theorem85_chi G k hk hk4 hg W H u₀ hdeg hdeg0 hgH hnH hirrH hChiH hMfinH hcard
  rcases Nat.eq_zero_or_pos (G.deficiency k) with ht0 | htpos
  · have h1 := h85.1 ht0
    omega
  · have h2 := h85.2 htpos
    omega

/-- 唯一亏点时亏量恰为 1（M2 第二十四棒，第 3 步的辅助引理）：`u₀` 处出度 `k−1`、
其余点出度 `≥ k`，则 `t(G,k) = 1`。证法：亏量和中 `u₀` 一项为 1、其余项为 0。 -/
public theorem deficiency_eq_one_of_unique {V : Type} [Fintype V] (G : Digraph V) (k : ℕ)
    (hk : 1 ≤ k) (u₀ : V) (hdeg : ∀ v, v ≠ u₀ → k ≤ G.outDegree v)
    (hdeg0 : G.outDegree u₀ = k - 1) :
    G.deficiency k = 1 := by
  unfold Digraph.deficiency
  have hrest : ∑ v ∈ Finset.univ.erase u₀, (k - G.outDegree v) = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun v _ => Nat.zero_le _)]
    intro v hv
    have hne : v ≠ u₀ := (Finset.mem_erase.mp hv).1
    have h := hdeg v hne
    omega
  have hsplit : (k - G.outDegree u₀)
      + ∑ v ∈ Finset.univ.erase u₀, (k - G.outDegree v)
      = ∑ v, (k - G.outDegree v) :=
    Finset.add_sum_erase Finset.univ (fun v => k - G.outDegree v)
      (Finset.mem_univ u₀)
  rw [← hsplit, hrest, hdeg0]
  omega

/-- 全集上的诱导子图亏量不变（M2 第二十四棒，第 3 步的辅助引理）：χ-字典序论证中
排除 `S = univ` 的情形用（此时 `χ(J) = χ(H)`，与 `χ(J) < χ(H)` 矛盾）。 -/
public theorem deficiency_induced_univ {W : Type} [Fintype W] (H : Digraph W) (k : ℕ) :
    (H.inducedSubgraph Finset.univ).deficiency k = H.deficiency k := by
  unfold Digraph.deficiency
  calc ∑ a : ↥(Finset.univ : Finset W),
          (k - (H.inducedSubgraph Finset.univ).outDegree a)
      = ∑ a : ↥(Finset.univ : Finset W), (k - H.outDegree (a : W)) := by
        apply Finset.sum_congr rfl
        intro a _
        have h1 : (H.inducedSubgraph Finset.univ).outDegree a = H.outDegree (a : W) := by
          have h := outDegree_induced_eq (G := H) Finset.univ a.2
          have h2 : (⟨a.1, a.2⟩ : ↥(Finset.univ : Finset W)) = a := rfl
          rw [h2] at h
          rw [h, outDegree_eq_card_filter]
          congr 1
          ext w
          simp
        rw [h1]
    _ = ∑ v ∈ Finset.univ, (k - H.outDegree v) :=
        Finset.sum_coe_sort Finset.univ (fun v => k - H.outDegree v)
    _ = ∑ v, (k - H.outDegree v) := by rfl

/-- 外层 k 归纳步 χ 版（M2 第二十四棒，第 3 步；二十六棒：`hmin_inner` 已删，
角落分支由 `hM` 经 `hM_finset_of_hM` 下传的 `hMfin` 供）：`shen_M_step` 的
`hhmin` 黑箱由 χ-强归纳假设 `hChi`（字典序 `(χ, n)`：`χ(J) < χ(G)`，或
`χ(J) = χ(G)` 且 `|J| < |G|`）代替。`hChiH` 的导出：归约图 `H` 的亏量为 1
（`deficiency_eq_one_of_unique`），故 `χ(H) = χ(G)`（`t≥1`）或 `χ(G)+1`（`t=0`）；
`χ(J) < χ(H)` 时前者直接得第一分量，后者若 `χ(J) = χ(G)` 则 `S ≠ univ`（否则
`deficiency_induced_univ` 给 `χ(J) = χ(H)`），故 `|S| < |G|` 得第二分量。 -/
public theorem shen_M_step_chi {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (k : ℕ) (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hg : 2 * k - 1 ≤ G.girth)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hδ : ∀ v, 1 ≤ G.outDegree v)
    (hM : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X) (r : ℕ),
      1 ≤ r → r < k → (∀ v, 1 ≤ J.outDegree v) → (∀ v, ¬ J.Adj v v) →
      2 * r - 1 ≤ J.girth →
      r * (J.girth - 1) + 1 ≤ Fintype.card X + J.deficiency r)
    (hChi : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X),
      (∀ v, 1 ≤ J.outDegree v) → 2 * k - 1 ≤ J.girth → (∀ v, ¬ J.Adj v v) →
      (Fintype.card X + J.deficiency k < Fintype.card V + G.deficiency k
        ∨ (Fintype.card X + J.deficiency k = Fintype.card V + G.deficiency k
          ∧ Fintype.card X < Fintype.card V)) →
      (J.deficiency k = 0 → Fintype.card X ≥ k * (J.girth - 1) + 1) ∧
      (1 ≤ J.deficiency k → Fintype.card X ≥ k * (J.girth - 1) + 2 - J.deficiency k)) :
    k * (G.girth - 1) + 1 ≤ Fintype.card V + G.deficiency k := by
  by_contra hcon
  push_neg at hcon
  have hcontra : Fintype.card V + G.deficiency k < k * (G.girth - 1) + 2 := by omega
  have hMfin := hM_finset_of_hM G k hirr hM
  have hlink := isLinked_of_counterexample G hk hirr hδ hg hMfin hcontra
  have hC : G.HasCycleOfLength G.girth := by
    have hne : {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ}.Nonempty := by
      by_contra hcon2
      have hempty : {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun _ hx => hcon2 ⟨_, hx⟩)
      have h0 : G.girth = 0 := by
        unfold Digraph.girth
        rw [hempty, Nat.sInf_empty]
      omega
    exact (Nat.sInf_mem hne).2
  obtain ⟨W, hFW, hNW, H, u₀, hdeg, hdeg0, hgH, hcard, hirrH⟩ :=
    hred_graph_of_deficiency G k hk hg hirr hlink hC
  have hdefH : H.deficiency k = 1 :=
    deficiency_eq_one_of_unique H k (by omega) u₀ hdeg hdeg0
  have hChiH : ∀ (S : Finset W) [Nonempty ↥S],
      (∀ v, 1 ≤ (H.inducedSubgraph S).outDegree v) →
      2 * k - 1 ≤ (H.inducedSubgraph S).girth →
      (∀ v, ¬ (H.inducedSubgraph S).Adj v v) →
      S.card + (H.inducedSubgraph S).deficiency k < Fintype.card W + H.deficiency k →
      (((H.inducedSubgraph S).deficiency k = 0 →
        S.card ≥ k * ((H.inducedSubgraph S).girth - 1) + 1) ∧
      (1 ≤ (H.inducedSubgraph S).deficiency k →
        S.card ≥ k * ((H.inducedSubgraph S).girth - 1) + 2 - (H.inducedSubgraph S).deficiency k)) := by
    intro S hS hδS hgS hirrS hlt
    haveI := hS
    have hcardpos : 1 ≤ Fintype.card V := Fintype.card_pos
    have hlex : Fintype.card ↥S + (H.inducedSubgraph S).deficiency k
          < Fintype.card V + G.deficiency k
        ∨ (Fintype.card ↥S + (H.inducedSubgraph S).deficiency k
            = Fintype.card V + G.deficiency k
          ∧ Fintype.card ↥S < Fintype.card V) := by
      rw [Fintype.card_coe]
      rcases hcard with hcard1 | ⟨ht0, hcard0⟩
      · left
        omega
      · by_cases hlt2 : S.card + (H.inducedSubgraph S).deficiency k
            < Fintype.card V + G.deficiency k
        · exact Or.inl hlt2
        · right
          have heq : S.card + (H.inducedSubgraph S).deficiency k
              = Fintype.card V + G.deficiency k := by omega
          refine ⟨heq, ?_⟩
          by_contra hnotlt
          push_neg at hnotlt
          have hScard : S.card ≤ Fintype.card W := Finset.card_le_univ S
          have hSeq : S = Finset.univ := by
            apply Finset.eq_univ_of_card
            omega
          have hdefS : (H.inducedSubgraph S).deficiency k = 1 := by
            rw [hSeq, deficiency_induced_univ]
            exact hdefH
          omega
    have h := hChi ↥S (H.inducedSubgraph S) hδS hgS hirrS hlex
    rwa [Fintype.card_coe] at h
  have hMk := @shen_M_of_reduction_chi V _ _ G k hk hk4 hg W hFW hNW H u₀ hdeg hdeg0 hgH
    hirrH hChiH hcard hM
  omega

/-- χ-字典序强归纳（M2 第二十四棒，第 3 步；二十六棒：`hmin_inner` 已删，
角落分支由 `hM` 经 `hM_finset_of_hM` 下传的 `hMfin` 供）：对固定 k（`2 ≤ k ≤ 4`）
与外层 k 归纳假设 `hM`，Theorem 8.5 的加强两分支形式对一切图成立——归纳测度为
字典序 `(χ(G), |G|)`，其中 `χ(G) = |G| + t(G,k)`（外层 χ 强归纳、内层点数强归纳）。
归纳步：反设两分支其一失败得 `χ(G) < k(g−1)+2`，Claim 1 + 归约图 H
（`χ(H) = χ(G)` 或 `χ(G)+1`、`t(H)=1`），`hChiH` 由归纳假设供（`χ(J) < χ(H)`
时：`χ(J) < χ(G)` 走外层 IH；`χ(J) = χ(G)` 只在 `t=0` 时可能，此时 `S ≠ univ`
故 `|S| < |G|` 走内层 IH），调 `shen_theorem85_chi` 得两分支、矛盾。 -/
public theorem shen_M_chi_ind {k : ℕ} (hk : 2 ≤ k) (hk4 : k ≤ 4)
    (hM : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X) (r : ℕ),
      1 ≤ r → r < k → (∀ v, 1 ≤ J.outDegree v) → (∀ v, ¬ J.Adj v v) →
      2 * r - 1 ≤ J.girth →
      r * (J.girth - 1) + 1 ≤ Fintype.card X + J.deficiency r) :
    ∀ (m n : ℕ) (V : Type) [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ v, 1 ≤ G.outDegree v) → 2 * k - 1 ≤ G.girth → (∀ v, ¬ G.Adj v v) →
      Fintype.card V + G.deficiency k = m → Fintype.card V = n →
      (G.deficiency k = 0 → Fintype.card V ≥ k * (G.girth - 1) + 1) ∧
      (1 ≤ G.deficiency k → Fintype.card V ≥ k * (G.girth - 1) + 2 - G.deficiency k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro V _ _ G hδ hg hirr hm hn
      by_contra hcon
      rw [not_and_or] at hcon
      have hcontra : Fintype.card V + G.deficiency k < k * (G.girth - 1) + 2 := by
        rcases hcon with h1 | h2
        · rw [not_imp] at h1
          obtain ⟨ht0, hnlt⟩ := h1
          omega
        · rw [not_imp] at h2
          obtain ⟨ht1, hnlt⟩ := h2
          omega
      have hMfin := hM_finset_of_hM G k hirr hM
      have hlink := isLinked_of_counterexample G hk hirr hδ hg hMfin hcontra
      have hC : G.HasCycleOfLength G.girth := by
        have hne : {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ}.Nonempty := by
          by_contra hcon2
          have hempty : {ℓ | 2 ≤ ℓ ∧ G.HasCycleOfLength ℓ} = ∅ :=
            Set.eq_empty_of_forall_notMem (fun _ hx => hcon2 ⟨_, hx⟩)
          have h0 : G.girth = 0 := by
            unfold Digraph.girth
            rw [hempty, Nat.sInf_empty]
          omega
        exact (Nat.sInf_mem hne).2
      obtain ⟨W, hFW, hNW, H, u₀, hdeg, hdeg0, hgH, hcard, hirrH⟩ :=
        hred_graph_of_deficiency G k hk hg hirr hlink hC
      have hdefH : H.deficiency k = 1 :=
        deficiency_eq_one_of_unique H k (by omega) u₀ hdeg hdeg0
      have hChiH : ∀ (S : Finset W) [Nonempty ↥S],
          (∀ v, 1 ≤ (H.inducedSubgraph S).outDegree v) →
          2 * k - 1 ≤ (H.inducedSubgraph S).girth →
          (∀ v, ¬ (H.inducedSubgraph S).Adj v v) →
          S.card + (H.inducedSubgraph S).deficiency k < Fintype.card W + H.deficiency k →
          (((H.inducedSubgraph S).deficiency k = 0 →
            S.card ≥ k * ((H.inducedSubgraph S).girth - 1) + 1) ∧
          (1 ≤ (H.inducedSubgraph S).deficiency k →
            S.card ≥ k * ((H.inducedSubgraph S).girth - 1) + 2 - (H.inducedSubgraph S).deficiency k)) := by
        intro S hS hδS hgS hirrS hlt
        haveI := hS
        have hcardpos : 1 ≤ Fintype.card V := Fintype.card_pos
        by_cases hltm : S.card + (H.inducedSubgraph S).deficiency k < m
        · have h := ihm _ hltm (S.card) ↥S (H.inducedSubgraph S) hδS hgS hirrS
            (by rw [Fintype.card_coe]) (by rw [Fintype.card_coe])
          rwa [Fintype.card_coe] at h
        · have heq : S.card + (H.inducedSubgraph S).deficiency k = m := by
            rcases hcard with hcard1 | ⟨ht0, hcard0⟩
            · exfalso
              omega
            · omega
          have hSlt : S.card < n := by
            by_contra hnotlt
            push_neg at hnotlt
            have hScard : S.card ≤ Fintype.card W := Finset.card_le_univ S
            rcases hcard with hcard1 | ⟨ht0, hcard0⟩
            · exfalso
              omega
            · have hSeq : S = Finset.univ := by
                apply Finset.eq_univ_of_card
                omega
              have hdefS : (H.inducedSubgraph S).deficiency k = 1 := by
                rw [hSeq, deficiency_induced_univ]
                exact hdefH
              omega
          have h := ihn _ hSlt ↥S (H.inducedSubgraph S) hδS hgS hirrS
            (by rw [Fintype.card_coe]; exact heq) (by rw [Fintype.card_coe])
          rwa [Fintype.card_coe] at h
      have hgH' : 2 * k - 1 ≤ H.girth := by rw [hgH]; exact hg
      have hnH := @hnH_of_outer_induction W hFW hNW H k hk hgH' u₀ hdeg hdeg0 hirrH hM
      have hMfinH := hM_finset_of_hM H k hirrH hM
      have h85 := @shen_theorem85_chi V _ _ G k hk hk4 hg W hFW hNW H u₀ hdeg hdeg0 hgH
        hnH hirrH hChiH hMfinH hcard
      rcases hcon with h1 | h2
      · rw [not_imp] at h1
        obtain ⟨ht0, hnlt⟩ := h1
        have hb := h85.1 ht0
        omega
      · rw [not_imp] at h2
        obtain ⟨ht1, hnlt⟩ := h2
        have hb := h85.2 ht1
        omega

/-- 外层 k 强归纳组装 χ 版（M2 第二十四棒，第 3 步；二十六棒：`hmin_inner`
黑箱已删尽——内球角落由外层归纳 M(k−1) 闭合，见进展-01.md 里程碑 26）：
一切 k ≤ 4 的 M(k)，无残余假设。k=1 基例如旧版；k≥2 时 `hChi`
由 χ-字典序强归纳 `shen_M_chi_ind` 供（一切图的加强两分支成立，故更小 `(χ, n)`
的图上成立），再调 `shen_M_step_chi`。 -/
public theorem shen_M_all_chi :
    ∀ (k : ℕ), 1 ≤ k → k ≤ 4 → ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V),
      (∀ v, 1 ≤ G.outDegree v) → 2 * k - 1 ≤ G.girth → (∀ v, ¬ G.Adj v v) →
      k * (G.girth - 1) + 1 ≤ Fintype.card V + G.deficiency k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hk4 V _ _ G hδ hg hirr
    rcases Nat.lt_or_ge k 2 with hklt | hk2
    · have hkeq : k = 1 := by omega
      subst hkeq
      have hg1 := girth_le_card_of_forall_one_le_outDegree (G := G) hirr hδ
      have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos
      omega
    · have hM : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X) (r : ℕ),
          1 ≤ r → r < k → (∀ v, 1 ≤ J.outDegree v) → (∀ v, ¬ J.Adj v v) →
          2 * r - 1 ≤ J.girth →
          r * (J.girth - 1) + 1 ≤ Fintype.card X + J.deficiency r := by
        intro X _ _ J r hr1 hrk hδJ hirrJ hgJ
        exact ih r hrk hr1 (by omega) X J hδJ hgJ hirrJ
      have hChi : ∀ (X : Type) [Fintype X] [Nonempty X] (J : Digraph X),
          (∀ v, 1 ≤ J.outDegree v) → 2 * k - 1 ≤ J.girth → (∀ v, ¬ J.Adj v v) →
          (Fintype.card X + J.deficiency k < Fintype.card V + G.deficiency k
            ∨ (Fintype.card X + J.deficiency k = Fintype.card V + G.deficiency k
              ∧ Fintype.card X < Fintype.card V)) →
          (J.deficiency k = 0 → Fintype.card X ≥ k * (J.girth - 1) + 1) ∧
          (1 ≤ J.deficiency k → Fintype.card X ≥ k * (J.girth - 1) + 2 - J.deficiency k) := by
        intro X _ _ J hδJ hgJ hirrJ _
        exact shen_M_chi_ind hk2 hk4 hM
          (Fintype.card X + J.deficiency k) (Fintype.card X) X J hδJ hgJ hirrJ rfl rfl
      exact shen_M_step_chi G k hk2 hk4 hg hirr hδ hM hChi

end Digraph

/-- Shen 2000, Corollary 8.6（k ≤ 4 版）：无环图上 `δ⁺(G) ≥ k` ⟹
`g ≤ max{⌈n/k⌉, 2k−2}`。陈述修正（M2 第二十七棒）：骨架缺 `hirr`（有环时
陈述为假：Z₅ 加环，δ⁺=2、girth=5、界=3）与 `k ≤ 4`（`shen_M_all_chi`
只到 4）；证明放此文件（Girth.lean 调 `shen_M_all_chi` 会成导入环，
与 `shen_theorem85` 同例），Girth.lean 的骨架 sorry 已删。 -/
public theorem shen_corollary86 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) (k : ℕ)
    (hk : 1 ≤ k) (hk4 : k ≤ 4) (hirr : ∀ v, ¬ G.Adj v v)
    (hδ : ∀ v, k ≤ G.outDegree v) :
    G.girth ≤ max ((Fintype.card V + k - 1) / k) (2 * k - 2) := by
  have hδ1 : ∀ v, 1 ≤ G.outDegree v := fun v => le_trans hk (hδ v)
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · -- k = 1：界退化为 max{n, 0} = n，girth ≤ n
    have hk1 : k = 1 := by omega
    subst hk1
    have hg := Digraph.girth_le_card_of_forall_one_le_outDegree (G := G) hirr hδ1
    simp only [Nat.add_sub_cancel, Nat.div_one]
    omega
  · -- k ≥ 2：girth ≤ 2k−2 时直接得；否则 M(k) + t=0 给 girth ≤ ⌈n/k⌉
    by_cases hg2 : 2 * k - 1 ≤ G.girth
    · have hM := Digraph.shen_M_all_chi k hk hk4 V G hδ1 hg2 hirr
      have ht0 : G.deficiency k = 0 := (Digraph.deficiency_eq_zero_iff G k).mpr hδ
      rw [ht0, Nat.add_zero] at hM
      have hg1 : 1 ≤ G.girth := by omega
      have hmul : G.girth * k ≤ Fintype.card V + k - 1 := by
        have hgk : G.girth * k = k * (G.girth - 1) + k := by
          -- 只改写左端第一个 G.girth（`rw [e]` 会连右端的 `G.girth - 1` 一起改）
          nth_rewrite 1 [← Nat.sub_add_cancel hg1]
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (G.girth - 1) k]
        rw [hgk]
        omega
      have hle : G.girth ≤ (Fintype.card V + k - 1) / k := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
        exact hmul
      exact le_max_of_le_left hle
    · have hle : G.girth ≤ 2 * k - 2 := by omega
      exact le_max_of_le_right hle

/-- Shen 2000, Theorem 8.1（k ≤ 4 大阶版）：无环图上 `δ⁺(G) ≥ k` 且
`n ≥ 2k²−3k+1` ⟹ `g ≤ ⌈n/k⌉`。原文（博士论文 §8.1）："Since n ≥ 2k²−3k+1,
2k−2 ≤ ⌈n/k⌉. By Corollary 8.6, g ≤ max{⌈n/k⌉, 2k−2} = ⌈n/k⌉."
注意：本定理只覆盖大阶情形；CH(4) 仍缺 n ≤ 20 的有限情形（见进展-01.md
M2 第二十八棒卡点），故 Statement.lean 的 `caccetta_haggkvist_four` 本棒不填。 -/
public theorem shen_theorem81 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) (k : ℕ)
    (hk : 1 ≤ k) (hk4 : k ≤ 4) (hirr : ∀ v, ¬ G.Adj v v)
    (hδ : ∀ v, k ≤ G.outDegree v)
    (hn : 2 * k ^ 2 - 3 * k + 1 ≤ Fintype.card V) :
    G.girth ≤ (Fintype.card V + k - 1) / k := by
  have hcor := shen_corollary86 G k hk hk4 hirr hδ
  have hmax : 2 * k - 2 ≤ (Fintype.card V + k - 1) / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    have h1 : (2 * k - 2) * k = 2 * k ^ 2 - 2 * k := by
      rw [tsub_mul, pow_two]
      congr 1
      ring
    rw [h1]
    omega
  rwa [max_eq_left hmax] at hcor
