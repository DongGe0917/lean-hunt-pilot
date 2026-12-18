module

public import CaccettaHaggkvist.Girth
public import CaccettaHaggkvist.Subgraph
public import CaccettaHaggkvist.Walk
public import Mathlib.Tactic

open Classical

/-!
# Shen 路线：Claim 2（顶点分裂 + t=1 归约）

Shen 2000, Theorem 8.5 证明中的 Claim 2（论文 §8.1 L5099–L5149）：
`A` 为全体 `M(k)` 反例中 `χ = n+t` 最小者之集，则存在 `G ∈ A` 使 `t = 1`。

- Case 2.1（`t = 0`）：取 `g`-圈 `C` 与一点 `u`，删 `u` 处 `deg⁺(u)−k+1` 条
  不在 `C` 中的出弧得 `G₀`，`t(G₀,k) = 1`，`g` 不变，`n` 不变。
  印文 `χ(G₀) = χ(G)` 为误，实为 `χ(G₀) = χ(G)+1`（见进展-01.md M2 第三棒 (c)）。
- Case 2.2（无 `t = 0` 的 `G ∈ A`）：取 `t` 最小的 `G ∈ A`；若 `t ≥ 2`，
  由 Claim 1（k-linked）得弧 `u → v` 使 `deg⁺(u) < k ≤ deg⁺(v)`；
  顶点分裂：`V₁ = V ∪ {v'}`，`E₁ = E ∪ {(u,v')} ∪ {(v',w) : (v,w) ∈ E}`。
  注意弧 `(u,v)` 是**保留**的，`(u,v')` 是**新增**的（不是替换）——于是
  `deg⁺(u)` 加 1（亏减 1）、`deg⁺(v') = deg⁺(v) ≥ k`（亏贡献 0），
  `t(G₁,k) = t−1`，`n(G₁) = n+1`，`χ` 不变，`g(G₁) = g`。

本文件（M2 第十二棒）只做两处构造 + 基本量（3 条小引理，见进展-01.md）：
`splitVertex_props`（分裂的基本量）、`splitVertex_girth`（分裂保 girth）、
`deleteArcs_t0`（删弧的基本量）。不做：迭代 `t≥2 → t=1` 的组装（需 Claim 1
k-linked 供每步弧存在 + 分裂保 k-linked，另立一棒）；`hn_H`/`hmin_H`/`hu0_H`
的消去（外层 k 归纳 / χ-强归纳 / ε 重算，仍留黑箱）；k=5 角落；
Corollary 8.6/Theorem 8.1。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- 顶点分裂（Shen 论文 Case 2.2）：在弧 `u → v`（`deg⁺(u) < k ≤ deg⁺(v)`）
处添一个新点 `v'`，复制 `v` 的全部出边，并新增一条弧 `(u, v')`；
原弧 `(u, v)` 保留。`v'` 用 `Unit` 的唯一元表示，故新顶点集为 `V ⊕ Unit`。 -/
@[expose] public def splitVertex (G : Digraph V) (u v : V) : Digraph (V ⊕ Unit) :=
  ⟨fun x y =>
    Sum.elim (fun a => Sum.elim (fun b => G.Adj a b) (fun _ => a = u) y)
      (fun _ => Sum.elim (fun b => G.Adj v b) (fun _ => False) y) x⟩

/-- 分裂图的邻接（`inl`–`inl`）：就是原图的邻接。 -/
public theorem splitVertex_adj_inl_inl {u v : V} {a b : V} :
    (G.splitVertex u v).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b :=
  Iff.rfl

/-- 分裂图的邻接（`inl`–`inr`）：只有 `(u, v')` 这一条新弧。 -/
public theorem splitVertex_adj_inl_inr {u v : V} {a : V} {x : Unit} :
    (G.splitVertex u v).Adj (Sum.inl a) (Sum.inr x) ↔ a = u :=
  Iff.rfl

/-- 分裂图的邻接（`inr`–`inl`）：`v'` 复制 `v` 的出边。 -/
public theorem splitVertex_adj_inr_inl {u v : V} {b : V} {x : Unit} :
    (G.splitVertex u v).Adj (Sum.inr x) (Sum.inl b) ↔ G.Adj v b :=
  Iff.rfl

/-- 分裂图的邻接（`inr`–`inr`）：没有弧。 -/
public theorem splitVertex_adj_inr_inr {u v : V} {x y : Unit} :
    (G.splitVertex u v).Adj (Sum.inr x) (Sum.inr y) ↔ False :=
  Iff.rfl

variable [Fintype V]

/-- 一棒顶点分裂的基本量（小引理 1）：点数 `+1`；`u` 处出度 `+1`（新弧
`(u, v')`）、`v'` 处出度 `= deg⁺(v)`、其余点出度不变；亏量减 1（`χ` 不变）；
无环继承。 -/
public theorem splitVertex_props (G : Digraph V) (k : ℕ)
    {u v : V} (hu : G.outDegree u < k) (hv : k ≤ G.outDegree v) :
    Fintype.card (V ⊕ Unit) = Fintype.card V + 1
    ∧ (∀ a : V, (G.splitVertex u v).outDegree (Sum.inl a)
        = G.outDegree a + (if a = u then 1 else 0))
    ∧ (G.splitVertex u v).outDegree (Sum.inr ()) = G.outDegree v
    ∧ (G.splitVertex u v).deficiency k = G.deficiency k - 1
    ∧ ((∀ w, ¬ G.Adj w w) → ∀ w, ¬ (G.splitVertex u v).Adj w w) := by
  have hdeg_inl : ∀ a : V, (G.splitVertex u v).outDegree (Sum.inl a)
      = G.outDegree a + (if a = u then 1 else 0) := by
    intro a
    rw [outDegree_eq_card_filter, outDegree_eq_card_filter, Finset.card_filter,
      Finset.card_filter, Fintype.sum_sum_type]
    have e1 : (∑ b : V, (if (G.splitVertex u v).Adj (Sum.inl a) (Sum.inl b)
        then (1 : ℕ) else 0)) = ∑ b : V, (if G.Adj a b then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [splitVertex_adj_inl_inl]
    have e2 : (∑ _x : Unit, (if (G.splitVertex u v).Adj (Sum.inl a) (Sum.inr _x)
        then (1 : ℕ) else 0)) = (if a = u then 1 else 0) := by
      rw [Fintype.sum_unique, splitVertex_adj_inl_inr]
    rw [e1, e2]
  have hdeg_inr : (G.splitVertex u v).outDegree (Sum.inr ()) = G.outDegree v := by
    rw [outDegree_eq_card_filter, outDegree_eq_card_filter, Finset.card_filter,
      Finset.card_filter, Fintype.sum_sum_type]
    have e1 : (∑ b : V, (if (G.splitVertex u v).Adj (Sum.inr ()) (Sum.inl b)
        then (1 : ℕ) else 0)) = ∑ b : V, (if G.Adj v b then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [splitVertex_adj_inr_inl]
    have e2 : (∑ _x : Unit, (if (G.splitVertex u v).Adj (Sum.inr ()) (Sum.inr _x)
        then (1 : ℕ) else 0)) = 0 := by
      rw [Fintype.sum_unique, splitVertex_adj_inr_inr]
      simp
    rw [e1, e2, add_zero]
  have hdef : (G.splitVertex u v).deficiency k = G.deficiency k - 1 := by
    have h1 : ∀ a : V, (k - (G.splitVertex u v).outDegree (Sum.inl a))
        = (k - G.outDegree a) - (if a = u then 1 else 0) := by
      intro a
      rw [hdeg_inl a]
      by_cases ha : a = u
      · subst ha
        simp only [eq_self_iff_true, if_true]
        omega
      · simp [ha]
    have hU : (∑ _x : Unit, (k - (G.splitVertex u v).outDegree (Sum.inr _x))) = 0 := by
      rw [Fintype.sum_unique, hdeg_inr]
      omega
    show (∑ w : V ⊕ Unit, (k - (G.splitVertex u v).outDegree w))
        = (∑ a : V, (k - G.outDegree a)) - 1
    rw [Fintype.sum_sum_type, hU, add_zero]
    have hsum : (∑ a : V, (k - (G.splitVertex u v).outDegree (Sum.inl a)))
        = ∑ a : V, ((k - G.outDegree a) - (if a = u then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro a _
      exact h1 a
    rw [hsum, Finset.sum_tsub_distrib]
    · have hI : (∑ a : V, (if a = u then (1 : ℕ) else 0)) = 1 := by
        rw [Finset.sum_ite_eq']
        simp
      rw [hI]
    · intro a _
      by_cases ha : a = u
      · subst ha
        rw [ite_eq_left rfl]
        omega
      · simp [ha]
  have hirr : (∀ w, ¬ G.Adj w w) → ∀ w, ¬ (G.splitVertex u v).Adj w w := by
    intro h w
    cases w with
    | inl a =>
      rw [splitVertex_adj_inl_inl]
      exact h a
    | inr _ =>
      rw [splitVertex_adj_inr_inr]
      intro hF
      exact hF
  have hcard : Fintype.card (V ⊕ Unit) = Fintype.card V + 1 := by
    rw [Fintype.card_sum]
    simp
  exact ⟨hcard, hdeg_inl, hdeg_inr, hdef, hirr⟩

/-- 一棒顶点分裂保 girth（小引理 2）：`H.girth = G.girth`。
`G` 的最短圈经 `inl` 提升为 `H` 的圈；`H` 的最短圈经 `v' ↦ v` 得 `G` 中
同长闭游走，再由 `closedWalk_contains_cycle` 得长 `≤` 之圈。 -/
public theorem splitVertex_girth {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    {u v : V} (huv : G.Adj u v) (hirr : ∀ w, ¬ G.Adj w w)
    (hC : G.HasCycleOfLength G.girth) (hg : 2 ≤ G.girth) :
    (G.splitVertex u v).girth = G.girth := by
  set H := G.splitVertex u v with hHdef
  set g := G.girth with hgdef
  set ℓ := H.girth with hℓdef
  have hℓ2 : 2 ≤ ℓ := by
    have hHcyc : H.HasCycleOfLength g := by
      obtain ⟨f, hinj, hadj⟩ := hC
      refine ⟨fun i => Sum.inl (f i), ?_, ?_⟩
      · exact Sum.inl_injective.comp hinj
      · intro i
        rw [splitVertex_adj_inl_inl]
        exact hadj i
    have hle1 : ℓ ≤ g := H.girth_le_of_hasCycleOfLength hg hHcyc
    have h2 := H.two_le_girth_of_hasCycleOfLength hg hHcyc
    exact h2
  have hHpos : 0 < ℓ := by omega
  haveI : NeZero ℓ := ⟨by omega⟩
  -- 方向 1 已在 hℓ2 中顺带得到（重算一次供 omega 用）
  have hle1 : ℓ ≤ g := by
    obtain ⟨f, hinj, hadj⟩ := hC
    have hHcyc : H.HasCycleOfLength g := by
      refine ⟨fun i => Sum.inl (f i), ?_, ?_⟩
      · exact Sum.inl_injective.comp hinj
      · intro i
        rw [splitVertex_adj_inl_inl]
        exact hadj i
    exact H.girth_le_of_hasCycleOfLength hg hHcyc
  -- 方向 2：H 的最短圈是取到的
  have hHne : ({m | 2 ≤ m ∧ H.HasCycleOfLength m}).Nonempty := ⟨g, hg, by
    obtain ⟨f, hinj, hadj⟩ := hC
    refine ⟨fun i => Sum.inl (f i), ?_, ?_⟩
    · exact Sum.inl_injective.comp hinj
    · intro i
      rw [splitVertex_adj_inl_inl]
      exact hadj i⟩
  have hHcyc_g : H.HasCycleOfLength ℓ := (Nat.sInf_mem hHne).2
  obtain ⟨fH, hinjH, hadjH⟩ := hHcyc_g
  -- 搬运映射 φ：v' ↦ v，其余不动
  set φ : V ⊕ Unit → V := Sum.elim id (fun _ => v) with hφdef
  have htrans : ∀ x y : V ⊕ Unit, H.Adj x y → G.Adj (φ x) (φ y) := by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        show G.Adj a b
        exact splitVertex_adj_inl_inl.mp hxy
      | inr _ =>
        have hau : a = u := splitVertex_adj_inl_inr.mp hxy
        subst hau
        show G.Adj a v
        exact huv
    | inr _ =>
      cases y with
      | inl b =>
        show G.Adj v b
        exact splitVertex_adj_inr_inl.mp hxy
      | inr _ =>
        exact False.elim (splitVertex_adj_inr_inr.mp hxy)
  -- Fin 旋转恒等式：(m+1) % ℓ 对应 finRotate
  have h1val : ((1 : Fin ℓ)).val = 1 := by
    show 1 % ℓ = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hrot : ∀ m : ℕ, (⟨(m + 1) % ℓ, Nat.mod_lt _ hHpos⟩ : Fin ℓ)
      = finRotate ℓ ⟨m % ℓ, Nat.mod_lt _ hHpos⟩ := by
    intro m
    rw [finRotate_apply]
    apply Fin.ext
    show (m + 1) % ℓ = (m % ℓ + (1 : Fin ℓ).val) % ℓ
    rw [h1val, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < ℓ by omega)]
  -- 沿搬运后的圈走 m 步
  have hwalk : ∀ m : ℕ,
      Walk G (φ (fH 0)) (φ (fH ⟨m % ℓ, Nat.mod_lt _ hHpos⟩)) m := by
    intro m
    induction m with
    | zero =>
      exact Walk.refl _
    | succ m ih =>
      have hadj : G.Adj (φ (fH ⟨m % ℓ, Nat.mod_lt _ hHpos⟩))
          (φ (fH ⟨(m + 1) % ℓ, Nat.mod_lt _ hHpos⟩)) := by
        have h1 := hadjH ⟨m % ℓ, Nat.mod_lt _ hHpos⟩
        rw [← hrot m] at h1
        exact htrans _ _ h1
      exact Walk.trans ih (Walk.of_adj hadj)
  -- 取 m = ℓ：得 G 中长 ℓ 的闭游走，含圈
  have hclosed : G.HasClosedWalk ℓ := by
    have hw := hwalk ℓ
    have h0 : (⟨ℓ % ℓ, Nat.mod_lt _ hHpos⟩ : Fin ℓ) = 0 := by
      simp
    rw [h0] at hw
    exact closedWalk_of_walk hw
  obtain ⟨ℓ', hℓ'2, hℓ'le, hGcyc⟩ :=
    closedWalk_contains_cycle hirr (by omega : 1 ≤ ℓ) hclosed
  have hle2 : g ≤ ℓ := le_trans (G.girth_le_of_hasCycleOfLength hℓ'2 hGcyc) hℓ'le
  exact le_antisymm hle1 hle2

/-- `t = 0` 时删弧（小引理 3）：在 `g`-圈上取点 `u`，删 `deg⁺(u)−k+1` 条
不在圈中的出弧得 `G₀`，`t(G₀,k) = 1` 且 `u` 为唯一亏点（出度 `k−1`）、
`girth` 不变、无环继承；并确认 `χ(G₀) = χ(G)+1`（印文 `χ(G₀)=χ(G)` 为误）。 -/
public theorem deleteArcs_t0 {V : Type} [Fintype V] [Nonempty V] (G : Digraph V) (k : ℕ)
    (hk : 2 ≤ k) (hirr : ∀ w, ¬ G.Adj w w)
    (hC : G.HasCycleOfLength G.girth) (hg : 2 ≤ G.girth)
    (ht0 : G.deficiency k = 0) :
    ∃ (G₀ : Digraph V) (u₀ : V),
      (∀ w, ¬ G₀.Adj w w)
      ∧ G₀.girth = G.girth
      ∧ (∀ v, v ≠ u₀ → G₀.outDegree v = G.outDegree v)
      ∧ G₀.outDegree u₀ = k - 1
      ∧ G₀.deficiency k = 1
      ∧ (∀ v, v ≠ u₀ → k ≤ G₀.outDegree v)
      ∧ Fintype.card V + G₀.deficiency k
          = Fintype.card V + G.deficiency k + 1 := by
  have hdeg : ∀ v, k ≤ G.outDegree v := (G.deficiency_eq_zero_iff k).mp ht0
  obtain ⟨f, hinj, hadj⟩ := hC
  haveI : NeZero G.girth := ⟨by omega⟩
  have hrot0 : finRotate G.girth 0 = 1 := by
    rw [finRotate_apply, zero_add]
  have hadj_u : G.Adj (f 0) (f 1) := by
    have h := hadj 0
    rw [hrot0] at h
    exact h
  -- 出邻集 O，删去圈后继 f 1 后的 T，及待删集 S
  set O := Finset.univ.filter (fun w => G.Adj (f 0) w) with hOdef
  have hOcard : O.card = G.outDegree (f 0) := by
    rw [hOdef, outDegree_eq_card_filter]
  have hw₁O : f 1 ∈ O := by
    rw [hOdef, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hadj_u⟩
  set T := O.erase (f 1) with hTdef
  have hTcard : T.card = G.outDegree (f 0) - 1 := by
    rw [hTdef, Finset.card_erase_of_mem hw₁O, hOcard]
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq
    (s := T) (n := G.outDegree (f 0) - k + 1) (by
      rw [hTcard]
      have hd := hdeg (f 0)
      omega)
  -- 删弧图 G₀
  set G₀ : Digraph V := ⟨fun a b => G.Adj a b ∧ ¬(a = f 0 ∧ b ∈ S)⟩ with hG₀def
  have hG₀adj : ∀ a b : V, G₀.Adj a b ↔ G.Adj a b ∧ ¬(a = f 0 ∧ b ∈ S) :=
    fun a b => Iff.rfl
  -- u 处出度 = k - 1（走 `Set.ncard` 层：`outDegree` 本身就是
  -- `Set.ncard`，无需 `Decidable` 实例，绕开 filter 实例不匹配问题）
  have hdeg_u : G₀.outDegree (f 0) = k - 1 := by
    have hsub : (S : Set V) ⊆ {w | G.Adj (f 0) w} := by
      intro w hw
      have hwS : w ∈ S := hw
      have hwT : w ∈ T := hST hwS
      rw [hTdef] at hwT
      have hwO : w ∈ O := (Finset.mem_erase.mp hwT).2
      rw [hOdef] at hwO
      exact (Finset.mem_filter.mp hwO).2
    have hset : {w | G₀.Adj (f 0) w} = {w | G.Adj (f 0) w} \ (S : Set V) := by
      ext w
      constructor
      · intro hw
        obtain ⟨h1, h2⟩ := (hG₀adj _ _).mp hw
        rw [Set.mem_sdiff]
        exact ⟨h1, fun hS => h2 ⟨rfl, hS⟩⟩
      · intro hw
        rw [Set.mem_sdiff] at hw
        obtain ⟨h1, hS⟩ := hw
        exact (hG₀adj _ _).mpr ⟨h1, fun h => hS h.2⟩
    have hdiff : ({w | G.Adj (f 0) w} \ (S : Set V)).ncard
        = {w | G.Adj (f 0) w}.ncard - (S : Set V).ncard := by
      have hfinA : ({w | G.Adj (f 0) w} : Set V).Finite := Set.toFinite _
      have hle : (S : Set V).ncard ≤ {w | G.Adj (f 0) w}.ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub hfinA
      omega
    show {w | G₀.Adj (f 0) w}.ncard = k - 1
    rw [hset, hdiff, Set.ncard_coe_finset]
    show G.outDegree (f 0) - S.card = k - 1
    rw [hScard]
    have hd := hdeg (f 0)
    omega
  -- 其余点出度不变（同样走 `Set.ncard` 层，无 filter 实例问题）
  have hdeg_other : ∀ v, v ≠ f 0 → G₀.outDegree v = G.outDegree v := by
    intro v hv
    have hsetv : {w | G₀.Adj v w} = {w | G.Adj v w} := by
      ext w
      simp only [Set.mem_ofPred_eq, hG₀adj]
      constructor
      · rintro ⟨h1, -⟩
        exact h1
      · intro h1
        exact ⟨h1, fun h => hv h.1⟩
    show {w | G₀.Adj v w}.ncard = {w | G.Adj v w}.ncard
    rw [hsetv]
  -- 亏量 = 1
  have hdef1 : G₀.deficiency k = 1 := by
    show (∑ v, (k - G₀.outDegree v)) = 1
    rw [Finset.sum_eq_single (f 0)]
    · rw [hdeg_u]
      omega
    · intro b _ hb
      rw [hdeg_other b hb]
      exact Nat.sub_eq_zero_of_le (hdeg b)
    · simp
  -- 圈 C 在 G₀ 中存活
  have hC0 : G₀.HasCycleOfLength G.girth := by
    refine ⟨f, hinj, ?_⟩
    intro i
    rw [hG₀adj]
    refine ⟨hadj i, ?_⟩
    rintro ⟨hfi, hwi⟩
    have hi0 : i = 0 := hinj hfi
    subst hi0
    rw [hrot0] at hwi
    exact Finset.notMem_erase _ _ (hST hwi)
  -- girth 不变
  have hle1 : G₀.girth ≤ G.girth := G₀.girth_le_of_hasCycleOfLength hg hC0
  have hle2 : G.girth ≤ G₀.girth := by
    have hne : ({m | 2 ≤ m ∧ G₀.HasCycleOfLength m}).Nonempty :=
      ⟨G.girth, hg, hC0⟩
    have hmem := Nat.sInf_mem hne
    obtain ⟨h2, hGcyc⟩ := hmem
    obtain ⟨f0, hinj0, hadj0⟩ := hGcyc
    have hG : G.HasCycleOfLength G₀.girth := by
      refine ⟨f0, hinj0, ?_⟩
      intro i
      exact ((hG₀adj _ _).mp (hadj0 i)).1
    exact G.girth_le_of_hasCycleOfLength h2 hG
  have hgirth : G₀.girth = G.girth := le_antisymm hle1 hle2
  have hirr0 : ∀ w, ¬ G₀.Adj w w := by
    intro w hw
    exact hirr w ((hG₀adj w w).mp hw).1
  have hdeg0 : ∀ v, v ≠ f 0 → k ≤ G₀.outDegree v := by
    intro v hv
    rw [hdeg_other v hv]
    exact hdeg v
  exact ⟨G₀, f 0, hirr0, hgirth, hdeg_other, hdeg_u, hdef1, hdeg0, by omega⟩

end Digraph
