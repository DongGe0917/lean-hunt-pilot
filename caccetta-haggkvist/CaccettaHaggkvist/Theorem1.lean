module

public import CaccettaHaggkvist.Ball
public import CaccettaHaggkvist.Basic
public import CaccettaHaggkvist.Reverse
public import CaccettaHaggkvist.Subgraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

open Classical

/-!
# Theorem 1（Hoàng–Reed 1987）：最小反例归约

本文件做最小反例设定、删边规整化（步骤 (a)(b)）与 Theorem 1 步骤 (3)
（不等式 (3)）、步骤 (4)（`|S_{i-1}| < 2k₁ − |S_i|`），不写步骤 (5)–(6)，
不开 CH(2)/CH(3)。

- `IsCounterexample k₁ G`：`G` 是 CH(k₁) 的反例（无环、每点出度 `≥ k₁`、
  无长 `ℓ` 满足 `2 ≤ ℓ ∧ ℓ * k₁ < n + k₁` 的圈）。
- `exists_minimal_counterexample`：CH(k₁) 不成立时，存在顶点数最小的反例。
- `exists_regular_counterexample`：删边可使每点出度恰为 `k₁`，仍是反例。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- CH(k₁) 的反例：有限非空无环有向图，每点出度 `≥ k₁`，
但没有长 `ℓ` 满足 `2 ≤ ℓ ∧ ℓ * k₁ < n + k₁` 的圈。 -/
@[expose] public def IsCounterexample (k₁ : ℕ) {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ (∀ v, k₁ ≤ G.outDegree v) ∧
    ¬ ∃ ℓ, 2 ≤ ℓ ∧ ℓ * k₁ < Fintype.card V + k₁ ∧ G.HasCycleOfLength ℓ

/-- 圈对边包含单调：子图的圈也是原图的圈。 -/
public theorem hasCycleOfLength_of_adj_mono {H : Digraph V}
    (h : ∀ v w, H.Adj v w → G.Adj v w) {ℓ : ℕ} (hc : H.HasCycleOfLength ℓ) :
    G.HasCycleOfLength ℓ := by
  obtain ⟨f, hinj, hadj⟩ := hc
  exact ⟨f, hinj, fun i => h _ _ (hadj i)⟩

/-- CH(k₁) 不成立时，存在顶点数最小的反例。 -/
public theorem exists_minimal_counterexample {k₁ : ℕ}
    (h : ¬ CaccettaHaggkvistFor k₁) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : Digraph V),
      IsCounterexample k₁ G ∧
        ∀ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : Digraph W),
          IsCounterexample k₁ H → Fintype.card V ≤ Fintype.card W := by
  have hex : ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : Digraph V),
      IsCounterexample k₁ G := by
    by_contra hcon
    apply h
    intro _ V _ _ G hirr hdeg
    by_contra hno
    exact hcon ⟨V, inferInstance, inferInstance, G, hirr, hdeg, hno⟩
  have hS : ∃ n, ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : Digraph V),
      Fintype.card V = n ∧ IsCounterexample k₁ G := by
    obtain ⟨V, hV, hne, G, hce⟩ := hex
    exact ⟨Fintype.card V, V, hV, hne, G, rfl, hce⟩
  obtain ⟨V, hV, hne, G, hcard, hce⟩ := Nat.find_spec hS
  refine ⟨V, hV, hne, G, hce, ?_⟩
  intro W hW hneW H hH
  rw [hcard]
  exact Nat.find_min' hS ⟨W, hW, hneW, H, rfl, hH⟩

/-- 删边规整化：每点出度恰为 `k₁` 的子图仍是反例。 -/
public theorem exists_regular_counterexample {k₁ : ℕ} {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) (hG : IsCounterexample k₁ G) :
    ∃ H : Digraph V, (∀ v w, H.Adj v w → G.Adj v w) ∧
      (∀ v, H.outDegree v = k₁) ∧ IsCounterexample k₁ H := by
  obtain ⟨hirr, hdeg, hno⟩ := hG
  have hchoose : ∀ v : V, ∃ t : Finset V,
      t ⊆ Finset.univ.filter (fun w => G.Adj v w) ∧ t.card = k₁ := by
    intro v
    apply Finset.exists_subset_card_eq
    rw [← outDegree_eq_card_filter]
    exact hdeg v
  choose ch hch_sub hch_card using hchoose
  have hsub : ∀ v w, (⟨fun v w => w ∈ ch v⟩ : Digraph V).Adj v w → G.Adj v w := by
    intro v w hw
    exact (Finset.mem_filter.mp (hch_sub v hw)).2
  have hdegH : ∀ v, (⟨fun v w => w ∈ ch v⟩ : Digraph V).outDegree v = k₁ := by
    intro v
    show {w | (⟨fun v w => w ∈ ch v⟩ : Digraph V).Adj v w}.ncard = k₁
    have hset : {w | (⟨fun v w => w ∈ ch v⟩ : Digraph V).Adj v w} = ↑(ch v) := by
      ext w
      exact Iff.rfl
    rw [hset, Set.ncard_coe_finset]
    exact hch_card v
  refine ⟨⟨fun v w => w ∈ ch v⟩, hsub, hdegH, ?_, ?_, ?_⟩
  · intro v hv
    exact hirr v (hsub v v hv)
  · intro v
    exact (hdegH v).ge
  · intro ⟨ℓ, h2, hlt, hcyc⟩
    exact hno ⟨ℓ, h2, hlt, hasCycleOfLength_of_adj_mono hsub hcyc⟩

/-- Theorem 1 步骤 (3)（Hoàng–Reed 1987 原文的不等式 (3)，去天花板形式）：
设 `G` 为 CH(`k₁`) 的反例，`t` 满足 `t * k₁ < n + k₁`（即 `t = ⌈n/k₁⌉`
的上半），`x`、`i` 满足步骤 (1)（`i ≤ ⌈t/2⌉` 且 `|T_i| < i * k₁`），
`r = |S_i|` 满足 `1 ≤ r < k₁`，则 `t * (k₁ - r) < ⌈t/2⌉ * k₁ - r`。
其中 `⌈t/2⌉` 在自然数里写成 `(t+1)/2`，`i ≤ ⌈t/2⌉` 写成 `2 * i ≤ t + 1`。
证明按原文：`F` 为 `T_{i-1}` 的诱导子图，每点在 `F` 内出度 `≥ k₁ - r`，
由 `k₁` 的最小性对 `F` 用 C–H 得圈长 `ℓ`，此圈在 `G` 中故 `ℓ > t`，
于是 `t * (k₁ - r) < |F| = |T_{i-1}| < i * k₁ - r ≤ ⌈t/2⌉ * k₁ - r`。
注：`1 ≤ r` 在此引理中取为假设（单凭本引理的假设排除不了 `r = 0`；
在总装配里由 `G` 的顶点数最小性排除）。 -/
public theorem step3_ineq {k₁ : ℕ} {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hCH : ∀ k, 0 < k → k < k₁ → CaccettaHaggkvistFor k)
    (hG : IsCounterexample k₁ G)
    {n t : ℕ} (hn : Fintype.card V = n) (ht2 : t * k₁ < n + k₁)
    {x : V} {i : ℕ} (hi_pos : 1 ≤ i) (hi_le : 2 * i ≤ t + 1)
    (hi_small : (Ball G x i).card < i * k₁)
    (hr1 : 1 ≤ (Sphere G x i).card) (hr2 : (Sphere G x i).card < k₁) :
    t * (k₁ - (Sphere G x i).card) < (t + 1) / 2 * k₁ - (Sphere G x i).card := by
  obtain ⟨hirr, hdeg, hno⟩ := hG
  have hk1 : 0 < k₁ := by omega
  have hkr : 0 < k₁ - (Sphere G x i).card := by omega
  have hkrr : k₁ - (Sphere G x i).card < k₁ := by omega
  -- `T_{i-1}` 中每点的出邻都在 `T_i = T_{i-1} ∪ S_i` 内
  have hmem : ∀ v, v ∈ Ball G x (i - 1) → ∀ w, G.Adj v w →
      w ∈ Ball G x (i - 1) ∨ w ∈ Sphere G x i := by
    intro v hv w hw
    rw [mem_ball] at hv
    have hwball : w ∈ Ball G x i := by
      rw [mem_ball]
      refine ⟨reachable_trans hv.1 (reachable_of_walk (Walk.of_adj hw)), ?_⟩
      have hle := dist_le_succ_of_adj hv.1 hw
      omega
    have hdist : dist G x w ≤ i := (mem_ball.mp hwball).2
    have hreach : Reachable G x w := (mem_ball.mp hwball).1
    by_cases hle : dist G x w ≤ i - 1
    · exact Or.inl (mem_ball.mpr ⟨hreach, hle⟩)
    · exact Or.inr (mem_sphere.mpr ⟨hreach, by omega⟩)
  -- `F` 上每点出度 `≥ k₁ - r`
  have hminF : ∀ a : ↥(Ball G x (i - 1)),
      k₁ - (Sphere G x i).card ≤ (G.inducedSubgraph (Ball G x (i - 1))).outDegree a :=
    minOutDegree_induced_ge (Ball G x (i - 1)) (Sphere G x i) hdeg hmem
  -- `x ∈ T_{i-1}`，故 `F` 非空
  have hx : x ∈ Ball G x (i - 1) := by
    rw [mem_ball]
    refine ⟨reachable_refl x, ?_⟩
    rw [dist_self]
    omega
  haveI : Nonempty ↥(Ball G x (i - 1)) := ⟨⟨x, hx⟩⟩
  -- 对 `F` 用 C–H（`k₁ - r`）
  obtain ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩ :=
    hCH (k₁ - (Sphere G x i).card) hkr hkrr hkr
      (G := G.inducedSubgraph (Ball G x (i - 1)))
      (fun a => inducedSubgraph_irrefl hirr a) hminF
  rw [Fintype.card_coe] at hℓlt
  -- `F` 的圈搬回 `G`（顶点类型不同，不能走 `hasCycleOfLength_of_adj_mono`）
  obtain ⟨f, hinj, hadj⟩ := hℓcyc
  have hℓcycG : G.HasCycleOfLength ℓ :=
    ⟨Subtype.val ∘ f, Subtype.val_injective.comp hinj,
      fun i => inducedSubgraph_adj.mp (hadj i)⟩
  -- `G` 无短圈，故 `ℓ > t`
  have hℓt : t < ℓ := by
    have hnot : ¬ (ℓ * k₁ < Fintype.card V + k₁) :=
      fun hlt => hno ⟨ℓ, hℓ2, hlt, hℓcycG⟩
    rw [hn] at hnot
    have hge : n + k₁ ≤ ℓ * k₁ := by omega
    have hlt2 : t * k₁ < ℓ * k₁ := lt_of_lt_of_le ht2 hge
    by_contra hcon
    push_neg at hcon
    have hle : ℓ * k₁ ≤ t * k₁ := Nat.mul_le_mul_right _ hcon
    omega
  -- 故 `t * (k₁ - r) < |F|`
  have htF : t * (k₁ - (Sphere G x i).card) < (Ball G x (i - 1)).card := by
    have h1 : (t + 1) * (k₁ - (Sphere G x i).card)
        ≤ ℓ * (k₁ - (Sphere G x i).card) :=
      Nat.mul_le_mul_right _ (by omega : t + 1 ≤ ℓ)
    have hdist : (t + 1) * (k₁ - (Sphere G x i).card)
        = t * (k₁ - (Sphere G x i).card) + (k₁ - (Sphere G x i).card) := by
      rw [add_mul, one_mul]
    omega
  -- `|T_i| = |T_{i-1}| + r`，收尾
  have hsum : (Ball G x i).card
      = (Ball G x (i - 1)).card + (Sphere G x i).card := by
    have hi_eq : i - 1 + 1 = i := by omega
    have h := card_ball_succ (G := G) x (i - 1)
    rw [hi_eq] at h
    exact h
  have hi_c : i ≤ (t + 1) / 2 := by omega
  have h3 : i * k₁ ≤ (t + 1) / 2 * k₁ := Nat.mul_le_mul_right _ hi_c
  omega

/-- Theorem 1 步骤 (4)（Hoàng–Reed 1987 原文的不等式 (4)）：
设 `x`、`i` 满足步骤 (1)（`1 ≤ i`，`i` 为使 `|T_i| < i * k₁` 的最小下标，
即 `|T_j| ≥ j * k₁` 对一切 `j < i`），`r = |S_i|` 满足步骤 (2) 的下界
`k₁ < 2 * r`，则 `|S_{i-1}| < 2 * k₁ - r` 且 `|S_{i-1}| < ⌈(3/2) * k₁⌉`
（自然数里写成 `(3 * k₁ + 1) / 2`）。
证明按原文：`i ≥ 2` 时 `|T_i| = |T_{i-2}| + |S_{i-1}| + |S_i|`，
结合 `|T_{i-2}| ≥ (i - 2) * k₁` 与 `|T_i| < i * k₁` 得
`|S_{i-1}| + |S_i| < 2 * k₁`；`i = 1` 时 `|S_0| = 1`、
`|T_1| = 1 + |S_1| < k₁`，同样得和 `< 2 * k₁`。后半由 (2) 的
`k₁ < 2 * r` 用 `omega` 收尾。
注：`k₁ < 2 * r` 在此引理中取为假设（它由步骤 (3) 的不等式推出，
属步骤 (2) 下界的待办，总装配时再补）；本引理是纯计数，
不需要反例假设与 `k₁` 的最小性。 -/
public theorem step4_bound {k₁ : ℕ} {V : Type} [Fintype V] (G : Digraph V)
    {x : V} {i : ℕ} (hi_pos : 1 ≤ i)
    (hmin : ∀ j, j < i → j * k₁ ≤ (Ball G x j).card)
    (hi_small : (Ball G x i).card < i * k₁)
    (hr : k₁ < 2 * (Sphere G x i).card) :
    (Sphere G x (i - 1)).card < 2 * k₁ - (Sphere G x i).card ∧
      (Sphere G x (i - 1)).card < (3 * k₁ + 1) / 2 := by
  -- 关键计数：`|S_{i-1}| + |S_i| < 2 * k₁`
  have hsum : (Sphere G x (i - 1)).card + (Sphere G x i).card < 2 * k₁ := by
    by_cases hi1 : i = 1
    · subst hi1
      -- `|S_0| = 1`，`|T_1| = 1 + |S_1| < k₁`
      have hs0 : (Sphere G x (1 - 1)).card = 1 := by
        show (Sphere G x 0).card = 1
        rw [sphere_zero, Finset.card_singleton]
      have hT1 : (Ball G x 1).card = 1 + (Sphere G x 1).card := by
        have h := card_ball_succ (G := G) x 0
        rw [ball_zero, Finset.card_singleton] at h
        exact h
      have h1 : (Ball G x 1).card < 1 * k₁ := hi_small
      rw [hs0]
      omega
    · have hi2 : 2 ≤ i := by omega
      have e1 : i - 2 + 1 = i - 1 := by omega
      have e2 : i - 1 + 1 = i := by omega
      have h1 := card_ball_succ (G := G) x (i - 2)
      rw [e1] at h1
      have h2 := card_ball_succ (G := G) x (i - 1)
      rw [e2] at h2
      have hmin2 := hmin (i - 2) (by omega)
      -- `omega` 看不懂 `(i - 2) * k₁` 与 `i * k₁` 的关系，先线性化
      have hmul : (i - 2) * k₁ + 2 * k₁ = i * k₁ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hi2]
      omega
  constructor <;> omega

/-- 步骤 (5) 的列表工具：链 `l` 中 `l[a] = l[b]`（`a < b`）时，
`(l.drop a).take (b - a + 1)` 是长 `b - a` 的闭游走。
（改写自 `closedWalk_contains_cycle` 情形 B 的切分。） -/
public theorem step5_closedWalk_of_repeat {G : Digraph V} {l : List V}
    (hchain : l.IsChain G.Adj) {a b : ℕ} (hab : a < b)
    (hb : b < l.length) (heq : l[a]'(by omega) = l[b]'(by omega)) :
    G.HasClosedWalk (b - a) := by
  have hlen' : ((l.drop a).take (b - a + 1)).length = b - a + 1 := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have hchain' : ((l.drop a).take (b - a + 1)).IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    rw [hlen'] at hk
    have e1 : ((l.drop a).take (b - a + 1))[k]'(by omega) = l[a + k]'(by omega) := by
      rw [List.getElem_take, List.getElem_drop]
    have e2 : ((l.drop a).take (b - a + 1))[k + 1]'(by omega)
        = l[a + (k + 1)]'(by omega) := by
      rw [List.getElem_take, List.getElem_drop]
    show G.Adj (((l.drop a).take (b - a + 1))[k]'(by omega))
      (((l.drop a).take (b - a + 1))[k + 1]'(by omega))
    rw [e1, e2]
    exact hchain.getElem (a + k) (by omega)
  have hhead' : ((l.drop a).take (b - a + 1)).head? = some (l[a]'(by omega)) := by
    rw [List.head?_eq_getElem?]
    rw [List.getElem?_eq_getElem
      (by omega : (0 : ℕ) < ((l.drop a).take (b - a + 1)).length)]
    congr 1
    rw [List.getElem_take, List.getElem_drop]
    congr 1
  have elast' : ((l.drop a).take (b - a + 1)).getLast? = some (l[b]'(by omega)) := by
    rw [List.getLast?_eq_getElem?]
    have hlen1 : ((l.drop a).take (b - a + 1)).length - 1 = b - a := by omega
    rw [hlen1]
    rw [List.getElem?_eq_getElem
      (by omega : b - a < ((l.drop a).take (b - a + 1)).length)]
    congr 1
    rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega
  have hclosed' : ((l.drop a).take (b - a + 1)).head? =
      ((l.drop a).take (b - a + 1)).getLast? := by
    rw [hhead', elast', heq]
  have hne' : (l.drop a).take (b - a + 1) ≠ [] := by
    intro hc
    rw [hc] at hlen'
    simp at hlen'
  exact ⟨(l.drop a).take (b - a + 1), hchain', hlen', hclosed', hne'⟩

/-- Theorem 1 步骤 (5) 之汇点引理：若 `S_{i-1}` 的诱导子图无圈，则每点
`y ∈ S_{i-1}` 都能在 `S_{i-1}` 内走到一个汇点 `y'`（在 `S_{i-1}` 内
无出邻），且 `y'` 有一条出边到 `T_{i-2}`。
证明：反设可达点都有出邻，则可造任意长游走；长 `|S_{i-1}|` 的游走
有 `|S_{i-1}| + 1` 个顶点，鸽巢得重复，切出闭游走，含圈，矛盾。
汇点 `y'` 的 `k₁` 条出边都不在 `S_{i-1}` 内、都在 `T_i` 内，
而 `|S_i| < k₁`，故至少一条落在 `T_{i-2}` 内。 -/
public theorem step5_sink {k₁ : ℕ} {V : Type} [Fintype V] (G : Digraph V)
    (hirr : ∀ v, ¬ G.Adj v v)
    (hreg : ∀ v, G.outDegree v = k₁)
    {x : V} {i : ℕ} (hi2 : 2 ≤ i)
    (hr : (Sphere G x i).card < k₁)
    (hacyc : ∀ ℓ, 2 ≤ ℓ →
      ¬ (G.inducedSubgraph (Sphere G x (i - 1))).HasCycleOfLength ℓ)
    {y : V} (hy : y ∈ Sphere G x (i - 1)) :
    ∃ y' y'' : V, ∃ hy' : y' ∈ Sphere G x (i - 1),
      y'' ∈ Ball G x (i - 2) ∧
      (G.inducedSubgraph (Sphere G x (i - 1))).Reachable ⟨y, hy⟩ ⟨y', hy'⟩ ∧
      (∀ w ∈ Sphere G x (i - 1), ¬ G.Adj y' w) ∧ G.Adj y' y'' := by
  set S := Sphere G x (i - 1) with hS
  set F := G.inducedSubgraph S with hF
  -- 汇点存在：反设每一点可达点都有出邻，则可造任意长游走，鸽巢得圈
  have hsink : ∃ z : S, F.Reachable ⟨y, hy⟩ z ∧ ∀ w : S, ¬ F.Adj z w := by
    by_contra hcon
    push_neg at hcon
    have hwalk : ∀ m : ℕ, ∃ z, Nonempty (Walk F ⟨y, hy⟩ z m) := by
      intro m
      induction m with
      | zero => exact ⟨⟨y, hy⟩, ⟨Walk.refl _⟩⟩
      | succ m ih =>
        obtain ⟨z, ⟨w⟩⟩ := ih
        obtain ⟨w', hw'⟩ := hcon z (reachable_of_walk w)
        exact ⟨w', ⟨Walk.trans w (Walk.of_adj hw')⟩⟩
    obtain ⟨z, ⟨w⟩⟩ := hwalk S.card
    obtain ⟨l, hchain, hlen, -, -⟩ := w.toList
    have hcard : Fintype.card S = S.card := Fintype.card_coe S
    obtain ⟨a, -, b, -, hab, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
        (t := Finset.univ)
        (f := fun i : Fin (S.card + 1) => l[i.val]'(by have := i.isLt; omega))
        (by simp only [Finset.card_univ, Fintype.card_coe, Fintype.card_fin]; omega)
        (by intro _ _; exact Finset.mem_univ _)
    have hval : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · obtain ⟨ℓ, h2, -, hcyc⟩ := closedWalk_contains_cycle (G := F)
        (fun a => inducedSubgraph_irrefl hirr a) (by omega)
        (step5_closedWalk_of_repeat hchain hlt (by have hb := b.isLt; omega) heq)
      exact hacyc ℓ h2 hcyc
    · obtain ⟨ℓ, h2, -, hcyc⟩ := closedWalk_contains_cycle (G := F)
        (fun a => inducedSubgraph_irrefl hirr a) (by omega)
        (step5_closedWalk_of_repeat hchain hgt (by have ha := a.isLt; omega) heq.symm)
      exact hacyc ℓ h2 hcyc
  obtain ⟨⟨y', hy'⟩, hreach, hsink'⟩ := hsink
  have hsinkG : ∀ w ∈ S, ¬ G.Adj y' w := by
    intro w hw h
    exact hsink' ⟨w, hw⟩ (inducedSubgraph_adj.mpr h)
  -- y' 的出邻都在 Ball (i-2) ∪ Sphere i 内
  have hout : ∀ w, G.Adj y' w → w ∈ Ball G x (i - 2) ∨ w ∈ Sphere G x i := by
    intro w hw
    have hwball : w ∈ Ball G x i := by
      have h := succ_mem_ball hy' hw
      rwa [show i - 1 + 1 = i by omega] at h
    rw [mem_ball] at hwball
    obtain ⟨hreach, hdist⟩ := hwball
    have hne : dist G x w ≠ i - 1 := by
      intro h
      exact (hsinkG w (mem_sphere.mpr ⟨hreach, h⟩)) hw
    by_cases hdi : dist G x w = i
    · exact Or.inr (mem_sphere.mpr ⟨hreach, hdi⟩)
    · exact Or.inl (mem_ball.mpr ⟨hreach, by omega⟩)
  -- 计数：若 y' 的出邻都不在 T_{i-2} 内，则全在 S_i 内，与 |S_i| < k₁ 矛盾
  have hcard : (Finset.univ.filter (fun w => G.Adj y' w)).card = k₁ := by
    rw [← outDegree_eq_card_filter]
    exact hreg y'
  have hex : ∃ y'', y'' ∈ Ball G x (i - 2) ∧ G.Adj y' y'' := by
    by_contra hcon2
    push_neg at hcon2
    have hsub : Finset.univ.filter (fun w => G.Adj y' w) ⊆ Sphere G x i := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rcases hout w hw.2 with h | h
      · exact absurd hw.2 (hcon2 w h)
      · exact h
    have hle : (Finset.univ.filter (fun w => G.Adj y' w)).card
        ≤ (Sphere G x i).card := Finset.card_le_card hsub
    omega
  obtain ⟨y'', hy'', hy''adj⟩ := hex
  exact ⟨y', y'', hy', hy'', hreach, hsinkG, hy''adj⟩

/-- 闭游走含圈（顶点数版）：长 `n ≥ 1` 的闭游走列表含长 `ℓ ∈ [2, l.toFinset.card]` 的圈。
`closedWalk_contains_cycle` 的加强版：圈长按列表的不同顶点数计——步骤 (5) 的
C' 计数要用到它（替换新弧只添 `S_{i-1}` 内顶点与 `y''`，故圈长 ≤ 不同顶点数）。
证明：对边数强归纳，照抄 `closedWalk_contains_cycle` 的情形分法
（情形 A 取列表本身、情形 B 切出更短闭游走），只在两处补 toFinset 计数。 -/
public theorem closedWalk_cycle_le_card {G : Digraph V} (hirr : ∀ v, ¬ G.Adj v v)
    {n : ℕ} (hn : 1 ≤ n) {l : List V} (hlen : l.length = n + 1)
    (hchain : l.IsChain G.Adj) (hclosed : l.head? = l.getLast?) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ l.toFinset.card ∧ G.HasCycleOfLength ℓ := by
  have key : ∀ N : ℕ, ∀ l : List V, l.length = N + 1 → 1 ≤ N →
      l.IsChain G.Adj → l.head? = l.getLast? →
      ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ l.toFinset.card ∧ G.HasCycleOfLength ℓ := by
    intro N
    refine Nat.strong_induction_on
      (motive := fun N => ∀ l : List V, l.length = N + 1 → 1 ≤ N →
        l.IsChain G.Adj → l.head? = l.getLast? →
        ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ l.toFinset.card ∧ G.HasCycleOfLength ℓ) N ?_
    intro N IH l hlen hn1 hchain hclosed
    -- 首尾顶点相等：l[0] = l[N]
    have h0 : l[0]'(by omega) = l[N]'(by omega) := by
      have ehead : l.head? = l[0]? := List.head?_eq_getElem?
      have elast : l.getLast? = l[N]? := by
        rw [List.getLast?_eq_getElem?]
        congr 1
        omega
      have e0 : l[0]? = l[N]? := by rw [← ehead, hclosed, elast]
      rw [List.getElem?_eq_getElem (by omega : (0 : ℕ) < l.length),
        List.getElem?_eq_getElem (by omega : N < l.length)] at e0
      exact Option.some.inj e0
    by_cases hnodup : (l.take N).Nodup
    · -- 情形 A：前 N 个顶点互不相同，l 本身就是圈；不同顶点数恰为 N
      have hn2 : 2 ≤ N := by
        rcases Nat.lt_or_ge N 2 with hlt | hge
        · have hn1' : N = 1 := by omega
          subst hn1'
          obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (by simpa using hlen)
          have hab : a = b := by simpa using hclosed
          have hadj : G.Adj a a := by
            have hadj0 := hchain.getElem 0 (by simp)
            simpa [hab] using hadj0
          exact absurd hadj (hirr a)
        · exact hge
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      -- 不同顶点数 = N = m + 1
      have hcard : l.toFinset.card = m + 1 := by
        have hsplit : l = l.take (m + 1) ++ [l[m + 1]'(by omega)] := by
          have h1 : l.take (m + 1) ++ l.drop (m + 1) = l :=
            List.take_append_drop (m + 1) l
          have h2 : l.drop (m + 1) = [l[m + 1]'(by omega)] := by
            rw [List.drop_eq_getElem_cons (by omega : m + 1 < l.length)]
            have hdrop : l.drop (m + 1 + 1) = [] := by
              rw [← List.length_eq_zero_iff, List.length_drop]
              omega
            rw [hdrop]
          calc l = l.take (m + 1) ++ l.drop (m + 1) := h1.symm
            _ = l.take (m + 1) ++ [l[m + 1]'(by omega)] := by rw [h2]
        have hmem : l[m + 1]'(by omega) ∈ (l.take (m + 1)).toFinset := by
          rw [List.mem_toFinset]
          have h0eq : l[m + 1]'(by omega) = l[0]'(by omega) := h0.symm
          rw [h0eq]
          have h0' : (l.take (m + 1))[0]'(by rw [List.length_take]; omega)
              = l[0]'(by omega) := List.getElem_take
          rw [← h0']
          exact List.getElem_mem (by rw [List.length_take]; omega)
        have hto : ([l[m + 1]'(by omega)] : List V).toFinset
            = {l[m + 1]'(by omega)} := by simp
        rw [hsplit, List.toFinset_append, hto, Finset.union_singleton,
          Finset.insert_eq_of_mem hmem, List.toFinset_card_of_nodup hnodup,
          List.length_take, hlen]
        omega
      set f : Fin (m + 1) → V := fun i => l[i.val]'(by have := i.isLt; omega) with hf
      have hf_val : ∀ i : Fin (m + 1), f i = l[i.val]'(by have := i.isLt; omega) :=
        fun i => rfl
      have hinj : Function.Injective f := by
        intro i j hij
        have htake_len : (l.take (m + 1)).length = m + 1 := by
          rw [List.length_take, hlen]
          omega
        have hinj_take := (List.nodup_iff_injective_getElem).mp hnodup
        have hij_elem : l[i.val]'(by omega) = l[j.val]'(by omega) := by
          rw [← hf_val i, ← hf_val j]
          exact hij
        have hij_nat : (l.take (m + 1))[i.val]'(by omega) =
            (l.take (m + 1))[j.val]'(by omega) := by
          rw [List.getElem_take, List.getElem_take]
          exact hij_elem
        have heq : (⟨i.val, by rw [htake_len]; exact i.isLt⟩ :
              Fin (l.take (m + 1)).length) =
            (⟨j.val, by rw [htake_len]; exact j.isLt⟩ :
              Fin (l.take (m + 1)).length) := by
          apply hinj_take
          show (l.take (m + 1))[i.val]'(by omega) =
            (l.take (m + 1))[j.val]'(by omega)
          exact hij_nat
        have h2 := congrArg Fin.val heq
        have hval : i.val = j.val := h2
        exact Fin.ext hval
      have hadj : ∀ i, G.Adj (f i) (f (finRotate (m + 1) i)) := by
        intro i
        by_cases hi : i.val + 1 < m + 1
        · have hrot : (finRotate (m + 1) i).val = i.val + 1 := by
            rw [finRotate_apply]
            exact Fin.val_add_one_of_lt (Fin.lt_def.mpr (by rw [Fin.val_last]; omega))
          have hrot' : finRotate (m + 1) i = ⟨i.val + 1, hi⟩ := Fin.ext hrot
          have hadj0 := hchain.getElem i.val (by omega : i.val + 1 < l.length)
          rw [hrot', hf_val, hf_val]
          exact hadj0
        · have hi' : i.val = m := by
            have := i.isLt
            omega
          have hlast : i = Fin.last m := Fin.ext (by simp [hi'])
          have hrot : finRotate (m + 1) i = 0 := by
            rw [hlast]
            exact finRotate_last
          have hadj1 := hchain.getElem m (by omega : m + 1 < l.length)
          have hfi : f i = l[m]'(by omega) := by
            rw [hf_val]
            congr 1
          have hf0 : f 0 = l[0]'(by omega) := by
            rw [hf_val]
            congr 1
          rw [hrot, hfi, hf0, h0]
          exact hadj1
      have hcyc : G.HasCycleOfLength (m + 1) := Exists.intro f ⟨hinj, hadj⟩
      exact ⟨m + 1, hn2, by omega, hcyc⟩
    · -- 情形 B：前 N 个顶点有重复，切出更短闭游走
      have htake_len : (l.take N).length = N := by
        rw [List.length_take, hlen]
        omega
      have hex : ∃ i j : Fin (l.take N).length, i ≠ j ∧
          (l.take N)[i] = (l.take N)[j] := by
        by_contra hcon
        apply hnodup
        rw [List.nodup_iff_injective_getElem]
        intro a b hab
        by_contra hne
        exact hcon ⟨a, b, hne, hab⟩
      obtain ⟨i, j, hne, hij⟩ := hex
      have hi_lt : i.val < N := by have h := i.isLt; omega
      have hj_lt : j.val < N := by have h := j.isLt; omega
      have hij' : l[i.val]'(by omega) = l[j.val]'(by omega) := by
        have h1 : (l.take N)[i] = l[i.val]'(by omega) := List.getElem_take
        have h2 : (l.take N)[j] = l[j.val]'(by omega) := List.getElem_take
        rw [h1, h2] at hij
        exact hij
      set a := min i.val j.val with ha
      set b := max i.val j.val with hb
      have hne' : i.val ≠ j.val := fun hh => hne (Fin.ext hh)
      have hab : a < b := by omega
      have ha_lt : a < N := by omega
      have hb_lt : b < N := by omega
      have hab_eq : l[a]'(by omega) = l[b]'(by omega) := by
        have h1 : l[a]? = l[b]? := by
          rcases le_total i.val j.val with hle | hle
          · have ea : a = i.val := by simp [ha, min_eq_left hle]
            have eb : b = j.val := by simp [hb, max_eq_right hle]
            rw [ea, eb]
            have e1 := List.getElem?_eq_getElem (show i.val < l.length by omega)
            have e2 := List.getElem?_eq_getElem (show j.val < l.length by omega)
            rw [e1, e2]
            exact congrArg some hij'
          · have ea : a = j.val := by simp [ha, min_eq_right hle]
            have eb : b = i.val := by simp [hb, max_eq_left hle]
            rw [ea, eb]
            have e1 := List.getElem?_eq_getElem (show j.val < l.length by omega)
            have e2 := List.getElem?_eq_getElem (show i.val < l.length by omega)
            rw [e1, e2]
            exact congrArg some hij'.symm
        have e1 := List.getElem?_eq_getElem (show a < l.length by omega)
        have e2 := List.getElem?_eq_getElem (show b < l.length by omega)
        rw [e1, e2] at h1
        exact Option.some.inj h1
      have hlen' : ((l.drop a).take (b - a + 1)).length = b - a + 1 := by
        rw [List.length_take, List.length_drop, hlen]
        omega
      have hchain' : ((l.drop a).take (b - a + 1)).IsChain G.Adj := by
        rw [List.isChain_iff_getElem]
        intro k hk
        rw [hlen'] at hk
        have e1 : ((l.drop a).take (b - a + 1))[k]'(by omega) = l[a + k]'(by omega) := by
          rw [List.getElem_take, List.getElem_drop]
        have e2 : ((l.drop a).take (b - a + 1))[k + 1]'(by omega)
            = l[a + (k + 1)]'(by omega) := by
          rw [List.getElem_take, List.getElem_drop]
        show G.Adj (((l.drop a).take (b - a + 1))[k]'(by omega))
          (((l.drop a).take (b - a + 1))[k + 1]'(by omega))
        rw [e1, e2]
        exact hchain.getElem (a + k) (by omega)
      have hhead' : ((l.drop a).take (b - a + 1)).head? = some (l[a]'(by omega)) := by
        rw [List.head?_eq_getElem?]
        rw [List.getElem?_eq_getElem
          (by omega : (0 : ℕ) < ((l.drop a).take (b - a + 1)).length)]
        congr 1
        rw [List.getElem_take, List.getElem_drop]
        congr 1
      have elast' : ((l.drop a).take (b - a + 1)).getLast? = some (l[b]'(by omega)) := by
        rw [List.getLast?_eq_getElem?]
        have hlen1 : ((l.drop a).take (b - a + 1)).length - 1 = b - a := by omega
        rw [hlen1]
        rw [List.getElem?_eq_getElem
          (by omega : b - a < ((l.drop a).take (b - a + 1)).length)]
        congr 1
        rw [List.getElem_take, List.getElem_drop]
        congr 1
        omega
      have hclosed' : ((l.drop a).take (b - a + 1)).head? =
          ((l.drop a).take (b - a + 1)).getLast? := by
        rw [hhead', elast', hab_eq]
      have hsub : ((l.drop a).take (b - a + 1)).toFinset ⊆ l.toFinset := by
        intro x hx
        rw [List.mem_toFinset] at hx ⊢
        exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
      obtain ⟨ℓ, h2, hle, hcyc⟩ := IH (b - a) (by omega)
        ((l.drop a).take (b - a + 1)) hlen' (by omega) hchain' hclosed'
      exact ⟨ℓ, h2, le_trans hle (Finset.card_le_card hsub), hcyc⟩
  exact key n l hlen hn hchain hclosed

/-- 链的拼接：`l₁` 的末元是 `x`，`x :: l₂` 是链，则 `l₁ ++ l₂` 是链。 -/
private theorem isChain_append_cons {V : Type*} {R : V → V → Prop} {l₁ l₂ : List V}
    {x : V} (h₁ : l₁.IsChain R) (h₂ : (x :: l₂).IsChain R)
    (hlast : l₁.getLast? = some x) : (l₁ ++ l₂).IsChain R := by
  revert h₁ hlast
  induction l₁ with
  | nil =>
    intro h₁ hlast
    simp at hlast
  | cons a l₁ ih =>
    intro h₁ hlast
    by_cases hl₁ : l₁ = []
    · subst hl₁
      have hax : a = x := by simpa using hlast
      subst hax
      exact h₂
    · rw [List.isChain_cons] at h₁
      rw [List.cons_append, List.isChain_cons]
      obtain ⟨hhead, htail⟩ := h₁
      refine ⟨?_, ?_⟩
      · intro b hb
        have hb' : l₁.head? = some b := by
          have h : (l₁ ++ l₂).head? = some b := hb
          rwa [List.head?_append_of_ne_nil l₁ hl₁] at h
        exact hhead b hb'
      · exact ih htail (by
          have h := hlast
          rw [List.getLast?_cons] at h
          have hgd : l₁.getLast?.getD a = x := Option.some.inj h
          obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp (by
            intro hne
            exact hl₁ (List.getLast?_eq_none_iff.mp hne))
          rw [hy] at hgd
          rw [hy]
          exact congrArg some hgd)

/-- 左部非空则拼接非空。 -/
private theorem append_ne_nil_left {V : Type*} {l₁ l₂ : List V} (h : l₁ ≠ []) :
    l₁ ++ l₂ ≠ [] := by
  intro h'
  apply h
  have hl : l₁.length = 0 := by
    have hc := congrArg List.length h'
    simp only [List.length_append, List.length_nil, Nat.add_eq_zero_iff] at hc
    exact hc.1
  exact List.length_eq_zero_iff.mp hl

/-- 步骤 (5) 之搬运：H-圈的弧逐条换成 G-游走（旧弧 1 步；新弧经 F 内游走 +
`y'→y''` 两步），拼成 G 中闭游走列表；其不同顶点都在 `S_{i-1}` 或 ψ' 像里，
故不同顶点数 ≤ ℓ + |S_{i-1}|。ℓ ≥ 1 即可（环情形 ℓ = 1 时也成立）。 -/
public theorem step5_transport {V : Type} [Fintype V] (G : Digraph V)
    (tgt sink : V → V)
    {x : V} {i : ℕ} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (htgt : ∀ y, y ∈ Sphere G x (i - 1) → tgt y ∈ Ball G x (i - 2))
    (hsink : ∀ y (hy : y ∈ Sphere G x (i - 1)),
      ∃ hs : sink y ∈ Sphere G x (i - 1),
      (G.inducedSubgraph (Sphere G x (i - 1))).Reachable ⟨y, hy⟩ ⟨sink y, hs⟩ ∧
      G.Adj (sink y) (tgt y))
    (f : Fin ℓ → ↥(Ball G x (i - 1)))
    (hadj : ∀ j, G.Adj (f j).1 (f (finRotate ℓ j)).1 ∨
      ((f j).1 ∈ Sphere G x (i - 1) ∧
        G.Adj (tgt (f j).1) (f (finRotate ℓ j)).1)) :
    ∃ L : List V, L.IsChain G.Adj ∧ L.head? = L.getLast? ∧ 2 ≤ L.length ∧
      L.toFinset.card ≤ ℓ + (Sphere G x (i - 1)).card := by
  obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  subst hm
  set S := Sphere G x (i - 1) with hS
  set F := G.inducedSubgraph S with hF
  set ψ' : Fin (m + 1) → V := fun j =>
    if (f j).1 ∈ S then tgt (f j).1 else (f j).1 with hψ'
  set e : ℕ → V := fun k =>
    if h : k < m + 1 then (f ⟨k, h⟩).1 else (f ⟨0, by omega⟩).1 with he
  have he0 : e 0 = (f ⟨0, by omega⟩).1 := by
    simp only [he, dif_pos (by omega : (0 : ℕ) < m + 1)]
  have key : ∀ k : ℕ, k ≤ m + 1 → ∃ L : List V, L.IsChain G.Adj ∧
      L.head? = some (f ⟨0, by omega⟩).1 ∧ L.getLast? = some (e k) ∧ L ≠ [] ∧
      k + 1 ≤ L.length ∧
      (∀ v ∈ L, v ∈ S ∨ v ∈ Finset.image ψ' Finset.univ) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[(f ⟨0, by omega⟩).1], List.IsChain.singleton _,
        by simp, by simp [he0], by simp, by simp, ?_⟩
      intro v hv
      simp only [List.mem_singleton] at hv
      rw [hv]
      by_cases hmem : (f ⟨0, by omega⟩).1 ∈ S
      · exact Or.inl hmem
      · exact Or.inr (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
          by simp only [hψ', if_neg hmem]⟩)
    | succ k ih =>
      intro hk
      obtain ⟨L, hchain, hhead, hlast, hne, hlenk, hverts⟩ := ih (by omega)
      have hkℓ : k < m + 1 := by omega
      have hadjk := hadj ⟨k, hkℓ⟩
      have hek : e k = (f ⟨k, hkℓ⟩).1 := by simp only [he, dif_pos hkℓ]
      have hend : e (k + 1) = (f (finRotate (m + 1) ⟨k, hkℓ⟩)).1 := by
        by_cases hlt : k + 1 < m + 1
        · have hrot : finRotate (m + 1) ⟨k, hkℓ⟩ = ⟨k + 1, hlt⟩ := by
            apply Fin.ext
            rw [finRotate_apply]
            exact Fin.val_add_one_of_lt
              (Fin.lt_def.mpr (by rw [Fin.val_last]; show k < m; omega))
          simp only [he, dif_pos hlt, hrot]
        · have hke : k = m := by omega
          have hlast' : (⟨k, hkℓ⟩ : Fin (m + 1)) = Fin.last m := by
            apply Fin.ext
            show k = m
            omega
          have hrot : finRotate (m + 1) ⟨k, hkℓ⟩ = ⟨0, by omega⟩ := by
            rw [hlast', finRotate_last]
            exact Fin.ext (by simp)
          simp only [he, dif_neg hlt, hrot]
      have hheadmem : e (k + 1) ∈ S ∨
          e (k + 1) ∈ Finset.image ψ' Finset.univ := by
        by_cases hmem : (f (finRotate (m + 1) ⟨k, hkℓ⟩)).1 ∈ S
        · exact Or.inl (hend ▸ hmem)
        · exact Or.inr (Finset.mem_image.mpr ⟨finRotate (m + 1) ⟨k, hkℓ⟩,
            Finset.mem_univ _,
            by rw [hend]; simp only [hψ', if_neg hmem]⟩)
      rcases hadjk with hold | ⟨hnewS, hnew⟩
      · -- 旧弧：rest = [e (k+1)]
        refine ⟨L ++ [e (k + 1)], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · apply isChain_append_cons hchain _ hlast
          have h2 : (e k :: [e (k + 1)]).IsChain G.Adj := by
            rw [List.isChain_cons]
            refine ⟨?_, List.IsChain.singleton _⟩
            intro b hb
            simp at hb
            rw [← hb, hek, hend]
            exact hold
          exact h2
        · rwa [List.head?_append_of_ne_nil L hne, hhead]
        · rw [List.getLast?_eq_some_iff]
          exact ⟨L, rfl⟩
        · exact append_ne_nil_left hne
        · rw [List.length_append]
          simp only [List.length_singleton]
          omega
        · intro v hv
          rw [List.mem_append, List.mem_singleton] at hv
          rcases hv with hv | hv
          · exact hverts v hv
          · rw [hv]; exact hheadmem
      · -- 新弧：F-游走 + [tgt, e (k+1)]
        obtain ⟨hs, hreach, hadj'⟩ := hsink (f ⟨k, hkℓ⟩).1 hnewS
        obtain ⟨n, w⟩ := Digraph.exists_walk_of_reachable hreach
        obtain ⟨l, hchainF, hlenF, hheadF, hlastF⟩ := w.toList
        have hchainG : (l.map Subtype.val).IsChain G.Adj := by
          rw [List.isChain_iff_getElem]
          intro j hj
          rw [List.length_map] at hj
          rw [List.getElem_map, List.getElem_map]
          exact inducedSubgraph_adj.mp (hchainF.getElem j (by omega))
        have hheadG : (l.map Subtype.val).head? = some (f ⟨k, hkℓ⟩).1 := by
          rw [List.head?_map, hheadF]
          simp
        have hlastG : (l.map Subtype.val).getLast? = some (sink (f ⟨k, hkℓ⟩).1) := by
          rw [List.getLast?_map, hlastF]
          simp
        have hlmne : (l.map Subtype.val) ≠ [] := by
          intro h
          rw [h] at hheadG
          simp at hheadG
        have hvertslm : ∀ v ∈ (l.map Subtype.val), v ∈ S := by
          intro v hv
          rw [List.mem_map] at hv
          obtain ⟨a, _, rfl⟩ := hv
          exact a.2
        obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.mp hheadG
        have hchainseg : ((l.map Subtype.val) ++
            [tgt (f ⟨k, hkℓ⟩).1, e (k + 1)]).IsChain G.Adj := by
          apply isChain_append_cons hchainG _ hlastG
          rw [List.isChain_cons]
          refine ⟨?_, ?_⟩
          · intro b hb
            simp at hb
            rw [← hb]
            exact hadj'
          · rw [List.isChain_cons]
            refine ⟨?_, List.IsChain.singleton _⟩
            intro b hb
            simp at hb
            rw [← hb, hend]
            exact hnew
        have h2 : ((f ⟨k, hkℓ⟩).1 ::
            (ys ++ [tgt (f ⟨k, hkℓ⟩).1, e (k + 1)])).IsChain G.Adj := by
          rw [← List.cons_append, ← hys]
          exact hchainseg
        have hseg'ne : ys ++ [tgt (f ⟨k, hkℓ⟩).1, e (k + 1)] ≠ [] := by
          intro h
          have h2' := congrArg List.length h
          simp at h2'
        refine ⟨L ++ (ys ++ [tgt (f ⟨k, hkℓ⟩).1, e (k + 1)]), ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact isChain_append_cons hchain h2 (by rw [hek] at hlast; exact hlast)
        · rwa [List.head?_append_of_ne_nil L hne, hhead]
        · rw [List.getLast?_eq_some_iff]
          exact ⟨L ++ ys ++ [tgt (f ⟨k, hkℓ⟩).1], by simp [List.append_assoc]⟩
        · exact append_ne_nil_left hne
        · have hseg'1 : 1 ≤ (ys ++ [tgt (f ⟨k, hkℓ⟩).1, e (k + 1)]).length :=
            Nat.pos_of_ne_zero (fun h => hseg'ne (List.length_eq_zero_iff.mp h))
          rw [List.length_append]
          omega
        · intro v hv
          rw [List.mem_append] at hv
          rcases hv with hv | hv
          · exact hverts v hv
          · rw [List.mem_append] at hv
            rcases hv with hv | hv
            · exact Or.inl (hvertslm v (by rw [hys]; exact List.mem_cons_of_mem _ hv))
            · rw [List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact Or.inr (Finset.mem_image.mpr ⟨⟨k, hkℓ⟩, Finset.mem_univ _,
                  by simp only [hψ', if_pos hnewS]⟩)
              · rw [List.mem_singleton] at hv
                rw [hv]
                exact hheadmem
  obtain ⟨L, hchain, hhead, hlast, hne, hlenL, hverts⟩ := key (m + 1) le_rfl
  refine ⟨L, hchain, ?_, ?_, ?_⟩
  · rw [hhead, hlast]
    congr 1
    simp only [he, dif_neg (by omega : ¬ m + 1 < m + 1)]
  · omega
  · have hsub : L.toFinset ⊆ S ∪ Finset.image ψ' Finset.univ := by
      intro v hv
      rw [List.mem_toFinset] at hv
      rcases hverts v hv with h | h
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr h)
    calc L.toFinset.card ≤ (S ∪ Finset.image ψ' Finset.univ).card :=
          Finset.card_le_card hsub
      _ ≤ S.card + (Finset.image ψ' Finset.univ).card := Finset.card_union_le _ _
      _ ≤ S.card + (m + 1) := by
        have h1 := Finset.card_image_le (s := Finset.univ) (f := ψ')
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega
      _ = (m + 1) + S.card := by omega

/-- 嫁接图 H 的最小出度仍为 k₁：`y ∈ T_{i-2}` 时用 y 自身的出边（全在 `T_{i-1}` 内）；
`y ∈ S_{i-1}` 时用 `tgt y ∈ T_{i-2}` 的出边（全在 `T_{i-1}` 内），按新边计入 H。
计数用出邻集的 attach + image（`Finset.attachFinset` 不存在）。 -/
private theorem step5_graft_minDegree {k₁ : ℕ} {V : Type} [Fintype V] (G : Digraph V)
    (hreg : ∀ v, G.outDegree v = k₁)
    {x : V} {i : ℕ} (hi2 : 2 ≤ i)
    (tgt : V → V) (htgt : ∀ y, y ∈ Sphere G x (i - 1) → tgt y ∈ Ball G x (i - 2))
    (H : Digraph ↥(Ball G x (i - 1)))
    (hH : ∀ u v : ↥(Ball G x (i - 1)),
      H.Adj u v ↔ G.Adj u.1 v.1 ∨ (u.1 ∈ Sphere G x (i - 1) ∧ G.Adj (tgt u.1) v.1)) :
    ∀ u, k₁ ≤ H.outDegree u := by
  intro u
  obtain ⟨y, hy⟩ := u
  -- 每条 w0 ∈ T_{i-2} 的出边都落在 T_{i-1} 内
  have hwT : ∀ w0 : V, w0 ∈ Ball G x (i - 2) → ∀ w, G.Adj w0 w →
      w ∈ Ball G x (i - 1) := by
    intro w0 hw0 w hw
    rw [mem_ball]
    refine ⟨reachable_trans (mem_ball.mp hw0).1
      (reachable_of_walk (Walk.of_adj hw)), ?_⟩
    have hle := dist_le_succ_of_adj (mem_ball.mp hw0).1 hw
    have hdist := (mem_ball.mp hw0).2
    omega
  -- 通用：w0 ∈ T_{i-2} 且其出边都给出 H 的出边，则 H 出度 ≥ k₁
  have key : ∀ w0 : V, w0 ∈ Ball G x (i - 2) →
      (∀ w : ↥(Ball G x (i - 1)), G.Adj w0 w.1 → H.Adj ⟨y, hy⟩ w) →
      k₁ ≤ H.outDegree ⟨y, hy⟩ := by
    intro w0 hw0 hedge
    rw [outDegree_eq_card_filter]
    have hAcard : (Finset.univ.filter (fun w => G.Adj w0 w)).card = k₁ := by
      rw [← outDegree_eq_card_filter]
      exact hreg w0
    set g : {w // w ∈ Finset.univ.filter (fun w => G.Adj w0 w)} →
        ↥(Ball G x (i - 1)) :=
      fun a => ⟨a.1, hwT w0 hw0 a.1 (Finset.mem_filter.mp a.2).2⟩ with hg
    have hginj : Function.Injective g := by
      intro a b hab
      have h1 : a.1 = b.1 := by
        have h := congrArg Subtype.val hab
        exact h
      exact Subtype.ext h1
    have hsub : (Finset.univ.filter (fun w => G.Adj w0 w)).attach.image g ⊆
        Finset.univ.filter (fun v : ↥(Ball G x (i - 1)) => H.Adj ⟨y, hy⟩ v) := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨a, -, rfl⟩ := hv
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hedge _ ?_⟩
      have h1 : (g a : ↥(Ball G x (i - 1))).1 = a.1 := rfl
      rw [h1]
      exact (Finset.mem_filter.mp a.2).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hginj, Finset.card_attach, hAcard] at hcard
    exact hcard
  by_cases hy2 : y ∈ Ball G x (i - 2)
  · exact key y hy2 (fun w hw => (hH ⟨y, hy⟩ w).mpr (Or.inl hw))
  · have hyS : y ∈ Sphere G x (i - 1) := by
      obtain ⟨hreach, hdist⟩ := mem_ball.mp hy
      refine mem_sphere.mpr ⟨hreach, ?_⟩
      by_contra hcon
      have hle : dist G x y ≤ i - 2 := by omega
      exact hy2 (mem_ball.mpr ⟨hreach, hle⟩)
    exact key (tgt y) (htgt y hyS) (fun w hw => (hH ⟨y, hy⟩ w).mpr (Or.inr ⟨hyS, hw⟩))

/-- Theorem 1 步骤 (5)（Hoàng–Reed 1987 原文的不等式 (5)）：
`G` 为反例、每点出度恰 `k₁`、`i` 为使 `|T_i| < i * k₁` 的下标（`2 ≤ i ≤ (t+1)/2`，
`|S_i| ≥ 1`、`|S_i| < k₁`），`S_{i-1}` 的诱导子图无圈，则 `G` 有长
`ℓ ≤ ⌈t/2⌉ + |S_{i-1}|`（写成 `(t+1)/2 + |S_{i-1}|`）的圈。
证明按原文：由 step5_sink 取 sink/tgt，在 `T_{i-1}` 上建嫁接图 H（旧边 + 新边）；
H 有环则由 `y ⇝ y' → y'' → y` 直接得圈（transport ℓ = 1）；否则 H 无环、最小出度
≥ k₁（`step5_graft_minDegree`）、顶点少于 G，由顶点最小性得 H-圈，
再经 transport + `closedWalk_cycle_le_card` 得 G 的圈，长 ≤ ℓ + |S_{i-1}|，
而 H-圈长 `ℓ ≤ (t+1)/2`（因 `|T_{i-1}| < i * k₁` 且 `2i ≤ t+1`）。
`hmin` 即顶点最小性（总装配时由 `exists_minimal_counterexample` 供给）。 -/
public theorem step5_cycle {k₁ : ℕ} {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hG : IsCounterexample k₁ G)
    (hreg : ∀ v, G.outDegree v = k₁)
    {n t : ℕ} (hn : Fintype.card V = n) (ht2 : t * k₁ < n + k₁)
    (hmin : ∀ {V' : Type} [Fintype V'] [Nonempty V'] (H : Digraph V'),
      Fintype.card V' < n → (∀ v, ¬ H.Adj v v) → (∀ v, k₁ ≤ H.outDegree v) →
      ∃ ℓ, 2 ≤ ℓ ∧ ℓ * k₁ < Fintype.card V' + k₁ ∧ H.HasCycleOfLength ℓ)
    {x : V} {i : ℕ} (hi_pos : 1 ≤ i) (hi2 : 2 ≤ i) (hi_le : 2 * i ≤ t + 1)
    (hi_small : (Ball G x i).card < i * k₁)
    (hr1 : 1 ≤ (Sphere G x i).card) (hr2 : (Sphere G x i).card < k₁)
    (hacyc : ∀ ℓ, 2 ≤ ℓ →
      ¬ (G.inducedSubgraph (Sphere G x (i - 1))).HasCycleOfLength ℓ) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ (t + 1) / 2 + (Sphere G x (i - 1)).card ∧
      G.HasCycleOfLength ℓ := by
  obtain ⟨hirr, hdeg, hno⟩ := hG
  -- 计数：|T_{i-1}| < n 且 |T_{i-1}| < i * k₁
  have hsum : (Ball G x i).card
      = (Ball G x (i - 1)).card + (Sphere G x i).card := by
    have hi_eq : i - 1 + 1 = i := by omega
    have h := card_ball_succ (G := G) x (i - 1)
    rw [hi_eq] at h
    exact h
  have hTi : (Ball G x i).card ≤ n := by
    have hle := Finset.card_le_card (Finset.subset_univ (Ball G x i))
    rw [Finset.card_univ, hn] at hle
    exact hle
  have hTlt : (Ball G x (i - 1)).card < n := by omega
  have hTlt2 : (Ball G x (i - 1)).card < i * k₁ := by omega
  -- 对 S_{i-1} 上的每个点选汇点与目标
  have hchoice : ∀ a : ↥(Sphere G x (i - 1)), ∃ y' y'' : V,
      ∃ hy' : y' ∈ Sphere G x (i - 1),
      y'' ∈ Ball G x (i - 2) ∧
      (G.inducedSubgraph (Sphere G x (i - 1))).Reachable a ⟨y', hy'⟩ ∧
      G.Adj y' y'' := by
    intro a
    obtain ⟨y', y'', hy', hy'', hreach, -, hadj⟩ :=
      step5_sink G hirr hreg hi2 hr2 hacyc a.2
    exact ⟨y', y'', hy', hy'', hreach, hadj⟩
  choose sinkS tgtS hsinkS htgtS hreachS hadjS using hchoice
  set sink : V → V := fun y =>
    if h : y ∈ Sphere G x (i - 1) then sinkS ⟨y, h⟩ else y with hsinkdef
  set tgt : V → V := fun y =>
    if h : y ∈ Sphere G x (i - 1) then tgtS ⟨y, h⟩ else y with htgdef
  have htgt : ∀ y, y ∈ Sphere G x (i - 1) → tgt y ∈ Ball G x (i - 2) := by
    intro y hy
    simp only [htgdef, dif_pos hy]
    exact htgtS ⟨y, hy⟩
  have hsink : ∀ y (hy : y ∈ Sphere G x (i - 1)),
      ∃ hs : sink y ∈ Sphere G x (i - 1),
      (G.inducedSubgraph (Sphere G x (i - 1))).Reachable ⟨y, hy⟩ ⟨sink y, hs⟩ ∧
      G.Adj (sink y) (tgt y) := by
    intro y hy
    have hsinkeq : sink y = sinkS ⟨y, hy⟩ := by simp only [hsinkdef, dif_pos hy]
    have htgteq : tgt y = tgtS ⟨y, hy⟩ := by simp only [htgdef, dif_pos hy]
    have hs : sink y ∈ Sphere G x (i - 1) := by
      rw [hsinkeq]; exact hsinkS ⟨y, hy⟩
    refine ⟨hs, ?_, ?_⟩
    · have hreach := hreachS ⟨y, hy⟩
      have heq : (⟨sink y, hs⟩ : ↥(Sphere G x (i - 1))) =
          ⟨sinkS ⟨y, hy⟩, hsinkS ⟨y, hy⟩⟩ := Subtype.ext hsinkeq
      rw [heq]
      exact hreach
    · rw [hsinkeq, htgteq]
      exact hadjS ⟨y, hy⟩
  -- 嫁接图 H：T_{i-1} 上的图，旧边 + 新边
  set H : Digraph ↥(Ball G x (i - 1)) := ⟨fun u v =>
    G.Adj u.1 v.1 ∨ (u.1 ∈ Sphere G x (i - 1) ∧ G.Adj (tgt u.1) v.1)⟩ with hHdef
  have hH : ∀ u v : ↥(Ball G x (i - 1)),
      H.Adj u v ↔ G.Adj u.1 v.1 ∨
        (u.1 ∈ Sphere G x (i - 1) ∧ G.Adj (tgt u.1) v.1) :=
    fun u v => Iff.rfl
  have hminH : ∀ u, k₁ ≤ H.outDegree u :=
    step5_graft_minDegree G hreg hi2 tgt htgt H hH
  have hx : x ∈ Ball G x (i - 1) := by
    rw [mem_ball]
    refine ⟨reachable_refl x, ?_⟩
    rw [dist_self]
    omega
  haveI : Nonempty ↥(Ball G x (i - 1)) := ⟨⟨x, hx⟩⟩
  -- 环情形 vs 无环情形
  by_cases hloop : ∃ y : ↥(Ball G x (i - 1)), H.Adj y y
  · obtain ⟨⟨y, hyT⟩, hloop'⟩ := hloop
    rcases (hH ⟨y, hyT⟩ ⟨y, hyT⟩).mp hloop' with hgyy | ⟨hyS, hty⟩
    · exact absurd hgyy (hirr y)
    · obtain ⟨L, hchain, hheadlast, hlen2, hcard⟩ :=
        step5_transport G tgt sink (x := x) (i := i) (ℓ := 1) (by omega)
          htgt hsink (fun _ => ⟨y, hyT⟩) (by
            intro j
            exact Or.inr ⟨hyS, hty⟩)
      obtain ⟨ℓ', hℓ'2, hℓ'le, hℓ'cyc⟩ := closedWalk_cycle_le_card hirr
        (n := L.length - 1) (by omega) (by omega) hchain hheadlast
      refine ⟨ℓ', hℓ'2, ?_, hℓ'cyc⟩
      have ht1 : 1 ≤ (t + 1) / 2 := by omega
      omega
  · push_neg at hloop
    obtain ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩ :=
      hmin H (by rw [Fintype.card_coe]; exact hTlt) hloop hminH
    rw [Fintype.card_coe] at hℓlt
    have hk1 : 0 < k₁ := by omega
    have h1 : ℓ * k₁ < (i + 1) * k₁ := by
      have h2 : (i + 1) * k₁ = i * k₁ + k₁ := by rw [add_mul, one_mul]
      omega
    have hℓle : ℓ ≤ (t + 1) / 2 := by
      have h2 : ℓ < i + 1 := Nat.lt_of_mul_lt_mul_right h1
      have hi2' : i ≤ (t + 1) / 2 := by omega
      omega
    obtain ⟨f, hinj, hadj⟩ := hℓcyc
    obtain ⟨L, hchain, hheadlast, hlen2, hcard⟩ :=
      step5_transport G tgt sink (x := x) (i := i) (ℓ := ℓ) (by omega)
        htgt hsink f (by
          intro j
          exact (hH _ _).mp (hadj j))
    obtain ⟨ℓ', hℓ'2, hℓ'le, hℓ'cyc⟩ := closedWalk_cycle_le_card hirr
      (n := L.length - 1) (by omega) (by omega) hchain hheadlast
    exact ⟨ℓ', hℓ'2, by omega, hℓ'cyc⟩

/-- Theorem 1 步骤 (6)（Hoàng–Reed 1987 原文收尾）：
由 step5 的圈（长 `≤ ⌈t/2⌉ + |S_{i-1}|`）+ 反例性质（一切圈长 `> t`）
+ step4（`|S_{i-1}| + r < 2k₁`）+ 步骤 (2) 下界（`k₁ < 2r`）+ `n ≤ t·k₁`，
得 `n ≤ 3k₁²`。
证明：先由 `ℓ ≤ t` 会推出 `ℓ·k₁ ≤ t·k₁ < n + k₁` 得 `ℓ > t`；
于是 `t < ⌈t/2⌉ + |S_{i-1}|`，`omega` 得 `t < 3k₁`；
末端乘法走 `Nat.mul_le_mul_right`。 -/
public theorem step6_bound {k₁ : ℕ} {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hG : IsCounterexample k₁ G)
    {n t : ℕ} (hn : Fintype.card V = n) (ht2 : t * k₁ < n + k₁) (htn : n ≤ t * k₁)
    {x : V} {i : ℕ}
    (hcycle : ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ (t + 1) / 2 + (Sphere G x (i - 1)).card ∧
      G.HasCycleOfLength ℓ)
    (h4 : (Sphere G x (i - 1)).card < 2 * k₁ - (Sphere G x i).card)
    (h2 : k₁ < 2 * (Sphere G x i).card)
    (hr2 : (Sphere G x i).card < k₁) :
    n ≤ 3 * k₁ ^ 2 := by
  obtain ⟨-, -, hno⟩ := hG
  obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ := hcycle
  -- `G` 的一切圈长 `> t`
  have hℓt : t < ℓ := by
    by_contra hcon
    push_neg at hcon
    have hle : ℓ * k₁ ≤ t * k₁ := Nat.mul_le_mul_right _ hcon
    have hlt : ℓ * k₁ < Fintype.card V + k₁ := by rw [hn]; omega
    exact hno ⟨ℓ, hℓ2, hlt, hℓcyc⟩
  -- 故 `t < 3k₁`
  have ht3 : t < 3 * k₁ := by omega
  -- 末端乘法
  have hmul1 : t * k₁ ≤ (3 * k₁ - 1) * k₁ :=
    Nat.mul_le_mul_right _ (by omega : t ≤ 3 * k₁ - 1)
  have hmul2 : (3 * k₁ - 1) * k₁ ≤ (3 * k₁) * k₁ :=
    Nat.mul_le_mul_right _ (by omega)
  have hmul3 : (3 * k₁) * k₁ = 3 * k₁ ^ 2 := by rw [pow_two, mul_assoc]
  omega

/-- Theorem 1 步骤 (2) 的 `r` 界（`r = |S_i|`）：`1 ≤ r`、`r < k₁`、`k₁ < 2r`。
- `r < k₁`：`i` 的最小性 + `card_ball_succ`。
- `1 ≤ r`：反设 `r = 0`。`i = 1` 时 `|T_1| = 1 + |S_1| ≥ 1 + k₁` 矛盾；
  `i ≥ 2` 时 `T_{i-1}` 的诱导子图 `F` 最小出度仍 `≥ k₁` 且 `|F| < n`，
  由顶点最小性得短圈，搬回 `G` 矛盾。
- `k₁ < 2r`：取前两项调 `step3_ineq`，再非线性推导（设 `s = k₁ - r`，
  由 `t·s < ⌈t/2⌉·k₁ - r` 与 `k₁ = r + s`、`r ≤ s` 化出
  `⌊t/2⌋·s < (⌈t/2⌉-1)·r ≤ (⌈t/2⌉-1)·s`，与 `⌈t/2⌉ ≤ ⌊t/2⌋ + 1` 矛盾）。 -/
public theorem step2_bounds {k₁ : ℕ} {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hCH : ∀ k, 0 < k → k < k₁ → CaccettaHaggkvistFor k)
    (hG : IsCounterexample k₁ G)
    {n t : ℕ} (hn : Fintype.card V = n) (ht2 : t * k₁ < n + k₁)
    (hmin : ∀ {V' : Type} [Fintype V'] [Nonempty V'] (H : Digraph V'),
      Fintype.card V' < n → (∀ v, ¬ H.Adj v v) → (∀ v, k₁ ≤ H.outDegree v) →
      ∃ ℓ, 2 ≤ ℓ ∧ ℓ * k₁ < Fintype.card V' + k₁ ∧ H.HasCycleOfLength ℓ)
    {x : V} {i : ℕ} (hi_pos : 1 ≤ i) (hi_le : 2 * i ≤ t + 1)
    (hmin_i : ∀ j, j < i → j * k₁ ≤ (Ball G x j).card)
    (hi_small : (Ball G x i).card < i * k₁) :
    1 ≤ (Sphere G x i).card ∧ (Sphere G x i).card < k₁ ∧
      k₁ < 2 * (Sphere G x i).card := by
  have hGcopy := hG
  obtain ⟨hirr, hdeg, hno⟩ := hG
  -- `0 < k₁`（否则 `|T_i| < 0`）
  have hk1 : 0 < k₁ := by
    rcases Nat.eq_zero_or_pos k₁ with h0 | hpos
    · subst h0
      simp at hi_small
    · exact hpos
  -- 球的计数递推
  have hsum : (Ball G x i).card
      = (Ball G x (i - 1)).card + (Sphere G x i).card := by
    have hi_eq : i - 1 + 1 = i := by omega
    have h := card_ball_succ (G := G) x (i - 1)
    rw [hi_eq] at h
    exact h
  -- `r < k₁`
  have hr2 : (Sphere G x i).card < k₁ := by
    have h1 : (i - 1) * k₁ ≤ (Ball G x (i - 1)).card := by
      by_cases hi1 : i = 1
      · have hi0 : i - 1 = 0 := by omega
        rw [hi0, zero_mul]
        exact Nat.zero_le _
      · exact hmin_i (i - 1) (by omega)
    have h3 : (i - 1) * k₁ + k₁ = i * k₁ := by
      have h : (i - 1) * k₁ + 1 * k₁ = i * k₁ := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hi_pos]
      rwa [one_mul] at h
    omega
  -- `1 ≤ r`
  have hr1 : 1 ≤ (Sphere G x i).card := by
    by_contra hcon
    push_neg at hcon
    have hr0 : (Sphere G x i).card = 0 := by omega
    by_cases hi1 : i = 1
    · subst hi1
      have hS1 : k₁ ≤ (Sphere G x 1).card := by
        have hsub : Finset.univ.filter (fun w => G.Adj x w) ⊆ Sphere G x 1 := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨-, hwx⟩ := hw
          rw [mem_sphere]
          refine ⟨?_, ?_⟩
          · exact reachable_of_walk (Walk.of_adj hwx)
          · have hle := dist_le_of_walk (Walk.of_adj hwx)
            have hne : w ≠ x := by
              intro h
              subst h
              exact hirr w hwx
            have h0 : dist G x w ≠ 0 := by
              intro h0
              have hwx' := eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hwx)) h0
              exact hne hwx'.symm
            omega
        have hdeg1 : k₁ ≤ (Finset.univ.filter (fun w => G.Adj x w)).card := by
          rw [← outDegree_eq_card_filter]
          exact hdeg x
        exact le_trans hdeg1 (Finset.card_le_card hsub)
      have hT1 : (Ball G x 1).card = 1 + (Sphere G x 1).card := by
        have h := card_ball_succ (G := G) x 0
        rw [ball_zero, Finset.card_singleton] at h
        exact h
      omega
    · have hi2 : 2 ≤ i := by omega
      -- 出邻落在 `T_i` 内（与 step3 的 `hmem` 相同）
      have hmem : ∀ v, v ∈ Ball G x (i - 1) → ∀ w, G.Adj v w →
          w ∈ Ball G x (i - 1) ∨ w ∈ Sphere G x i := by
        intro v hv w hw
        rw [mem_ball] at hv
        have hwball : w ∈ Ball G x i := by
          rw [mem_ball]
          refine ⟨reachable_trans hv.1 (reachable_of_walk (Walk.of_adj hw)), ?_⟩
          have hle := dist_le_succ_of_adj hv.1 hw
          omega
        have hdist : dist G x w ≤ i := (mem_ball.mp hwball).2
        have hreach : Reachable G x w := (mem_ball.mp hwball).1
        by_cases hle : dist G x w ≤ i - 1
        · exact Or.inl (mem_ball.mpr ⟨hreach, hle⟩)
        · exact Or.inr (mem_sphere.mpr ⟨hreach, by omega⟩)
      -- `F` 上每点出度 `≥ k₁`（`r = 0`）
      have hminF : ∀ a : ↥(Ball G x (i - 1)),
          k₁ ≤ (G.inducedSubgraph (Ball G x (i - 1))).outDegree a := by
        intro a
        have hle := minOutDegree_induced_ge (Ball G x (i - 1)) (Sphere G x i) hdeg hmem a
        rw [hr0, Nat.sub_zero] at hle
        exact hle
      have hx : x ∈ Ball G x (i - 1) := by
        rw [mem_ball]
        refine ⟨reachable_refl x, ?_⟩
        rw [dist_self]
        omega
      haveI : Nonempty ↥(Ball G x (i - 1)) := ⟨⟨x, hx⟩⟩
      -- `|F| < n`
      have hFlt : (Ball G x (i - 1)).card < n := by
        have hleTi : (Ball G x (i - 1)).card ≤ (Ball G x i).card :=
          Finset.card_le_card (ball_mono (G := G) (by omega : i - 1 ≤ i))
        have hi_le2 : i ≤ (t + 1) / 2 := by omega
        have hm1 : i * k₁ ≤ (t + 1) / 2 * k₁ := Nat.mul_le_mul_right _ hi_le2
        have ht3 : 3 ≤ t := by omega
        have hm2 : (t + 1) / 2 * k₁ ≤ (t - 1) * k₁ :=
          Nat.mul_le_mul_right _ (by omega)
        have hsub : (t - 1) * k₁ = t * k₁ - k₁ := by
          rw [Nat.sub_mul, one_mul]
        have hm3 : (t - 1) * k₁ < n := by omega
        omega
      -- 对 `F` 用顶点最小性
      obtain ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩ :=
        hmin (G.inducedSubgraph (Ball G x (i - 1)))
          (by rw [Fintype.card_coe]; exact hFlt)
          (fun a => inducedSubgraph_irrefl hirr a) hminF
      rw [Fintype.card_coe] at hℓlt
      obtain ⟨f, hinj, hadj⟩ := hℓcyc
      have hℓcycG : G.HasCycleOfLength ℓ :=
        ⟨Subtype.val ∘ f, Subtype.val_injective.comp hinj,
          fun i => inducedSubgraph_adj.mp (hadj i)⟩
      have hlt : ℓ * k₁ < Fintype.card V + k₁ := by rw [hn]; omega
      exact hno ⟨ℓ, hℓ2, hlt, hℓcycG⟩
  -- `k₁ < 2r`：调 `step3_ineq` 再非线性推导
  have hr3 : k₁ < 2 * (Sphere G x i).card := by
    by_contra hcon
    push_neg at hcon
    have h3ineq := step3_ineq G hCH hGcopy hn ht2 hi_pos hi_le hi_small hr1 hr2
    have hks : k₁ = (Sphere G x i).card + (k₁ - (Sphere G x i).card) := by omega
    have hrs : (Sphere G x i).card ≤ k₁ - (Sphere G x i).card := by omega
    have hts : t * (k₁ - (Sphere G x i).card)
        = (t + 1) / 2 * (k₁ - (Sphere G x i).card)
          + t / 2 * (k₁ - (Sphere G x i).card) := by
      conv_lhs => rw [show t = (t + 1) / 2 + t / 2 from by omega]
      rw [Nat.add_mul]
    have hAk : (t + 1) / 2 * k₁
        = (t + 1) / 2 * (Sphere G x i).card
          + (t + 1) / 2 * (k₁ - (Sphere G x i).card) := by
      conv_lhs => rw [hks]
      rw [Nat.mul_add]
    have hZ1 : (t + 1) / 2 * (Sphere G x i).card
        ≤ t / 2 * (Sphere G x i).card + (Sphere G x i).card := by
      have hle : (t + 1) / 2 ≤ t / 2 + 1 := by omega
      calc (t + 1) / 2 * (Sphere G x i).card
          ≤ (t / 2 + 1) * (Sphere G x i).card := Nat.mul_le_mul_right _ hle
        _ = t / 2 * (Sphere G x i).card + (Sphere G x i).card := by
            rw [Nat.add_mul, one_mul]
    have hZ2 : t / 2 * (Sphere G x i).card
        ≤ t / 2 * (k₁ - (Sphere G x i).card) :=
      Nat.mul_le_mul le_rfl hrs
    omega
  exact ⟨hr1, hr2, hr3⟩

/-- Theorem 1（Hoàng–Reed 1987）总装配：最小反例 + 规整化 + `t = ⌈n/k₁⌉`
+ 步骤 (1) 的 `(x, i)` 存在性（取为假设；步骤 (1) 本身见进展-01.md 的卡点）
→ `n ≤ 3k₁²`。
`S_{i-1}` 有圈时圈长 `≤ |S_{i-1}|`，直接得 step6 的圈；无圈时走 `step5_cycle`。
顶点最小性 `hmin` 由 `hminV` 供给。 -/
public theorem theorem1_main {k₁ : ℕ} {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hCH : ∀ k, 0 < k → k < k₁ → CaccettaHaggkvistFor k)
    (hG : IsCounterexample k₁ G)
    (hreg : ∀ v, G.outDegree v = k₁)
    (hminV : ∀ (W : Type) (_ : Fintype W) (_ : Nonempty W) (H : Digraph W),
      IsCounterexample k₁ H → Fintype.card V ≤ Fintype.card W)
    {n t : ℕ} (hn : Fintype.card V = n) (ht2 : t * k₁ < n + k₁) (htn : n ≤ t * k₁)
    (h1 : ∃ x i, 1 ≤ i ∧ 2 * i ≤ t + 1 ∧ (Ball G x i).card < i * k₁ ∧
      ∀ j, j < i → j * k₁ ≤ (Ball G x j).card) :
    n ≤ 3 * k₁ ^ 2 := by
  have hGcopy := hG
  obtain ⟨hirr, hdeg, -⟩ := hG
  obtain ⟨x, i, hi_pos, hi_le, hi_small, hmin_i⟩ := h1
  -- 顶点最小性（step2/step5 用的形式）
  have hmin : ∀ {V' : Type} [Fintype V'] [Nonempty V'] (H : Digraph V'),
      Fintype.card V' < n → (∀ v, ¬ H.Adj v v) → (∀ v, k₁ ≤ H.outDegree v) →
      ∃ ℓ, 2 ≤ ℓ ∧ ℓ * k₁ < Fintype.card V' + k₁ ∧ H.HasCycleOfLength ℓ := by
    intro V' _ _ H hcard hirrH hdegH
    by_contra hnone
    push_neg at hnone
    have hce : IsCounterexample k₁ H := by
      refine ⟨hirrH, hdegH, ?_⟩
      rintro ⟨ℓ, hℓ2, hℓlt, hcyc⟩
      exact hnone ℓ hℓ2 hℓlt hcyc
    have hle := hminV V' inferInstance inferInstance H hce
    rw [hn] at hle
    omega
  -- `i ≥ 2`（`i = 1` 时 `|T_1| = 1 + |S_1| ≥ 1 + k₁`）
  have hi2 : 2 ≤ i := by
    by_cases hi1 : i = 1
    · subst hi1
      have hS1 : k₁ ≤ (Sphere G x 1).card := by
        have hsub : Finset.univ.filter (fun w => G.Adj x w) ⊆ Sphere G x 1 := by
          intro w hw
          rw [Finset.mem_filter] at hw
          obtain ⟨-, hwx⟩ := hw
          rw [mem_sphere]
          refine ⟨?_, ?_⟩
          · exact reachable_of_walk (Walk.of_adj hwx)
          · have hle := dist_le_of_walk (Walk.of_adj hwx)
            have hne : w ≠ x := by
              intro h
              subst h
              exact hirr w hwx
            have h0 : dist G x w ≠ 0 := by
              intro h0
              have hwx' := eq_of_dist_eq_zero (reachable_of_walk (Walk.of_adj hwx)) h0
              exact hne hwx'.symm
            omega
        have hdeg1 : k₁ ≤ (Finset.univ.filter (fun w => G.Adj x w)).card := by
          rw [← outDegree_eq_card_filter]
          exact hdeg x
        exact le_trans hdeg1 (Finset.card_le_card hsub)
      have hT1 : (Ball G x 1).card = 1 + (Sphere G x 1).card := by
        have h := card_ball_succ (G := G) x 0
        rw [ball_zero, Finset.card_singleton] at h
        exact h
      have h1' : (Ball G x 1).card < 1 * k₁ := hi_small
      omega
    · omega
  -- 步骤 (2) 的 `r` 界
  obtain ⟨hr1, hr2, hr3⟩ :=
    step2_bounds G hCH hGcopy hn ht2 hmin hi_pos hi_le hmin_i hi_small
  -- 步骤 (4)
  obtain ⟨h4, -⟩ := step4_bound G hi_pos hmin_i hi_small hr3
  -- `S_{i-1}` 有圈 / 无圈分情况
  by_cases hacyc : ∀ ℓ, 2 ≤ ℓ →
      ¬ (G.inducedSubgraph (Sphere G x (i - 1))).HasCycleOfLength ℓ
  · obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ :=
      step5_cycle G hGcopy hreg hn ht2 hmin hi_pos hi2 hi_le hi_small hr1 hr2 hacyc
    exact step6_bound G hGcopy hn ht2 htn ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ h4 hr3 hr2
  · push_neg at hacyc
    obtain ⟨ℓ, hℓ2, hℓcyc⟩ := hacyc
    obtain ⟨f, hinj, hadj⟩ := hℓcyc
    have hℓle : ℓ ≤ (Sphere G x (i - 1)).card := by
      have hcard := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin, Fintype.card_coe] at hcard
      exact hcard
    have hℓcycG : G.HasCycleOfLength ℓ :=
      ⟨Subtype.val ∘ f, Subtype.val_injective.comp hinj,
        fun i => inducedSubgraph_adj.mp (hadj i)⟩
    exact step6_bound G hGcopy hn ht2 htn ⟨ℓ, hℓ2, by omega, hℓcycG⟩ h4 hr3 hr2

/-- 步骤 (1) 小引理 1（平均论证）：反设 `∀ x, ∀ i ∈ [1, m], |T_i(x)| ≥ i·k₁` 下，
任意 `a, b ∈ [1, m]` 都有中心 `x₀` 使 `|T_a(x₀)| + |U_b(x₀)| ≥ (a + b)·k₁`。
证明：`Σ_x |U_b(x)| = Σ_x |T_b(x)|`（双计数）与 `Σ_x |T_a(x)| ≥ n·a·k₁`、
`Σ_x |T_b(x)| ≥ n·b·k₁` 相加；若每点和都 `< (a+b)·k₁`，则总和 `< n·(a+b)·k₁`，矛盾。 -/
public theorem step1_avg {k₁ : ℕ} {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    {m a b : ℕ} (ham : a ≤ m) (hbm : b ≤ m) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (h : ∀ x : V, ∀ i : ℕ, 1 ≤ i → i ≤ m → i * k₁ ≤ (Ball G x i).card) :
    ∃ x₀ : V, (a + b) * k₁ ≤ (Ball G x₀ a).card + (Ball G.reverse x₀ b).card := by
  by_contra hcon
  push_neg at hcon
  -- 每半径的和下界
  have hsumT : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      Fintype.card V * (r * k₁) ≤ ∑ x : V, (Ball G x r).card := by
    intro r hr1 hrm
    have hle : (∑ _x : V, r * k₁) ≤ ∑ x : V, (Ball G x r).card := by
      apply Finset.sum_le_sum
      intro x _
      exact h x r hr1 hrm
    simp only [Finset.sum_const_nat (fun x _ => rfl), Finset.card_univ] at hle
    exact hle
  -- 反向球的和下界（双计数化回正向球）
  have hsumU : Fintype.card V * (b * k₁) ≤ ∑ x : V, (Ball G.reverse x b).card := by
    rw [← sum_card_ball_eq_sum_card_ball_reverse (G := G) b]
    exact hsumT b hb1 hbm
  -- 总和下界
  have htot : Fintype.card V * ((a + b) * k₁)
      ≤ ∑ x : V, ((Ball G x a).card + (Ball G.reverse x b).card) := by
    rw [Finset.sum_add_distrib]
    have hmul : Fintype.card V * ((a + b) * k₁)
        = Fintype.card V * (a * k₁) + Fintype.card V * (b * k₁) := by
      rw [Nat.add_mul, Nat.mul_add]
    rw [hmul]
    exact Nat.add_le_add (hsumT a ha1 ham) hsumU
  -- 总和上界（反设逐点 `<`），矛盾
  have hsum : ∑ x : V, ((Ball G x a).card + (Ball G.reverse x b).card)
      < Fintype.card V * ((a + b) * k₁) := by
    have hlt : ∑ x : V, ((Ball G x a).card + (Ball G.reverse x b).card)
        < ∑ _x : V, (a + b) * k₁ := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro x _
      exact hcon x
    rw [Finset.sum_const_nat (fun x _ => rfl), Finset.card_univ] at hlt
    exact hlt
  omega

/-- 步骤 (1) 小引理 2（好情形）：`t` 偶且 `t·k₁ ≥ n + 2` 时步骤 (1) 成立。
取 `(a, b) = (m, m)`（`m = ⌈t/2⌉`，`2m = t`）：平均论证得 `|T_m(x₀)| + |U_m(x₀)| ≥ t·k₁ ≥ n + 2`，
故 `|T_m ∩ U_m| ≥ 2`，取 `y ≠ x₀` 在交集中；`dist` 和 `≤ 2m = t` 且 `≥ 2`，
闭游走含长 `≤ t` 的圈，与反例性质矛盾；于是反设不成立，再取最小的 `i`。 -/
public theorem step1_good {k₁ : ℕ} {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hG : IsCounterexample k₁ G)
    {n t : ℕ} (hn : Fintype.card V = n) (ht2 : t * k₁ < n + k₁) (htn : n ≤ t * k₁)
    (ht : 3 ≤ t) (htev : t % 2 = 0) (htight : n + 2 ≤ t * k₁) :
    ∃ x i, 1 ≤ i ∧ 2 * i ≤ t + 1 ∧ (Ball G x i).card < i * k₁ ∧
      ∀ j, j < i → j * k₁ ≤ (Ball G x j).card := by
  obtain ⟨hirr, -, hno⟩ := hG
  have hm2 : 2 * ((t + 1) / 2) = t := by omega
  have hm1 : 1 ≤ (t + 1) / 2 := by omega
  -- 先证不带最小性的存在性
  have hex : ∃ x i, 1 ≤ i ∧ 2 * i ≤ t + 1 ∧ (Ball G x i).card < i * k₁ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x₀, havg⟩ := step1_avg (G := G) (m := (t + 1) / 2) (a := (t + 1) / 2)
      (b := (t + 1) / 2) le_rfl le_rfl hm1 hm1
      (fun x i hi1 him => hcon x i hi1 (by omega))
    -- 交集基数 ≥ 2
    have hmm : ((t + 1) / 2 + (t + 1) / 2) * k₁ = t * k₁ := by
      rw [← Nat.two_mul, hm2]
    rw [hmm] at havg
    have hinter : 2 ≤ (Ball G x₀ ((t + 1) / 2) ∩ Ball G.reverse x₀ ((t + 1) / 2)).card := by
      have hunion : (Ball G x₀ ((t + 1) / 2) ∪ Ball G.reverse x₀ ((t + 1) / 2)).card ≤ n := by
        calc (Ball G x₀ ((t + 1) / 2) ∪ Ball G.reverse x₀ ((t + 1) / 2)).card
            ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by rw [Finset.card_univ, hn]
      have hcard := Finset.card_union_add_card_inter (Ball G x₀ ((t + 1) / 2))
        (Ball G.reverse x₀ ((t + 1) / 2))
      omega
    -- 取交集中 ≠ x₀ 的点
    obtain ⟨y₁, y₂, hy₁, hy₂, hne⟩ := Finset.one_lt_card_iff.mp
      (show 1 < (Ball G x₀ ((t + 1) / 2) ∩ Ball G.reverse x₀ ((t + 1) / 2)).card by omega)
    have hy : ∃ y ∈ Ball G x₀ ((t + 1) / 2) ∩ Ball G.reverse x₀ ((t + 1) / 2), y ≠ x₀ := by
      by_cases h1 : y₁ = x₀
      · exact ⟨y₂, hy₂, fun h => hne (by rw [h1, h])⟩
      · exact ⟨y₁, hy₁, h1⟩
    obtain ⟨y, hy_mem, hy_ne⟩ := hy
    rw [Finset.mem_inter, mem_ball, mem_ball_reverse] at hy_mem
    obtain ⟨⟨hreach1, hd1⟩, ⟨hreach2, hd2⟩⟩ := hy_mem
    -- 两段 dist 都 ≥ 1
    have hd1pos : 1 ≤ dist G x₀ y := by
      rcases Nat.eq_zero_or_pos (dist G x₀ y) with h0 | hpos
      · exfalso
        have hxy : x₀ = y := eq_of_dist_eq_zero hreach1 h0
        exact hy_ne hxy.symm
      · exact hpos
    have hd2pos : 1 ≤ dist G y x₀ := by
      rcases Nat.eq_zero_or_pos (dist G y x₀) with h0 | hpos
      · exfalso
        have hxy : y = x₀ := eq_of_dist_eq_zero hreach2 h0
        exact hy_ne hxy
      · exact hpos
    -- 闭游走含圈 ≤ t，矛盾
    have hwalk : Walk G x₀ x₀ (dist G x₀ y + dist G y x₀) :=
      Walk.trans (exists_walk_dist hreach1) (exists_walk_dist hreach2)
    obtain ⟨ℓ, hℓ2, hℓle, hℓcyc⟩ := closedWalk_contains_cycle hirr
      (by omega : 1 ≤ dist G x₀ y + dist G y x₀) (closedWalk_of_walk hwalk)
    have hℓlt : ℓ * k₁ < Fintype.card V + k₁ := by
      have hℓt : ℓ ≤ t := by omega
      have hmul : ℓ * k₁ ≤ t * k₁ := Nat.mul_le_mul hℓt le_rfl
      omega
    exact hno ⟨ℓ, hℓ2, hℓlt, hℓcyc⟩
  -- 再取最小的 i
  obtain ⟨x, i₀, hi₀1, hi₀le, hi₀small⟩ := hex
  have hex' : ∃ i, 1 ≤ i ∧ 2 * i ≤ t + 1 ∧ (Ball G x i).card < i * k₁ :=
    ⟨i₀, hi₀1, hi₀le, hi₀small⟩
  refine ⟨x, Nat.find hex', (Nat.find_spec hex').1, (Nat.find_spec hex').2.1,
    (Nat.find_spec hex').2.2, ?_⟩
  have hile := (Nat.find_spec hex').2.1
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    rw [ball_zero, Finset.card_singleton]
    simp
  · have hj1 : 1 ≤ j := by omega
    by_contra hjlt
    push_neg at hjlt
    have hpj : 1 ≤ j ∧ 2 * j ≤ t + 1 ∧ (Ball G x j).card < j * k₁ :=
      ⟨hj1, by omega, hjlt⟩
    exact Nat.find_min hex' hj hpj

end Digraph
