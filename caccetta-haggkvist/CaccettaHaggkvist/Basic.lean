module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Caccetta–Häggkvist 猜想：定义层

本文件只放定义（与 Ten Challenges 03 页的规范形式逐字同构），不放证明。

- `Digraph.outDegree`：顶点出度（出邻集的基数）。
- `Digraph.HasCycleOfLength`：长为 `ℓ` 的有向圈（`ℓ` 个不同顶点，循环首尾相接）。
- `CaccettaHaggkvistFor r`：猜想固定最小出度 `r` 的情形。

Mathlib 4.36 只有裸 `Digraph` 定义（`Adj : V → V → Prop`），无出度、无有向圈
理论；全部基础设施见后续文件。
-/

namespace Digraph

variable {V : Type*} (G : Digraph V)

/-- 出度：出邻集的基数（无穷时 `Set.ncard` 给 0）。
`@[expose]` 必不可少：Lean 4.36 模块系统里 `public` 只管名字可见，定义体默认
不暴露（下游 `show`/`unfold`/匿名构造子/defeq 都穿不过）；`@[expose]` 才把体暴露出去。 -/
@[expose] public noncomputable def outDegree (v : V) : ℕ :=
  {w | G.Adj v w}.ncard

/-- 长为 `ℓ` 的有向圈：`ℓ` 个不同顶点，cyclically 首尾相接。 -/
@[expose] public def HasCycleOfLength (ℓ : ℕ) : Prop :=
  ∃ f : Fin ℓ → V, Function.Injective f ∧ ∀ i, G.Adj (f i) (f (finRotate ℓ i))

end Digraph

/-- CH(r)：`0 < r` → 每个有限非空无环有向图，每点出度 `≥ r`，
则有长 `ℓ` 满足 `2 ≤ ℓ ∧ ℓ * r < n + r`（即 `ℓ ≤ ⌈n / r⌉`）的圈。 -/
@[expose] public def CaccettaHaggkvistFor (r : ℕ) : Prop :=
  0 < r → ∀ {V : Type} [Fintype V] [Nonempty V] (G : Digraph V),
    (∀ v, ¬ G.Adj v v) → (∀ v, r ≤ G.outDegree v) →
      ∃ ℓ, 2 ≤ ℓ ∧ ℓ * r < Fintype.card V + r ∧ G.HasCycleOfLength ℓ
