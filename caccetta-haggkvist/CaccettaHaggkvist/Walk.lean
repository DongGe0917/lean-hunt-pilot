module

public import CaccettaHaggkvist.Basic
public import Batteries.Data.List.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# 有向游走与闭游走

基础设施之一。

- `Digraph.Walk`：归纳定义的有向游走（从 `x` 到 `y`、长 `n` 条边），用于可达与
  距离推理（见 `Ball.lean`）。
- `Digraph.HasClosedWalk`：列表形式的闭游走（`List.IsChain` + 首尾相接）。
- `closedWalk_contains_cycle`（本文件后半）：长 `n ≥ 1` 的闭游走含长
  `ℓ ∈ [2, n]` 的有向圈（无环图）——论文 Theorem 1 的 (1) 与 (5) 都要用到它。
-/

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- 有向游走：从 `x` 到 `y`、长 `n`（`n` 条边）。 -/
public inductive Walk (G : Digraph V) : V → V → ℕ → Prop
  | refl (v : V) : Walk G v v 0
  | step {u v w : V} {n : ℕ} (h : G.Adj u v) (hw : Walk G v w n) : Walk G u w (n + 1)

/-- 游走的拼接。 -/
public theorem Walk.trans {x y z : V} {m n : ℕ}
    (hxy : Walk G x y m) (hyz : Walk G y z n) : Walk G x z (m + n) := by
  revert hyz
  induction hxy with
  | refl v =>
    intro hyz
    simpa using hyz
  | step h hw ih =>
    intro hyz
    rw [show ∀ k : ℕ, k + 1 + n = k + n + 1 from fun k => by omega]
    exact Walk.step h (ih hyz)

/-- 一条边就是长 1 的游走。 -/
public theorem Walk.of_adj {x y : V} (h : G.Adj x y) : Walk G x y 1 :=
  Walk.step h (Walk.refl y)

/-- 长 0 的游走起止相同。 -/
public theorem Walk.eq_of_length_zero {x y : V} (w : Walk G x y 0) : x = y := by
  cases w with
  | refl v => rfl

/-- 游走化为顶点列表（首尾即起止点）。 -/
public theorem Walk.toList {x y : V} {n : ℕ} (w : Walk G x y n) :
    ∃ l : List V, l.IsChain G.Adj ∧ l.length = n + 1 ∧ l.head? = some x ∧
      l.getLast? = some y := by
  induction w with
  | refl v =>
    exact ⟨[v], List.IsChain.singleton v, by simp, by simp, by simp⟩
  | step h hw ih =>
    rename_i u v w n
    obtain ⟨l, hchain, hlen, hhead, hlast⟩ := ih
    refine ⟨u :: l, ?_, ?_, ?_, ?_⟩
    · rw [List.isChain_cons]
      refine ⟨?_, hchain⟩
      intro z hz
      rw [hhead] at hz
      simp at hz
      rw [← hz]
      exact h
    · simp [hlen]
    · simp
    · rw [List.getLast?_cons, hlast]
      simp

/-- 闭游走：长 `n`（`n` 条边）的首尾相接链。
`@[expose]`：Ball.lean 等下游文件要拆开它取列表，须暴露定义体（见 Basic.lean 注释）。 -/
@[expose] public def HasClosedWalk (G : Digraph V) (n : ℕ) : Prop :=
  ∃ l : List V, l.IsChain G.Adj ∧ l.length = n + 1 ∧ l.head? = l.getLast? ∧ l ≠ []

/-- 从 `x` 出发的长 `n ≥ 1` 闭游走（归纳游走版）给出列表版闭游走。 -/
public theorem closedWalk_of_walk {x : V} {n : ℕ} (w : Walk G x x n) :
    G.HasClosedWalk n := by
  obtain ⟨l, hchain, hlen, hhead, hlast⟩ := w.toList
  refine ⟨l, hchain, hlen, ?_, ?_⟩
  · rw [hhead, hlast]
  · rintro rfl
    simp at hlen

/-- 闭游走含圈（无环图）：长 `n ≥ 1` 的闭游走含长 `ℓ ∈ [2, n]` 的有向圈。
证明：对 `n` 强归纳。取闭游走列表 `l`；若前 `n` 个顶点互不相同，则 `l`
本身就是圈；否则在第一个重复处切出更短的闭游走，用归纳假设。 -/
public theorem closedWalk_contains_cycle {G : Digraph V} (hirr : ∀ v, ¬ G.Adj v v)
    {n : ℕ} (hn : 1 ≤ n) (h : G.HasClosedWalk n) :
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ n ∧ G.HasCycleOfLength ℓ := by
  revert hn h
  refine Nat.strong_induction_on (motive := fun n => 1 ≤ n → G.HasClosedWalk n →
    ∃ ℓ, 2 ≤ ℓ ∧ ℓ ≤ n ∧ G.HasCycleOfLength ℓ) n ?_
  intro n IH hn h
  obtain ⟨l, hchain, hlen, hclosed, hne⟩ := h
  have hlen2 : 2 ≤ l.length := by omega
  -- 首尾顶点相等：l[0] = l[n]
  have h0 : l[0]'(by omega) = l[n]'(by omega) := by
    have ehead : l.head? = l[0]? := List.head?_eq_getElem?
    have elast : l.getLast? = l[n]? := by
      rw [List.getLast?_eq_getElem?]
      congr 1
      omega
    have e0 : l[0]? = l[n]? := by rw [← ehead, hclosed, elast]
    rw [List.getElem?_eq_getElem (by omega : (0 : ℕ) < l.length),
      List.getElem?_eq_getElem (by omega : n < l.length)] at e0
    exact Option.some.inj e0
  by_cases hnodup : (l.take n).Nodup
  · -- 情形 A：前 n 个顶点互不相同，l 本身就是圈
    have hn2 : 2 ≤ n := by
      rcases Nat.lt_or_ge n 2 with hlt | hge
      · have hn1 : n = 1 := by omega
        subst hn1
        obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (by simpa using hlen)
        have hab : a = b := by simpa using hclosed
        have hadj : G.Adj a a := by
          have hadj0 := hchain.getElem 0 (by simp)
          simpa [hab] using hadj0
        exact absurd hadj (hirr a)
      · exact hge
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set f : Fin (m + 1) → V := fun i => l[i.val]'(by have := i.isLt; omega) with hf
    have hf_val : ∀ i : Fin (m + 1), f i = l[i.val]'(by have := i.isLt; omega) :=
      fun i => rfl
    -- 单射：由 take 的 Nodup（先立为 have，末尾用展平的匿名构造子一次穿过
    -- HasCycleOfLength 的 def；嵌套 ⟨f, ?_, ?_⟩ 与 show/unfold 在此处均失效，见进展-01）
    have hinj : Function.Injective f := by
      intro i j hij
      have htake_len : (l.take (m + 1)).length = m + 1 := by
        rw [List.length_take, hlen]
        omega
      have hinj_take := (List.nodup_iff_injective_getElem).mp hnodup
      have hinj_take := (List.nodup_iff_injective_getElem).mp hnodup
      have hij_elem : l[i.val]'(by omega) = l[j.val]'(by omega) := by
        rw [← hf_val i, ← hf_val j]
        exact hij
      -- getElem_take 是 Nat 下标的引理：先用 Nat 下标证 take 列表的等式
      have hij_nat : (l.take (m + 1))[i.val]'(by omega) =
          (l.take (m + 1))[j.val]'(by omega) := by
        rw [List.getElem_take, List.getElem_take]
        exact hij_elem
      -- 再把定型后的 Fin 下标喂给 hinj_take；show 靠 beta/iota/证明无关性化归
      have heq : (⟨i.val, by rw [htake_len]; exact i.isLt⟩ :
            Fin (l.take (m + 1)).length) =
          (⟨j.val, by rw [htake_len]; exact j.isLt⟩ :
            Fin (l.take (m + 1)).length) := by
        apply hinj_take
        show (l.take (m + 1))[i.val]'(by omega) =
          (l.take (m + 1))[j.val]'(by omega)
        exact hij_nat
      -- congrArg 的隐式元变量须先从 heq 定出，不能直接对 i.val = j.val 定型
      have h2 := congrArg Fin.val heq
      have hval : i.val = j.val := h2
      exact Fin.ext hval
    -- 循环邻接
    have hadj : ∀ i, G.Adj (f i) (f (finRotate (m + 1) i)) := by
      intro i
      by_cases hi : i.val + 1 < m + 1
      · have hrot : (finRotate (m + 1) i).val = i.val + 1 := by
          rw [finRotate_apply]
          exact Fin.val_add_one_of_lt (Fin.lt_def.mpr (by rw [Fin.val_last]; omega))
        -- 先在 Fin 层面改写（目标里只有 Fin，没有带证明项的 getElem，motive 安全），
        -- 再展开 f；直接 rw [hrot] 会进 getElem 的证明项而 motive 失败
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
        -- rw [hi'] 会进 getElem 证明项而 motive 失败：congr 1 化到下标等式，
        -- 再由 congr 自带的 assumption 以 hi' 关掉（故无后续 exact）
        have hfi : f i = l[m]'(by omega) := by
          rw [hf_val]
          congr 1
        have hf0 : f 0 = l[0]'(by omega) := by
          rw [hf_val]
          congr 1
        rw [hrot, hfi, hf0, h0]
        exact hadj1
    -- HasCycleOfLength 是 def：匿名构造子（嵌套/展平/直接）在本文件均穿不过它
    -- （show/unfold 同样失效，原因待查；见进展-01）。改用 Exists.intro，
    -- 其与 def 的合一走默认透明度的 defeq；⟨hinj, hadj⟩ 只穿 And，无需展开。
    have hcyc : G.HasCycleOfLength (m + 1) := Exists.intro f ⟨hinj, hadj⟩
    exact ⟨m + 1, hn2, le_refl _, hcyc⟩
  · -- 情形 B：前 n 个顶点有重复，切出更短闭游走
    have htake_len : (l.take n).length = n := by
      rw [List.length_take, hlen]
      omega
    have hex : ∃ i j : Fin (l.take n).length, i ≠ j ∧
        (l.take n)[i] = (l.take n)[j] := by
      by_contra hcon
      apply hnodup
      rw [List.nodup_iff_injective_getElem]
      intro a b hab
      by_contra hne
      exact hcon ⟨a, b, hne, hab⟩
    obtain ⟨i, j, hne, hij⟩ := hex
    have hi_lt : i.val < n := by have h := i.isLt; omega
    have hj_lt : j.val < n := by have h := j.isLt; omega
    have hij' : l[i.val]'(by omega) = l[j.val]'(by omega) := by
      have h1 : (l.take n)[i] = l[i.val]'(by omega) := List.getElem_take
      have h2 : (l.take n)[j] = l[j.val]'(by omega) := List.getElem_take
      rw [h1, h2] at hij
      exact hij
    set a := min i.val j.val with ha
    set b := max i.val j.val with hb
    have hne' : i.val ≠ j.val := fun hh => hne (Fin.ext hh)
    have hab : a < b := by omega
    have ha_lt : a < n := by omega
    have hb_lt : b < n := by omega
    have hab_eq : l[a]'(by omega) = l[b]'(by omega) := by
      -- 经 getElem? 绕开 getElem 证明项对下标的依赖（rw 不能重写证明项内的下标）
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
    have hne' : (l.drop a).take (b - a + 1) ≠ [] := by
      intro hc
      rw [hc] at hlen'
      simp at hlen'
    obtain ⟨ℓ, h2, hle, hcyc⟩ := IH (b - a) (by omega) (by omega)
      ⟨(l.drop a).take (b - a + 1), hchain', hlen', hclosed', hne'⟩
    exact ⟨ℓ, h2, by omega, hcyc⟩

end Digraph
