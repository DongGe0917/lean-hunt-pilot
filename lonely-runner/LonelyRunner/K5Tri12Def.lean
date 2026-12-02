/-
# Lonely Runner — k=5 B3 分支（W = 12 子层）有限核查：定义层（里程碑 50）

对应进展-50.md §1–§3：交叠层 B3 分支（`K5OvTri`：`quadCard6 = 0 ∧
1 ≤ tripSum6`，占交叠失败 30.0%）的 W=12 子层（占 B3 的 78.24%）
有限核查定义。钉 W 判定为钉不死（进展-50 §2），W=12 单层改走
完备剩余类核查：杀手只依赖 mod 72（`badF6_mod` / `badG6_mod`），
锚极大性口径（`6 ∣ v → v < 12`）在剩余类上的投影为
`r % 6 ≠ 0 ∨ r = 6`（`calib12`）。

核查命题（逐字）：口径内剩余类四元组若 BadF6 覆盖 `range 12`、
有三重点（某点被 ≥3 名杀手覆盖）、无四重点，则 G6 并集基数
`< 60 = 5·12`。探针 `notes/probe_m50.py` Part B 全量预验：
口径剩余类 61 个、(BadF6, badG6) 类型恰 31 种，通过四元组
1,145,664 个（类型级 71,604），最小裕量恰 4、裕量 ≤ 0 者 0。

核查按类型代表元 `repTri12`（31 个，全 < 36）枚举，类型完备性
由 `typeCover12` 单独核查（每个口径剩余类与某代表元同型）。
主核查按 a-代表元子表分 4 块（`K5Tri12C1`–`C4`），逐块内核
`decide`、串行构建（M49 教训：并行构建多块 decide 内存叠加
会被 OOM 杀）。
-/

import LonelyRunner.K5Sect

namespace LonelyRunner

/-- `W = 12` 坏性的 Bool 读法（供内核 `decide` 核查；
`badRep6` 的 W=12 版）。 -/
def badRep12 (v m : ℕ) : Bool :=
  decide (badCond6 (2 * 12) (((2 * m + 1) * v) % (2 * 12)))

/-- 指标 `m` 处被坏杀手覆盖的次数（0..4，Bool 指示和）。 -/
def cntB12 (a b c d m : ℕ) : ℕ :=
  (if badRep12 a m then 1 else 0) + (if badRep12 b m then 1 else 0)
    + (if badRep12 c m then 1 else 0) + (if badRep12 d m then 1 else 0)

/-- `W = 12` 覆盖的 Bool 读法：每个 `m < 12` 至少被一名杀手覆盖。 -/
def covB12 (a b c d : ℕ) : Bool :=
  (List.range 12).all (fun m => 1 ≤ cntB12 a b c d m)

/-- 有三重点的 Bool 读法：某个 `m < 12` 被 ≥3 名杀手覆盖
（等价于 `1 ≤ tripSum6`，桥见 `K5Tri12.lean`）。 -/
def triB12 (a b c d : ℕ) : Bool :=
  (List.range 12).any (fun m => 3 ≤ cntB12 a b c d m)

/-- 有四重点的 Bool 读法：某个 `m < 12` 被 4 名杀手覆盖
（等价于 `1 ≤ quadCard6`，桥见 `K5Tri12.lean`）。 -/
def quadB12 (a b c d : ℕ) : Bool :=
  (List.range 12).any (fun m => cntB12 a b c d m = 4)

/-- `W = 12` 的逐点好指标（`g6Good` 的 W=12 版）：`u % 6 ≠ 0`
且四名杀手在细格 `u` 处都不杀（`min` 距离 `≥ 12`），即
`u ∉ badG6 12 x` 对四名杀手同时成立的 Bool 读法。
环境集 `{u < 72 : ¬ 6 ∣ u}` 恰 60 个元素，故「存在好指标」
⟺「G6 并集基数 `< 60`」（桥 `good12_not_mem` + 环境基数
论证在 `K5Tri12.lean`）。逐点读法避免在内核 `decide` 内
计算 Finset 并集基数（M50 初版因此爆递归深度，教训见
进展-50 §3；B1 的 `g6Good` 路线同此）。 -/
def good12 (a b c d u : ℕ) : Bool :=
  decide (¬ 6 ∣ u)
    && decide (12 ≤ min ((u * a) % (6 * 12)) (6 * 12 - (u * a) % (6 * 12)))
    && decide (12 ≤ min ((u * b) % (6 * 12)) (6 * 12 - (u * b) % (6 * 12)))
    && decide (12 ≤ min ((u * c) % (6 * 12)) (6 * 12 - (u * c) % (6 * 12)))
    && decide (12 ≤ min ((u * d) % (6 * 12)) (6 * 12 - (u * d) % (6 * 12)))

/-- B3 核查好性：覆盖 ∧ 有三重 ∧ 无四重的代表元四元组
存在逐点好指标（等价于 G6 并集基数 `< 60`，桥见
`K5Tri12.lean` 的 `union_card_lt_of_checkTri12`）。 -/
def triGood12 (a b c d : ℕ) : Bool :=
  if covB12 a b c d && triB12 a b c d && !quadB12 a b c d then
    (List.range 72).any (fun u => good12 a b c d u)
  else true

/-- 类型代表元：mod 72 口径剩余类的 `(BadF6 12 ·, badG6 12 ·)`
类型共 31 种，各取最小代表（全 < 36；探针 `probe_m50` Part B：
重数皆 2，唯载体型 6 的重数为 1——其反射 66 被口径排除）。 -/
def repTri12 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23,
   25, 26, 27, 28, 29, 31, 32, 33, 34, 35]

/-- B3 分块核查：`a` 取给定代表元子表、`b c d` 取全体代表元。 -/
def checkTri12From (L : List ℕ) : Bool :=
  L.all (fun a => repTri12.all (fun b => repTri12.all (fun c =>
    repTri12.all (fun d => triGood12 a b c d))))

/-- 装配口径（锚极大性 `6 ∣ v → v < 12`）在剩余类上的 Bool 读法：
`r % 6 ≠ 0 ∨ r = 6`（实际速度 `x` 满足正性与 `6 ∣ x → x < 12` 时，
其剩余类 `x % 72` 必满足此式，见 `calib12_of_maximal`）。 -/
def calib12 (r : ℕ) : Bool := decide (r % 6 ≠ 0 ∨ r = 6)

/-- 类型完备性核查：每个 `r < 72` 若满足口径 `calib12`，
则与某个代表元 `r' ∈ repTri12` 同型（BadF6 与 badG6 两集合皆等）。 -/
def typeCover12 : Bool :=
  (List.range 72).all (fun r => !calib12 r || repTri12.any (fun r' =>
    decide (BadF6 12 r' = BadF6 12 r ∧ badG6 12 r' = badG6 12 r)))

end LonelyRunner
