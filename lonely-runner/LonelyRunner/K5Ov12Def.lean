/-
# Lonely Runner — k=5 B2/B4 分支（W = 12 子层）有限核查：定义层（里程碑 51）

对应进展-51.md §1–§3：交叠层 B2 分支（`K5OvQuad`：`1 ≤ quadCard6`，
占交叠失败 3.1%）与 B4 分支（`K5OvPairCarr`：`tripSum6 = 0 ∧
K5OvCarrier`，占 6.7%）的 W=12 子层有限核查定义。两支的 W=12
子层均走 M50 的类型级分块串行核查：杀手只依赖 mod 72
（`badF6_mod` / `badG6_mod`），锚极大性口径在剩余类上的投影
与 B3 同为 `calib12`（`r % 6 ≠ 0 ∨ r = 6`），类型代表元与
逐点好指标整体复用 `K5Tri12Def` 的 `repTri12`（31 型）/
`good12` / `covB12` / `quadB12`。

核查命题（逐字）：
- B2：口径内代表元四元组若 BadF6 覆盖 `range 12` 且有四重点
  （`quadB12`），则 G6 网格上存在逐点好指标（等价于 G6 并集
  基数 `< 60 = 5·12`，桥见 `K5Ov12.lean`）。
- B4：口径内代表元四元组若 BadF6 覆盖 `range 12`、无三重点
  （`noTriB12`：每点覆盖次数 `≤ 2`，等价于 `tripSum6 = 0`）
  且至少一名杀手为载体（`carrB12`：坏集为空，等价于
  `g·e6Of = -2W`），则存在逐点好指标。

探针 `notes/probe_m51.py` Part B 全量预验（口径/类型口径与
`probe_m50` Part B 逐字同款）：B2 通过四元组加权 62,208 个、
最小裕量恰 6；B4 通过四元组加权 420,336 个、最小裕量恰 4；
两支裕量 ≤ 0 者皆 0——核查命题先探针定真（进展-51 §1）。

主核查按 a-代表元分块（`K5Ov12C1`–`C8`，B2 与 B4 各 31 个
单代表元定理），逐块内核 `decide`、串行构建（M49/M50 教训）。
-/

import LonelyRunner.K5Tri12Def

namespace LonelyRunner

/-! ## B2（四重）核查谓词 -/

/-- B2 核查好性：覆盖 ∧ 有四重点的代表元四元组存在逐点好
指标（等价于 G6 并集基数 `< 60`，桥见 `K5Ov12.lean` 的
`union_card_lt_of_checkQuad12`）。逐点读法避免在内核
`decide` 内计算 Finset 并集基数（M50 教训）。 -/
def quadGood12 (a b c d : ℕ) : Bool :=
  if covB12 a b c d && quadB12 a b c d then
    (List.range 72).any (fun u => good12 a b c d u)
  else true

/-- B2 分块核查：`a` 取给定代表元子表、`b c d` 取全体代表元。 -/
def checkQuad12From (L : List ℕ) : Bool :=
  L.all (fun a => repTri12.all (fun b => repTri12.all (fun c =>
    repTri12.all (fun d => quadGood12 a b c d))))

/-! ## B4（纯两两带载体）核查谓词 -/

/-- 无三重点的 Bool 读法：每个 `m < 12` 至多被 2 名杀手覆盖
（等价于 `tripSum6 12 a b c d = 0`，桥见 `K5Ov12Bridge.lean`
的 `noTriB12_eq_true_iff`）。 -/
def noTriB12 (a b c d : ℕ) : Bool :=
  (List.range 12).all (fun m => decide (cntB12 a b c d m ≤ 2))

/-- 载体的 Bool 读法：杀手 `v` 在 `W = 12` 的坏集为空
（`badRep12` 处处为假；等价于 `BadF6 12 v = ∅`，桥见
`carrB12_eq_true_iff`；再经 `carrier_iff_badF6_empty`
等价于乘积条件 `g·e6Of = -2W`）。 -/
def carrB12 (v : ℕ) : Bool :=
  (List.range 12).all (fun m => !badRep12 v m)

/-- B4 核查好性：覆盖 ∧ 无三重点 ∧ 至少一名载体的代表元
四元组存在逐点好指标（等价于 G6 并集基数 `< 60`，桥见
`K5Ov12.lean` 的 `union_card_lt_of_checkPc12`）。 -/
def pcGood12 (a b c d : ℕ) : Bool :=
  if covB12 a b c d && noTriB12 a b c d
      && (carrB12 a || carrB12 b || carrB12 c || carrB12 d) then
    (List.range 72).any (fun u => good12 a b c d u)
  else true

/-- B4 分块核查：`a` 取给定代表元子表、`b c d` 取全体代表元。 -/
def checkPc12From (L : List ℕ) : Bool :=
  L.all (fun a => repTri12.all (fun b => repTri12.all (fun c =>
    repTri12.all (fun d => pcGood12 a b c d))))

end LonelyRunner
