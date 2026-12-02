/-
# Lonely Runner — k=5 B1 分支（W < 12）有限核查：定义层（里程碑 49）

对应进展-49.md §4：里程碑 48 的交叠层 B1 分支（`K5OvSmall`，
装配口径下即 `W = 6`）的有限核查定义。核查命题（逐字，C2 口径）：
每个满足装配口径的剩余类四元组 `(a,b,c,d) ∈ [0,36)⁴`——口径 =
锚极大性在剩余类上的投影 `r % 6 ≠ 0 ∨ r = 6`（M44 教训：逐字
残差/核查必须自带锚极大性；探针 `notes/probe_m49b.py`：无口径
时 181,295 个覆盖四元组无孤独点、失败者全部含被 6 整除且 ≠6
的剩余类；C2 口径下覆盖 114,048 个、失败 0；本地 + insta-dgnew
双跑一致）——若四杀手覆盖对径族（`cover6B`），则 G6 网格
`{u/36 : 6 ∤ u}` 上必有孤独点（`g6Good`）。

直接 36⁴ 单体 `decide` 内核内存爆炸（机上实测 >7.4 GiB、
>4 分钟未收敛、中止；`#eval` 编译求值 7 秒得 `true`），故按
K4Sect 的 `wCheckBFrom` 先例分块：`checkB1From lo hi` 只查
`a ∈ [lo, hi)`，12 块 × 3 = 36，逐块 `decide`（单块机上实测
约 56 秒、内存正常）。
-/

import LonelyRunner.K5Sect

namespace LonelyRunner

/-- `W = 6` 坏性的 Bool 读法（供内核 `decide` 核查；
`badRep` 的 N=6 / W=6 版）。 -/
def badRep6 (v m : ℕ) : Bool :=
  decide (badCond6 (2 * 6) (((2 * m + 1) * v) % (2 * 6)))

/-- `W = 6` 覆盖的 Bool 读法：每个 `m < 6` 至少被一名杀手覆盖。 -/
def cover6B (a b c d : ℕ) : Bool :=
  (List.range 6).all (fun m => badRep6 a m || badRep6 b m
    || badRep6 c m || badRep6 d m)

/-- 装配口径（锚极大性）在剩余类上的 Bool 读法：`r % 6 ≠ 0 ∨ r = 6`
（实际速度 `x` 满足正性与 `6 ∣ x → x ≤ 6` 时，其剩余类 `x % 36`
必满足此式，见 `calib6_of_maximal`）。 -/
def calib6 (r : ℕ) : Bool := decide (r % 6 ≠ 0 ∨ r = 6)

/-- B1 分块核查（`a ∈ [lo, hi)`）：口径内且覆盖的剩余类四元组在
G6 网格上有孤独点。 -/
def checkB1From (lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all (fun a => (List.range 36).all (fun b =>
    (List.range 36).all (fun c => (List.range 36).all (fun d =>
      if calib6 a && calib6 b && calib6 c && calib6 d && cover6B a b c d then
        (List.range 36).any (fun u => g6Good a b c d u)
      else true))))

end LonelyRunner
