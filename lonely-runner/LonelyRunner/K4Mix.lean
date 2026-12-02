/-
# K4-1b′-混合 密度分类 + 值证转移放电（里程碑 16）

对应进展-16.md：关闭 v6 残余支 (iv)（深缺陷 ∧ 混合 ∧
¬行匹配 ∧ ¬族）的有限部分，并把行匹配放电推广到任意深
杀手约化速度。三层结构：

* **密度必要条件**（`mixed_density_of_coverage`）：深缺陷 +
  全覆盖 + 混合双同伴 ⟹ 逐 `c ≠ 2` 类
  `Wu·Wn ≤ Wn·B5(Wu,vu) + 5·Wu·pcnt(Wn,vn,c)`
  （逐类平铺 `deep_class_tiling` + 均匀侧类计数
  `class_count_mul_five_of_not_dvd_five` + 非均匀侧类计数
  `class_count_eq_mul_pattern_of_dvd_five`）。
* **型分类**（`mixed_density_classification`）：满足密度必要
  条件的混合型对 ⟹ 或在 544 对存活名单 `mixSurvivingPairs`
  内（`Wu, Wn ≤ 50` 有限核查 `mix_class_check`），或为开放族
  形状（`Wu = 3`、`vu % 6 ∈ {1, 5}`、`55 ≤ Wn`）。大侧由解析
  帽排除：`Wn ≥ 55` 时均匀侧弱界 `275·B5 < 141·Wu`
  （`Wu ≥ 8` 由 `five_mul_bpat5_card_le` 自动给出，
  `Wu ≤ 7` 由 `smallU_check`）；`Wu ≥ 51`、`Wn ≤ 50` 时
  非均匀侧弱类 `1275·pcnt < 149·Wn`（`nVec_weakM`）。
* **值证转移放电**：存活名单内的对经 `row_spec` 取回
  `l3Data` 见证行（`v₀' ∈ {2, 4}` 两行齐全，
  `mix_row_check`）；见证点对任意深杀手都被漏过
  （`deep_badF5_eq_class_two` 在尺度 `W` 与尺度 `L` 两侧
  给出类 2 等式），对同伴侧经 `mem_badF5_mod` +
  `Bpat5_eq_mod` 从约化代表转移（`mixed_discharge_gen`）；
  族形状经图样等式归约到 `family_discharge`
  （`family_discharge_gen`）。合成
  `deep_mixed_impossible`：深缺陷 + 混合 ⟹ 不可能全覆盖。

不使用 `native_decide`/`ofReduceBool`，全部核查为普通
内核 `decide`。
-/

import LonelyRunner.K4NN
import LonelyRunner.K4Inf

namespace LonelyRunner

/-- 小均匀型全表：`5 ∤ Wu`、`1 ≤ Wu ≤ 50`、`1 ≤ vu < 2Wu`、
`gcd(vu, Wu) = 1`（`vu ≥ 1`：真实构型中约化速度为正）。 -/
def uTypes : List (ℕ × ℕ) :=
  ((List.range 50).map (fun i => i + 1)).filter (fun W' => ¬ 5 ∣ W')
    |>.flatMap (fun W' =>
      ((List.range (2 * W')).filter (fun v' => 1 ≤ v' ∧ Nat.gcd v' W' = 1)).map
        (fun v' => (W', v')))

/-- 均匀型 + B5 数据表（`B5 = (Bpat5 Wu vu).card`）。 -/
def uVecData : List (ℕ × ℕ × ℕ) :=
  uTypes.map (fun t => (t.1, t.2, (Bpat5 t.1 t.2).card))

/-- 混合密度必要条件（Bool）：逐 `c ∈ {0, 1, 3, 4}` 类
`Wu·Wn ≤ Wn·B5u + 5·Wu·pcnt_n(c)`。 -/
def densCondM (u : ℕ × ℕ × ℕ) (n : ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (u.1 * n.1 ≤ n.1 * u.2.2 + 5 * u.1 * n.2.2.1)
    && decide (u.1 * n.1 ≤ n.1 * u.2.2 + 5 * u.1 * n.2.2.2.1)
    && decide (u.1 * n.1 ≤ n.1 * u.2.2 + 5 * u.1 * n.2.2.2.2.2.1)
    && decide (u.1 * n.1 ≤ n.1 * u.2.2 + 5 * u.1 * n.2.2.2.2.2.2)

/-- 非均匀侧弱类谓词（帽 (ii)）：类 `0, 1, 3, 4` 中有一类
满足 `1275·pcnt(c) < 149·Wn`。 -/
def nWeakB (t : ℕ × ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  decide (1275 * t.2.2.1 < 149 * t.1)
    || decide (1275 * t.2.2.2.1 < 149 * t.1)
    || decide (1275 * t.2.2.2.2.2.1 < 149 * t.1)
    || decide (1275 * t.2.2.2.2.2.2 < 149 * t.1)

/-- 混合存活有序对全表（544 对）：`l3Data` 的型投影
（约化代表 `vu ∈ [0, 2Wu)`、`vn ∈ [0, 2Wn)`；由里程碑 16
探针 `notes/probe_m16.py` 从 `l3Data` 逐行投影生成，
`mix_class_check` 以内核 decide 复核其完备性）。 -/
def mixSurvivingPairs : List (ℕ × ℕ × ℕ × ℕ) := [
  (3, 1, 10, 1), (3, 1, 10, 3), (3, 1, 10, 7), (3, 1, 10, 9),
  (3, 1, 10, 11), (3, 1, 10, 13), (3, 1, 10, 17), (3, 1, 10, 19),
  (3, 1, 15, 1), (3, 1, 15, 2), (3, 1, 15, 4), (3, 1, 15, 7),
  (3, 1, 15, 8), (3, 1, 15, 11), (3, 1, 15, 13), (3, 1, 15, 14),
  (3, 1, 15, 16), (3, 1, 15, 17), (3, 1, 15, 19), (3, 1, 15, 22),
  (3, 1, 15, 23), (3, 1, 15, 26), (3, 1, 15, 28), (3, 1, 15, 29),
  (3, 1, 25, 1), (3, 1, 25, 2), (3, 1, 25, 3), (3, 1, 25, 4),
  (3, 1, 25, 6), (3, 1, 25, 7), (3, 1, 25, 8), (3, 1, 25, 9),
  (3, 1, 25, 11), (3, 1, 25, 12), (3, 1, 25, 13), (3, 1, 25, 14),
  (3, 1, 25, 16), (3, 1, 25, 17), (3, 1, 25, 18), (3, 1, 25, 19),
  (3, 1, 25, 21), (3, 1, 25, 22), (3, 1, 25, 23), (3, 1, 25, 24),
  (3, 1, 25, 26), (3, 1, 25, 27), (3, 1, 25, 28), (3, 1, 25, 29),
  (3, 1, 25, 31), (3, 1, 25, 32), (3, 1, 25, 33), (3, 1, 25, 34),
  (3, 1, 25, 36), (3, 1, 25, 37), (3, 1, 25, 38), (3, 1, 25, 39),
  (3, 1, 25, 41), (3, 1, 25, 42), (3, 1, 25, 43), (3, 1, 25, 44),
  (3, 1, 25, 46), (3, 1, 25, 47), (3, 1, 25, 48), (3, 1, 25, 49),
  (3, 1, 30, 1), (3, 1, 30, 7), (3, 1, 30, 11), (3, 1, 30, 13),
  (3, 1, 30, 17), (3, 1, 30, 19), (3, 1, 30, 23), (3, 1, 30, 29),
  (3, 1, 30, 31), (3, 1, 30, 37), (3, 1, 30, 41), (3, 1, 30, 43),
  (3, 1, 30, 47), (3, 1, 30, 49), (3, 1, 30, 53), (3, 1, 30, 59),
  (3, 1, 35, 1), (3, 1, 35, 3), (3, 1, 35, 9), (3, 1, 35, 11),
  (3, 1, 35, 13), (3, 1, 35, 17), (3, 1, 35, 19), (3, 1, 35, 23),
  (3, 1, 35, 27), (3, 1, 35, 29), (3, 1, 35, 31), (3, 1, 35, 33),
  (3, 1, 35, 37), (3, 1, 35, 39), (3, 1, 35, 41), (3, 1, 35, 43),
  (3, 1, 35, 47), (3, 1, 35, 51), (3, 1, 35, 53), (3, 1, 35, 57),
  (3, 1, 35, 59), (3, 1, 35, 61), (3, 1, 35, 67), (3, 1, 35, 69),
  (3, 1, 40, 1), (3, 1, 40, 3), (3, 1, 40, 7), (3, 1, 40, 9),
  (3, 1, 40, 11), (3, 1, 40, 13), (3, 1, 40, 17), (3, 1, 40, 19),
  (3, 1, 40, 21), (3, 1, 40, 23), (3, 1, 40, 27), (3, 1, 40, 29),
  (3, 1, 40, 31), (3, 1, 40, 33), (3, 1, 40, 37), (3, 1, 40, 39),
  (3, 1, 40, 41), (3, 1, 40, 43), (3, 1, 40, 47), (3, 1, 40, 49),
  (3, 1, 40, 51), (3, 1, 40, 53), (3, 1, 40, 57), (3, 1, 40, 59),
  (3, 1, 40, 61), (3, 1, 40, 63), (3, 1, 40, 67), (3, 1, 40, 69),
  (3, 1, 40, 71), (3, 1, 40, 73), (3, 1, 40, 77), (3, 1, 40, 79),
  (3, 1, 45, 1), (3, 1, 45, 2), (3, 1, 45, 4), (3, 1, 45, 7),
  (3, 1, 45, 8), (3, 1, 45, 11), (3, 1, 45, 13), (3, 1, 45, 14),
  (3, 1, 45, 16), (3, 1, 45, 17), (3, 1, 45, 19), (3, 1, 45, 22),
  (3, 1, 45, 23), (3, 1, 45, 26), (3, 1, 45, 28), (3, 1, 45, 29),
  (3, 1, 45, 31), (3, 1, 45, 32), (3, 1, 45, 34), (3, 1, 45, 37),
  (3, 1, 45, 38), (3, 1, 45, 41), (3, 1, 45, 43), (3, 1, 45, 44),
  (3, 1, 45, 46), (3, 1, 45, 47), (3, 1, 45, 49), (3, 1, 45, 52),
  (3, 1, 45, 53), (3, 1, 45, 56), (3, 1, 45, 58), (3, 1, 45, 59),
  (3, 1, 45, 61), (3, 1, 45, 62), (3, 1, 45, 64), (3, 1, 45, 67),
  (3, 1, 45, 68), (3, 1, 45, 71), (3, 1, 45, 73), (3, 1, 45, 74),
  (3, 1, 45, 76), (3, 1, 45, 77), (3, 1, 45, 79), (3, 1, 45, 82),
  (3, 1, 45, 83), (3, 1, 45, 86), (3, 1, 45, 88), (3, 1, 45, 89),
  (3, 1, 50, 1), (3, 1, 50, 3), (3, 1, 50, 7), (3, 1, 50, 9),
  (3, 1, 50, 11), (3, 1, 50, 13), (3, 1, 50, 17), (3, 1, 50, 19),
  (3, 1, 50, 21), (3, 1, 50, 23), (3, 1, 50, 27), (3, 1, 50, 29),
  (3, 1, 50, 31), (3, 1, 50, 33), (3, 1, 50, 37), (3, 1, 50, 39),
  (3, 1, 50, 41), (3, 1, 50, 43), (3, 1, 50, 47), (3, 1, 50, 49),
  (3, 1, 50, 51), (3, 1, 50, 53), (3, 1, 50, 57), (3, 1, 50, 59),
  (3, 1, 50, 61), (3, 1, 50, 63), (3, 1, 50, 67), (3, 1, 50, 69),
  (3, 1, 50, 71), (3, 1, 50, 73), (3, 1, 50, 77), (3, 1, 50, 79),
  (3, 1, 50, 81), (3, 1, 50, 83), (3, 1, 50, 87), (3, 1, 50, 89),
  (3, 1, 50, 91), (3, 1, 50, 93), (3, 1, 50, 97), (3, 1, 50, 99),
  (3, 5, 10, 1), (3, 5, 10, 3), (3, 5, 10, 7), (3, 5, 10, 9),
  (3, 5, 10, 11), (3, 5, 10, 13), (3, 5, 10, 17), (3, 5, 10, 19),
  (3, 5, 15, 1), (3, 5, 15, 2), (3, 5, 15, 4), (3, 5, 15, 7),
  (3, 5, 15, 8), (3, 5, 15, 11), (3, 5, 15, 13), (3, 5, 15, 14),
  (3, 5, 15, 16), (3, 5, 15, 17), (3, 5, 15, 19), (3, 5, 15, 22),
  (3, 5, 15, 23), (3, 5, 15, 26), (3, 5, 15, 28), (3, 5, 15, 29),
  (3, 5, 25, 1), (3, 5, 25, 2), (3, 5, 25, 3), (3, 5, 25, 4),
  (3, 5, 25, 6), (3, 5, 25, 7), (3, 5, 25, 8), (3, 5, 25, 9),
  (3, 5, 25, 11), (3, 5, 25, 12), (3, 5, 25, 13), (3, 5, 25, 14),
  (3, 5, 25, 16), (3, 5, 25, 17), (3, 5, 25, 18), (3, 5, 25, 19),
  (3, 5, 25, 21), (3, 5, 25, 22), (3, 5, 25, 23), (3, 5, 25, 24),
  (3, 5, 25, 26), (3, 5, 25, 27), (3, 5, 25, 28), (3, 5, 25, 29),
  (3, 5, 25, 31), (3, 5, 25, 32), (3, 5, 25, 33), (3, 5, 25, 34),
  (3, 5, 25, 36), (3, 5, 25, 37), (3, 5, 25, 38), (3, 5, 25, 39),
  (3, 5, 25, 41), (3, 5, 25, 42), (3, 5, 25, 43), (3, 5, 25, 44),
  (3, 5, 25, 46), (3, 5, 25, 47), (3, 5, 25, 48), (3, 5, 25, 49),
  (3, 5, 30, 1), (3, 5, 30, 7), (3, 5, 30, 11), (3, 5, 30, 13),
  (3, 5, 30, 17), (3, 5, 30, 19), (3, 5, 30, 23), (3, 5, 30, 29),
  (3, 5, 30, 31), (3, 5, 30, 37), (3, 5, 30, 41), (3, 5, 30, 43),
  (3, 5, 30, 47), (3, 5, 30, 49), (3, 5, 30, 53), (3, 5, 30, 59),
  (3, 5, 35, 1), (3, 5, 35, 3), (3, 5, 35, 9), (3, 5, 35, 11),
  (3, 5, 35, 13), (3, 5, 35, 17), (3, 5, 35, 19), (3, 5, 35, 23),
  (3, 5, 35, 27), (3, 5, 35, 29), (3, 5, 35, 31), (3, 5, 35, 33),
  (3, 5, 35, 37), (3, 5, 35, 39), (3, 5, 35, 41), (3, 5, 35, 43),
  (3, 5, 35, 47), (3, 5, 35, 51), (3, 5, 35, 53), (3, 5, 35, 57),
  (3, 5, 35, 59), (3, 5, 35, 61), (3, 5, 35, 67), (3, 5, 35, 69),
  (3, 5, 40, 1), (3, 5, 40, 3), (3, 5, 40, 7), (3, 5, 40, 9),
  (3, 5, 40, 11), (3, 5, 40, 13), (3, 5, 40, 17), (3, 5, 40, 19),
  (3, 5, 40, 21), (3, 5, 40, 23), (3, 5, 40, 27), (3, 5, 40, 29),
  (3, 5, 40, 31), (3, 5, 40, 33), (3, 5, 40, 37), (3, 5, 40, 39),
  (3, 5, 40, 41), (3, 5, 40, 43), (3, 5, 40, 47), (3, 5, 40, 49),
  (3, 5, 40, 51), (3, 5, 40, 53), (3, 5, 40, 57), (3, 5, 40, 59),
  (3, 5, 40, 61), (3, 5, 40, 63), (3, 5, 40, 67), (3, 5, 40, 69),
  (3, 5, 40, 71), (3, 5, 40, 73), (3, 5, 40, 77), (3, 5, 40, 79),
  (3, 5, 45, 1), (3, 5, 45, 2), (3, 5, 45, 4), (3, 5, 45, 7),
  (3, 5, 45, 8), (3, 5, 45, 11), (3, 5, 45, 13), (3, 5, 45, 14),
  (3, 5, 45, 16), (3, 5, 45, 17), (3, 5, 45, 19), (3, 5, 45, 22),
  (3, 5, 45, 23), (3, 5, 45, 26), (3, 5, 45, 28), (3, 5, 45, 29),
  (3, 5, 45, 31), (3, 5, 45, 32), (3, 5, 45, 34), (3, 5, 45, 37),
  (3, 5, 45, 38), (3, 5, 45, 41), (3, 5, 45, 43), (3, 5, 45, 44),
  (3, 5, 45, 46), (3, 5, 45, 47), (3, 5, 45, 49), (3, 5, 45, 52),
  (3, 5, 45, 53), (3, 5, 45, 56), (3, 5, 45, 58), (3, 5, 45, 59),
  (3, 5, 45, 61), (3, 5, 45, 62), (3, 5, 45, 64), (3, 5, 45, 67),
  (3, 5, 45, 68), (3, 5, 45, 71), (3, 5, 45, 73), (3, 5, 45, 74),
  (3, 5, 45, 76), (3, 5, 45, 77), (3, 5, 45, 79), (3, 5, 45, 82),
  (3, 5, 45, 83), (3, 5, 45, 86), (3, 5, 45, 88), (3, 5, 45, 89),
  (3, 5, 50, 1), (3, 5, 50, 3), (3, 5, 50, 7), (3, 5, 50, 9),
  (3, 5, 50, 11), (3, 5, 50, 13), (3, 5, 50, 17), (3, 5, 50, 19),
  (3, 5, 50, 21), (3, 5, 50, 23), (3, 5, 50, 27), (3, 5, 50, 29),
  (3, 5, 50, 31), (3, 5, 50, 33), (3, 5, 50, 37), (3, 5, 50, 39),
  (3, 5, 50, 41), (3, 5, 50, 43), (3, 5, 50, 47), (3, 5, 50, 49),
  (3, 5, 50, 51), (3, 5, 50, 53), (3, 5, 50, 57), (3, 5, 50, 59),
  (3, 5, 50, 61), (3, 5, 50, 63), (3, 5, 50, 67), (3, 5, 50, 69),
  (3, 5, 50, 71), (3, 5, 50, 73), (3, 5, 50, 77), (3, 5, 50, 79),
  (3, 5, 50, 81), (3, 5, 50, 83), (3, 5, 50, 87), (3, 5, 50, 89),
  (3, 5, 50, 91), (3, 5, 50, 93), (3, 5, 50, 97), (3, 5, 50, 99),
  (4, 1, 10, 1), (4, 1, 10, 3), (4, 1, 10, 7), (4, 1, 10, 9),
  (4, 1, 10, 11), (4, 1, 10, 13), (4, 1, 10, 17), (4, 1, 10, 19),
  (4, 3, 10, 1), (4, 3, 10, 3), (4, 3, 10, 7), (4, 3, 10, 9),
  (4, 3, 10, 11), (4, 3, 10, 13), (4, 3, 10, 17), (4, 3, 10, 19),
  (4, 5, 10, 1), (4, 5, 10, 3), (4, 5, 10, 7), (4, 5, 10, 9),
  (4, 5, 10, 11), (4, 5, 10, 13), (4, 5, 10, 17), (4, 5, 10, 19),
  (4, 7, 10, 1), (4, 7, 10, 3), (4, 7, 10, 7), (4, 7, 10, 9),
  (4, 7, 10, 11), (4, 7, 10, 13), (4, 7, 10, 17), (4, 7, 10, 19),
  (8, 1, 10, 1), (8, 1, 10, 3), (8, 1, 10, 7), (8, 1, 10, 9),
  (8, 1, 10, 11), (8, 1, 10, 13), (8, 1, 10, 17), (8, 1, 10, 19),
  (8, 3, 10, 1), (8, 3, 10, 3), (8, 3, 10, 7), (8, 3, 10, 9),
  (8, 3, 10, 11), (8, 3, 10, 13), (8, 3, 10, 17), (8, 3, 10, 19),
  (8, 5, 10, 1), (8, 5, 10, 3), (8, 5, 10, 7), (8, 5, 10, 9),
  (8, 5, 10, 11), (8, 5, 10, 13), (8, 5, 10, 17), (8, 5, 10, 19),
  (8, 7, 10, 1), (8, 7, 10, 3), (8, 7, 10, 7), (8, 7, 10, 9),
  (8, 7, 10, 11), (8, 7, 10, 13), (8, 7, 10, 17), (8, 7, 10, 19),
  (8, 9, 10, 1), (8, 9, 10, 3), (8, 9, 10, 7), (8, 9, 10, 9),
  (8, 9, 10, 11), (8, 9, 10, 13), (8, 9, 10, 17), (8, 9, 10, 19),
  (8, 11, 10, 1), (8, 11, 10, 3), (8, 11, 10, 7), (8, 11, 10, 9),
  (8, 11, 10, 11), (8, 11, 10, 13), (8, 11, 10, 17), (8, 11, 10, 19),
  (8, 13, 10, 1), (8, 13, 10, 3), (8, 13, 10, 7), (8, 13, 10, 9),
  (8, 13, 10, 11), (8, 13, 10, 13), (8, 13, 10, 17), (8, 13, 10, 19),
  (8, 15, 10, 1), (8, 15, 10, 3), (8, 15, 10, 7), (8, 15, 10, 9),
  (8, 15, 10, 11), (8, 15, 10, 13), (8, 15, 10, 17), (8, 15, 10, 19)]

set_option maxRecDepth 262144
set_option maxHeartbeats 1600000

/-- **混合分类核查（带 1：`0 < Wu ≤ 5`）**（内核 decide）。 -/
theorem mix_class_check_1 : ((uVecData.filter (fun u => 0 < u.1 ∧ u.1 ≤ 5)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **混合分类核查（带 2：`5 < Wu ≤ 10`）**（内核 decide）。 -/
theorem mix_class_check_2 : ((uVecData.filter (fun u => 5 < u.1 ∧ u.1 ≤ 10)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **混合分类核查（带 3：`10 < Wu ≤ 15`）**（内核 decide）。 -/
theorem mix_class_check_3 : ((uVecData.filter (fun u => 10 < u.1 ∧ u.1 ≤ 15)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **混合分类核查（带 4：`15 < Wu ≤ 20`）**（内核 decide）。 -/
theorem mix_class_check_4 : ((uVecData.filter (fun u => 15 < u.1 ∧ u.1 ≤ 20)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **混合分类核查（带 5：`20 < Wu ≤ 25`）**（内核 decide）。 -/
theorem mix_class_check_5 : ((uVecData.filter (fun u => 20 < u.1 ∧ u.1 ≤ 25)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **混合分类核查（带 6：`25 < Wu ≤ 30`）**（内核 decide）。 -/
theorem mix_class_check_6 : ((uVecData.filter (fun u => 25 < u.1 ∧ u.1 ≤ 30)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **混合分类核查（带 7：`30 < Wu ≤ 35`）**（内核 decide）。 -/
theorem mix_class_check_7 : ((uVecData.filter (fun u => 30 < u.1 ∧ u.1 ≤ 35)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **混合分类核查（带 8：`35 < Wu ≤ 40`）**（内核 decide）。 -/
theorem mix_class_check_8 : ((uVecData.filter (fun u => 35 < u.1 ∧ u.1 ≤ 40)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **混合分类核查（带 9：`40 < Wu ≤ 45`）**（内核 decide）。 -/
theorem mix_class_check_9 : ((uVecData.filter (fun u => 40 < u.1 ∧ u.1 ≤ 45)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **混合分类核查（带 10：`45 < Wu ≤ 50`）**（内核 decide）。 -/
theorem mix_class_check_10 : ((uVecData.filter (fun u => 45 < u.1 ∧ u.1 ≤ 50)).product nVecData).all
    (fun p => !densCondM p.1 p.2
      || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)) = true := by
  decide

/-- **非均匀侧弱类核查**（帽 (ii)）：每个小非均匀型都有
弱类（内核 decide）。 -/
theorem nVec_weakM : nVecData.all nWeakB = true := by decide

/-- **小型均匀核查**（帽 (i) 的 `Wu ≤ 7` 部分）：每个小型
均匀型或是开放族形状（`Wu = 3`、`vu ∈ {1, 5}`），或满足
弱界 `275·B5 < 141·Wu`（内核 decide）。 -/
theorem smallU_check : (uVecData.filter (fun t => t.1 ≤ 7)).all
    (fun t => decide ((t.1 = 3 ∧ (t.2.1 = 1 ∨ t.2.1 = 5))
      ∨ 275 * t.2.2 < 141 * t.1)) = true := by
  decide

/-- 见证行匹配谓词：存活对在 `v₀' ∈ {2, 4}` 的两行都存在于
`l3Data`（`L = lcm(lcm 5 Wu) Wn`）。 -/
def rowMatchB (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  [2, 4].all (fun v0 => l3Data.any (fun r =>
    r.1 = p.1 && r.2.1 = p.2.1 && r.2.2.1 = p.2.2.1
      && r.2.2.2.1 = p.2.2.2 && r.2.2.2.2.1 = v0
      && r.2.2.2.2.2.1 = Nat.lcm (Nat.lcm 5 p.1) p.2.2.1))

/-- **见证行核查**：544 存活对的见证行齐全（内核 decide）。 -/
theorem mix_row_check : mixSurvivingPairs.all rowMatchB = true := by decide

set_option maxRecDepth 512
set_option maxHeartbeats 200000

/-- 型表成员刻画。 -/
theorem mem_uTypes {W' v' : ℕ} :
    (W', v') ∈ uTypes ↔ (∃ i : ℕ, i < 50 ∧ W' = i + 1) ∧ ¬ 5 ∣ W'
      ∧ 1 ≤ v' ∧ v' < 2 * W' ∧ Nat.gcd v' W' = 1 := by
  classical
  unfold uTypes
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨a, ⟨⟨i, hi, rfl⟩, ha5⟩, x, ⟨⟨hx, hxg⟩, hax⟩⟩
    have hW' : W' = i + 1 := (Prod.ext_iff.mp hax).1.symm
    have hv' : v' = x := (Prod.ext_iff.mp hax).2.symm
    refine ⟨⟨i, hi, hW'⟩, ?_, ?_, ?_, ?_⟩
    · rw [hW']; exact of_decide_eq_true ha5
    · rw [hv']; exact (of_decide_eq_true hxg).1
    · rw [hv', hW']; exact hx
    · rw [hv', hW']; exact (of_decide_eq_true hxg).2
  · rintro ⟨⟨i, hi, rfl⟩, h5, hv'1, hv', hg⟩
    exact ⟨i + 1, ⟨⟨i, hi, rfl⟩, decide_eq_true h5⟩, v',
      ⟨⟨hv', decide_eq_true ⟨hv'1, hg⟩⟩, rfl⟩⟩

/-- 抽象均匀型（约化代表）进入数据表。 -/
theorem row_mem_u {W' v' : ℕ} (h5 : ¬ 5 ∣ W') (hW' : 0 < W') (hW'50 : W' ≤ 50)
    (hv'1 : 1 ≤ v') (hv' : v' < 2 * W') (hcop : Nat.Coprime v' W') :
    (W', v', (Bpat5 W' v').card) ∈ uVecData := by
  have hmem : (W', v') ∈ uTypes := by
    rw [mem_uTypes]
    exact ⟨⟨W' - 1, by omega, by omega⟩, h5, hv'1, hv', hcop⟩
  exact List.mem_map.mpr ⟨(W', v'), hmem, rfl⟩

/-- **混合分类规格（带版）**：给定带内分类核查，带内混合型对
若逐 `c ≠ 2` 类满足密度必要条件，则其型组在存活名单内。 -/
theorem class_spec_of_band {lo hi Wu vu Wn vn : ℕ}
    (hcheck : ((uVecData.filter (fun u => lo < u.1 ∧ u.1 ≤ hi)).product
        nVecData).all
      (fun p => !densCondM p.1 p.2
        || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1))
      = true)
    (hu5 : ¬ 5 ∣ Wu) (hWu : 0 < Wu) (hWu50 : Wu ≤ 50)
    (hlo : lo < Wu) (hhi : Wu ≤ hi)
    (hvu1 : 1 ≤ vu) (hvu : vu < 2 * Wu) (hcopu : Nat.Coprime vu Wu)
    (hn5 : 5 ∣ Wn) (hWn : 0 < Wn) (hWn50 : Wn ≤ 50) (hcopn : Nat.Coprime vn Wn)
    (hdens : ∀ c : ℕ, c < 5 → c ≠ 2 →
      Wu * Wn ≤ Wn * (Bpat5 Wu vu).card + 5 * Wu * pcnt Wn vn c) :
    (Wu, vu, Wn, vn % (2 * Wn)) ∈ mixSurvivingPairs := by
  have hdens' : ∀ c : ℕ, c < 5 → c ≠ 2 →
      Wu * Wn ≤ Wn * (Bpat5 Wu vu).card
        + 5 * Wu * pcnt Wn (vn % (2 * Wn)) c := by
    intro c hc hc2
    have h := hdens c hc hc2
    rwa [pcnt_eq_mod] at h
  have hmemu := row_mem_u hu5 hWu hWu50 hvu1 hvu hcopu
  have hmemn := row_mem hn5 hWn hWn50 (Nat.mod_lt _ (by omega))
    (coprime_mod_two_mul hcopn)
  have hmemprod : ((Wu, vu, (Bpat5 Wu vu).card),
      (Wn, vn % (2 * Wn), pcntVec5 Wn (vn % (2 * Wn))))
      ∈ (uVecData.filter (fun u => lo < u.1 ∧ u.1 ≤ hi)).product nVecData :=
    List.mem_product.mpr
      ⟨List.mem_filter.mpr ⟨hmemu, decide_eq_true ⟨hlo, hhi⟩⟩, hmemn⟩
  have hall : ∀ p ∈ (uVecData.filter (fun u => lo < u.1 ∧ u.1 ≤ hi)).product
        nVecData,
      !densCondM p.1 p.2
        || mixSurvivingPairs.contains (p.1.1, p.1.2.1, p.2.1, p.2.2.1)
        = true := by
    have h1 := hcheck
    rwa [List.all_eq_true] at h1
  have hrow := hall _ hmemprod
  have hdB : densCondM (Wu, vu, (Bpat5 Wu vu).card)
      (Wn, vn % (2 * Wn), pcntVec5 Wn (vn % (2 * Wn))) = true := by
    unfold densCondM pcntVec5
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact decide_eq_true (hdens' 0 (by norm_num) (by norm_num))
    · exact decide_eq_true (hdens' 1 (by norm_num) (by norm_num))
    · exact decide_eq_true (hdens' 3 (by norm_num) (by norm_num))
    · exact decide_eq_true (hdens' 4 (by norm_num) (by norm_num))
  rw [hdB] at hrow
  simp only [Bool.not_true, Bool.false_or] at hrow
  exact List.contains_iff_mem.mp hrow

/-- **混合分类规格**：盒内混合型对若逐 `c ≠ 2` 类满足密度
必要条件，则其型组在 544 存活名单内（按 `Wu` 分带调用核查）。 -/
theorem class_spec_mixed {Wu vu Wn vn : ℕ} (hu5 : ¬ 5 ∣ Wu) (hWu : 0 < Wu)
    (hWu50 : Wu ≤ 50) (hvu1 : 1 ≤ vu) (hvu : vu < 2 * Wu)
    (hcopu : Nat.Coprime vu Wu)
    (hn5 : 5 ∣ Wn) (hWn : 0 < Wn) (hWn50 : Wn ≤ 50) (hcopn : Nat.Coprime vn Wn)
    (hdens : ∀ c : ℕ, c < 5 → c ≠ 2 →
      Wu * Wn ≤ Wn * (Bpat5 Wu vu).card + 5 * Wu * pcnt Wn vn c) :
    (Wu, vu, Wn, vn % (2 * Wn)) ∈ mixSurvivingPairs := by
  by_cases h1 : Wu ≤ 5
  · exact class_spec_of_band mix_class_check_1 hu5 hWu hWu50 (by omega) h1
      hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens
  by_cases h2 : Wu ≤ 10
  · exact class_spec_of_band mix_class_check_2 hu5 hWu hWu50 (by omega) h2
      hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens
  by_cases h3 : Wu ≤ 15
  · exact class_spec_of_band mix_class_check_3 hu5 hWu hWu50 (by omega) h3
      hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens
  by_cases h4 : Wu ≤ 20
  · exact class_spec_of_band mix_class_check_4 hu5 hWu hWu50 (by omega) h4
      hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens
  by_cases h5 : Wu ≤ 25
  · exact class_spec_of_band mix_class_check_5 hu5 hWu hWu50 (by omega) h5
      hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens
  by_cases h6 : Wu ≤ 30
  · exact class_spec_of_band mix_class_check_6 hu5 hWu hWu50 (by omega) h6
      hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens
  by_cases h7 : Wu ≤ 35
  · exact class_spec_of_band mix_class_check_7 hu5 hWu hWu50 (by omega) h7
      hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens
  by_cases h8 : Wu ≤ 40
  · exact class_spec_of_band mix_class_check_8 hu5 hWu hWu50 (by omega) h8
      hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens
  by_cases h9 : Wu ≤ 45
  · exact class_spec_of_band mix_class_check_9 hu5 hWu hWu50 (by omega) h9
      hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens
  · exact class_spec_of_band mix_class_check_10 hu5 hWu hWu50 (by omega)
      (by omega) hvu1 hvu hcopu hn5 hWn hWn50 hcopn hdens

/-- 弱类规格（混合版）：小非均匀型必有类 `c ∈ {0, 1, 3, 4}`
使 `1275·pcnt(c) < 149·Wn`。 -/
theorem weakM_spec {W' v' : ℕ} (h5 : 5 ∣ W') (hW' : 0 < W') (hW'50 : W' ≤ 50)
    (hv' : v' < 2 * W') (hcop : Nat.Coprime v' W') :
    ∃ c : ℕ, (c = 0 ∨ c = 1 ∨ c = 3 ∨ c = 4)
      ∧ 1275 * pcnt W' v' c < 149 * W' := by
  have hmem := row_mem h5 hW' hW'50 hv' hcop
  have hall : ∀ x ∈ nVecData, nWeakB x = true := by
    have h1 := nVec_weakM
    rwa [List.all_eq_true] at h1
  have hrow := hall _ hmem
  unfold nWeakB at hrow
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at hrow
  rcases hrow with ((h | h) | h) | h
  · exact ⟨0, Or.inl rfl, of_decide_eq_true h⟩
  · exact ⟨1, Or.inr (Or.inl rfl), of_decide_eq_true h⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), of_decide_eq_true h⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), of_decide_eq_true h⟩

/-- 小型均匀规格（帽 (i)）：`Wu ≤ 7` 的均匀型或是开放族
形状，或满足弱界 `275·B5 < 141·Wu`。 -/
theorem smallU_spec {Wu vu : ℕ} (hu5 : ¬ 5 ∣ Wu) (hWu : 0 < Wu) (hWu7 : Wu ≤ 7)
    (hvu1 : 1 ≤ vu) (hvu : vu < 2 * Wu) (hcop : Nat.Coprime vu Wu) :
    (Wu = 3 ∧ (vu = 1 ∨ vu = 5)) ∨ 275 * (Bpat5 Wu vu).card < 141 * Wu := by
  have hmem := row_mem_u hu5 hWu (by omega) hvu1 hvu hcop
  have hmemf : (Wu, vu, (Bpat5 Wu vu).card)
      ∈ uVecData.filter (fun t => t.1 ≤ 7) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hWu7⟩
  have hall : ∀ x ∈ uVecData.filter (fun t => t.1 ≤ 7),
      decide ((x.1 = 3 ∧ (x.2.1 = 1 ∨ x.2.1 = 5))
        ∨ 275 * x.2.2 < 141 * x.1) = true := by
    have h1 := smallU_check
    rwa [List.all_eq_true] at h1
  have hrow := hall _ hmemf
  exact of_decide_eq_true hrow

/-- **见证行规格**：存活名单内的型对在 `v₀' ∈ {2, 4}` 的
见证行都存在于 `l3Data`（`L = lcm(lcm 5 Wu) Wn`）。 -/
theorem row_spec {Wu vu Wn vn : ℕ}
    (hpair : (Wu, vu, Wn, vn) ∈ mixSurvivingPairs) (v0 : ℕ)
    (hv0 : v0 = 2 ∨ v0 = 4) :
    ∃ m : ℕ, (Wu, vu, Wn, vn, v0, Nat.lcm (Nat.lcm 5 Wu) Wn, m)
      ∈ l3Data := by
  have hall : ∀ p ∈ mixSurvivingPairs, rowMatchB p = true := by
    have h1 := mix_row_check
    rwa [List.all_eq_true] at h1
  have hrow := hall _ hpair
  unfold rowMatchB at hrow
  rw [List.all_eq_true] at hrow
  have hv0mem : v0 ∈ [2, 4] := by
    rcases hv0 with h | h <;> rw [h] <;> decide
  have h2 := hrow v0 hv0mem
  rw [List.any_eq_true] at h2
  obtain ⟨⟨a, b, c, d, e, f, g⟩, hr, hrb⟩ := h2
  dsimp only at hrb
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true] at hrb
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hrb
  refine ⟨g, ?_⟩
  rw [of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3,
    of_decide_eq_true h4, of_decide_eq_true h5, of_decide_eq_true h6] at hr
  exact hr

/-- **混合密度必要条件（构型层）**：深缺陷 + 全覆盖 + 混合
双同伴（`u` 均匀、`n` 非均匀）⟹ 逐 `c ≠ 2` 类密度不等式
`Wu·Wn ≤ Wn·B5(Wu,vu) + 5·Wu·pcnt(Wn,vn,c)`。 -/
theorem mixed_density_of_coverage {W v₀ u n : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hu5 : ¬ 5 ∣ (W / u.gcd W)) (hn5 : 5 ∣ (W / n.gcd W))
    (hfail : BadF5 W v₀ ∪ BadF5 W u ∪ BadF5 W n = Finset.range W) :
    ∀ c : ℕ, c < 5 → c ≠ 2 →
      (W / u.gcd W) * (W / n.gcd W)
        ≤ (W / n.gcd W) * (Bpat5 (W / u.gcd W) (u / u.gcd W)).card
          + 5 * (W / u.gcd W) * pcnt (W / n.gcd W) (n / n.gcd W) c := by
  classical
  set gu := u.gcd W with hgu
  set Wu := W / gu with hWu_def
  set vu := u / gu with hvu_def
  set gn := n.gcd W with hgn
  set Wn := W / gn with hWn_def
  set vn := n / gn with hvn_def
  intro c hc hc2
  have hWu_eq : W = gu * Wu :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right u W)).symm
  have hWn_eq : W = gn * Wn :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right n W)).symm
  have ht := deep_class_tiling hW h5W hWp he hfail c hc hc2
  rw [class_count_eq_mul_pattern_of_dvd_five hW hn5 c] at ht
  have ht' : ((BadF5 W u).filter (fun m => m % 5 = c)).card
        + gn * pcnt Wn vn c
      = W / 5 + ((BadF5 W u ∩ BadF5 W n).filter
          (fun m => m % 5 = c)).card := ht
  have hu5' : (5 : ℕ) * ((BadF5 W u).filter (fun m => m % 5 = c)).card
      = gu * (Bpat5 Wu vu).card := by
    have h1 := class_count_mul_five_of_not_dvd_five hW h5W hu5 c hc
    have h2 := badF5_card_eq W u hW
    have h3 : (Bset5 (W / u.gcd W) (u / u.gcd W)).card
        = (Bpat5 Wu vu).card := (bpat5_card_eq Wu vu).symm
    calc (5 : ℕ) * ((BadF5 W u).filter (fun m => m % 5 = c)).card
        = (BadF5 W u).card := h1
      _ = u.gcd W * (Bset5 (W / u.gcd W) (u / u.gcd W)).card := h2
      _ = gu * (Bpat5 Wu vu).card := by rw [h3, hgu]
  have hge : W ≤ gu * (Bpat5 Wu vu).card + 5 * (gn * pcnt Wn vn c) := by
    have hW5 : 5 * (W / 5) = W := Nat.mul_div_cancel' h5W
    omega
  have eScale : (gu * (Bpat5 Wu vu).card + 5 * (gn * pcnt Wn vn c))
        * (Wu * Wn)
      = W * (Wn * (Bpat5 Wu vu).card + 5 * Wu * pcnt Wn vn c) := by
    have t1 : (gu * (Bpat5 Wu vu).card) * (Wu * Wn)
        = W * (Wn * (Bpat5 Wu vu).card) := by
      have e : (gu * (Bpat5 Wu vu).card) * (Wu * Wn)
          = (gu * Wu) * (Wn * (Bpat5 Wu vu).card) := by ring
      rw [e, ← hWu_eq]
    have t2 : (5 * (gn * pcnt Wn vn c)) * (Wu * Wn)
        = W * (5 * Wu * pcnt Wn vn c) := by
      have e : (5 * (gn * pcnt Wn vn c)) * (Wu * Wn)
          = (gn * Wn) * (5 * Wu * pcnt Wn vn c) := by ring
      rw [e, ← hWn_eq]
    calc (gu * (Bpat5 Wu vu).card + 5 * (gn * pcnt Wn vn c)) * (Wu * Wn)
        = (gu * (Bpat5 Wu vu).card) * (Wu * Wn)
          + (5 * (gn * pcnt Wn vn c)) * (Wu * Wn) := by ring
      _ = W * (Wn * (Bpat5 Wu vu).card)
          + W * (5 * Wu * pcnt Wn vn c) := by rw [t1, t2]
      _ = W * (Wn * (Bpat5 Wu vu).card + 5 * Wu * pcnt Wn vn c) := by ring
  have h2 := Nat.mul_le_mul_right (Wu * Wn) hge
  rw [eScale] at h2
  exact le_of_mul_le_mul_left h2 hW

/-- **帽 (i) 算术**：均匀侧弱界 + 非均匀侧统一类界 +
`Wn ≥ 55` ⟹ 密度必要条件在类 `0` 处失败。 -/
theorem density_fail_of_weak_u {Wu Wn B pc : ℕ} (hWu : 0 < Wu) (hWn : 55 ≤ Wn)
    (hB : 275 * B < 141 * Wu) (hpc : 25 * pc ≤ 2 * Wn + 24)
    (hdens : Wu * Wn ≤ Wn * B + 5 * Wu * pc) : False := by
  have e1 : 25 * (Wu * Wn) ≤ 25 * (Wn * B) + 125 * (Wu * pc) := by
    have h := Nat.mul_le_mul_left 25 hdens
    have e : 25 * (Wn * B + 5 * Wu * pc)
        = 25 * (Wn * B) + 125 * (Wu * pc) := by ring
    rwa [e] at h
  have e2 : 125 * (Wu * pc) ≤ 10 * (Wu * Wn) + 120 * Wu := by
    have h := Nat.mul_le_mul_left (5 * Wu) hpc
    have e : (5 * Wu) * (25 * pc) = 125 * (Wu * pc) := by ring
    have e' : (5 * Wu) * (2 * Wn + 24) = 10 * (Wu * Wn) + 120 * Wu := by ring
    rwa [e, e'] at h
  have e3 : 275 * (Wn * B) < 141 * (Wu * Wn) := by
    have h := (Nat.mul_lt_mul_left (show 0 < Wn by omega)).mpr hB
    have e : Wn * (275 * B) = 275 * (Wn * B) := by ring
    have e' : Wn * (141 * Wu) = 141 * (Wu * Wn) := by ring
    rwa [e, e'] at h
  have e4 : 55 * Wu ≤ Wu * Wn := by
    have h : Wu * 55 ≤ Wu * Wn := Nat.mul_le_mul_left Wu hWn
    have e : Wu * 55 = 55 * Wu := by ring
    rwa [e] at h
  omega

/-- **帽 (ii) 算术**：非均匀侧弱类 + 均匀侧 `B5` 统一界 +
`Wu ≥ 51` ⟹ 密度必要条件在弱类处失败。 -/
theorem density_fail_of_weak_n {Wu Wn B pc : ℕ} (hWn : 0 < Wn) (hWu : 51 ≤ Wu)
    (hB : 5 * B ≤ 2 * Wu + 4) (hpc : 1275 * pc < 149 * Wn)
    (hdens : Wu * Wn ≤ Wn * B + 5 * Wu * pc) : False := by
  have e1 : 25 * (Wu * Wn) ≤ 25 * (Wn * B) + 125 * (Wu * pc) := by
    have h := Nat.mul_le_mul_left 25 hdens
    have e : 25 * (Wn * B + 5 * Wu * pc)
        = 25 * (Wn * B) + 125 * (Wu * pc) := by ring
    rwa [e] at h
  have e2 : 25 * (Wn * B) ≤ 10 * (Wu * Wn) + 20 * Wn := by
    have h := Nat.mul_le_mul_left (5 * Wn) hB
    have e : (5 * Wn) * (5 * B) = 25 * (Wn * B) := by ring
    have e' : (5 * Wn) * (2 * Wu + 4) = 10 * (Wu * Wn) + 20 * Wn := by ring
    rwa [e, e'] at h
  have e3 : 6375 * (Wu * pc) < 745 * (Wu * Wn) := by
    have h := (Nat.mul_lt_mul_left (show 0 < 5 * Wu by omega)).mpr hpc
    have e : (5 * Wu) * (1275 * pc) = 6375 * (Wu * pc) := by ring
    have e' : (5 * Wu) * (149 * Wn) = 745 * (Wu * Wn) := by ring
    rwa [e, e'] at h
  have e4 : 51 * Wn ≤ Wu * Wn := Nat.mul_le_mul_right Wn hWu
  omega

/-- **混合型分类（型层）**：满足密度必要条件的混合型对
⟹ 或在 544 存活名单内，或为开放族形状
（`Wu = 3`、`vu % 6 ∈ {1, 5}`、`Wn ≥ 55`）。 -/
theorem mixed_density_classification {Wu vu Wn vn : ℕ}
    (hu5 : ¬ 5 ∣ Wu) (hWu : 0 < Wu) (hvu1 : 1 ≤ vu) (hvu : vu < 2 * Wu)
    (hcopu : Nat.Coprime vu Wu)
    (hn5 : 5 ∣ Wn) (hWn : 0 < Wn) (hcopn : Nat.Coprime vn Wn)
    (hdens : ∀ c : ℕ, c < 5 → c ≠ 2 →
      Wu * Wn ≤ Wn * (Bpat5 Wu vu).card + 5 * Wu * pcnt Wn vn c) :
    (Wu, vu, Wn, vn % (2 * Wn)) ∈ mixSurvivingPairs
      ∨ (Wu = 3 ∧ (vu % 6 = 1 ∨ vu % 6 = 5) ∧ 55 ≤ Wn) := by
  by_cases hWn55 : 55 ≤ Wn
  · by_cases hfam : Wu = 3 ∧ (vu % 6 = 1 ∨ vu % 6 = 5)
    · exact Or.inr ⟨hfam.1, hfam.2, hWn55⟩
    · exfalso
      have hweak : 275 * (Bpat5 Wu vu).card < 141 * Wu := by
        by_cases hWu7 : Wu ≤ 7
        · rcases smallU_spec hu5 hWu hWu7 hvu1 hvu hcopu with
            ⟨h3, h135⟩ | hlt
          · exact (hfam ⟨h3, by
              have hlt6 : vu < 6 := by
                have h := hvu
                rw [h3] at h
                omega
              rw [Nat.mod_eq_of_lt hlt6]
              exact h135⟩).elim
          · exact hlt
        · have hB := five_mul_bpat5_card_le hcopu
          have e : 275 * (Bpat5 Wu vu).card
              = 55 * (5 * (Bpat5 Wu vu).card) := by ring
          omega
      exact density_fail_of_weak_u hWu hWn55 hweak
        (pcnt_density_bound hn5 hWn hcopn (by norm_num))
        (hdens 0 (by norm_num) (by norm_num))
  · have hWn50 : Wn ≤ 50 := by
      obtain ⟨k, hk⟩ := hn5
      omega
    by_cases hWu51 : 51 ≤ Wu
    · exfalso
      obtain ⟨c₀, hc₀, hweak⟩ := weakM_spec hn5 hWn hWn50
        (Nat.mod_lt _ (by omega)) (coprime_mod_two_mul hcopn)
      rw [← pcnt_eq_mod] at hweak
      have hc₀5 : c₀ < 5 := by
        rcases hc₀ with rfl | rfl | rfl | rfl <;> norm_num
      have hc₀2 : c₀ ≠ 2 := by
        rcases hc₀ with rfl | rfl | rfl | rfl <;> norm_num
      exact density_fail_of_weak_n hWn hWu51
        (five_mul_bpat5_card_le hcopu) hweak (hdens c₀ hc₀5 hc₀2)
    · have hWu50 : Wu ≤ 50 := by omega
      exact Or.inl (class_spec_mixed hu5 hWu hWu50 hvu1 hvu hcopu
        hn5 hWn hWn50 hcopn hdens)

/-- **图样转移**：`Wu ∣ L`、代表 `x` 与 `Wu` 互素时，尺度
`L` 上速度 `(L / Wu) * x` 的坏集成员等价于图样成员。 -/
theorem mem_badF5_pattern_transfer {L Wu x m : ℕ} (hL : 0 < L)
    (hWuL : Wu ∣ L) (hcop : Nat.Coprime x Wu) :
    m ∈ BadF5 L ((L / Wu) * x) ↔ m < L ∧ m % Wu ∈ Bpat5 Wu x := by
  classical
  set A := L / Wu with hA_def
  have hWu_pos : 0 < Wu := by
    rcases Wu with _ | w
    · simp only [Nat.zero_dvd] at hWuL
      omega
    · omega
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd hL hWuL) hWu_pos
  have hgcd : (A * x).gcd L = A := by
    have hL_eq : A * Wu = L := by
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hWuL
    have hg1 : Nat.gcd x Wu = 1 := hcop
    rw [← hL_eq, Nat.gcd_mul_left, hg1, Nat.mul_one]
  have hdiv : A * x / (A * x).gcd L = x := by
    rw [hgcd, Nat.mul_div_cancel_left x hA_pos]
  have hW' : L / (A * x).gcd L = Wu := by
    rw [hgcd]
    obtain ⟨t, ht⟩ := hWuL
    rcases t with _ | t'
    · simp at ht; omega
    · have e1 : A = t' + 1 := by
        rw [hA_def, ht]; exact Nat.mul_div_cancel_left (t' + 1) hWu_pos
      rw [e1, ht, Nat.mul_comm Wu (t' + 1)]
      exact Nat.mul_div_cancel_left Wu (by omega)
  rw [mem_badF5_mod hL, hW', hdiv]

/-- **约化模 6 包**：`W / u.gcd W = 3` 时速度 `u` 可替换为
`g·(vu % 6)`：gcd、`W` 商、速度商与坏集都不变。 -/
theorem reduced_mod_six {W u : ℕ} (hW : 0 < W) (hWu : W / u.gcd W = 3) :
    (u.gcd W * ((u / u.gcd W) % 6)).gcd W = u.gcd W
    ∧ W / (u.gcd W * ((u / u.gcd W) % 6)).gcd W = 3
    ∧ (u.gcd W * ((u / u.gcd W) % 6))
        / (u.gcd W * ((u / u.gcd W) % 6)).gcd W = (u / u.gcd W) % 6
    ∧ BadF5 W u = BadF5 W (u.gcd W * ((u / u.gcd W) % 6)) := by
  classical
  set g := u.gcd W with hg_def
  set vu := u / g with hvu_def
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right u hW
  have hW_eq : W = g * 3 := by
    have h := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u W)).symm
    rw [← hg_def, hWu] at h
    exact h
  have hcop : Nat.Coprime vu 3 := by
    have h : Nat.Coprime vu (W / g) := by
      have h0 := Nat.coprime_div_gcd_div_gcd hgpos
      rwa [← hg_def, ← hvu_def] at h0
    rwa [hWu] at h
  have h1 : Nat.gcd (vu % 6) 3 = 1 := by
    rw [Nat.gcd_comm (vu % 6) 3, Nat.gcd_rec 3 (vu % 6),
      Nat.mod_mod_of_dvd vu (show 3 ∣ 6 by norm_num),
      ← Nat.gcd_rec 3 vu, Nat.gcd_comm 3 vu]
    exact hcop
  have hgcd : (g * (vu % 6)).gcd W = g := by
    rw [hW_eq, Nat.gcd_mul_left, h1, Nat.mul_one]
  refine ⟨hgcd, ?_, ?_, ?_⟩
  · rw [hgcd]; exact hWu
  · rw [hgcd]; exact Nat.mul_div_cancel_left (vu % 6) hgpos
  · ext m
    have hA : m ∈ BadF5 W u ↔ m < W ∧ m % 3 ∈ Bpat5 3 vu := by
      have h : m ∈ BadF5 W u ↔ m < W ∧ m % (W / u.gcd W)
          ∈ Bpat5 (W / u.gcd W) (u / u.gcd W) := mem_badF5_mod hW
      rw [← hg_def, ← hvu_def, hWu] at h
      exact h
    have hB : m ∈ BadF5 W (g * (vu % 6))
        ↔ m < W ∧ m % 3 ∈ Bpat5 3 (vu % 6) := by
      have h : m ∈ BadF5 W (g * (vu % 6)) ↔ m < W
          ∧ m % (W / (g * (vu % 6)).gcd W)
            ∈ Bpat5 (W / (g * (vu % 6)).gcd W)
              ((g * (vu % 6)) / (g * (vu % 6)).gcd W) := mem_badF5_mod hW
      rw [hgcd, hWu, Nat.mul_div_cancel_left (vu % 6) hgpos] at h
      exact h
    have h6 : Bpat5 3 vu = Bpat5 3 (vu % 6) := Bpat5_eq_mod 3 vu
    rw [hA, hB, h6]

/-- **开放族放电（推广）**：族形状以代表模 6 为准
（`vu % 6 ∈ {1, 5}`），经 `reduced_mod_six` 归约到
`family_discharge`。 -/
theorem family_discharge_gen {W v₀ u n Wn : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (hdeep : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hu3 : W / u.gcd W = 3) (huv : (u / u.gcd W) % 6 = 1 ∨ (u / u.gcd W) % 6 = 5)
    (hWn : W / n.gcd W = Wn) (h5n : 5 ∣ Wn) (hWn55 : 55 ≤ Wn)
    (hfail : BadF5 W v₀ ∪ BadF5 W u ∪ BadF5 W n = Finset.range W) :
    False := by
  obtain ⟨hgcd, hW3, hdiv, hEq⟩ := reduced_mod_six hW hu3
  rw [hEq] at hfail
  have huv' : (u.gcd W * ((u / u.gcd W) % 6))
        / (u.gcd W * ((u / u.gcd W) % 6)).gcd W = 1
      ∨ (u.gcd W * ((u / u.gcd W) % 6))
        / (u.gcd W * ((u / u.gcd W) % 6)).gcd W = 5 := by
    rw [hdiv]; exact huv
  exact family_discharge hW h5W hdeep he hW3 huv' hWn h5n hWn55 hfail

/-- **混合行匹配放电（推广）**：型对在存活名单内 ⟹ 见证行
存在（`row_spec`，取 `v₀' = 2`）；深侧经类 2 等式从任意深
`v₀'` 转移见证，同伴侧经图样转移引理在尺度 `L` 上使用见证。 -/
theorem mixed_discharge_gen {W v₀ u n : ℕ} (hW : 0 < W)
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hpair : (W / u.gcd W, (u / u.gcd W) % (2 * (W / u.gcd W)),
        W / n.gcd W, (n / n.gcd W) % (2 * (W / n.gcd W)))
      ∈ mixSurvivingPairs)
    (hfail : BadF5 W v₀ ∪ BadF5 W u ∪ BadF5 W n = Finset.range W) :
    False := by
  classical
  set Wu := W / u.gcd W with hWu_def
  set Wn := W / n.gcd W with hWn_def
  obtain ⟨m, hrow⟩ := row_spec hpair 2 (Or.inl rfl)
  set L := Nat.lcm (Nat.lcm 5 Wu) Wn with hL_def
  obtain ⟨hmL, hd0, hu0, hn0⟩ := l3_spec hrow
  have hWu_pos : 0 < Wu :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right u W))
      (Nat.gcd_pos_of_pos_right u hW)
  have hWn_pos : 0 < Wn :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right n W))
      (Nat.gcd_pos_of_pos_right n hW)
  have h5W : 5 ∣ W := by
    have h1 : W = v₀.gcd W * (W / v₀.gcd W) :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right v₀ W)).symm
    rw [hWp] at h1
    exact ⟨v₀.gcd W, by omega⟩
  have hWuW : Wu ∣ W := by
    have h1 : W = u.gcd W * Wu :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right u W)).symm
    exact ⟨u.gcd W, h1.trans (Nat.mul_comm _ _)⟩
  have hWnW : Wn ∣ W := by
    have h1 : W = n.gcd W * Wn :=
      (Nat.mul_div_cancel' (Nat.gcd_dvd_right n W)).symm
    exact ⟨n.gcd W, h1.trans (Nat.mul_comm _ _)⟩
  have hLW : L ∣ W := Nat.lcm_dvd (Nat.lcm_dvd h5W hWuW) hWnW
  have h5L : 5 ∣ L :=
    dvd_trans (Nat.dvd_lcm_left 5 Wu) (Nat.dvd_lcm_left _ Wn)
  have hWuL : Wu ∣ L :=
    dvd_trans (Nat.dvd_lcm_right 5 Wu) (Nat.dvd_lcm_left _ Wn)
  have hWnL : Wn ∣ L := Nat.dvd_lcm_right _ Wn
  have hLpos : 0 < L := by
    have h1 : 0 < Nat.lcm 5 Wu := by
      unfold Nat.lcm
      exact Nat.div_pos
        (Nat.le_trans (Nat.gcd_le_left Wu (by norm_num))
          (Nat.le_mul_of_pos_right 5 hWu_pos))
        (Nat.gcd_pos_of_pos_left Wu (by norm_num))
    rw [hL_def]
    unfold Nat.lcm
    exact Nat.div_pos
      (Nat.le_trans (Nat.gcd_le_left Wn h1)
        (Nat.le_mul_of_pos_right (Nat.lcm 5 Wu) hWn_pos))
      (Nat.gcd_pos_of_pos_left Wn h1)
  set A5 := L / 5 with hA5_def
  have hA5pos : 0 < A5 := Nat.div_pos (Nat.le_of_dvd hLpos h5L) (by norm_num)
  have hgcdL : (A5 * 2).gcd L = A5 := by
    have hL_eq : A5 * 5 = L := by
      rw [Nat.mul_comm, hA5_def]; exact Nat.mul_div_cancel' h5L
    have hg1 : Nat.gcd 2 5 = 1 := rfl
    rw [← hL_eq, Nat.gcd_mul_left, hg1, Nat.mul_one]
  have hL5' : L / A5 = 5 := by
    obtain ⟨t, ht⟩ := h5L
    rcases t with _ | t'
    · simp at ht; omega
    · have e1 : A5 = t' + 1 := by
        rw [hA5_def, ht]; exact Nat.mul_div_cancel_left (t' + 1) (by norm_num)
      rw [e1, ht, Nat.mul_comm 5 (t' + 1)]
      exact Nat.mul_div_cancel_left 5 (by omega)
  have hdivL : A5 * 2 / A5 = 2 := Nat.mul_div_cancel_left 2 hA5pos
  have hmW : m < W := lt_of_lt_of_le hmL (Nat.le_of_dvd hW hLW)
  have hm5 : m % 5 ≠ 2 := by
    intro hcon
    apply hd0
    rw [mem_badF5_mod hLpos]
    refine ⟨hmL, ?_⟩
    rw [hgcdL, hL5', hdivL]
    have hB : Bpat5 5 2 = {2} := by decide
    rw [hB]
    exact Finset.mem_singleton.mpr hcon
  have hcopuL : Nat.Coprime ((u / u.gcd W) % (2 * Wu)) Wu :=
    coprime_mod_two_mul
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right u hW))
  have hcopnL : Nat.Coprime ((n / n.gcd W) % (2 * Wn)) Wn :=
    coprime_mod_two_mul
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n hW))
  have hm : m ∈ Finset.range W := Finset.mem_range.mpr hmW
  rw [← hfail] at hm
  rcases Finset.mem_union.mp hm with h | hnm
  · rcases Finset.mem_union.mp h with h0 | hu'
    · have hdeepW := deep_badF5_eq_class_two hW hWp he
      rw [hdeepW] at h0
      exact hm5 (Finset.mem_filter.mp h0).2
    · exfalso
      apply hu0
      have hpat : m % Wu ∈ Bpat5 Wu ((u / u.gcd W) % (2 * Wu)) := by
        have h1 : m % Wu ∈ Bpat5 Wu (u / u.gcd W) :=
          ((mem_badF5_mod hW).mp hu').2
        rwa [Bpat5_eq_mod] at h1
      exact (mem_badF5_pattern_transfer hLpos hWuL hcopuL).mpr ⟨hmL, hpat⟩
  · exfalso
    apply hn0
    have hpat : m % Wn ∈ Bpat5 Wn ((n / n.gcd W) % (2 * Wn)) := by
      have h1 : m % Wn ∈ Bpat5 Wn (n / n.gcd W) :=
        ((mem_badF5_mod hW).mp hnm).2
      rwa [Bpat5_eq_mod] at h1
    exact (mem_badF5_pattern_transfer hLpos hWnL hcopnL).mpr ⟨hmL, hpat⟩

/-- **深缺陷混合不可能（综合）**：深缺陷 + 全覆盖 + 一均匀
一非均匀同伴（均匀侧速度 `0 < u < W`）⟹ 矛盾。支 (iv) 的
有限密度存活混合对与开放族在此一并放电。 -/
theorem deep_mixed_impossible {W v₀ u n : ℕ} (hW : 0 < W) (h5W : 5 ∣ W)
    (hWp : W / v₀.gcd W = 5) (he : e5Of W v₀ = -5)
    (hu5 : ¬ 5 ∣ (W / u.gcd W)) (hn5 : 5 ∣ (W / n.gcd W))
    (hu0 : 0 < u) (hun : u < W)
    (hfail : BadF5 W v₀ ∪ BadF5 W u ∪ BadF5 W n = Finset.range W) :
    False := by
  classical
  set Wu := W / u.gcd W with hWu_def
  set vu := u / u.gcd W with hvu_def
  set Wn := W / n.gcd W with hWn_def
  set vn := n / n.gcd W with hvn_def
  have hgupos : 0 < u.gcd W := Nat.gcd_pos_of_pos_right u hW
  have hgnpos : 0 < n.gcd W := Nat.gcd_pos_of_pos_right n hW
  have hWu_pos : 0 < Wu :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right u W)) hgupos
  have hWn_pos : 0 < Wn :=
    Nat.div_pos (Nat.le_of_dvd hW (Nat.gcd_dvd_right n W)) hgnpos
  have hcopu : Nat.Coprime vu Wu := Nat.coprime_div_gcd_div_gcd hgupos
  have hcopn : Nat.Coprime vn Wn := Nat.coprime_div_gcd_div_gcd hgnpos
  have hvu1 : 1 ≤ vu :=
    Nat.div_pos (Nat.le_of_dvd hu0 (Nat.gcd_dvd_left u W)) hgupos
  have hvu : vu < 2 * Wu := by
    have e1 : vu * u.gcd W = u := Nat.div_mul_cancel (Nat.gcd_dvd_left u W)
    have e2 : Wu * u.gcd W = W := by
      rw [Nat.mul_comm]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right u W)
    have hlt : vu * u.gcd W < Wu * u.gcd W := by rw [e1, e2]; exact hun
    have h3 : vu < Wu := lt_of_mul_lt_mul_right hlt (Nat.zero_le _)
    omega
  have hdens := mixed_density_of_coverage hW h5W hWp he hu5 hn5 hfail
  rcases mixed_density_classification hu5 hWu_pos hvu1 hvu hcopu hn5 hWn_pos
      hcopn hdens with hpair | ⟨h3, hmod, hWn55⟩
  · have hvu_mod : vu % (2 * Wu) = vu := Nat.mod_eq_of_lt hvu
    rw [← hvu_mod] at hpair
    exact mixed_discharge_gen hW hWp he hpair hfail
  · exact family_discharge_gen hW h5W hWp he h3 hmod rfl hn5 hWn55 hfail

end LonelyRunner
