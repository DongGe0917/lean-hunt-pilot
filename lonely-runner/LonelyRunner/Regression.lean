/-
# Lonely Runner — k=3 回归核查（里程碑 3b）

对 3a 探针（`notes/verify_m3_results.txt`，34/34 PASS）中抽取的实例，
在形式化侧以 `decide` 复核同一批数值事实：两杀手的 `BadF` 基数 `= W/2`、
对径重叠 `= 0`、亏量 `eOf = 0`、记录乘子 `c` 处的区域交换、
`F+` 重叠 `= W/4`。另附刚性引理在 `W = 4, 8, 12` 的全称 `decide` 核查
（一切奇乘子满足交换条件 ⟹ `c = W ± 1`）。
-/

import LonelyRunner.H23

namespace LonelyRunner

open Finset

/-- 探针例 `(3, 4, 7)`：`W = 4`，杀手 `3, 7`，乘子 `c = 5`（差型）。 -/
theorem reg_347 : (BadF 4 3).card = 2 ∧ (BadF 4 7).card = 2 ∧
    (BadF 4 3 ∩ BadF 4 7).card = 0 ∧ eOf 4 3 = 0 ∧ eOf 4 7 = 0 ∧
    (∀ r ∈ Finset.range 8, Odd r → (badCond 8 ((r * 5) % 8) ↔ ¬ badCond 8 r)) ∧
    (BadQ 4 3 ∩ BadQ 4 7).card = 1 := by decide

/-- 探针例 `(3, 4, 9)`：`W = 4`，杀手 `3, 9`，乘子 `c = 3`（和型）。 -/
theorem reg_349 : (BadF 4 3).card = 2 ∧ (BadF 4 9).card = 2 ∧
    (BadF 4 3 ∩ BadF 4 9).card = 0 ∧ eOf 4 3 = 0 ∧ eOf 4 9 = 0 ∧
    (∀ r ∈ Finset.range 8, Odd r → (badCond 8 ((r * 3) % 8) ↔ ¬ badCond 8 r)) ∧
    (BadQ 4 3 ∩ BadQ 4 9).card = 1 := by decide

/-- 探针例 `(3, 5, 8)`：`W = 8`，杀手 `3, 5`，乘子 `c = 7`（和型）。 -/
theorem reg_358 : (BadF 8 3).card = 4 ∧ (BadF 8 5).card = 4 ∧
    (BadF 8 3 ∩ BadF 8 5).card = 0 ∧ eOf 8 3 = 0 ∧ eOf 8 5 = 0 ∧
    (∀ r ∈ Finset.range 16, Odd r → (badCond 16 ((r * 7) % 16) ↔ ¬ badCond 16 r)) ∧
    (BadQ 8 3 ∩ BadQ 8 5).card = 2 := by decide

/-- 探针例 `(5, 11, 16)`：`W = 16`，杀手 `5, 11`，乘子 `c = 15`（和型）。 -/
theorem reg_51116 : (BadF 16 5).card = 8 ∧ (BadF 16 11).card = 8 ∧
    (BadF 16 5 ∩ BadF 16 11).card = 0 ∧ eOf 16 5 = 0 ∧ eOf 16 11 = 0 ∧
    (∀ r ∈ Finset.range 32, Odd r → (badCond 32 ((r * 15) % 32) ↔ ¬ badCond 32 r)) ∧
    (BadQ 16 5 ∩ BadQ 16 11).card = 4 := by decide

/-- 探针例 `(7, 13, 20)`：`W = 20`，杀手 `7, 13`，乘子 `c = 19`（和型）。 -/
theorem reg_71320 : (BadF 20 7).card = 10 ∧ (BadF 20 13).card = 10 ∧
    (BadF 20 7 ∩ BadF 20 13).card = 0 ∧ eOf 20 7 = 0 ∧ eOf 20 13 = 0 ∧
    (∀ r ∈ Finset.range 40, Odd r → (badCond 40 ((r * 19) % 40) ↔ ¬ badCond 40 r)) ∧
    (BadQ 20 7 ∩ BadQ 20 13).card = 5 := by decide

/-- 探针例 `(12, 17, 19)`：`W = 12`（锚为最小速度），杀手 `17, 19`，
乘子 `c = 11`（和型）。 -/
theorem reg_121719 : (BadF 12 17).card = 6 ∧ (BadF 12 19).card = 6 ∧
    (BadF 12 17 ∩ BadF 12 19).card = 0 ∧ eOf 12 17 = 0 ∧ eOf 12 19 = 0 ∧
    (∀ r ∈ Finset.range 24, Odd r → (badCond 24 ((r * 11) % 24) ↔ ¬ badCond 24 r)) ∧
    (BadQ 12 17 ∩ BadQ 12 19).card = 3 := by decide

/-- 探针例 `(5, 12, 17)`：`W = 12`，杀手 `5, 17`，乘子 `c = 13`（差型）。 -/
theorem reg_51217 : (BadF 12 5).card = 6 ∧ (BadF 12 17).card = 6 ∧
    (BadF 12 5 ∩ BadF 12 17).card = 0 ∧ eOf 12 5 = 0 ∧ eOf 12 17 = 0 ∧
    (∀ r ∈ Finset.range 24, Odd r → (badCond 24 ((r * 13) % 24) ↔ ¬ badCond 24 r)) ∧
    (BadQ 12 5 ∩ BadQ 12 17).card = 3 := by decide

/-- 刚性全称核查（`W = 4`）：满足区域交换的奇乘子只有 `3, 5`。 -/
theorem rigidity_check_W4 : ∀ c ∈ Finset.range 8, Odd c →
    (∀ r ∈ Finset.range 8, Odd r → (badCond 8 ((r * c) % 8) ↔ ¬ badCond 8 r)) →
    c = 3 ∨ c = 5 := by decide

/-- 刚性全称核查（`W = 8`）：满足区域交换的奇乘子只有 `7, 9`。 -/
theorem rigidity_check_W8 : ∀ c ∈ Finset.range 16, Odd c →
    (∀ r ∈ Finset.range 16, Odd r → (badCond 16 ((r * c) % 16) ↔ ¬ badCond 16 r)) →
    c = 7 ∨ c = 9 := by decide

/-- 刚性全称核查（`W = 12`）：满足区域交换的奇乘子只有 `11, 13`。 -/
theorem rigidity_check_W12 : ∀ c ∈ Finset.range 24, Odd c →
    (∀ r ∈ Finset.range 24, Odd r → (badCond 24 ((r * c) % 24) ↔ ¬ badCond 24 r)) →
    c = 11 ∨ c = 13 := by decide

end LonelyRunner
