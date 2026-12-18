module

public import CaccettaHaggkvist.Basic

/-!
# Caccetta–Häggkvist 猜想：目标陈述

Hoàng–Reed 1987《A note on short cycles in digraphs》（Discrete Math. 66, 103–107）
Theorem 2：C–H 猜想对 `k ≤ 5` 成立。本线形式化其中 `k = 4` 与 `k = 5` 两情形。

骨架阶段两定理以 `sorry` 占位（随填随清，交付态零 sorry）。
-/

/-- Hoàng–Reed 1987, Theorem 2, case k = 4. -/
public theorem caccetta_haggkvist_four : CaccettaHaggkvistFor 4 := by
  sorry

/-- Hoàng–Reed 1987, Theorem 2, case k = 5. -/
public theorem caccetta_haggkvist_five : CaccettaHaggkvistFor 5 := by
  sorry
