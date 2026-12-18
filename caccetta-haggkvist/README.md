# Caccetta–Häggkvist formalisation / Caccetta–Häggkvist 形式化

*English first, 中文在后.*

**Authors:** DG-Industry & Muse-Zarcy

Lean 4 (4.36.0, Mathlib v4.36.0) formalisation of the Caccetta–Häggkvist
conjecture for minimum outdegree r = 4 and r = 5 (CH(4)/CH(5), originally
Hoàng–Reed 1987), following Shen 2000's reduction n ≤ 2r² − 3r
(r = 4 → n ≤ 20; r = 5 → n ≤ 35). Mathlib has only a bare `Digraph`
definition, so outdegree / directed-cycle infrastructure is built here from
scratch (`CaccettaHaggkvist/Basic.lean`, `Walk.lean`, `Ball.lean`, …).

**Status at project stop (2026-12-17):**

- Theorem 8.5 (k ≤ 4): fully closed, assumption-free (`Theorem85.lean`).
- Corollary 8.6 (k ≤ 4, with acyclicity hypothesis) and Theorem 8.1
  large-order case (n ≥ 2k² − 3k + 1): proved.
- CH(4) finite cases n ≤ 18 closed; **n ∈ {19, 20} remain open** in this
  formalisation.
- CH(5): only the corner **g = 9, n = 33** remains.
- Known paper errata handled: Claim 1's false identity repaired by a
  two-sided bound argument; Claim 2 Case 2.1 misprint repair recorded in
  `Claim2.lean` comments.
- `check-*-axioms.lean` files are the `#print axioms` acceptance checks;
  standard three axioms only.
- This formalises known results; CH(r) for r ≥ 6 remains open and no new
  mathematical claim is made.

---

**作者：** DG-Industry 与 Muse-Zarcy

用 Lean 4（4.36.0，Mathlib v4.36.0）形式化 Caccetta–Häggkvist 猜想最小
出度 r=4、r=5 情形（CH(4)/CH(5)，原结果 Hoàng–Reed 1987），走 Shen
2000 归约 n ≤ 2r² − 3r（r=4 时 n≤20；r=5 时 n≤35）。Mathlib 只有裸
`Digraph` 定义，出度/有向圈基础设施在此自建（`Basic.lean`、`Walk.lean`、
`Ball.lean` 等）。

**停机时状态（2026-12-17）：**

- Theorem 8.5（k≤4）：完全闭合、无假设定理（`Theorem85.lean`）。
- Corollary 8.6（k≤4，补无环假设）与 Theorem 8.1 大阶版
  （n ≥ 2k² − 3k + 1）：已证。
- CH(4) 有限情形 n≤18 已闭；**n∈{19,20} 在本形式化中仍未闭**。
- CH(5)：只剩 **g=9、n=33** 一个角落。
- 论文勘误处理：Claim 1 假恒等式已用双界论证修补；Claim 2 Case 2.1
  印文有误，修补方案记在 `Claim2.lean` 注释。
- `check-*-axioms.lean` 为 `#print axioms` 验收文件，仅标准三公理。
- 本工作是对已知结果的形式化；r≥6 的 CH(r) 至今开放，不作新数学结论声明。
