# Pendulum — Simple Pendulum period theorem, milestone 3

*English first, 中文在后。*

`Descent.lean` is a working copy of a new file written for the upstream
[Physlib](https://github.com/leanprover-community/physlib) project, where its
path is

```
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Descent.lean
```

(registered in `Physlib.lean` after `SimplePendulum/Basic`). It is **work in
progress held in this repository only — it has not been submitted upstream**.

It completes **milestone 3** of the Simple Pendulum period theorem
($T = 4\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$) as scoped by the TODO in
upstream `PeriodFormula.lean`: the quarter period as the first hitting time
of θ = 0 by the motion released from rest. Contents (604 lines, 23
declarations, all `lemma`, no `sorry`, no added axioms):

- **Descent monotonicity (L1):** for a solution released from rest at
  $\theta_0 \in (0, \pi)$, the angle decreases strictly on
  $[0, \mathrm{quarterPeriod}]$ and the angular velocity stays negative
  before the first zero (`strictAntiOn_angle_quarterPeriod`,
  `deriv_angle_neg_of_lt_quarterPeriod`, …).
- **First hitting time (L2):** the set of positive zeros of the angle is
  nonempty and its infimum is its least element
  (`isLeast_quarterPeriod`, `quarterPeriod_mem`).

Acceptance: `lake build Physlib.ClassicalMechanics.Pendulum.SimplePendulum.Descent`
succeeds against upstream master `1c3c16e` (Lean 4.36.0, 6669 jobs);
`#print axioms` for the 11 main declarations gives exactly
[propext, Classical.choice, Quot.sound]. Milestones 4–6 (the integral
formula and the elliptic-integral substitution) are **not** done; a
feasibility assessment is in `进展-02.md` (Chinese), which is the full
progress report for this line.

---

`Descent.lean` 是为上游 [Physlib](https://github.com/leanprover-community/physlib)
项目新写文件的工作副本，其在上游中的路径为
`Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Descent.lean`
（在 `Physlib.lean` 中登记于 `SimplePendulum/Basic` 之后）。**它目前只存放在
本仓库，尚未向上游提交。**

它完成了单摆周期定理（$T = 4\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$）的
**里程碑 3**（范围按上游 `PeriodFormula.lean` 的 TODO 界定）：把四分之一
周期取为自静止释放的运动首次到达 θ = 0 的时刻。内容（604 行、23 个声明、
全 `lemma`、无 `sorry`、无新增公理）：

- **下落单调性（L1）**：自 $\theta_0 \in (0, \pi)$ 静止释放的解，角度在
  $[0, \mathrm{quarterPeriod}]$ 上严格下降、到达前角速度恒负；
- **首次到达时间（L2）**：角度的正零点集非空，其下确界即其最小元。

验收：在上游 master `1c3c16e`（Lean 4.36.0）上构建通过（6669 jobs）；
11 个主要声明的 `#print axioms` 恰为标准三公理。里程碑 4–6（积分公式与
椭圆积分代换）**未做**，可达性评估与本线完整报告见 `进展-02.md`。
