# Pendulum — Simple Pendulum period theorem, milestones 3 + 4

*English first, 中文在后。*

This directory holds working copies of new files written for the upstream
[Physlib](https://github.com/leanprover-community/physlib) project, where
their paths are

```
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Descent.lean
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Quadrature.lean
```

(`Descent` registered in `Physlib.lean` after `SimplePendulum/Basic`;
`Quadrature` after `SimplePendulum/PeriodFormula`.) They are **work in
progress held in this repository only — nothing has been submitted
upstream**.

They complete **milestones 3 and 4** of the Simple Pendulum period theorem
($T = 4\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$) as scoped by the TODO in
upstream `PeriodFormula.lean`.

**Milestone 3 — `Descent.lean`** (604 lines, 23 declarations; report
`进展-02.md`): the quarter period as the first hitting time of θ = 0 by the
motion released from rest. The angle is strictly antitone on
$[0, \mathrm{quarterPeriod}]$ with negative angular velocity before arrival
(descent monotonicity), and the set of positive zeros is nonempty with its
infimum as its least element (`isLeast_quarterPeriod`). Acceptance:
`lake build …SimplePendulum.Descent` succeeds against upstream master
`1c3c16e` (Lean 4.36.0, 6669 jobs); `#print axioms` for the 11 main
declarations gives exactly [propext, Classical.choice, Quot.sound].

**Milestone 4 — `Quadrature.lean`** (580 lines, 14 lemmas; report
`进展-03.md`): the quarter period as a definite integral,

$$\mathrm{quarterPeriod}\ \theta = \sqrt{\ell/(2g)} \int_0^{\theta_0} (\cos u - \cos\theta_0)^{-1/2}\,du$$

(main result `quarterPeriod_eq_integral`, statement aligned verbatim with
the TODO skeleton). Proof shape: the pointwise energy first integral gives
the angular velocity as a negative square root along the descent
(`deriv_angle_eq_neg_rpow`); integrability of the singular integrand is
proved by the comparison estimate $\cos u - \cos\theta_0 \ge c\,(\theta_0 - u)$
with an explicit constant (`cos_sub_cos_ge_of_mem_Icc`,
`integrableOn_cos_sub_rpow`); the change of variables from time to angle is
done on a truncated descent $[\varepsilon, q]$ first — Mathlib has no
improper-integral substitution lemma for singular endpoints — and the
result follows by letting $\varepsilon \to 0^+$ through continuity of the
primitive. Acceptance: `lake build …SimplePendulum.Quadrature` succeeds
(6671 jobs in the dependency closure), the file itself with zero errors
and zero warnings; `#print axioms` for the 6 main declarations gives
exactly [propext, Classical.choice, Quot.sound]; no `sorry`, no
`native_decide`. (Verification scope, as for milestone 3: the target
module and its dependency closure; a full-repo `lake build Physlib` and
`lint_all` were not run.)

**Next: milestone 5** (elliptic substitution
$\sin(\theta/2) = \sin(\theta_0/2)\sin\varphi$, rewriting the integral as
$\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$). The updated blocker assessment is
in `进展-03.md` §4: the convergence side is largely discharged already by
milestone 4's integrability work, and the truncated-substitution framework
is reusable; the main remaining risk is Mathlib's sparse
`completeEllipticK` API (little beyond the definition), so the substituted
integral must be matched to the definition of K term by term. Milestone 6
(assembly + global existence of the motion) remains the hardest step of
the series and is independent of milestone 5.

---

`Descent.lean` 与 `Quadrature.lean` 是为上游
[Physlib](https://github.com/leanprover-community/physlib) 项目新写文件的
工作副本，其在上游中的路径为
`Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Descent.lean` 与
`Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Quadrature.lean`
（前者在 `Physlib.lean` 中登记于 `SimplePendulum/Basic` 之后，后者登记于
`SimplePendulum/PeriodFormula` 之后）。**它们目前只存放在本仓库，尚未
向上游提交。**

两者完成了单摆周期定理（$T = 4\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$）的
**里程碑 3 与里程碑 4**（范围按上游 `PeriodFormula.lean` 的 TODO 界定）。

**里程碑 3——`Descent.lean`**（604 行、23 个声明；报告 `进展-02.md`）：
把四分之一周期取为自静止释放的运动首次到达 θ = 0 的时刻。角度在
$[0, \mathrm{quarterPeriod}]$ 上严格反单调、到达前角速度恒负（下落
单调性），角度的正零点集非空、其下确界即其最小元
（`isLeast_quarterPeriod`）。验收：在上游 master `1c3c16e`（Lean
4.36.0）上构建通过（6669 jobs）；11 个主要声明的 `#print axioms` 恰为
标准三公理。

**里程碑 4——`Quadrature.lean`**（580 行、14 个引理；报告 `进展-03.md`）：
四分之一周期等于定积分

$$\mathrm{quarterPeriod}\ \theta = \sqrt{\ell/(2g)} \int_0^{\theta_0} (\cos u - \cos\theta_0)^{-1/2}\,du$$

（主结果 `quarterPeriod_eq_integral`，陈述与 TODO 骨架逐字对齐）。证明
结构：能量第一积分给出下落途中角速度的负平方根公式
（`deriv_angle_eq_neg_rpow`）；奇异被积函数的可积性由比较估计
$\cos u - \cos\theta_0 \ge c\,(\theta_0 - u)$（显式常数）证得
（`cos_sub_cos_ge_of_mem_Icc`、`integrableOn_cos_sub_rpow`）；时间到
角度的换元先在截断下降段 $[\varepsilon, q]$ 上做——Mathlib 没有奇异
端点的反常积分换元引理——再令 $\varepsilon \to 0^+$、由原函数连续性
取极限。验收：`lake build …SimplePendulum.Quadrature` 通过（依赖闭包
6671 jobs），文件本身零 error、零 warning；6 个主要声明的
`#print axioms` 恰为标准三公理；无 sorry、无 `native_decide`。（验收
范围与里程碑 3 先例一致：目标模块及其依赖闭包；全量 `lake build
Physlib` 与 `lint_all` 未跑。）

**下一步：里程碑 5**（椭圆代换
$\sin(\theta/2) = \sin(\theta_0/2)\sin\varphi$，把积分化为
$\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$）。更新后的卡点评估见
`进展-03.md` §4：收敛性一侧已基本由里程碑 4 的可积性工作卸下，
截断换元框架可整体复用；主要剩余风险在 Mathlib 的 `completeEllipticK`
API 稀疏（基本只有定义），代换后的积分须逐项对到 K 的定义积分上。
里程碑 6（组装 + 运动的全局存在性）仍是全系列最硬的一环，与里程碑 5
相互独立。
