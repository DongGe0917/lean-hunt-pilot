# Pendulum — Simple Pendulum period theorem, milestones 3 + 4 + 5

*English first, 中文在后。*

This directory holds working copies of new files written for the upstream
[Physlib](https://github.com/leanprover-community/physlib) project, where
their paths are

```
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Descent.lean
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Quadrature.lean
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/EllipticSubstitution.lean
```

(`Descent` registered in `Physlib.lean` after `SimplePendulum/Basic`;
`Quadrature` after `SimplePendulum/PeriodFormula`;
`EllipticSubstitution` after `Descent`, alphabetical.) They are **work in
progress held in this repository only — nothing has been submitted
upstream**.

They complete **milestones 3, 4 and 5** of the Simple Pendulum period theorem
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

**Milestone 5 — `EllipticSubstitution.lean`** (566 lines, 1 definition +
15 lemmas; report `进展-04.md`): the elliptic substitution
$\sin(\theta/2) = \sin(\theta_0/2)\sin\varphi$ rewrites the integral as

$$\mathrm{quarterPeriod}\ \theta = \sqrt{\ell/g}\; K(\sin^2(\theta_0/2)),$$

with $K$ = `Real.completeEllipticK` and the parameter convention
$m = \sin^2(\theta_0/2)$ matched verbatim against its definition. Constant
chain audited on paper before proving: $\cos u - \cos\theta_0 =
2k^2\cos^2\varphi$ and the Jacobian give $I = \sqrt 2\,K(k^2)$, and
$\sqrt{\ell/(2g)}\cdot\sqrt 2 = \sqrt{\ell/g}$. The substituted angle is
smooth on the whole $\varphi$ side; the substitution is performed on
truncated intervals $[0, b]$, $b < \pi/2$, and closed by $b \to (\pi/2)^-$,
with the convergence side carried by milestone 4's integrability result.
Acceptance: `lake build …SimplePendulum.EllipticSubstitution` succeeds
(6677 jobs in the dependency closure), zero errors and zero warnings;
`#print axioms` for the 8 main declarations gives exactly [propext,
Classical.choice, Quot.sound]; no `sorry`, no `native_decide`.
(Verification scope as before: target module + dependency closure.)

**Next: milestone 6.** The formula side is now closed:
$\mathrm{periodFormula}\ \theta_0 = 4 \cdot \mathrm{quarterPeriod}\ \theta$
is a pure algebraic corollary. What remains is on the ODE side: (6a)
periodicity assembly for a given global solution (reachable; inputs —
uniqueness, evenness, first hitting time — are all in place) and (6b)
global existence, still the hardest step of the series (Mathlib has only
local existence; no ready "a priori bound ⇒ global existence" lemma).

---

`Descent.lean`、`Quadrature.lean` 与 `EllipticSubstitution.lean` 是为
上游 [Physlib](https://github.com/leanprover-community/physlib) 项目新写
文件的工作副本，其在上游中的路径为
`Physlib/ClassicalMechanics/Pendulum/SimplePendulum/` 下的同名文件
（`Descent` 登记于 `SimplePendulum/Basic` 之后、`Quadrature` 登记于
`SimplePendulum/PeriodFormula` 之后、`EllipticSubstitution` 按字母序
登记于 `Descent` 之后）。**它们目前只存放在本仓库，尚未向上游提交。**

三者完成了单摆周期定理（$T = 4\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$）的
**里程碑 3、4 与 5**（范围按上游 `PeriodFormula.lean` 的 TODO 界定）。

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

**里程碑 5——`EllipticSubstitution.lean`**（566 行、1 个定义 + 15 个
引理；报告 `进展-04.md`）：椭圆代换
$\sin(\theta/2) = \sin(\theta_0/2)\sin\varphi$ 把积分化为

$$\mathrm{quarterPeriod}\ \theta = \sqrt{\ell/g}\; K(\sin^2(\theta_0/2)),$$

其中 $K$ 为 `Real.completeEllipticK`，参数约定 $m = \sin^2(\theta_0/2)$
已逐字对到其定义积分。常数链动手前先纸面对账：$\cos u - \cos\theta_0
= 2k^2\cos^2\varphi$ 与雅可比相乘得 $I = \sqrt 2\,K(k^2)$，再
$\sqrt{\ell/(2g)}\cdot\sqrt 2 = \sqrt{\ell/g}$。代换角在 $\varphi$ 一侧
处处光滑；代换在截断区间 $[0, b]$（$b < \pi/2$）上做、$b \to (\pi/2)^-$
取极限收官，收敛性由里程碑 4 的可积性承载。验收：`lake build
…SimplePendulum.EllipticSubstitution` 通过（依赖闭包 6677 jobs），零
error、零 warning；8 个主要声明的 `#print axioms` 恰为标准三公理；无
sorry、无 `native_decide`。（验收范围同前：目标模块 + 依赖闭包。）

**下一步：里程碑 6。** 公式一侧已彻底关闭：
$\mathrm{periodFormula}\ \theta_0 = 4 \cdot \mathrm{quarterPeriod}\
\theta$ 是纯代数推论。剩余卡点全在 ODE 一侧：(6a) 给定全局解的周期性
总装（输入已齐：唯一性、偶性、首次到达时间）可达；(6b) 全局存在性仍
是最硬一环（Mathlib 只有局部存在性，无现成「先验界 ⇒ 全局存在」
引理）。
