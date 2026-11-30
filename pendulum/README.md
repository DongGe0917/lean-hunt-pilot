# Pendulum — Simple Pendulum period theorem, milestones 3 + 4 + 5 + 6a

*English first, 中文在后。*

This directory holds working copies of new files written for the upstream
[Physlib](https://github.com/leanprover-community/physlib) project, where
their paths are

```
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Descent.lean
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Quadrature.lean
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/EllipticSubstitution.lean
Physlib/ClassicalMechanics/Pendulum/SimplePendulum/Periodicity.lean
```

(`Descent` registered in `Physlib.lean` after `SimplePendulum/Basic`;
`Quadrature` after `SimplePendulum/PeriodFormula`;
`EllipticSubstitution` after `Descent`, alphabetical; `Periodicity`
after `SimplePendulum/PeriodFormula`, before `Quadrature`.) They are
**work in progress held in this repository only — nothing has been
submitted upstream**.

They complete **milestones 3, 4, 5 and 6a** of the Simple Pendulum period theorem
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

**Milestone 6a — `Periodicity.lean`** (355 lines, 10 lemmas; report
`进展-05.md`): the periodicity assembly. Given a global solution $\theta$
released from rest at $\theta_0$ (the standard hypothesis set of
milestones 3–5; global existence itself is milestone 6b — 6a depends
only on its statement, not on its proof), the motion is periodic with
period `periodFormula θ₀`:

$$\texttt{Function.Periodic}\ \theta\ (\texttt{S.periodFormula}\ \theta_0 : \texttt{Time})$$

(main result `periodic_periodFormula`). The assembly: the algebraic
corollary `periodFormula_eq_four_mul_quarterPeriod`
($\mathrm{periodFormula}\ \theta_0 = 4 \cdot \mathrm{quarterPeriod}\
\theta$, from milestone 5 by `ring`); two solution-symmetry lemmas new
in this file — time translation (`isSolution_comp_add_const`) and
negation (`isSolution_neg`) of a solution are again solutions; and the
uniqueness theorem, applied at the bottom crossing and at the half
period, giving half-period antisymmetry
$\theta\,(t + (\uparrow q + \uparrow q)) = -\theta\, t$, applied twice
to close the full period. Acceptance: `lake build
…SimplePendulum.Periodicity` succeeds (6683 jobs in the dependency
closure), the file itself with zero errors and zero warnings;
`#print axioms` for all 10 declarations gives exactly [propext,
Classical.choice, Quot.sound]; no `sorry`, no `native_decide`.
(Verification scope as before: target module + dependency closure.)

**Next: milestone 6b only.** What remains of TODO (6) is global
existence: assembling "globally Lipschitz field ⇒ integral curve for
all time" (Mathlib formalises only local existence,
`exists_local_solution`) plus the smoothness bootstrap from an integral
curve to `ContDiff ∞`. Still the hardest step of the series (estimated
at least milestones 4 + 5 combined); once done, 6a composes with it
unchanged.

---

`Descent.lean`、`Quadrature.lean`、`EllipticSubstitution.lean` 与
`Periodicity.lean` 是为
上游 [Physlib](https://github.com/leanprover-community/physlib) 项目新写
文件的工作副本，其在上游中的路径为
`Physlib/ClassicalMechanics/Pendulum/SimplePendulum/` 下的同名文件
（`Descent` 登记于 `SimplePendulum/Basic` 之后、`Quadrature` 登记于
`SimplePendulum/PeriodFormula` 之后、`EllipticSubstitution` 按字母序
登记于 `Descent` 之后、`Periodicity` 登记于
`SimplePendulum/PeriodFormula` 之后、`Quadrature` 之前）。
**它们目前只存放在本仓库，尚未向上游提交。**

四者完成了单摆周期定理（$T = 4\sqrt{\ell/g}\,K(\sin^2(\theta_0/2))$）的
**里程碑 3、4、5 与 6a**（范围按上游 `PeriodFormula.lean` 的 TODO 界定）。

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

**里程碑 6a——`Periodicity.lean`**（355 行、10 个引理；报告
`进展-05.md`）：周期性总装。给定自 $\theta_0$ 静止释放的全局解
$\theta$（沿用里程碑 3–5 的标准假设组；全局存在性本身是里程碑
6b——6a 只依赖其陈述、不依赖其证明），运动以 `periodFormula θ₀`
为周期：`Function.Periodic θ (S.periodFormula θ₀ : Time)`（主结果
`periodic_periodFormula`）。组装结构：代数推论
`periodFormula_eq_four_mul_quarterPeriod`（$\mathrm{periodFormula}\
\theta_0 = 4 \cdot \mathrm{quarterPeriod}\ \theta$，由里程碑 5 经
`ring` 收官）；本文件新补的两个解对称引理——解的时间平移
（`isSolution_comp_add_const`）与取负（`isSolution_neg`）仍是解；
唯一性定理在底部穿越与半周期处使用，给出半周期反对称性
$\theta\,(t + (\uparrow q + \uparrow q)) = -\theta\, t$，用两次闭合
整周期。验收：`lake build …SimplePendulum.Periodicity` 通过（依赖
闭包 6683 jobs），文件本身零 error、零 warning；全部 10 个声明的
`#print axioms` 恰为标准三公理；无 sorry、无 `native_decide`。
（验收范围同前：目标模块 + 依赖闭包。）

**下一步：只剩里程碑 6b。** TODO (6) 剩余的是全局存在性：组装
「全局 Lipschitz 场 ⇒ 全时间轴积分曲线」（Mathlib 只形式化了局部
存在性 `exists_local_solution`）与从积分曲线到 `ContDiff ∞` 的
光滑性自举。仍是全系列最硬一环（量级评估 ≥ 里程碑 4+5 之和）；6b
完成后与 6a 无需改动即可复合。
