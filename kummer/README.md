# Kummer's criterion — phase 1: the finite-check foundation

*English first, 中文在后。*

This directory is a standalone Lean 4 project (Mathlib v4.36.0) laying the
foundation for the formalisation of **Kummer's criterion** — the statement

```
RegularPrimes.isRegularPrime_iff_Bernoulli (p : ℕ) [Fact p.Prime] :
  IsRegularPrime p ↔ ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num
```

an open problem listed on lefttosolve.com, with the statement originating
from google-deepmind/formal-conjectures
(`FormalConjectures/Wikipedia/RegularPrimes.lean`); it is **not** in Mathlib.
This phase deliberately does **not** attack the criterion itself — it builds
the ground under the right-hand side (RHS) and maps exactly what the
criterion's proof would still need. Full report: `进展-L3.md` (Chinese).
Nothing has been submitted anywhere.

## What is proved here

**One general finite-check theorem.** For *every* natural number `p`
(no primality hypothesis),

```
theorem kummerRHS_iff_check (p : ℕ) : KummerRHS p ↔ kummerCheck p = true
```

where `KummerRHS p` is the verbatim RHS of the criterion and `kummerCheck p`
is an executable Boolean decision procedure. Any concrete prime's RHS is
henceforth this theorem plus a single kernel `decide`, replacing the
per-prime hand-written proofs of practice batch 1.

**The computation layer, and an empirical finding.** The first attempt
computed Bernoulli numbers by a rational-valued DP (Pascal-triangle
binomials + the Bernoulli recursion over ℚ); its correctness is proved
(`Kummer/BernoulliDP.lean`, `bernRat_eq : bernRat n = bernoulli' n`), but it
turned out that **the Lean kernel cannot reduce `Rat.add` / `Rat.mul` at
all** — even `(1/2 : ℚ) + (1/3 : ℚ) = 5/6` fails by `decide` — so that DP,
though proved correct, can never be evaluated by the kernel. The project
therefore rerouted to an **integer-pair DP** (`Kummer/BernoulliInt.lean`):
unnormalised pairs (n, d) with ℤ/ℕ arithmetic only (kernel-reducible),
one gcd normalisation per Bernoulli number, and the bridge
`bernoulli'_num_eq_int : (bernoulli' n).num = bernNumInt n`.
(`decide` needs `set_option maxRecDepth 100000` — an elaborator option;
it does not affect the axiom set.)

**Instances** — all obtained from the general theorem + `decide`, all
kernel-certified:

| Kind | Primes |
|---|---|
| RHS true — regression (batch-1 hand proofs) | 5, 7, 11, 13, 17, 19, 23, 29, 31 |
| RHS true — boundary (vacuous, `Icc 2 (p-3) = ∅`) | 2, 3 |
| RHS true — **new this phase** | **41, 43, 47** |
| RHS false — recovered (witness k = 32, 37 ∣ num B₃₂) | ¬RHS(37) |
| RHS false — **new this phase** (witness k = 44) | **¬RHS(59)** |

together with the single-witness refutation principle
`not_kummerRHS_of_dvd`. A statement audit (8 items, in `进展-L3.md`)
confirms the upstream statement matches the textbook criterion; two notes
are recorded: the hypothesis `Even k` is load-bearing (for odd k ≥ 3,
`bernoulli' k = 0` and `p ∣ 0` always), and transcriptions of the LHS must
keep the `[Fact p.Prime]` instance argument.

**Acceptance.** `lake build` succeeds for the whole project; the 17
headline theorems in `Kummer/Axioms.lean` all report `#print axioms` =
exactly [propext, Classical.choice, Quot.sound]. No `sorry`, no
`native_decide`, no `Lean.ofReduceBool` anywhere.

## The criterion itself: roadmap conclusion

The equivalence between the class-number side and the Bernoulli-numerator
side is **not** within near-term reach in current Mathlib. Three bridges on
every known proof route are missing: (i) the **h⁻ formula** — the relative
class number via L(1, χ) for odd Dirichlet characters, with L-values given
by generalised Bernoulli numbers B_{1,χ} (Mathlib has neither B_{k,χ} nor
the L(1,χ)-to-class-number link); (ii) the **congruence step** translating
p-divisibility of h⁻ into p-divisibility of ordinary Bernoulli numerators;
(iii) the **h⁺ side** via the cyclotomic-unit index theorem
[Mathlib has only the basic cyclotomic units, no index theorem].
Stickelberger's theorem and the Herbrand–Ribet theorem are likewise
absent. The criterion is therefore a research-grade formalisation project;
what this phase delivers is that the RHS side is now completely
parameterised — if any of the three bridges lands, the LHS can be attached
to it. Details: `进展-L3.md` §3.

## Files

- `Kummer/Pascal.lean` — Pascal-triangle binomials (`chooseFast_eq`)
- `Kummer/BernoulliDP.lean` — ℚ-valued DP (proved correct; not
  kernel-evaluable — kept as proof-side infrastructure and as the carrier
  of the empirical finding above)
- `Kummer/BernoulliInt.lean` — integer-pair DP, `bernNumInt`,
  `bernoulli'_num_eq_int`
- `Kummer/KummerRHS.lean` — `KummerRHS`, `kummerCheck`, the general
  theorem, the refutation principle, all instances
- `Kummer/Axioms.lean` — `#print axioms` audit
- `lakefile.lean`, `lake-manifest.json`, `lean-toolchain` — Mathlib
  v4.36.0 pin (same as practice batch 1)

---

# Kummer 判则 · 一期：有限检查地基

*中文版（英文在前）。*

本目录是一个独立的 Lean 4 项目（Mathlib v4.36.0），为 **Kummer 判则**
的形式化打地基。判则陈述

```
RegularPrimes.isRegularPrime_iff_Bernoulli (p : ℕ) [Fact p.Prime] :
  IsRegularPrime p ↔ ∀ k ∈ Finset.Icc 2 (p - 3), Even k → ¬ (p : ℤ) ∣ (bernoulli' k).num
```

是 lefttosolve.com 上的开放题，陈述源出 google-deepmind/formal-conjectures
（`FormalConjectures/Wikipedia/RegularPrimes.lean`），**不在 Mathlib 中**。
本期有意**不攻判则本体**——只把判则右手边（RHS）之下的地基打实，并把
判则证明还缺什么逐项摸清。完整报告见 `进展-L3.md`。未向任何站点提交。

## 本期所证

**一条通用有限检查定理。** 对**一切**自然数 p（不限素数）成立：

```
theorem kummerRHS_iff_check (p : ℕ) : KummerRHS p ↔ kummerCheck p = true
```

其中 `KummerRHS p` 是判则 RHS 的逐字转述，`kummerCheck p` 是可执行的
布尔判定程序。从此任何具体素数的 RHS 检查 = 这条定理 + 一次内核
`decide`，取代练手线第一批逐个素数手写的证明。

**计算层与一个实证发现。** 第一版方案用 ℚ 值 DP（Pascal 三角形二项式
系数 + Bernoulli 递推，全程 ℚ）计算 Bernoulli 数，其正确性已证完
（`Kummer/BernoulliDP.lean`，`bernRat_eq : bernRat n = bernoulli' n`），
但实测发现：**Lean 内核完全不能归约 `Rat.add` / `Rat.mul`**——连
`(1/2 : ℚ) + (1/3 : ℚ) = 5/6` 的 `decide` 都失败——故该 DP 证明上正确、
内核里永远算不出。项目因此改道为**整数对 DP**
（`Kummer/BernoulliInt.lean`）：未归一化整数对 (n, d)，只用 ℤ/ℕ 运算
（内核可归约），每个 Bernoulli 数算完做一次 gcd 归一化，核心桥为
`bernoulli'_num_eq_int : (bernoulli' n).num = bernNumInt n`。
（`decide` 需要 `set_option maxRecDepth 100000`，是阐述器选项，不影响
公理集。）

**实例清单**——全部由通用定理 + `decide` 得到，全部内核认证：

| 类别 | 素数 |
|---|---|
| RHS 为真——回归（第一批手写证明） | 5, 7, 11, 13, 17, 19, 23, 29, 31 |
| RHS 为真——边界（空真，`Icc 2 (p-3) = ∅`） | 2, 3 |
| RHS 为真——**本期新增** | **41, 43, 47** |
| RHS 为假——回收（见证 k = 32，37 ∣ B₃₂ 分子） | ¬RHS(37) |
| RHS 为假——**本期新增**（见证 k = 44） | **¬RHS(59)** |

另有单见证否证原理 `not_kummerRHS_of_dvd`。命题对齐审计（8 项，见
`进展-L3.md`）确认上游陈述与教科书判则逐项一致；两条记录：`Even k`
假设是承重的（奇数 k ≥ 3 时 `bernoulli' k = 0` 而 `p ∣ 0` 恒真），
转述 LHS 时须保留 `[Fact p.Prime]` 实例参数。

**验收。** 全项目 `lake build` 通过；`Kummer/Axioms.lean` 中 17 条头条
定理的 `#print axioms` 全部恰为 [propext, Classical.choice, Quot.sound]。
全程无 sorry、无 `native_decide`、无 `Lean.ofReduceBool`。

## 判则本体：路线图结论

类数侧与 Bernoulli 分子侧之间的等价，在当前 Mathlib 下**近期不可达**。
已知证明路线上的三座桥都缺：(i) **h⁻ 公式**——相对类数经奇 Dirichlet
特征的 L(1,χ) 表达、L 值经广义 Bernoulli 数 B_{1,χ} 给出（Mathlib 两端
皆无）；(ii) **同余环节**——把 h⁻ 的 p 整除性翻译成普通 Bernoulli 数
分子的 p 整除性（无）；(iii) **h⁺ 侧**——分圆单位指数定理（Mathlib 只有
基础分圆单位元，无指数定理）。Stickelberger 定理与 Herbrand–Ribet
定理同样缺失。结论：**判则本体是研究级形式化工程，不在近期可达
范围**；本期地基已把 RHS 侧完全参数化——三座桥将来有其一落地，LHS 侧
即可接上。细节见 `进展-L3.md` §3。

## 文件

- `Kummer/Pascal.lean`——Pascal 三角形二项式系数（`chooseFast_eq`）
- `Kummer/BernoulliDP.lean`——ℚ 值 DP（正确性已证；内核不可求值，
  保留为证明侧基础设施与上述实证发现的载体）
- `Kummer/BernoulliInt.lean`——整数对 DP、`bernNumInt`、
  `bernoulli'_num_eq_int`
- `Kummer/KummerRHS.lean`——`KummerRHS`、`kummerCheck`、通用定理、
  否证原理、全部实例
- `Kummer/Axioms.lean`——`#print axioms` 审计
- `lakefile.lean`、`lake-manifest.json`、`lean-toolchain`——Mathlib
  v4.36.0 锁定（与练手线第一批同版）
