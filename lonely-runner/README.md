# Lonely Runner — step R1.H2 formalisation campaign (k = 3 closed; k = 4, k = 5)

*English first, 中文在后 (Chinese version below).*

**Authors:** DG-Industry & Muse-Zarcy

This directory is a standalone Lean 4 project (Lean 4.36.0, Mathlib v4.36.0) formalising cases of step **H2** of the Lonely Runner problem, in the form listed on lefttosolve.com: for integer speeds with overall gcd 1, $3 \le k \le 7$ moving runners and one stationary runner, some time $t$ puts every runner at distance $\ge 1/(k+1)$ from the stationary one. H2 is the sub-case of the integer-slice theorem carrying two extra hypotheses — (i) some speed is divisible by $k+1$, and (ii) adjacent speeds have ratio $< 2k/(k-1)$. The mother reduction R1 was accepted on-platform in 2026-11 by others (PR #4166). **Nothing in this project has been submitted anywhere.** Statements were audited verbatim against the site and against `formal-conjectures` (milestone 1, `reports/进展-01.md`).

**The statement layer (`LonelyRunner/Statement.lean`) is included verbatim, including its exactly two `sorry` placeholders (lines 31 and 72).** These are the site's own reduction-step placeholders — the mother conjecture anchor (`lonely_runner_conjecture`) and the H2 statement itself (`h2_placeholder`) — *not* gaps in this project's proofs: every theorem of this project is proved from the explicitly stated combinatorial hypotheses, and the proved implication `integerCase_implies_h2` / `integerCase_implies_h2k` (in `Statement.lean` / `Split.lean`, themselves sorry-free) records exactly how H2 sits inside the integer-slice theorem. Accordingly, in the axiom audit exactly two names — `h2_placeholder` and `lonely_runner_conjecture` — report `sorryAx`; **every other one of the 934 audited declarations depends on exactly the standard three axioms [propext, Classical.choice, Quot.sound]**. No `native_decide` and no `ofReduceBool` is used anywhere in the project; all finite checks are kernel `decide` on explicit finite propositions.

**Hypothesis (ii) has never been used.** From milestone 1 through milestone 53, no proof in this project uses the adjacent-ratio hypothesis (ii). It is carried in the statements for fidelity and recorded as unused in every milestone report.

## Results, graded exactly

### k = 3 — closed unconditionally

`H2_3` is proved with no residual hypothesis (milestone 6, `LonelyRunner/F17.lean`, assembled over the counting/fibre development in `Counting.lean`, `Quarter.lean`, `H23.lean`, `Tight.lean`, `Upgrade.lean`). Literature context: k ≤ 6 was already proved by Barajas–Serra (2008, peer-reviewed); this is an independent Lean kernel certification of the H2 sub-case at k = 3, not a first proof of the k = 3 Lonely Runner case.

### k = 4 — conditional main theorem v14; branches (ii), (iii), (iv) closed; precise residuals

The current main theorem is **v14** (`LonelyRunner/K4V14.lean`: `core_lonely5_v14`, `h2_4_v14`, with residual `residual_v14_of_residual_v13`). Inside it:

- **Branch (iv)** is fully closed (milestones 15–17).
- **Branch (ii)** is fully closed (milestone 29: theorem T′ in `K4Classif.lean` plus the even-W closure of K4-1d-B in `K4Bad2.lean`, after a verification-seat catch and repair; the FC0 layer was closed in milestone 26 by the 20-shadow argument, `K4FC0Close.lean`, and the 1-FC layer in milestone 27).
- **Branch (iii)** is fully closed inside the main theorem (milestone 33: assembly `pc_assembled` in `K4PC.lean` over the section-descent machine `K4Descent.lean`, the single-section type machine `K4TypesQ.lean`, and the 2-adic valuation sieve `K4Pow2.lean`).
- Unconditional machinery includes: the general closed form for the G5 bad-set cardinality (`badG5_card_general`, `K4G5Gen.lean` — milestone 36, "K4-2a closed"), the G5 fibre machine (`K4G5Fib.lean`, union bound $|\cup\mathrm{badG5}| \le 4W$), the A-class counting closure (`K4ClassCnt.lean`), and the section identity machine (`K4Sect.lean`).

**What remains open at k = 4 — stated verbatim, because it changed shape in milestone 34.** The v14 residual hypothesis is *not* dischargeable by classification alone: milestone 34 verified (by explicit probe-checked configurations, odd $w=(1,7,8,15)$ and even $w=(1,10,20,30)$, $(1,14,19,20)$, $(1,14,20,21)$) that for gap-compatible overlapping failure configurations all eight v14 residual disjuncts are false. In other words, branches (ii) and (iii) above are closures of the $20 \nmid W$ subclasses — real, but narrower than the pre-milestone-34 framing. An unconditional H2_4 additionally needs:

- a genuine endgame disjunct **D9** covering the gap-compatible overlapping population (census-exact: 2,479 configurations at $w_3 \le 75$, milestone 35), discharged via the G5 rescue machinery — whose remaining content is the union bound, isolated as the verbatim residual **`K4_2b_R2`** (`K4G5Diag.lean`; the counting bound is exactly 1 short, and the remaining cases are equivalent to a restatement of the original problem on that population, milestone 38);
- the branch-(i) family **K4-1g**, specifically the pattern-rigidity residuals **K4-1g-A-R** and **K4-1g-BC** (the counting-forced half of A is closed in `K4ClassCnt.lean`; the trichotomy K4-1g-0 is *not* an arithmetic theorem — only its all-even exclusion is proved);
- **K4-1c**, the point-level tiling step of the same pattern-layer root.

These three are one root — pattern-level (as opposed to counting-level) control of the bad-set patterns — and are the reason the k = 4 line is parked at v14 rather than ground further.

### k = 5 — disjoint layer mostly closed; overlap layer mapped, finite layers closed

The skeleton (`K5.lean`: `K5FailEq`, `core_lonely6`, conditional assembly `h2_5_of_gapfree`) is at the same standard as the k = 4 skeleton. Census (probe-grade, dual-run identical): at $w_4 \le 42$, 26,537 failures, of which 79.5% are *overlapping* — the reverse of k = 4.

**Disjoint layer** (classified into five families S/D/T/M/N by `disjoint_fail_product_cases`, `K5Disj.lean`, milestone 43):

- **W = 6 modal class** — 88.1% of disjoint failures — is **discharged**: its shape is rigid (`w6_modal_rigid`, `K5W6.lean`) and a lonely point outside the antipodal family is constructed (`w6_modal_lonely`, `K5G6.lean`, milestone 42, via the G6 rescue bridge and a mod-36 finite check).
- **Family T′ is proved outright** (empty under anchor maximality, milestone 45) and **family D′ is closed unconditionally** (W is pinned to $12k$ with $k$ dividing all speeds, a finite check at W = 12, and a scaling assembly — `K5RescueD'_holds`, `K5PinD.lean`, milestone 47).
- **Family N′ is vacuous in the assembly calibre** (primitivity exclusion, `K5PrimN.lean`, milestone 47). Verbatim caveat: the originally registered statement `K5RescueN'` itself — whose face carries no gcd hypothesis and is nonempty — remains open; what is closed is its assembly-calibre content.
- **Family S′** is reduced to exactly one remaining link, the verbatim residual **`K5FiberOverlapS`** (milestone 46): the affine counting lemma `K5AffineCount6` is proved unconditionally, the fibre machine and the margin–overlap identity are formalised, and the last link is the joint distribution of within-fibre overlaps — the same wall family as k = 4's `K4_2b_R2`. (Milestone 44 note: the *originally* registered `K5RescueS` was literally false — it omitted anchor maximality — and is formally disproved in `K5Rescue.lean`; S′ is the corrected statement. The same audit falsified and corrected the original T/D/M residuals, milestone 45.)
- **Family M′** (`K5RescueM'`) remains open: its W-admissible set is arithmetically infinite (milestone 47), so it needs the geometry layer.

**Overlap layer** (five branches B1–B5 by `fail_cases_v1`, `K5Ov.lean`, milestone 48):

- **B1 (small W) is closed**: W = 6 failure configurations discharge under positivity + anchor maximality (`w6_lonely_of_fail6`, `K5B1.lean`, milestone 49).
- **B2, B3, B4: the W = 12 sublayers are closed** by type-level kernel checks (B3: 923,521 type quadruples, `K5Tri12.lean`, milestone 50; B2+B4: 1,847,042, `K5Ov12.lean`, milestone 51), and the W = 6 sublayers are wired to the B1 machine. The **W ≥ 18 residuals** (`K5OvTriResid`, `K5OvQuadResid`, `K5OvPairCarrResid`) were each reduced by the scaling machine to a primitive part ∧ a core part (milestone 52, `K5Scale.lean`, 26 theorems: pointwise pattern periodicity, all cardinality scaling laws); the core cells at W′ = 6 and W′ = 12 are discharged, the general core remains open — higher layers consist mostly of *new, non-lifted* types, so scaling alone provably does not close them.
- **B5 (pure pairwise, 45.5% of overlap failures) is the K5-1 wall body** — the Θ(W) overlap lower bound, same root as K4-1 — and is not ground against. Its balanced subfamily (40.7% of overlap failures) has a complete descent machine (`K5Balanced.lean`, milestone 53: general descent lemma, section bookkeeping identity `ovX6_eq_secOv3_add`, terminal-layer characterisation; balancedness itself is *not* preserved under descent — only 10.1% stay balanced, recorded honestly), with the verbatim residual **`K5OvBalancedDescent`** still open: its margin also lives entirely in the overlap joint distribution.

**Section-3 machine** (`K5Sect.lean`, milestone 49): the section identity $|\mathrm{BadF6}\,W\,v \cap \mathrm{classP}\,3| = |\mathrm{BadF6}\,(W/3)\,v|$ and its pairwise/union/overlap descent corollaries are formalised — the k = 5 analogue of k = 4's most effective machine. (There is no p = 2 section at k = 5; the 2-adic side goes through valuation sieves, as at k = 4.)

## How to reproduce

Requirements: Lean 4.36.0 (the `lean-toolchain` file pins it; elan will select it inside this directory) and Mathlib v4.36.0 (pinned in `lake-manifest.json`).

```bash
cd lonely-runner
lake exe cache get # fetch the Mathlib build cache
lake build # full build: 4106 jobs at milestone 53
```

Build notes: a full build wants ≳ 8 GiB of RAM (the project's own acceptance builds run on an 8 GiB machine). The kernel-`decide` check blocks (marked 【核查块】 in `../MANIFEST.md`) are split into one-representative-per-theorem files precisely so that builds can proceed module by module; on memory-constrained machines, Lake's default concurrent module builds exhaust memory (processes killed, exit 137), and the heaviest single modules (`K4Prim`, `K4Sect`) can exceed a ~6 GiB single-process cap on their own. This Lake version exposes no `--jobs` flag, so on a small machine build the modules one target at a time in dependency order (`lake build +LonelyRunner.<Module>`), finishing with a plain `lake build`. The packaging-time verification record for this snapshot — including an OOM failure of exactly this kind on a 6 GiB-capped VM — is in `BUILD-CHECK.md`.

Axiom audit:

```bash
lake env lean AxiomsCheck.lean # 934 #print axioms entries (milestone-53 state)
```

Reading the output: every declaration must report exactly `[propext, Classical.choice, Quot.sound]`, **except** `LonelyRunner.h2_placeholder` and `LonelyRunner.lonely_runner_conjecture`, which report `sorryAx` — these are the two baseline statement placeholders in `Statement.lean` (see above), present since milestone 1 and never used as hypotheses by any project theorem. Any further `sorryAx`, or any appearance of `Lean.ofReduceBool`, is a regression.

Statement integrity check:

```bash
md5sum LonelyRunner/Statement.lean
# expected: 0a3628044ed4ce499868f5e6a78fefed
grep -n sorry LonelyRunner/Statement.lean
# expected: exactly lines 31 and 72 (plus the word in comments)
```

The 53 milestone reports in `reports/` (Chinese) are the full audit trail: every milestone states its census/probe counts with dual-run md5s, its acceptance checks, and — in every single one — the standing record that hypothesis (ii) was not used. Probe scripts themselves (`notes/` in the working tree) are *not* included in this package; probe numbers are evidence-grade only and no theorem in this package depends on them.

## Layout

| Path | Contents |
|---|---|
| `LonelyRunner/Statement.lean`, `Split.lean`, `Infra.lean` | statement layer (verbatim, 2 baseline `sorry` placeholders) and infrastructure |
| `LonelyRunner/Counting.lean`, `Quarter.lean`, `H23.lean`, `Tight.lean`, `Regression.lean`, `Upgrade.lean`, `F17.lean` | k = 3 line; `F17.lean` is the unconditional closure of H2_3 |
| `LonelyRunner/K4*.lean` | k = 4 line: skeleton, class/fibre/section machines, G5 rescue layer, main-theorem chain v2–v14 (`K4V14.lean` is current) |
| `LonelyRunner/K5*.lean` | k = 5 line: skeleton, class tables, disjoint-layer families, G6 rescue layer, overlap branches, section-3 and scaling machines |
| `AxiomsCheck.lean`, `SpotCheck.lean`, `axioms.txt` | axiom acceptance (934 entries), spot checks, archived axiom output (earlier snapshot; re-run `AxiomsCheck.lean` for the current state) |
| `reports/进展-01.md` … `进展-53.md` | milestone reports M1–M53 (Chinese) |
| `BUILD-CHECK.md` | packaging-time verification record for this snapshot |
| `../MANIFEST.md` | per-file inventory (check blocks marked) |

---

# 孤独跑者 — 约化步 R1.H2 形式化战役（k=3 关闭；k=4、k=5）

**作者：** DG-Industry 与 Muse-Zarcy

本目录是一个独立的 Lean 4 工程（Lean 4.36.0、Mathlib v4.36.0），形式化 lefttosolve.com 所列孤独跑者问题约化步 **H2** 的各 k 情形：整数速度、整体 gcd 为 1、$3 \le k \le 7$ 名运动跑者加一名静止跑者，存在时刻 t 使每名跑者与静止者的距离 $\ge 1/(k+1)$。H2 是整数切片定理的子情形，带两条额外假设——(i) 某速度被 $k+1$ 整除，(ii) 相邻速度之比 $< 2k/(k-1)$。母约化 R1 已于 2026-11 由他人在平台接受（PR #4166）。**本项目未向任何地方提交过任何东西。** 题面已与站内原文及 `formal-conjectures` 逐字审计（里程碑 1，`reports/进展-01.md`）。

**陈述层（`LonelyRunner/Statement.lean`）原样收录，包括其恰好两处 `sorry` 占位（行 31、72）。** 这两处是站点约化步自身的占位——母猜想锚点（`lonely_runner_conjecture`）与 H2 本体（`h2_placeholder`）——*不是*本项目证明的缺口：本项目每条定理都从显式陈述的组合假设出发证明，已证蕴含 `integerCase_implies_h2` / `integerCase_implies_h2k`（在 `Statement.lean` / `Split.lean` 中，自身无 sorry）精确记录了 H2 在整数切片定理中的位置。因此公理审计中恰有两个名字——`h2_placeholder` 与 `lonely_runner_conjecture`——报告 `sorryAx`；**其余 934 条受审声明全部恰依赖标准三公理 [propext, Classical.choice, Quot.sound]**。全工程不使用 `native_decide` 与 `ofReduceBool`；一切有限核查都是显式有限命题上的内核 `decide`。

**假设 (ii) 从未被使用。** 自里程碑 1 至 53，本项目没有任何证明用到相邻速度比假设 (ii)；它只为陈述保真而保留，每期报告均如实记录未用。

## 成果（按精确等级）

### k = 3 —— 无条件关闭

`H2_3` 已无残差假设证明（里程碑 6，`LonelyRunner/F17.lean`，组装自 `Counting.lean`、`Quarter.lean`、`H23.lean`、`Tight.lean`、`Upgrade.lean` 的计数/纤维发展）。文献背景：k ≤ 6 已由 Barajas–Serra（2008，同行评审）证明；此处是 H2 子情形在 k=3 的独立 Lean 内核认证，不是 k=3 孤独跑者情形的首证。

### k = 4 —— 条件主定理 v14；分支 (ii)、(iii)、(iv) 关闭；残差逐字

当前主定理为 **v14**（`LonelyRunner/K4V14.lean`：`core_lonely5_v14`、`h2_4_v14`，残差 `residual_v14_of_residual_v13`）。其内：

- **分支 (iv)** 整体关闭（里程碑 15–17）。
- **分支 (ii)** 整体关闭（里程碑 29：`K4Classif.lean` 的定理 T′ 加 `K4Bad2.lean` 中 K4-1d-B 的偶 W 关闭——经验证席抓错并修复；FC0 层于里程碑 26 由 20-影子论证关闭（`K4FC0Close.lean`），1-FC 层于里程碑 27 关闭）。
- **分支 (iii)** 在主定理内整体关闭（里程碑 33：`K4PC.lean` 的组装 `pc_assembled`，架在截面下降机 `K4Descent.lean`、单截面型机 `K4TypesQ.lean` 与 2-进估值筛 `K4Pow2.lean` 之上）。
- 无条件机器包括：G5 坏集基数一般闭式（`badG5_card_general`，`K4G5Gen.lean`——里程碑 36，「K4-2a 关闭」）、G5 纤维机器（`K4G5Fib.lean`，并集界 $|\cup\mathrm{badG5}| \le 4W$）、A 类计数关闭（`K4ClassCnt.lean`）、截面恒等式机器（`K4Sect.lean`）。

**k=4 还剩什么——逐字写明，因为它在里程碑 34 变了形状。** v14 的残差假设*不能*仅靠分类卸除：里程碑 34 以显式探针核验构型（奇 $w=(1,7,8,15)$；偶 $w=(1,10,20,30)$、$(1,14,19,20)$、$(1,14,20,21)$）验证，对间隙相容的交叠失败构型，v14 的八个残差析取支全部为假。换言之，上述分支 (ii)、(iii) 的关闭是 $20 \nmid W$ 子类上的关闭——真实，但比里程碑 34 之前的表述窄。无条件 H2_4 还需要：

- 一条真正的终局析取支 **D9**，覆盖间隙相容交叠人群（普查精确：$w_3 \le 75$ 共 2,479 例，里程碑 35），经 G5 救援机器卸除——其剩余内容是并集界，分离为逐字残差 **`K4_2b_R2`**（`K4G5Diag.lean`；计数界恰差 1，剩余情形等价于原问题在该人群上的重述，里程碑 38）；
- 分支 (i) 家族 **K4-1g**，具体为图样刚性残差 **K4-1g-A-R** 与 **K4-1g-BC**（A 的计数强制半已在 `K4ClassCnt.lean` 关闭；三分 K4-1g-0 *不是*算术定理——只有其全偶排除被证明）；
- **K4-1c**，同一图样层根源的点级铺砌步。

三者同根——坏集图样的图样级（而非计数级）控制——这也是 k=4 线停在 v14 而非硬磨的原因。

### k = 5 —— 不交层大半关闭；交叠层已测绘、有限层关闭

骨架（`K5.lean`：`K5FailEq`、`core_lonely6`、条件组装 `h2_5_of_gapfree`）与 k=4 骨架同标准。普查（探针级、双跑一致）：$w_4 \le 42$ 共 26,537 个失败，其中 79.5% 为*交叠*——与 k=4 相反。

**不交层**（由 `K5Disj.lean` 的 `disjoint_fail_product_cases` 分为 S/D/T/M/N 五族，里程碑 43）：

- **W=6 模态类**——占不交失败 88.1%——**已放电**：形状刚性（`w6_modal_rigid`，`K5W6.lean`），且在对径族之外构造出孤独点（`w6_modal_lonely`，`K5G6.lean`，里程碑 42，经 G6 救援桥与 mod-36 有限核查）。
- **T′ 族直接证明**（锚极大性下为空，里程碑 45），**D′ 族无条件关闭**（W 被钉为 $12k$ 且 k 整除全体速度、W=12 有限核查、缩放组装——`K5RescueD'_holds`，`K5PinD.lean`，里程碑 47）。
- **N′ 族在装配口径下为空**（本原性排除，`K5PrimN.lean`，里程碑 47）。逐字提醒：原登记陈述 `K5RescueN'` 本身——其假设面不带 gcd 假设且非空——仍然开放；关闭的是其装配口径内容。
- **S′ 族**约化到唯一一环：逐字残差 **`K5FiberOverlapS`**（里程碑 46）：仿射计数引理 `K5AffineCount6` 已无条件证明，纤维机器与裕量—重叠恒等式已形式化，最后一环是纤维内重叠的联合分布——与 k=4 的 `K4_2b_R2` 同族墙。（里程碑 44 注记：*原*登记的 `K5RescueS` 逐字为假——漏了锚极大性——已在 `K5Rescue.lean` 中形式化证伪；S′ 是修正版。同一审计证伪并修正了原 T/D/M 残差，里程碑 45。）
- **M′ 族**（`K5RescueM'`）仍开放：其 W 容许集算术上无限（里程碑 47），须走几何层。

**交叠层**（由 `K5Ov.lean` 的 `fail_cases_v1` 分五分支 B1–B5，里程碑 48）：

- **B1（小 W）已关闭**：W=6 失败构型在正性 + 锚极大性下放电（`w6_lonely_of_fail6`，`K5B1.lean`，里程碑 49）。
- **B2、B3、B4：W=12 子层已关闭**（类型级内核核查：B3 共 923,521 个类型四元组，`K5Tri12.lean`，里程碑 50；B2+B4 共 1,847,042 个，`K5Ov12.lean`，里程碑 51），W=6 子层已接线至 B1 机器。**W ≥ 18 残差**（`K5OvTriResid`、`K5OvQuadResid`、`K5OvPairCarrResid`）各被缩放机器约化为本原部分 ∧ 核心部分（里程碑 52，`K5Scale.lean`，26 条定理：逐点图样周期性、全部基数缩放律）；W′=6 与 W′=12 两格核心已放电，一般核心仍开放——高层类型主体为*非提升的新类型*，缩放独力可证关不掉。
- **B5（纯两两，占交叠失败 45.5%）是 K5-1 墙本体**——Θ(W) 重叠下界，与 K4-1 同根——不硬啃。其平衡子族（占交叠失败 40.7%）有完整下降机器（`K5Balanced.lean`，里程碑 53：一般下降引理、截面记账恒等式 `ovX6_eq_secOv3_add`、终端层刻画；平衡性本身在下降下*不*保持——仅 10.1% 仍平衡，已如实记录），逐字残差 **`K5OvBalancedDescent`** 仍开放：其裕量同样全在重叠联合分布里。

**截面-3 机器**（`K5Sect.lean`，里程碑 49）：截面恒等式 $|\mathrm{BadF6}\,W\,v \cap \mathrm{classP}\,3| = |\mathrm{BadF6}\,(W/3)\,v|$ 及其成对交/并集/重叠下降推论已形式化——k=4 最有效机器的 k=5 对应物。（k=5 无 p=2 截面；2-进侧走估值筛，与 k=4 同。）

## 复现方法

要求：Lean 4.36.0（`lean-toolchain` 已钉版，在本目录内 elan 自动选用）与 Mathlib v4.36.0（`lake-manifest.json` 钉版）。

```bash
cd lonely-runner
lake exe cache get # 拉取 Mathlib 构建缓存
lake build # 全量构建：里程碑 53 时点 4106 jobs
```

构建注记：全量构建需要 ≳ 8 GiB 内存（本项目的验收构建跑在 8 GiB 机器上）。内核 `decide` 核查块（`../MANIFEST.md` 中标【核查块】）被拆成「每定理一个代表元」的文件，正是为使构建能逐模块推进；在内存受限的机器上，Lake 默认的模块并发构建会耗尽内存（进程被杀、exit 137），且最重的单个模块（`K4Prim`、`K4Sect`）单独就可能超过约 6 GiB 的单进程上限。此版 Lake 无 `--jobs` 选项，小机器上请按依赖顺序逐个目标构建（`lake build +LonelyRunner.<模块>`），最后以一次 `lake build` 收尾。本快照的打包期校验记录——含一次在 6 GiB 上限 VM 上同类 OOM 的实测——见 `BUILD-CHECK.md`。

公理审计：

```bash
lake env lean AxiomsCheck.lean # 934 条 #print axioms 登记（里程碑 53 状态）
```

判读：每条声明必须恰报告 `[propext, Classical.choice, Quot.sound]`，**唯** `LonelyRunner.h2_placeholder` 与 `LonelyRunner.lonely_runner_conjecture` 报告 `sorryAx`——即 `Statement.lean` 的两处基线陈述占位（见上），自里程碑 1 起存在、从未被任何项目定理用作假设。出现任何其他 `sorryAx`、或出现 `Lean.ofReduceBool`，即为回归。

陈述完整性校验：

```bash
md5sum LonelyRunner/Statement.lean
# 应为： 0a3628044ed4ce499868f5e6a78fefed
grep -n sorry LonelyRunner/Statement.lean
# 应为：恰行 31 与 72（注释中的 sorry 字样不计）
```

`reports/` 的 53 期里程碑报告（中文）是完整审计链：每期都写明普查/探针计数与双跑 md5、验收检查，以及——每一期都有——假设 (ii) 未被使用的常设记录。探针脚本本身（工作区的 `notes/`）*不*随包发布；探针数字仅为证据级，本包任何定理不依赖探针。

## 布局

| 路径 | 内容 |
|---|---|
| `LonelyRunner/Statement.lean`、`Split.lean`、`Infra.lean` | 陈述层（原样，2 处基线 `sorry` 占位）与基础设施 |
| `LonelyRunner/Counting.lean`、`Quarter.lean`、`H23.lean`、`Tight.lean`、`Regression.lean`、`Upgrade.lean`、`F17.lean` | k=3 线；`F17.lean` 为 H2_3 的无条件关闭 |
| `LonelyRunner/K4*.lean` | k=4 线：骨架、类/纤维/截面机器、G5 救援层、主定理链 v2–v14（`K4V14.lean` 为当前版） |
| `LonelyRunner/K5*.lean` | k=5 线：骨架、类全表、不交层五族、G6 救援层、交叠分支、截面-3 与缩放机器 |
| `AxiomsCheck.lean`、`SpotCheck.lean`、`axioms.txt` | 公理验收（934 条）、抽查、公理输出存档（较早快照；现行状态以重跑 `AxiomsCheck.lean` 为准） |
| `reports/进展-01.md` … `进展-53.md` | 里程碑报告 M1–M53（中文） |
| `BUILD-CHECK.md` | 本快照的打包期校验记录 |
| `../MANIFEST.md` | 逐文件清单（核查块标【核查块】） |
