# Lean Hunt Pilot — Update 9: the Lonely Runner line (k = 3 closed; k = 4, k = 5 campaigns)

*English first, 中文在后 (Chinese version below).*

**Authors:** DG-Industry & Muse-Zarcy

**This update adds one new directory, `lonely-runner/`**: the complete Lean 4 formalisation campaign against step **R1.H2** of the Lonely Runner problem as listed on lefttosolve.com (integer speeds, gcd 1, $3 \le k \le 7$ moving runners plus one stationary runner, threshold $1/(k+1)$). The mother reduction R1 was accepted on-platform in 2026-11 by others (PR #4166); this project attacks the descendant step H2 case by case in $k$. Statements were read from the public problem pages only; **nothing has been registered, submitted, or uploaded anywhere by this project** — this package is a local release snapshot, prepared for a future repository push that has not happened yet.

**Headline results (all Lean kernel-certified, `#print axioms` = exactly [propext, Classical.choice, Quot.sound] except for the two baseline statement placeholders noted in `lonely-runner/README.md`):**

- **k = 3: H2_3 is proved unconditionally** (milestone 6, file `F17.lean`). This is a complete, kernel-checked proof of the k = 3 case of step H2.
- **k = 4: conditional main theorem v14** (`K4V14.lean`) with branches (ii), (iii), (iv) fully closed inside it, plus a large body of unconditional machinery (closed forms, fibre machines, section/descent machines). The remaining content is isolated into verbatim-named residuals (the K4-1g family, `K4_2b_R2`, `K4-1c`, and the endgame disjunct D9 explained in the sub-README) — v14's residual hypothesis is *provably not dischargeable by classification alone*, a structural fact established in milestone 34 and stated plainly in the sub-README.
- **k = 5: the disjoint layer is mostly closed and the overlap layer is mapped and partially closed** — the W = 6 modal class (88% of disjoint failures) is discharged, families T′ and D′ are closed outright, N′ is vacuous in the assembly calibre, S′ is reduced to a single named link (`K5FiberOverlapS`); in the overlap layer, branch B1 and the W ≤ 12 layers of B2/B3/B4 are closed, the scaling/periodicity lemma family and the balanced-descent machine are formalised, and the remaining residuals are named verbatim.

One methodological fact is worth stating up front: **hypothesis (ii) of H2 (the adjacent-speed ratio bound) has never been used in any proof in this project, from milestone 1 through milestone 53.** Every closure above holds without it.

Full details, the exact grading of every result, the verbatim residual list, and build/verification instructions are in **`lonely-runner/README.md`**. The per-file inventory is in **`MANIFEST.md`**. The 53 milestone reports (Chinese) are in `lonely-runner/reports/`.

## Repository layout (this update)

| Path | Contents |
|---|---|
| `lonely-runner/LonelyRunner/` | the Lean library: 118 modules (statement layer, k = 3 line, k = 4 line v2–v14, k = 5 line through milestone 53) |
| `lonely-runner/LonelyRunner.lean`, `lakefile.lean`, `lean-toolchain`, `lake-manifest.json` | project root module and build configuration (Lean 4.36.0, Mathlib v4.36.0) |
| `lonely-runner/AxiomsCheck.lean`, `SpotCheck.lean`, `axioms.txt` | axiom-acceptance file (934 `#print axioms` entries at milestone 53), spot checks, archived axiom output |
| `lonely-runner/reports/进展-01.md` … `进展-53.md` | the 53 milestone reports (Chinese), the full audit trail |
| `lonely-runner/README.md` | detailed bilingual account: results grading, verbatim residuals, reproduction |
| `lonely-runner/BUILD-CHECK.md` | the packaging-time verification record for this snapshot (md5 reconciliation + in-package build) |
| `MANIFEST.md` | per-file inventory with sources and one-line descriptions; kernel-`decide` check blocks are marked 【核查块】 |

## License

MIT (see the cumulative repository's `LICENSE`). Problem statements originate from lefttosolve.com / google-deepmind/formal-conjectures; the proofs here are original to this project.

---

# Lean 猎题试点 · 更新 9：孤独跑者线（k=3 关闭；k=4、k=5 战役）

**作者：** DG-Industry 与 Muse-Zarcy

**本次更新新增一个目录 `lonely-runner/`**：针对 lefttosolve.com 上孤独跑者问题约化步 **R1.H2**（整数速度、整体 gcd 为 1、$3 \le k \le 7$ 名运动跑者加 1 名静止跑者、阈值 $1/(k+1)$）的完整 Lean 4 形式化战役。母约化 R1 已于 2026-11 由他人在平台接受（PR #4166）；本项目逐 k 攻其后代步 H2。题面只读公开问题页；**本项目未在任何地方注册、提交或上传过任何东西**——本包是本地发仓快照，为尚未发生的仓库推送备料。

**头条结果（全部经 Lean 内核认证，`#print axioms` 恰为标准三公理 [propext, Classical.choice, Quot.sound]，子 README 注明的两处基线陈述占位除外）：**

- **k = 3：H2_3 无条件证明**（里程碑 6，文件 `F17.lean`）。这是 H2 步 k=3 情形的完整内核认证证明。
- **k = 4：条件主定理 v14**（`K4V14.lean`），分支 (ii)、(iii)、(iv) 已在其内整体关闭，另有大量无条件机器（基数闭式、纤维机器、截面/下降机器）。剩余内容被分离为逐字命名的残差（K4-1g 家族、`K4_2b_R2`、`K4-1c`，以及子 README 解释的终局析取支 D9）——v14 的残差假设*已被证明不能仅靠分类关闭*，这是里程碑 34 确立的结构事实，子 README 中如实写明。
- **k = 5：不交层大半关闭、交叠层已测绘并部分关闭**——W=6 模态类（占不交失败 88%）已放电，T′、D′ 两族直接关闭，N′ 在装配口径下为空，S′ 约化到唯一具名一环 `K5FiberOverlapS`；交叠层中 B1 分支与 B2/B3/B4 的 W ≤ 12 层已关闭，图样周期/缩放引理族与平衡下降机器已形式化，其余残差逐字具名。

一条方法论事实先行声明：**H2 的假设 (ii)（相邻速度比界）自里程碑 1 至 53 从未在任何证明中被使用。** 上述全部关闭均不依赖它。

完整细节、每项成果的精确分级、残差逐字清单与构建/验收说明见 **`lonely-runner/README.md`**；逐文件清单见 **`MANIFEST.md`**；53 期里程碑报告（中文）在 `lonely-runner/reports/`。

## 本次更新的仓库布局

| 路径 | 内容 |
|---|---|
| `lonely-runner/LonelyRunner/` | Lean 库：118 个模块（陈述层、k=3 线、k=4 线 v2–v14、k=5 线至里程碑 53） |
| `lonely-runner/LonelyRunner.lean`、`lakefile.lean`、`lean-toolchain`、`lake-manifest.json` | 工程根模块与构建配置（Lean 4.36.0、Mathlib v4.36.0） |
| `lonely-runner/AxiomsCheck.lean`、`SpotCheck.lean`、`axioms.txt` | 公理验收文件（里程碑 53 时点 934 条 `#print axioms` 登记）、抽查、公理输出存档 |
| `lonely-runner/reports/进展-01.md` … `进展-53.md` | 53 期里程碑报告（中文），完整审计链 |
| `lonely-runner/README.md` | 详细双语说明：成果分级、残差逐字清单、复现方法 |
| `lonely-runner/BUILD-CHECK.md` | 本快照的打包期校验记录（md5 对账 + 包内构建） |
| `MANIFEST.md` | 逐文件清单（来源 + 一行说明）；内核 `decide` 核查块标有【核查块】|

## 许可

MIT（见累计仓 `LICENSE`）。题面源自 lefttosolve.com / google-deepmind/formal-conjectures；本项目证明为原创。

## Update 10 — `erdos64/`（Erdős #64，Erdős–Gyárfás 猜想）

- 典范扩张生成器 + 三层剪枝全量枚举：24 阶（17,688,526 节点）与 26 阶（122,266,139 节点）均以存活叶 0 闭合，枚举级证据。
- 定位：DD2026 文献已声称一般图 ≤40，本结果是独立全量枚举复核，不冒充前沿推进。
- 包内含全部代码、进展-01…11、每阶 totals/frontier 汇总与 `LEDGER-MANIFEST.md`；原始 chunk/叶数据留本地，仅在 manifest 中记数。
- 22 阶对账进行中（159/174 块）；28 阶未开跑。
- Canonical-expansion generator with 3-layer pruning, full enumeration: order 24 (17,688,526 nodes) and order 26 (122,266,139 nodes) both closed with 0 surviving leaves — enumeration-grade evidence. DD2026 already claims the general case up to order 40, so these closures are an independent full-enumeration reproduction, not a frontier claim. The package holds all code, reports 进展-01…11, per-order totals/frontier summaries and `LEDGER-MANIFEST.md`; raw chunk/leaf data stays local. Order 22 reconciliation is in progress (159/174 blocks); order 28 not launched.

## Update 10 — `erdos19/`（Erdős #19，Erdős–Faber–Lovász 猜想）

- n=9（50,166,354 个系统）与 n=10（13,480,967,630 个系统）均以 failures=0 完工，见证级独立复现（Hindman 已证 n≤10，非新前沿）。
- 包内含枚举/验证代码、SMS 管线自有代码、进展-01…06 与收官汇总；n≤7 见证随包，n=8 见证本体与 (13,55) stageA 产物留本地（见 `WITNESS-MANIFEST.md`）。
- (13,55) SMS 校准跑进行中，无结论。
- n=9 (50,166,354 systems) and n=10 (13,480,967,630 systems) both completed with failures=0 — witness-grade independent reproduction (Hindman already proved n≤10; not a new frontier). The package holds enumeration/verification code, own SMS-pipeline code, reports 进展-01…06 and closing summaries; n≤7 witnesses are included, while the n=8 witness body and the (13,55) stageA products stay local (see `WITNESS-MANIFEST.md`). The (13,55) SMS calibration run is in progress; no conclusion yet.
