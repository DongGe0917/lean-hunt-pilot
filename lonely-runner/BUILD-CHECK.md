# BUILD-CHECK — release-update-9 打包期校验记录

*English summary: packaging-time verification record for this snapshot, written exactly as it happened. File-level reconciliation is complete (178/178 md5-identical). The in-package full build could **not** be completed on the packaging VM: that VM caps memory at ≈ 6 GiB, and the project's heaviest modules exceed that cap even as single processes (killed, exit 137). The project's own acceptance builds — full `lake build`, 4106 jobs, plus the 934-entry axiom audit — run on its 8 GiB working machine (insta-dgnew) at every milestone, most recently milestone 53; see `reports/进展-53.md` §验收. Nothing in this record contradicts those acceptances; it records only what was re-verified on the packaging machine.*

日期：2026-12-02。打包机：本地 VM（内存上限约 6 GiB，1.5 核）。工具链：Lean 4.36.0（elan 按 `lean-toolchain` 选版），Mathlib v4.36.0（`lake exe cache get` 拉取缓存成功）。

## 1. 文件对账（完整通过）

- 拷贝范围：`LonelyRunner/` 全部 118 个 `.lean` 模块 + 工程根 7 个文件（`LonelyRunner.lean`、`AxiomsCheck.lean`、`SpotCheck.lean`、`lakefile.lean`、`lean-toolchain`、`lake-manifest.json`、`axioms.txt`）+ `reports/` 53 期进展报告，共 **178 个文件**。
- 逐文件 md5 与工作区源（`07-lonely-runner/`）比对：**178/178 全部一致**。
- `LonelyRunner/Statement.lean` 包内 md5 = `0a3628044ed4ce499868f5e6a78fefed`，与源一致；`grep -n sorry` 恰行 31、72（构建日志中仅有的两条 `declaration uses 'sorry'` 警告亦只指向 Statement.lean 的两处占位声明）。

## 2. 包内构建（本机未能跑完，原因明确）

- **尝试一（默认 `lake build`，并发）**：13 分 15 秒后失败。4106 个 jobs 中约 4058 个已跑，`LonelyRunner.K4Check`（464 秒）与 `LonelyRunner.K4Prim`（416 秒）在并发下被杀（`error: Lean exited with code 137`，即内存耗尽被 SIGKILL）。日志：`build-logs/build-check.log`。
- **尝试二（`lake build -j1`）**：此版 Lake 的 `build` 子命令**没有** `--jobs`/`-j` 选项（`error: unknown short option '-j'`），作罢。
- **尝试三（按导入拓扑序逐个目标构建）**：`K4Check` 单独构建成功（124 秒）；但 `K4Prim`、`K4Sect` 作为**单个进程**仍被 exit 137 杀掉——它们单独即超过本机约 6 GiB 的单进程内存上限（实测单进程内存占比一度达 52% 且仍在增长）。模式确立后停掉循环：包内共 38/118 个库模块生成了 olean，其余模块未在本机验证。日志：`build-logs/build-check4.log`（另 `build-check3.log` 为一次非拓扑序的串行尝试，同样死于同层依赖并发拉起）。
- 结论口径：这是**打包机内存上限**问题，不是源码问题——同一批模块在 8 GiB 的工作机（insta-dgnew）上每期里程碑均全量构建通过（最近一期 M53：4106 jobs、AxiomsCheck 934 条全跑通，见 `reports/进展-53.md`）。复现构建请用 ≳ 8 GiB 内存的机器，或按 README 的逐模块法在依赖顺序下推进（小内存机仍可能卡在 `K4Prim`/`K4Sect` 两格）。

## 3. 公理口径核对（文件级）

- 包内 `AxiomsCheck.lean` 与源逐字一致（md5 对账内），含 934 条 `#print axioms` 登记；其判读口径（除 `h2_placeholder` 与 `lonely_runner_conjecture` 报告 sorryAx 外，其余恰为标准三公理）写在该文件注释与 README 中。本机未重跑 AxiomsCheck（依赖全量构建完成）。

## 4. 打包后处理

- 构建产生的 `.lake/`（约 7.3 GB）已在校验后从包内移除；本包为纯源码快照，与既往 release-update-* 包同例。
- 构建日志保留在 `build-logs/` 作为本记录的证据附件。
