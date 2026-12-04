# Update 10 — 打包记录（BUILD-CHECK）

**中文摘要**：本包为 Erdős #64 与 Erdős #19 两条线的发布快照。#64 的 24/26 阶为枚举级闭合——DD2026 文献已声称一般图 ≤40，定位是独立全量枚举复核，不冒充前沿；#19 的 n=9/n=10 为见证级独立复现（Hindman 已证 n≤10，非新前沿），(13,55) 进行中、无结论。包内只收代码、进展报告与汇总/清单；原始台账数据（chunk/leaves）、n=8 见证本体、(13,55) stageA 产物与 evac 归档均排除，完整数据留本地，排除明细见下文。

**English summary**: This package is the release snapshot of the Erdős #64 and Erdős #19 lines. For #64, orders 24 and 26 are enumeration-grade closures — DD2026 already claims the general case up to order 40, so these are an independent full-enumeration reproduction, not a frontier claim. For #19, n=9 and n=10 are witness-grade independent reproductions (Hindman already proved n≤10; not a new frontier), and the (13,55) run is in progress with no conclusion. The package contains code, progress reports, and summaries/manifests only; raw ledger data (chunks/leaves), the n=8 witness body, the (13,55) stageA products and the evac archive are excluded and remain local — see the exclusion list below.

打包时点：2026-12-04。目标仓库：`DongGe0917/lean-hunt-pilot`（main），
底稿 head `4ba93a013c0e6a692d2c5f3665b00ddb685750c8`（Update 9）。
署名：DG-Industry & Muse-Zarcy。

## 包含

| 路径 | 文件数 | 大小 | 内容 |
|---|---|---|---|
| `erdos64/` | 85 | 423,837 B | 全部 .py/.c/.sh 代码（根目录、m4a、m4b、m4c、m5）、进展-01…11、每阶 totals/frontier 汇总 JSON、26 阶 frontier（468 B）、`LEDGER-MANIFEST.md` |
| `erdos19/` | 76 | 381,417 B | 全部自有代码（prototype 枚举/验证、sms/ 自有脚本与 stageB 转换器、boxlogs 驱动脚本）、进展-01…06、n=9/n=10 收官汇总、n≤7 见证、`WITNESS-MANIFEST.md` |
| `README.md` | 1 | 9,576 B | 远端现行版（head 4ba93a0）底稿 + 追加 erdos64/erdos19 双语小节 |
| `BUILD-CHECK.md` | 1 | 本文件 | — |

包体合计 163 个文件，819,273 B，全部 UTF-8 文本、无符号链接。

## 排除（完整数据位置）

- **erdos64**：`leaves_*.g6` 原始叶文件与 `chunk_*.json` 批量文件（24/26 阶各 9,217 块；
  512M 源目录主体）——只在 `LEDGER-MANIFEST.md` 记块数/节点/叶双口径与 totals md5。
  完整数据：本地 `06-erdos64/m4b/runs/`。另排除运行日志（*.log/*.out）、`__pycache__`、
  编译产物（m4c/gen_f5 二进制）、m4c/hybrid_runs 工作区、m4a/streams 数据。
  注：22 阶本地驱动打包时仍在运行，其半成品 chunk_112 相关文件未拷贝、未扰动。
- **erdos19**：(13,55) stageA 产物与 evac 归档（sms/evac/，约 3.5G 主体）、sms/logs 轮转日志、
  SMS 上游源码（sms/upstream*，非自有）、stageb_test 的 CNF 测试产物、
  编译产物（prototype/efl、efl_count2 二进制）。
  n=8 见证本体 w8.txt（14,915,763 B）只记 sha256 与条数（见 `WITNESS-MANIFEST.md`）；
  n=9/n=10 见证原件存 insta-new109 机器侧存档，包内收验证脚本与收官汇总。

## 证据等级口径

- **#64**：24/26 阶为**枚举级闭合**。DD2026 文献已声称一般图 ≤40，本结果定位为
  独立全量枚举复核，不冒充前沿推进。22 阶进行中（159/174），28 阶未开跑。
- **#19**：n=9/n=10 为**见证级独立复现**（Hindman 已证 n≤10，非新前沿）；
  (13,55) 进行中、无结论，不冒充结论。

## 推送记录

（推送完成后回填。）
