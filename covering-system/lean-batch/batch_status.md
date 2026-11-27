# 第三期·线二：≤10000 候选批量 Lean 形式化 — 状态表

日期：2026-11-27。项目：`lean-batch/`（Lean 4.36.0 + Mathlib v4.36.0，与 lean945 同版同缓存）。

做法：`LeanBatch/Counting.lean`、`LeanBatch/Capacity.lean` 为 lean945 同名文件的
逐字移植（仅改模块名/命名空间 `CoverBatch`），一般引理 `capacity_exclusion`
（Capacity.lean）原样复用；每个 N 一个文件 `LeanBatch/Cert<N>.lean`，含该 N 的
L1 证书数据（池 `pool<N>` = N 的全部 >1 约数、强迫族 `certT<N>`、证书算术）
与 L3 组装主定理。主定理陈述与 lean945 的 `no_odd_covering_lcm_dvd_945` 同构
（945 换成该 N）：不存在模互异、全奇、>1 且 lcm 整除 N 的整数覆盖系。

证书来源与入 Lean 前核对：一级证书（T、margin）取自
`../results/crt_batch_le10000.jsonl`；生成脚本 `gen_certs.py` 在 Python 精确
有理数（fractions.Fraction）下逐 N 复核：池 = {d : d∣N, d>1}、T ⊆ 池、T 两两
互素、margin = ∏_{T}(1−1/d) − ∑_{池\T} 1/d > 0 且与 jsonl 记录值相等——22 个
全部通过后才生成 Lean 文件。

验收口径（逐 N）：`lake build` 通过；`#print axioms`（独立核查文件
`AxiomsCheck.lean`，输出存 `axioms.txt`）只含
`[propext, Classical.choice, Quot.sound]`；源码无 sorry/admit/native_decide
（grep 全项目零命中）。

## 逐 N 结果

| N | 主定理 | 证书 T | margin | build | axioms |
|---|---|---|---|---|---|
| 1575 | `CoverBatch.no_odd_covering_lcm_dvd_1575` | {3, 5, 7} | 136/1575 | ✅ | ✅ 标准三公理 |
| 2205 | `CoverBatch.no_odd_covering_lcm_dvd_2205` | {3, 5, 7} | 86/735 | ✅ | ✅ 标准三公理 |
| 2835 | `CoverBatch.no_odd_covering_lcm_dvd_2835` | {3, 5, 7} | 16/189 | ✅ | ✅ 标准三公理 |
| 3465 | `CoverBatch.no_odd_covering_lcm_dvd_3465` | {3, 5, 7, 11} | 5/231 | ✅ | ✅ 标准三公理 |
| 4095 | `CoverBatch.no_odd_covering_lcm_dvd_4095` | {3, 5, 7, 13} | 19/455 | ✅ | ✅ 标准三公理 |
| 4725 | `CoverBatch.no_odd_covering_lcm_dvd_4725` | {3, 5, 7} | 32/945 | ✅ | ✅ 标准三公理 |
| 5355 | `CoverBatch.no_odd_covering_lcm_dvd_5355` | {3, 5, 7, 17} | 121/1785 | ✅ | ✅ 标准三公理 |
| 5775 | `CoverBatch.no_odd_covering_lcm_dvd_5775` | {3, 5, 7, 11} | 701/5775 | ✅ | ✅ 标准三公理 |
| 5985 | `CoverBatch.no_odd_covering_lcm_dvd_5985` | {3, 5, 7, 19} | 51/665 | ✅ | ✅ 标准三公理 |
| 6435 | `CoverBatch.no_odd_covering_lcm_dvd_6435` | {3, 5, 11, 13} | 241/2145 | ✅ | ✅ 标准三公理 |
| 6615 | `CoverBatch.no_odd_covering_lcm_dvd_6615` | {3, 5, 7} | 16/245 | ✅ | ✅ 标准三公理 |
| 6825 | `CoverBatch.no_odd_covering_lcm_dvd_6825` | {3, 5, 7, 13} | 319/2275 | ✅ | ✅ 标准三公理 |
| 7245 | `CoverBatch.no_odd_covering_lcm_dvd_7245` | {3, 5, 7, 23} | 31/345 | ✅ | ✅ 标准三公理 |
| 7425 | `CoverBatch.no_odd_covering_lcm_dvd_7425` | {3, 5, 11} | 52/495 | ✅ | ✅ 标准三公理 |
| 7875 | `CoverBatch.no_odd_covering_lcm_dvd_7875` | {3, 5, 7} | 64/875 | ✅ | ✅ 标准三公理 |
| 8085 | `CoverBatch.no_odd_covering_lcm_dvd_8085` | {3, 5, 7, 11} | 1231/8085 | ✅ | ✅ 标准三公理 |
| 8415 | `CoverBatch.no_odd_covering_lcm_dvd_8415` | {3, 5, 11, 17} | 7/51 | ✅ | ✅ 标准三公理 |
| 8505 | `CoverBatch.no_odd_covering_lcm_dvd_8505` | {3, 5, 7} | 32/405 | ✅ | ✅ 标准三公理 |
| 8925 | `CoverBatch.no_odd_covering_lcm_dvd_8925` | {3, 5, 7, 17} | 1469/8925 | ✅ | ✅ 标准三公理 |
| 9135 | `CoverBatch.no_odd_covering_lcm_dvd_9135` | {3, 5, 7, 29} | 313/3045 | ✅ | ✅ 标准三公理 |
| 9555 | `CoverBatch.no_odd_covering_lcm_dvd_9555` | {3, 5, 7, 13} | 233/1365 | ✅ | ✅ 标准三公理 |
| 9765 | `CoverBatch.no_odd_covering_lcm_dvd_9765` | {3, 5, 7, 31} | 23/217 | ✅ | ✅ 标准三公理 |

22/22 全部完成，无未完成项。

## 构建记录

- Mathlib 缓存：`lake exe cache get` 拉 9116 文件成功（日志 `cache-get.log`）。
- 首次全量并行 `lake build`（日志 `build.log`，7m58s）：18 个 Cert 成功；
  Cert8415/8505/9555/9765 的 Lean 进程被 OOM 杀（exit 137，本机 6 GB 共享内存、
  多个 `mem_pool` 的 decide 内核计算并行时内存叠加）——非证明失败。逐个串行
  重建后 4 个全部通过（各约 45–53 秒，日志 `build-retry.log`）。
- 从零重建验证：删除 `.lake/build` 后逐模块串行 `lake build`（Counting →
  Capacity → 22 个 Cert → 根模块），全部成功，总耗时 **9m58s**
  （日志 `build-clean.log`）；在该新构建上复跑 `AxiomsCheck.lean`，22 条输出
  仍全部为标准三公理。
- 工程备注：`mem_pool<N>` 沿用 lean945 的 `decide` 扫 `range (N+1)` 完备性
  证明，`maxRecDepth` 提到 1048576；N ≤ 9765 时单模块串行编译约 45–55 秒，
  无超时。后续再批量构建时建议逐模块串行，避免并行 OOM。
