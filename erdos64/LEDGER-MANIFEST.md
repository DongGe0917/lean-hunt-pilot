# Erdős #64 — 台账清单（LEDGER-MANIFEST）

生成于打包时点（2026-12-04）。口径：典范扩张生成器 + 三层剪枝（prune_mask=15）的全量枚举台账。
包内只收每阶的 `totals.json` / `frontier.json` 汇总；原始 `chunk_*.json` 与 `leaves_*.g6`
批量文件不入包，完整数据留本地 `~/workspace/lean-hunt-pilot/06-erdos64/m4b/runs/`。

*Generated at packaging time (2026-12-04). Calibre: full-enumeration ledgers of the
canonical-expansion generator with 3-layer pruning (prune_mask=15). The package carries
only the per-order `totals.json` / `frontier.json` summaries; the raw `chunk_*.json` and
`leaves_*.g6` bulk files are not included — the complete data remains local in
`~/workspace/lean-hunt-pilot/06-erdos64/m4b/runs/`.*

## 24 阶（pruned_24）— 已闭合

| 项 | 数 |
|---|---|
| 块数（chunk_*.json） | 9,217 |
| 节点（chunk JSON 合计） | 17,580,936 |
| 节点（split 以上，frontier） | 107,590 |
| 节点总和（totals.json） | 17,688,526 |
| 叶（chunk JSON leaves 合计） | 0 |
| 叶（leaves_*.g6 文件） | 9,217 个，全部为空（0 字节） |
| totals.json md5 | `2552d4303c4dcbb1a686968285c80237` |
| frontier.json md5 | `a1511d4fffcfe09e7e5195ada8d386f7` |

叶双口径（JSON 总和 / 叶文件）均为 0 ⇒ 24 阶无反例（枚举级）。

## 26 阶（pruned_26）— 已闭合

| 项 | 数 |
|---|---|
| 块数（chunk_*.json） | 9,217 |
| 节点（chunk JSON 合计） | 122,158,549 |
| 节点（split 以上，frontier） | 107,590 |
| 节点总和（totals.json） | 122,266,139 |
| 叶（chunk JSON leaves 合计） | 0 |
| 叶（leaves_*.g6 文件） | 9,217 个，全部为空（0 字节） |
| totals.json md5 | `86ea5df36f6fef4fdecae264aaa77fa3` |
| frontier.json md5 | `0f297846c1e4005400a88a4434a98855` |

叶双口径均为 0 ⇒ 26 阶无反例（枚举级）。

## 其余阶

- 18 阶（l1_18 / l1_18e 两口径）：totals/frontier 随包。
- 22 阶（l1_22e）：对账进行中（打包时点 159/174 块，本地 112–126 未完），
  无 totals.json，不下结论；随包 frontier.json 与 sub106 分片汇总。
- 28 阶：未开跑（m5/ 为开跑包与回归结果）。

— DG-Industry & Muse-Zarcy
