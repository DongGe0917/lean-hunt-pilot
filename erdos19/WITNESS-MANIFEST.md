# Erdős #19 — 见证清单（WITNESS-MANIFEST）

生成于打包时点（2026-12-04）。

*Generated at packaging time (2026-12-04). Witnesses for n≤7 are included in the
package; the n=8 witness body (14,915,763 B) is recorded below by sha256 and record
count only and remains local, and the n=9/n=10 witness originals are archived on the
compute box — the package carries the verification scripts and closing summaries.*

## 随包见证（#EFLW1 格式，prototype/witnesses/）

| 文件 | 阶 | 记录数 | 大小 |
|---|---|---|---|
| w1.txt | n=1 | — | 13 B |
| w2.txt | n=2 | — | 14 B |
| w3.txt | n=3 | — | 20 B |
| w4.txt | n=4 | — | 55 B |
| w5.txt | n=5 | — | 384 B |
| w6.txt | n=6 | — | 6,185 B |
| w7.txt | n=7 | 8,390 | 207,688 B |

## 未入包见证

- **w8.txt（n=8）**：14,915,763 B，433,039 条记录，超过入包上限，本体留本地
  `~/workspace/lean-hunt-pilot/08-erdos19/prototype/witnesses/w8.txt`。
  sha256：`c577651fa7de7f23ee14289461fd67625237dbbcae89eb0b6a08a154121244d6`
- **n=9 见证**：50,166,354 个系统、failures=0（见 进展-02.md）；见证原件不在本包，
  包内收录枚举/复验代码（prototype/）与收官汇总（boxlogs/run9/）。
- **n=10 见证**：13,480,967,630 个系统、failures=0；134,828 条见证记录经独立复验
  0 非法。见证原件存 insta-new109 机器侧 run10 存档，包内收录驱动/验证脚本与
  收官汇总（boxlogs/run10/、boxlogs/counts/n10_count.log）。

验证脚本 `prototype/efl_verify.py` 可对任一 #EFLW1 见证文件独立复验。

— DG-Industry & Muse-Zarcy
