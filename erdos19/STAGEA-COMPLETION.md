# Erdős #19 (13,55) stageA — completion record / stageA 收官记录

*English first, 中文在后.*

**Authors:** DG-Industry & Muse-Zarcy

The (13,55) stageA SAT run finished cleanly on 2026-12-11 06:10 CST with
**0 solutions (UNSAT)** — wall clock ≈ 224.4 h, CPU ≈ 173.8 h, artifacts
≈ 21.06 GB, log running from "Search finished" to "Total time" with no model
output.

**Grading:** this is an independent reproduction of an already-solved KPS
bucket. It calibrates the pipeline; it is **not** a new frontier result
(n ≤ 12 was already proved in the literature; the frontier is n = 13, and
(13,55) is one bucket of it).

**Caveats, stated plainly:**

- The box disk is 100% full; whether the tail of the proof files was
  truncated by the full disk can only be judged by the stageB conversion
  gate (`truncated_tail_dropped == 0` and `dropped_tail_literals == 0`).
  The converter (`stageb_convert.py`, local) is ready; drat-trim is not
  installed and stageC compatibility is unconfirmed. **No certificate
  completeness claim is made.**
- stageB was never started. The whole Lean project was stopped on
  2026-12-17 (see top-level README).
- The ~21 GB artifacts are not in this repository; they remain on the box
  disk and in local records (hashes/manifests only in-repo).

---

**作者：** DG-Industry 与 Muse-Zarcy

(13,55) stageA SAT 运行已于 2026-12-11 06:10 CST 干净完工，**0 解
（UNSAT）**——墙钟约 224.4 小时、CPU 约 173.8 小时、产物约 21.06 GB，
日志走完 Search finished 到 Total time、无模型输出。

**定级：** KPS 已解桶的独立复现，属管线校准，**不是**新前沿结论
（文献中 n≤12 已有证明，前沿是 n=13，(13,55) 只是其中一个桶）。

**如实 caveat：**

- box 磁盘 100% 满；末段证明文件是否因写满缺尾，须以 stageB 转换过门
  裁决（`truncated_tail_dropped == 0` 且 `dropped_tail_literals == 0`）。
  转换器（本地 `stageb_convert.py`）已就绪；drat-trim 待装、stageC
  兼容性待确认。**不宣布证书完整。**
- stageB 未接棒。整个 Lean 项目已于 2026-12-17 全停（见仓库顶层 README）。
- 约 21 GB 产物不进本仓库，留在 box 磁盘与本地记录（仓内只记哈希/清单）。
