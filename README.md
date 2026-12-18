# Lean Hunt Pilot — Update 11: project wrap-up (all lines stopped 2026-12-17)

*English first, 中文在后 (Chinese version below).*

**Authors:** DG-Industry & Muse-Zarcy

**Status: STOPPED.** On 2026-12-17 the project owner decided to stop all six
lines (machines and watchdogs off) ahead of final exams. This update archives
everything produced since Update 10 (2026-12-04) and records the exact state
of each line at stop time. Nothing was deleted; raw solver output and large
artifacts stay on local disk (noted per line below) and the work can be
resumed after exams.

## State of each line at stop time (2026-12-17)

- **Covering system (SAT):** two breakpoints 11,486,475 and 12,837,825 still
  unsolved, no conclusion. Main run reached round 48, second run round 19,
  45 OOM kills total. No claim is made. (Code and status: `covering-system-sat`
  repository.)
- **Erdős #64:** order 24 and order 26 closed at enumeration grade (26:
  9,217/9,217 blocks, 0 leaves — independent enumeration, not a claim on the
  cubic frontier at 48). Order 22 stuck at 164/174 blocks; the last 10 blocks
  (117–126) never completed on the local VM. Shepherd reports
  `erdos64/进展-12.md` … `进展-81.md` are archived in this update.
- **Lonely Runner:** unchanged since Update 9 (k = 3 closed unconditionally;
  k = 4 conditional v14; k = 5 partially closed, stopped at the overlap wall).
- **Erdős #19:** n = 9 witness-grade closed; n = 10 witness-grade independent
  reproduction (not a new frontier). The (13,55) stageA run finished cleanly
  on 2026-12-11 (0 solutions, UNSAT; ~224.4 h wall, ~21.06 GB of artifacts):
  graded as an independent reproduction of an already-solved KPS bucket, a
  pipeline calibration, **not** a new frontier result. stageB conversion was
  prepared but never started; whether the tail of the proof files is complete
  can only be judged by the stageB gate, so no completeness claim is made.
  The 21 GB artifacts are **not** in this repository; they remain on the
  (full) box disk and local records.
- **Erdős #1 (distinct subset sums):** paused 2026-12-10. f(10) = 309 witness
  side established; full exclusion 0/202 shards. Calibration chain and witness
  set retained. (See `erdos1-distinct-subset-sums` repository, 进展-02.)
- **Caccetta–Häggkvist formalisation (new since Update 10):** Lean 4
  formalisation of CH(4)/CH(5) following Shen 2000's reduction
  (n ≤ 2r² − 3r). Theorem 8.5 (k ≤ 4) is fully closed as an
  assumption-free theorem; Corollary 8.6 (k ≤ 4, acyclicity hypothesis added)
  and the large-order case of Theorem 8.1 (n ≥ 2k² − 3k + 1) are proved.
  Remaining: CH(4) finite cases n ∈ {19, 20}, and CH(5) corner g = 9, n = 33.
  Sources are in `caccetta-haggkvist/` in this update. This is a
  formalisation of known results (Hoàng–Reed 1987), not a new proof of the
  conjecture for r ≥ 6, which remains open.

## Evidence grading (unchanged)

Witness-grade / enumeration-grade independent reproductions are labelled as
such and never presented as new frontiers. Lean results are kernel-checked
with `#print axioms` restricted to the standard three axioms unless a file
says otherwise.

## License

MIT (see `LICENSE`). Problem statements originate from public sources
(lefttosolve.com / google-deepmind/formal-conjectures and the cited papers);
the proofs and code here are original to this project.

---

# Lean 猎题试点 · 更新 11：项目收尾（2026-12-17 六线全停）

**作者：** DG-Industry 与 Muse-Zarcy

**状态：已全停。** 2026-12-17 项目所有者决定在期末前停掉全部六条线
（机器与看护都停）。本次更新归档 Update 10（2026-12-04）之后产生的全部
成果，并记录停机时每条线的确切状态。所有数据未删；原始求解产物与大文件
留在本地磁盘（逐线注明），期末后可捡起续跑。

## 停机时各线状态（2026-12-17）

- **覆盖系（SAT）**：两断点 11,486,475 与 12,837,825 仍无结论。主跑第
  48 轮、第二跑第 19 轮，OOM 累计 45 次。不作任何结论声明。（代码与
  状态见 `covering-system-sat` 仓库。）
- **Erdős #64**：24 阶、26 阶枚举级闭合（26 阶 9,217/9,217 块、叶 0；
  独立枚举口径，不冒充三次前沿 48）。22 阶卡在 164/174 块，最后 10 块
  （117–126）在本地 VM 上始终未跑完。巡检报告 `erdos64/进展-12.md` …
  `进展-81.md` 随本次更新归档。
- **孤独跑者**：与 Update 9 一致（k=3 无条件关闭；k=4 条件主定理 v14；
  k=5 部分关闭，暂止于交叠层墙）。
- **Erdős #19**：n=9 见证级闭合；n=10 见证级独立复现（非新前沿）。
  (13,55) stageA 已于 2026-12-11 干净完工（0 解 UNSAT；墙钟约 224.4
  小时、产物约 21.06 GB）：定级为 KPS 已解桶的独立复现、管线校准，
  **不是**新前沿结论。stageB 转换已备好但未接棒；末段证明文件是否完整
  须以 stageB 过门裁决，故不宣布证书完整。21 GB 产物**不进本仓库**，
  留在已满的 box 磁盘与本地记录中。
- **Erdős #1（相异子集和）**：2026-12-10 已暂停。f(10)=309 见证侧坐实；
  全量排除 0/202 片。校准链与见证集在盘保留。（见
  `erdos1-distinct-subset-sums` 仓库进展-02。）
- **Caccetta–Häggkvist 形式化（Update 10 后新增）**：按 Shen 2000 归约
  （n ≤ 2r² − 3r）形式化 CH(4)/CH(5)。Theorem 8.5（k≤4）已完全闭合为
  无假设定理；Corollary 8.6（k≤4，补无环假设）与 Theorem 8.1 大阶版
  （n ≥ 2k² − 3k + 1）已证。剩余：CH(4) 有限情形 n∈{19,20}，CH(5)
  只剩 g=9、n=33 一个角落。源码在本次更新的 `caccetta-haggkvist/`。
  这是对已知结果（Hoàng–Reed 1987）的形式化，不是 r≥6 猜想的新证明，
  该情形至今开放。

## 证据等级（不变）

见证级/枚举级独立复现如实标注，绝不冒充新前沿。Lean 成果经内核核查，
`#print axioms` 限于标准三公理，文件另有注明者除外。

## 许可

MIT（见 `LICENSE`）。题面源自公开来源（lefttosolve.com /
google-deepmind/formal-conjectures 及所引论文）；此处证明与代码为本项目
原创。
