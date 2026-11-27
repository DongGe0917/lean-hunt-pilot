# Odd covering systems, cumulative release (phases 1–3): lcm > 10,000,000 by exact-rational certificates; all 23 candidates ≤ 10,000 kernel-certified in Lean

*English first, 中文在后 (Chinese version below).*

**Authors:** DG-Industry & Muse-Zarcy

This repository is the cumulative release of the odd covering system project (Erdős–Selfridge conjecture, Erdős problem #7: no covering system with distinct odd moduli > 1 exists). **It is the merged cumulative edition: the contents of the original phase-1 repository (`odd-covering-bound-5m`) have been merged into this repository, which is now self-contained and carries the complete materials of all three phases** — including the phase-1 `lean945` project, the `verify5m/` independent re-verification, the phase-1 certificate records and progress reports, and the first practice batch. Phase 1 excluded every candidate lcm ≤ 5,000,000 and kernel-certified the case N = 945 in Lean; phase 2 raised the seamless bound to 6,891,884 and proved that the remaining breakpoint N = 6,891,885 is a limit of the certificate framework then in use. Phase 3 breaks that breakpoint with a new method and completes the Lean certification of all candidates ≤ 10,000.

## Main result — and exactly what it is (and is not)

**Result.** Every density-sieve candidate N ≤ 10,000,000 (there are 20,661 of them) is excluded. Hence any covering system with distinct odd moduli > 1 must satisfy

$$\operatorname{lcm} > 10{,}000{,}000.$$

The exclusion is by explicit **exact-rational certificates** (Python `fractions`), each independently re-verified by a separate codebase; see the ledger below. **This 10⁷ bound is not formalised in Lean and carries no kernel certificate** — the Lean results cover only N ≤ 10,000 (next section) and must not be conflated with it.

| Range | Candidates | Conclusion | Evidence level |
|---|---|---|---|
| lcm ≤ 10,000 | 23 | all excluded | **Lean kernel certification** (phase-1 `lean945` + phase-3 `lean-batch`) |
| lcm ≤ 6,891,884 | 14,134 | all excluded | exact-rational CRT capacity certificates (levels 1–3) + independent re-verification |
| N = 6,891,885 (the breakpoint) | 1 | excluded | case-split + weighted-counting exact certificate + independent re-verification |
| (6,891,885, 10⁷] | 6,526 | all excluded | exact-rational certificates + independent re-verification |
| **lcm ≤ 10⁷ total** | **20,661** | **no odd distinct-moduli covering system** | certificate level (except ≤ 10,000, which is kernel-certified) |

How the bound was built. A folklore density obstruction forces any such lcm to be an odd "abundant-type" integer (Σ_{d|L, d>1} 1/d ≥ 1); the candidates are exactly those integers. Level 1 is the CRT capacity certificate of Mian–Siddique (Theorem 4.4 of arXiv:2607.25628); level 2 replaces the crude patch bound by the exact maximum intersection with the forced-uncovered set; level 3 enumerates per-prime local configurations over all prime powers. Levels 1–3 clear everything up to 6,891,884 and everything above the breakpoint up to 10⁷.

**The breakpoint, and how it fell.** Phase 2 proved that N = 6,891,885 = 3⁴·5·7·11·13·17 cannot be excluded inside the level-3 framework: its exact worst-case patch sum is 211973/209920 > 1, the per-prime ρ̄ relaxation is lossless on this instance, and all 511 forcing subfamilies were swept (details in `covering-system/进展-04.md`). The phase-3 certificate steps *outside* that framework in two moves:

1. **Case split by translation symmetry.** A translation t can be prescribed independently at each prime (CRT), so every used prime modulus can be normalised to class 0 simultaneously. Splitting on the set U ⊆ {3,5,7,11,13,17} of used primes gives 64 cases; the level-3 capacity computation closes 62. The two survivors are then split further using the residual translation freedom modulo 3, 9, 27, 81 (8 / 40 / 224 nodes), converging to exactly 40 "tower" branches in which the mod-3⁴ configuration is fully determined (the worst-case signature |A| = 41, g = (41,27,9,3,1)).
2. **Non-uniform weighted counting.** On each tower branch, product weights on the 41 points of the 3-part are found (proposed by an LP solver, *verified in exact rational arithmetic*) making the weighted capacity sum < 1: all 40 branches close, the worst weighted sum being 720707/737280 ≈ 0.9775, i.e. margin +16573/737280 ≈ +0.0225.

The certificate (`covering-system/results/sat_N6891885_certvariant.json`, produced by `sat6891885_certvariant.py`) was re-verified end-to-end by an independent bitmask implementation (`covering-system/verify-sat/`): every ρ table, all 64 stage-1 case sums, all 8/40/224 node sums of stages 2–4, and all 40 stage-5 weight sets agree verbatim (`all_checks_ok: true`); small-N controls show no false exclusions (N = 12, which does have a covering, is not excluded). The phase-2 framework-limit statement stands as a statement *about that framework*; the new certificate uses ingredients outside it.

**Independent verification (all phases).** Each phase's computation was re-checked by a separately written codebase sharing no code with the search pipeline: candidate lists recomputed from scratch with zero set difference (10,175 up to 5·10⁶; 10,486 in the new range of phase 2), and every recorded certificate recomputed with margins agreeing verbatim — phase 1: 10,211/10,211; phase 2 new range: level 2 10,486/10,486, level 3 12/12; phase 3 breakpoint: full agreement as above (100% throughout).

**SAT cross-check (undecided, not used).** A SAT encoding effort (E-INT encoding, `covering-system/sat6891885.py`, design notes in `sat6891885_encoding.md`) was validated on controls — N = 12 SAT with a verified covering, 45 and 105 UNSAT, 945 UNSAT in 1081 s, consistent with the earlier Boolean encoding — but the main run for 6,891,885 did not finish building its model within the allotted time and is **sealed as undecided** (status in `covering-system/results/sat_6891885_status.json`). No conclusion in this repository rests on it; it is retained only as a cross-check channel.

**Positioning — please read before citing.** Larger bounds have been *claimed* in unrefereed venues: a preprint posted on the Erdős Problems forum claims no lcm below **11,486,475**, and M. Schroeder's Zenodo preprints claim ω(L) ≥ 9, hence L ≥ 9.7×10⁹. Neither claim is peer-reviewed or, to our knowledge, independently verified. This result is presented as an independently re-checked per-candidate exact-rational exclusion — *not* as an unconditional record.

## Lean milestone: all 23 candidates ≤ 10,000 are kernel-certified

Separate from the certificate-level 10⁷ bound above, the small cases are now fully formalised:

- **N = 945** (phase 1): `covering-system/lean945/` in this repository. Main theorem `Cover945.no_odd_covering_lcm_dvd_945`, together with the general capacity-exclusion lemma (`capacity_exclusion`) of which the 945 case is an instantiation. This is an *independent re-proof*, not a first proof: Mian–Siddique (arXiv:2607.25628) already kernel-certified the exclusion of all candidates below 10⁴, including 945; its value here is the reusable general lemma and the independent implementation.
- **The other 22 candidates** (phase 3): `covering-system/lean-batch/` in this repository. The counting/capacity modules are verbatim ports of the 945 development (namespace `CoverBatch`); the general lemma `capacity_exclusion` is reused unchanged, and each candidate N gets one file `LeanBatch/Cert<N>.lean` with main theorem `CoverBatch.no_odd_covering_lcm_dvd_<N>` of the same shape. Certificate data (pool, forcing set T, margin) were re-derived and checked in exact rational arithmetic by `gen_certs.py` before generation (e.g. N = 1575: T = {3,5,7}, margin 136/1575; smallest margin: N = 3465, 5/231).

Acceptance evidence: after deleting `.lake/build`, a clean serial rebuild of all modules succeeds (9 min 58 s, `build-clean.log`); the independent check file `AxiomsCheck.lean` reports (`axioms.txt`) that **all 22 main theorems depend on exactly [propext, Classical.choice, Quot.sound]** — no `sorry`, no `admit`, no `native_decide` anywhere in the project. (Build note: build the modules serially; parallel `decide`-heavy builds can exhaust memory on small machines.)

Scope reminder: the Lean certification reaches lcm ≤ 10,000 only. Everything above 10,000 in this repository is exact-rational certificate level, not kernel-checked.

## Practice formalisations, batch 1 (lefttosolve)

`lefttosolve/` (merged in from the phase-1 repository) collects five groups of Lean proofs of **known results**, produced as exercises against problems listed on [lefttosolve.com](https://lefttosolve.com) (statements read from the public pages only; nothing was submitted there by this project):

1. The exact numerator of the Bernoulli number $B_{32}$ and $37 \mid (\mathrm{bernoulli}'\,32).\mathrm{num}$ — the key computation step behind "37 is irregular".
2. The finite instances of the right-hand side of Kummer's criterion for every regular prime $p < 37$ ($p \in \{5,7,11,13,17,19,23,29,31\}$).
3. Erdős problem 366, known witness $n = 8$ (a 3-full / 2-full adjacent pair statement).
4. Erdős problem 366, variant `three_two`: Golomb's witness $12167 = 23^3$.
5. A bounded negation variant of Erdős 366 `weaker`: no adjacent 3-full pair with first element in $1..200$ (proved by `native_decide`; uses `Lean.ofReduceBool`, as recorded in the sources).

An unfinished attempt at `¬IsRegularPrime 37` itself is included for the record (`lefttosolve/proj/LeftToSolve/RegularPrimes37Attempt.lean`); it contains `sorry` and is **not** a proof — Kummer's criterion is not in Mathlib. Full audit trail: `lefttosolve/选题单.md` and `lefttosolve/进展-L.md` (Chinese).

## Practice formalisations, batch 2 (lefttosolve)

`lefttosolve-batch2/` (carried over from phase 2) contains a second batch of Lean 4 exercises against problems listed on lefttosolve.com (statements and open-status read from the public pages/API only; nothing was submitted anywhere). Of five step-level targets attempted:

- **Completed (1):** `Green70.green_70.variants.five_visible`, step R1.H2 — every nonempty finite planar point set has a collinear 1-subset. Proof: `Batch2/Green70Step.lean`, theorem `green70_five_visible_R1_H2`; `#print axioms` = [propext, Classical.choice, Quot.sound] (independently re-checked). No `native_decide`, no `sorry`.
- **Attempt archived, not a proof:** `Erdos672.erdos_672.variants.oblath` (Obláth) — definitions ported and elaborated, proof route mapped (the remaining case reduces to x⁴+z⁴=2y⁴ and Fermat-style descent), but `Batch2/Erdos672Attempt.lean` contains `sorry` and is explicitly **not** counted as a result.
- Three further targets were analysed and not started, with reasons recorded; see `lefttosolve-batch2/进展-L2.md` for the full audit trail.

## How to reproduce

Requirements: Python 3 with `fractions` (standard library); `z3-solver` only for the optional SAT cross-checks. Lean projects need Lean 4.36.0 + Mathlib (`lake exe cache get`, then `lake build`).

```bash
cd covering-system
python3 search.py            # density sieve / candidate enumeration + verifier self-test
python3 crt_capacity.py      # level-1 certificates (reproduces the ≤10^4 exclusion)
python3 crt2_capacity.py     # level-2 certificates
python3 crt3_capacity.py     # level-3 certificates
python3 crt2_push.py         # push to 5·10^6 (writes results/*.jsonl)
python3 push10m.py           # phase-2 push to 10^7 (breakpoint left open there)
python3 sat6891885_certvariant.py   # phase-3 breakpoint certificate
cd verify5m && python3 vfy_certs.py   # independent re-check of the ≤5·10^6 certificates
cd ../verify10m && python3 vfy_certs10m.py  # independent re-check of the phase-2 range
cd ../verify-sat && python3 vfy_cert6891885.py  # independent re-check of the breakpoint certificate
```

Recorded outputs live in `covering-system/results/` (one JSON object per candidate: certificate family, margin as an exact fraction, verdict).

## Repository layout

| Path | Contents |
|---|---|
| `covering-system/crt*_capacity.py`, `crt2_push.py`, `push10m.py`, `crt3_pass10m.py` | certificate engines (levels 1–3) and batch drivers (phases 1–2) |
| `covering-system/search.py`, `crt_batch.py`, `crt_notes.md`, `命题与约束.md` | phase-1 density sieve / candidate enumeration, batch certificate runs, method notes and the formal problem statement with constraints C1–C8 (Chinese) |
| `covering-system/sat_search.py`, `cnf_search.py`, `sat_queue.py` | phase-1 SAT cross-check line (z3 pseudo-Boolean and CNF encodings; corroboration only, no conclusion rests on it) |
| `covering-system/crt3_flex.py`, `crt3x_exact.py`, `crt3x_sweep.py` | forcing-family subset sweep; exact worst-case computation behind the framework-limit result |
| `covering-system/sat6891885_certvariant.py` | phase-3 breakpoint certificate: translation-symmetry case split + weighted counting |
| `covering-system/sat6891885.py`, `sat6891885_encoding.md`, `workline1.md` | E-INT SAT encoding, design notes, phase-3 work log (SAT line sealed undecided) |
| `covering-system/results/` | per-candidate certificate records (jsonl/json), breakpoint certificate, SAT control results and run status, logs |
| `covering-system/verify5m/` | phase-1 independent re-verification code and report (`验证报告.md`) for the ≤ 5·10⁶ range |
| `covering-system/verify10m/` | independent re-verification code and summaries for the phase-2 range |
| `covering-system/verify-sat/` | independent re-verification of the breakpoint certificate |
| `covering-system/lean945/` | phase-1 Lean project kernel-certifying N = 945 (`axioms.txt`; report `进展-03A.md` inside) |
| `covering-system/lean-batch/` | Lean project certifying the 22 candidates ≠ 945 up to 10,000 (`axioms.txt`, `batch_status.md`, `gen_certs.py`) |
| `covering-system/进展-01.md`, `进展-02.md`, `进展-03B.md`, `进展-04.md`, `进展-05.md` | full progress reports for phases 1–3 (Chinese; the phase-3A Lean report is `lean945/进展-03A.md`) |
| `lefttosolve/` | practice batch 1 Lean project (`proj/`, sources only), `选题单.md` selection audit and `进展-L.md` full report (Chinese) |
| `lefttosolve-batch2/` | practice batch 2 Lean project (sources only), `进展-L2.md` full report (Chinese) |

This repository is self-contained: the phase-1 materials (the original sieve/SAT scripts, `lean945/`, `verify5m/` sources, the ≤ 5·10⁶ certificate records, and progress reports 01–03B) have been merged in, and the phase-2/3 drivers import the level-1/2/3 engines included here, so the full 10⁷ computation and every verification step can be reproduced from this repository alone.

## License

MIT (see `LICENSE`). Practice-line statements originate from google-deepmind/formal-conjectures via lefttosolve.com; the proofs here are original to this repository.

---

# 奇数覆盖系 · 累计发布（一至三期）：精确有理数证书排除至 lcm > 10,000,000；≤10000 的 23 个候选全部获 Lean 内核认证

**作者：** DG-Industry 与 Muse-Zarcy

本仓库是奇数覆盖系项目（Erdős–Selfridge 猜想，Erdős 问题 #7：不存在模互异、奇、且 >1 的覆盖系）的累计发布。**本仓为累计合并版：原第一期仓库（odd-covering-bound-5m）的内容已全部并入本仓，本仓自包含、含三期全部材料**——包括一期的 `lean945` 项目、`verify5m/` 独立复核、500 万阶段的证书记录与进展报告、练手线第一批。第一期排除了全部 lcm 候选 ≤ 5,000,000 并在 Lean 中内核认证了 N = 945 一例；第二期把无缝下界推到 6,891,884，并证明剩余断点 N = 6,891,885 是当时证书框架的上限；第三期用新方法攻克断点，并补齐 ≤10000 全部候选的 Lean 认证。

## 主结果——及其确切定位

**结果。** ≤ 10,000,000 的密度筛候选共 20,661 个，现已全部排除。故任何模互异、奇、>1 的覆盖系必有

$$\operatorname{lcm} > 10{,}000{,}000.$$

排除依据是显式的**精确有理数证书**（Python `fractions`），且每条都由独立代码复核（总账见下表）。**这条 10⁷ 下界不是 Lean 形式化、无内核证书**——Lean 结果只覆盖 N ≤ 10,000（见下一节），两者不得混同。

| 范围 | 候选数 | 结论 | 证据等级 |
|---|---|---|---|
| lcm ≤ 10000 | 23 | 全部排除 | **Lean 内核认证**（一期 `lean945` + 三期 `lean-batch`） |
| lcm ≤ 6,891,884 | 14,134 | 全部排除 | 精确有理数 CRT 容量证书（一至三级）+ 独立复核 |
| N = 6,891,885（断点） | 1 | 排除 | 分情形 + 加权计数精确证书 + 独立复核 |
| (6,891,885, 10⁷] | 6,526 | 全部排除 | 精确有理数证书 + 独立复核 |
| **lcm ≤ 10⁷ 合计** | **20,661** | **无奇互异模覆盖系** | 证书级（≤10000 部分为内核认证） |

下界的构造：由熟知的密度障碍，任何此类 lcm 必为奇的「丰数型」整数（Σ_{d|L, d>1} 1/d ≥ 1），候选恰为这类整数。一级是 Mian–Siddique 的 CRT 容量证书（arXiv:2607.25628 定理 4.4）；二级把粗糙的 patch 上界换成与强迫未覆盖集的精确最大交；三级对全部素幂逐素数枚举局部构型。一至三级清掉 6,891,884 以下全部候选与断点以上直至 10⁷ 的全部候选。

**断点及其攻克。** 第二期已证明 N = 6,891,885 = 3⁴·5·7·11·13·17 在三级框架内不可排除：其精确最坏 patch 和为 211973/209920 > 1，逐素数 ρ̄ 松弛在此例上零亏损，强迫族全部 511 个子集亦已扫尽（详见 `covering-system/进展-04.md`）。三期证书走出该框架，用了两步：

1. **平移对称性分情形。** 平移量 t 在各素数处的剩余可由 CRT 独立指定，故每个被用的素数模可同时规范到类 0。按被用素数集 U ⊆ {3,5,7,11,13,17} 分 64 情形，三级容量计算关闭 62 个；余下 2 个再用模 3、9、27、81 的剩余平移自由度逐级规范（节点数 8 / 40 / 224），收敛到恰好 40 个「塔」分支——模 3⁴ 的构型被完全确定（最坏签名 |A| = 41，g = (41,27,9,3,1)）。
2. **非均匀加权计数。** 对每个塔分支，在 3-部分的 41 个点上求乘积权重（由 LP 求解器提出、由精确有理数复算判定）使加权容量和 < 1：40 个分支全关，最差加权和为 720707/737280 ≈ 0.9775，即 margin +16573/737280 ≈ +0.0225。

证书（`covering-system/results/sat_N6891885_certvariant.json`，由 `sat6891885_certvariant.py` 生成）已由独立的位掩码实现全程复核（`covering-system/verify-sat/`）：ρ 表、阶段 1 全部 64 个情形和、阶段 2–4 全部 8/40/224 个节点和、阶段 5 全部 40 组权重均与证书逐字一致（`all_checks_ok: true`）；小 N 对照无误杀（N = 12 确有经典覆盖，未被排除）。第二期的框架上限结论作为「关于该框架」的结论依然成立；新证书用的正是框架之外的成分。

**独立复核（三期汇总）。** 每期的计算都由与搜索管线零代码共享的另一套代码复核：候选列表从头重算、集合差为零（≤5·10⁶ 恰 10,175 个；二期新区间恰 10,486 个）；全部已记录证书逐条复算、margin 逐字一致——一期 10,211/10,211；二期新区间二级 10,486/10,486、三级 12/12；三期断点如上全过（全程 100%）。

**SAT 互校验线（未决，不作依据）。** SAT 编码工作（E-INT 编码 `covering-system/sat6891885.py`，设计说明 `sat6891885_encoding.md`）已在对照例上验证——N = 12 为 SAT 且解经核验为真覆盖，45、105 为 UNSAT，945 为 UNSAT（1081 秒，与早期布尔编码的已知结果一致）——但 6,891,885 的主跑在时限内未建完模，**按未决封存**（状态见 `covering-system/results/sat_6891885_status.json`）。本仓库没有任何结论依赖它；保留它仅作互校验通道。

**定位——引用前请读。** 已有更大的未评审声称：erdosproblems 论坛预印本声称排到 **11,486,475**；Schroeder 的 Zenodo 预印本声称 ω(L)≥9 从而 lcm ≥ 9.7×10⁹。两者均未经同行评审、据我们所知亦未经独立复核。本结果的定位是「经独立复核的精确有理数逐候选排除」，**不是**无条件纪录。

## Lean 里程碑：≤10000 的 23 个候选全部获内核认证

与上面的证书级 10⁷ 下界分开：小情形现已全部形式化：

- **N = 945**（一期）：本仓库 `covering-system/lean945/`。主定理 `Cover945.no_odd_covering_lcm_dvd_945`，并附一般容量排除引理 `capacity_exclusion`（945 为其一代入）。归属说明：这是**独立复证**而非首创——Mian–Siddique（arXiv:2607.25628）已对 10⁴ 以下全部候选（含 945）给出内核认证；本工作的价值在可复用的一般引理与独立实现。
- **其余 22 个候选**（三期）：本仓库 `covering-system/lean-batch/`。计数/容量模块为 945 开发的逐字移植（命名空间 `CoverBatch`），一般引理 `capacity_exclusion` 原样复用；每个候选 N 一个文件 `LeanBatch/Cert<N>.lean`，主定理 `CoverBatch.no_odd_covering_lcm_dvd_<N>`，陈述与 945 版同构。证书数据（池、强迫集 T、margin）在生成前由 `gen_certs.py` 以精确有理数逐 N 复核（如 N = 1575：T = {3,5,7}、margin 136/1575；最小 margin 为 N = 3465 的 5/231）。

验收证据：删 `.lake/build` 后逐模块串行从零构建全通（9 分 58 秒，`build-clean.log`）；独立核查文件 `AxiomsCheck.lean` 的输出（`axioms.txt`）显示 **22 条主定理全部恰依赖 [propext, Classical.choice, Quot.sound]**；全项目无 sorry/admit/native_decide。（构建提示：请逐模块串行构建；`decide` 密集型模块并行构建在小内存机器上可能被 OOM 杀。）

范围提醒：Lean 认证只到 lcm ≤ 10,000；本仓库 10000 以上的全部内容均为精确有理数证书级，非内核认证。

## 练手线第一批（lefttosolve）

`lefttosolve/`（自一期仓库并入）收录 5 组**已知结果**的 Lean 证明，题目取自 [lefttosolve.com](https://lefttosolve.com) 的公开页面（仅读取陈述；本项目未向该站提交过任何内容）：

1. Bernoulli 数 $B_{32}$ 分子的精确值及 $37 \mid (\mathrm{bernoulli}'\,32).\mathrm{num}$——「37 是最小不正则素数」的关键计算步；
2. Kummer 判则右边对全部正则素数 $p<37$（$p\in\{5,7,11,13,17,19,23,29,31\}$）的有限核验实例；
3. Erdős 366 题已知见证 $n=8$；
4. Erdős 366 变体 `three_two`：Golomb 见证 $12167=23^3$；
5. Erdős 366 变体 `weaker` 的有界否定版：首元在 $1..200$ 内无相邻 3-full 对（以 `native_decide` 证明，引入 `Lean.ofReduceBool`，源码中已注明）。

另附 `¬IsRegularPrime 37` 本体的未完成尝试（`lefttosolve/proj/LeftToSolve/RegularPrimes37Attempt.lean`，含 `sorry`，**不是**证明——Kummer 判则不在 Mathlib 中），仅作记录。完整审计见 `lefttosolve/选题单.md` 与 `lefttosolve/进展-L.md`。

## 练手线第二批（lefttosolve）

`lefttosolve-batch2/`（沿第二期）为针对 lefttosolve.com 题目（仅从公开页面/API 读取陈述与开放状态，未向任何站点提交任何内容）的第二批 Lean 4 练习。5 个步骤级目标的结果：

- **完成（1 道）：** `Green70.green_70.variants.five_visible` 步骤 R1.H2——任一非空有限平面点集含共线 1 元子集。证明在 `Batch2/Green70Step.lean`，定理 `green70_five_visible_R1_H2`；`#print axioms` = [propext, Classical.choice, Quot.sound]（经独立复跑核验）。无 native_decide、无 sorry。
- **留档尝试，非证明：** `Erdos672.erdos_672.variants.oblath`（Obláth）——定义已按上游移植并 elaborate、路线已摸清（剩余情形归约到 x⁴+z⁴=2y⁴ 与 Fermat 式无穷递降），但文件 `Batch2/Erdos672Attempt.lean` 含 `sorry`，明确不计入成果。
- 另 3 个目标经分析未立项，理由留档；完整审计记录见 `lefttosolve-batch2/进展-L2.md`。

## 如何复算

环境：Python 3（`fractions` 为标准库）；SAT 互校验线另需 `z3-solver`。Lean 项目需 Lean 4.36.0 + Mathlib（先 `lake exe cache get` 再 `lake build`）。命令清单见上文 “How to reproduce”；已记录的输出在 `covering-system/results/`（每个候选一条 JSON：证书族、精确分数 margin、结论）。

## 目录说明

见上文表格。本仓自包含：一期材料（原始筛法/SAT 脚本、`lean945/`、`verify5m/` 源码、≤5·10⁶ 的证书记录、进展-01 至 03B、练手线第一批 `lefttosolve/`）已全部并入，二、三期驱动所依赖的一至三级证书引擎亦在本仓内，故 10⁷ 的全部计算与每一步复核都可仅凭本仓库复现。

## 许可证

MIT（见 `LICENSE`）。练手线题面源自 google-deepmind/formal-conjectures（经 lefttosolve.com 转引），证明为本仓库原创。
