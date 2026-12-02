# MANIFEST — release-update-9 打包清单

*English summary: every file in this package, its line count, its source path in the working tree (`07-lonely-runner/`), and a one-line description. Files marked 【核查块】 are kernel-`decide` check blocks: many small theorems of identical shape, split across files so builds stay serial-safe — their bulk is check data, not proof text. All files were copied verbatim; md5 reconciliation against the working tree passed for all 178 copied files (see `lonely-runner/BUILD-CHECK.md`).*

包内文件：Lean 源 125 个 + 进展报告 53 个 + README 两份 + 本清单一份；其中【核查块】27 个；Lean 源总行数 42380。

## Lean 源文件

| 包内路径 | 行数 | 来源（工作区） | 说明 |
|---|---|---|---|
| `lonely-runner/LonelyRunner/Counting.lean` | 862 | `07-lonely-runner/LonelyRunner/Counting.lean` | k=3 计数层：阈值 1/4 坏条件的整数形式与模纤维计数 |
| `lonely-runner/LonelyRunner/F17.lean` | 1167 | `07-lonely-runner/LonelyRunner/F17.lean` | k=3 收官组装：坏图样纤维分析与 H2_3 无条件关闭（M6，主文件） |
| `lonely-runner/LonelyRunner/H23.lean` | 600 | `07-lonely-runner/LonelyRunner/H23.lean` | k=3 模提升引理：x % (4W) 由 x % (2W) 决定（至多差 2W） |
| `lonely-runner/LonelyRunner/Infra.lean` | 210 | `07-lonely-runner/LonelyRunner/Infra.lean` | 基础设施封装：整体 gcd 整除每个速度等通用引理 |
| `lonely-runner/LonelyRunner/K4.lean` | 613 | `07-lonely-runner/LonelyRunner/K4.lean` | k=4 骨架：N=5 坏条件、BadF5/Bset5/e5Of、K4FailEq 与 core_lonely5 骨架 |
| `lonely-runner/LonelyRunner/K4Bad2.lean` | 250 | `07-lonely-runner/LonelyRunner/K4Bad2.lean` | K4-1d-B 关闭（偶 W 版）：偶 W、2-FC 覆盖的坏点计数论证（M29 验证席修正后版） |
| `lonely-runner/LonelyRunner/K4Band.lean` | 728 | `07-lonely-runner/LonelyRunner/K4Band.lean` | 图样类计数 cnt'(c)：坏集在 mod 5 类内的分布 |
| `lonely-runner/LonelyRunner/K4Check.lean` | 266 | `07-lonely-runner/LonelyRunner/K4Check.lean` | 【核查块】G5 网格点对三名速度剩余类的有限核查构件 |
| `lonely-runner/LonelyRunner/K4Class.lean` | 308 | `07-lonely-runner/LonelyRunner/K4Class.lean` | 深模式刻画：W' = 5 模式坏集的形状 |
| `lonely-runner/LonelyRunner/K4ClassA.lean` | 258 | `07-lonely-runner/LonelyRunner/K4ClassA.lean` | A 类算术形式化（16 定理库存）：5∣W' 时图样基数闭式 |
| `lonely-runner/LonelyRunner/K4ClassCnt.lean` | 372 | `07-lonely-runner/LonelyRunner/K4ClassCnt.lean` | A 类计数强制半关闭：类计数缩放 cnt = g·pcnt、excess-zero ⟹ 精确铺砌 |
| `lonely-runner/LonelyRunner/K4Classif.lean` | 688 | `07-lonely-runner/LonelyRunner/K4Classif.lean` | 好区引理与约化覆盖对分类（定理 T′：2-FC 覆盖 ⟹ t = 0） |
| `lonely-runner/LonelyRunner/K4Close105.lean` | 44 | `07-lonely-runner/LonelyRunner/K4Close105.lean` | W₀ = 105 逐杀手类型表（签名族层型数据） |
| `lonely-runner/LonelyRunner/K4Close11.lean` | 29 | `07-lonely-runner/LonelyRunner/K4Close11.lean` | 【核查块】W₀ = 11 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close13.lean` | 29 | `07-lonely-runner/LonelyRunner/K4Close13.lean` | 【核查块】W₀ = 13 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close14.lean` | 29 | `07-lonely-runner/LonelyRunner/K4Close14.lean` | 【核查块】W₀ = 14 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close16.lean` | 34 | `07-lonely-runner/LonelyRunner/K4Close16.lean` | 【核查块】W₀ = 16 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close20.lean` | 29 | `07-lonely-runner/LonelyRunner/K4Close20.lean` | 【核查块】W₀ = 20 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close25.lean` | 29 | `07-lonely-runner/LonelyRunner/K4Close25.lean` | 【核查块】W₀ = 25 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close2pSmall.lean` | 190 | `07-lonely-runner/LonelyRunner/K4Close2pSmall.lean` | W = 22 逐杀手类型表（q = 11 截面，2P 小层） |
| `lonely-runner/LonelyRunner/K4Close30.lean` | 32 | `07-lonely-runner/LonelyRunner/K4Close30.lean` | 【核查块】W₀ = 30 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close35.lean` | 30 | `07-lonely-runner/LonelyRunner/K4Close35.lean` | 【核查块】W₀ = 35 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close40.lean` | 32 | `07-lonely-runner/LonelyRunner/K4Close40.lean` | 【核查块】W₀ = 40 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close40C.lean` | 69 | `07-lonely-runner/LonelyRunner/K4Close40C.lean` | W₀ = 40 逐杀手类型表（单截面版） |
| `lonely-runner/LonelyRunner/K4Close50.lean` | 32 | `07-lonely-runner/LonelyRunner/K4Close50.lean` | 【核查块】W₀ = 50 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close50C.lean` | 68 | `07-lonely-runner/LonelyRunner/K4Close50C.lean` | W₀ = 50 逐杀手类型表（单截面版） |
| `lonely-runner/LonelyRunner/K4Close60.lean` | 44 | `07-lonely-runner/LonelyRunner/K4Close60.lean` | W₀ = 60 逐杀手类型表（单层关闭的型数据） |
| `lonely-runner/LonelyRunner/K4Close9.lean` | 29 | `07-lonely-runner/LonelyRunner/K4Close9.lean` | 【核查块】W₀ = 9 代表元全量 Bool 核查（内核 decide） |
| `lonely-runner/LonelyRunner/K4Close90.lean` | 44 | `07-lonely-runner/LonelyRunner/K4Close90.lean` | W₀ = 90 逐杀手类型表（单层关闭的型数据） |
| `lonely-runner/LonelyRunner/K4Closed.lean` | 458 | `07-lonely-runner/LonelyRunner/K4Closed.lean` | 关闭层辅助：奇数计数等基础引理 |
| `lonely-runner/LonelyRunner/K4Deep.lean` | 116 | `07-lonely-runner/LonelyRunner/K4Deep.lean` | 深缺陷杀手（W' = 5、e5Of = −5）的坏集基数恰为 W/5 |
| `lonely-runner/LonelyRunner/K4Descent.lean` | 449 | `07-lonely-runner/LonelyRunner/K4Descent.lean` | 截面下降机：不交覆盖沿任意奇因子下降、本原性保持；素数 p > 15 无本原不交覆盖 |
| `lonely-runner/LonelyRunner/K4Disj.lean` | 399 | `07-lonely-runner/LonelyRunner/K4Disj.lean` | 纤维划分和：5∣W 时坏集被 W/5 条纤维划分 |
| `lonely-runner/LonelyRunner/K4Even.lean` | 679 | `07-lonely-runner/LonelyRunner/K4Even.lean` | 纤维缺陷量 S(a) 与核心等价 (★) ⟺ 4∣R；纤维形 K4-1d-F；20∣W 一向蕴含 |
| `lonely-runner/LonelyRunner/K4FC0.lean` | 416 | `07-lonely-runner/LonelyRunner/K4FC0.lean` | FC0 层塌缩：(★) ⟺ S ≡ W/5 (mod 4)（残差 K4-1d-FC0 的提出处） |
| `lonely-runner/LonelyRunner/K4FC0Close.lean` | 373 | `07-lonely-runner/LonelyRunner/K4FC0Close.lean` | 20-影子点论证证明 K4-1d-FC0：FC0 层整体关闭（M26） |
| `lonely-runner/LonelyRunner/K4Fiber.lean` | 810 | `07-lonely-runner/LonelyRunner/K4Fiber.lean` | 模 5 纤维机器与 K4-1c 步定理：不交 ⟺ 缺陷和 = W、交叠 ⟹ ≥ W + 25 |
| `lonely-runner/LonelyRunner/K4G5.lean` | 382 | `07-lonely-runner/LonelyRunner/K4G5.lean` | G5 救援层：badG5 定义、单位纤维基数闭式与救援桥 exists_lonely_of_badG5_union_lt |
| `lonely-runner/LonelyRunner/K4G5Diag.lean` | 549 | `07-lonely-runner/LonelyRunner/K4G5Diag.lean` | K4_2b_R 收窄为 K4_2b_R2：对角子族关闭、β 条件显式形与组装 |
| `lonely-runner/LonelyRunner/K4G5Fib.lean` | 760 | `07-lonely-runner/LonelyRunner/K4G5Fib.lean` | G5 纤维机器：纤维恒等式、逐纤维基数闭式、并集界 |∪badG5| ≤ 4W、公共坏点机制 |
| `lonely-runner/LonelyRunner/K4G5Gen.lean` | 347 | `07-lonely-runner/LonelyRunner/K4G5Gen.lean` | badG5 一般基数闭式 badG5_card_general（K4-2a 关闭）：缩放计数引理 card_scaled_min_le |
| `lonely-runner/LonelyRunner/K4Half.lean` | 295 | `07-lonely-runner/LonelyRunner/K4Half.lean` | 半程平移不变性（W 偶、v 偶） |
| `lonely-runner/LonelyRunner/K4Inf.lean` | 738 | `07-lonely-runner/LonelyRunner/K4Inf.lean` | badCond5 的同倍缩放引理群 |
| `lonely-runner/LonelyRunner/K4Lift.lean` | 1255 | `07-lonely-runner/LonelyRunner/K4Lift.lean` | 周期提升引理：BadF5 在 (W, v) ↦ (kW, kv) 下的成员等价 |
| `lonely-runner/LonelyRunner/K4Main.lean` | 650 | `07-lonely-runner/LonelyRunner/K4Main.lean` | 约化坏图样 Bset5 的坐标版与 badF5_card_eq 组装件 |
| `lonely-runner/LonelyRunner/K4Mix.lean` | 891 | `07-lonely-runner/LonelyRunner/K4Mix.lean` | 小均匀型全表（混合行放电的型数据） |
| `lonely-runner/LonelyRunner/K4NN.lean` | 673 | `07-lonely-runner/LonelyRunner/K4NN.lean` | Bpat5 只依赖 v' mod 2W'（剩余同余） |
| `lonely-runner/LonelyRunner/K4Odd.lean` | 272 | `07-lonely-runner/LonelyRunner/K4Odd.lean` | 杀手奇偶指标定义与基础引理 |
| `lonely-runner/LonelyRunner/K4Odd2.lean` | 479 | `07-lonely-runner/LonelyRunner/K4Odd2.lean` | 半线坏点数：对径层计数 |
| `lonely-runner/LonelyRunner/K4OneFC.lean` | 167 | `07-lonely-runner/LonelyRunner/K4OneFC.lean` | 1-FC 不可覆盖（1-FC 层关闭构件，M27） |
| `lonely-runner/LonelyRunner/K4PC.lean` | 338 | `07-lonely-runner/LonelyRunner/K4PC.lean` | 支 (iii) P-C 组装：prim_descent_to_layer 与 pc_assembled（M33） |
| `lonely-runner/LonelyRunner/K4Parity.lean` | 154 | `07-lonely-runner/LonelyRunner/K4Parity.lean` | 反射 s ↦ M − s 保持 badCond5（对径对称基础） |
| `lonely-runner/LonelyRunner/K4Pow2.lean` | 315 | `07-lonely-runner/LonelyRunner/K4Pow2.lean` | 2-进估值筛关闭 V2 族：W₀ = 2^a·d（a ≥ 4）无本原不交覆盖（M32） |
| `lonely-runner/LonelyRunner/K4Prim.lean` | 322 | `07-lonely-runner/LonelyRunner/K4Prim.lean` | 类 C（截面类）基础定义与引理 |
| `lonely-runner/LonelyRunner/K4Rigid.lean` | 524 | `07-lonely-runner/LonelyRunner/K4Rigid.lean` | ±1 型奇杀手的 Z₅ 图样刚性 {0, 4} |
| `lonely-runner/LonelyRunner/K4Sect.lean` | 643 | `07-lonely-runner/LonelyRunner/K4Sect.lean` | p-截面机器：截面恒等式、型机与 C-精确本原幸存层关闭 {15,30,60,90,105} |
| `lonely-runner/LonelyRunner/K4TwoFC.lean` | 276 | `07-lonely-runner/LonelyRunner/K4TwoFC.lean` | 2-FC 缺陷和恒等式与残差二分 K4-1d-T / K4-1d-B、下降引理 |
| `lonely-runner/LonelyRunner/K4TwoP.lean` | 391 | `07-lonely-runner/LonelyRunner/K4TwoP.lean` | 层 2p（p 素数）杀手 gcd 的四种取值分类 |
| `lonely-runner/LonelyRunner/K4Types.lean` | 299 | `07-lonely-runner/LonelyRunner/K4Types.lean` | 图样反射与型机基础 |
| `lonely-runner/LonelyRunner/K4TypesQ.lean` | 104 | `07-lonely-runner/LonelyRunner/K4TypesQ.lean` | 单截面逐杀手类型机（H40/H50/2P 关闭构件，M31） |
| `lonely-runner/LonelyRunner/K4V10.lean` | 389 | `07-lonely-runner/LonelyRunner/K4V10.lean` | 主定理 v10：支 (iii) 约化至 K4-4c-P |
| `lonely-runner/LonelyRunner/K4V11.lean` | 349 | `07-lonely-runner/LonelyRunner/K4V11.lean` | 主定理 v11：支 (ii) 的 FC0 层整体关闭入主定理 |
| `lonely-runner/LonelyRunner/K4V12.lean` | 407 | `07-lonely-runner/LonelyRunner/K4V12.lean` | 主定理 v12：支 (ii) 的 1-FC 层关闭入主定理 |
| `lonely-runner/LonelyRunner/K4V13.lean` | 607 | `07-lonely-runner/LonelyRunner/K4V13.lean` | 主定理 v13：定理 T′ 与偶 W 形 B 关闭后支 (ii) 整体关闭 |
| `lonely-runner/LonelyRunner/K4V13Route.lean` | 244 | `07-lonely-runner/LonelyRunner/K4V13Route.lean` | 残差覆盖 v12 ⟹ v13（正确形状）：修复 v13 路由中 h12 类型漏 (ii-d) 的登记缺陷 |
| `lonely-runner/LonelyRunner/K4V14.lean` | 467 | `07-lonely-runner/LonelyRunner/K4V14.lean` | 主定理 v14（当前版）：支 (iii) 正式关闭入主定理；残差 = 支 (i) K4-1g 家族 + D9/G5 救援缺口（见 README） |
| `lonely-runner/LonelyRunner/K4V2.lean` | 235 | `07-lonely-runner/LonelyRunner/K4V2.lean` | 主定理版本链 v2：锚与三杀手的四种构型分案 |
| `lonely-runner/LonelyRunner/K4V3.lean` | 75 | `07-lonely-runner/LonelyRunner/K4V3.lean` | 主定理 v3：W 偶间隙放电 |
| `lonely-runner/LonelyRunner/K4V4.lean` | 91 | `07-lonely-runner/LonelyRunner/K4V4.lean` | 主定理 v4：W 奇间隙放电 |
| `lonely-runner/LonelyRunner/K4V5.lean` | 408 | `07-lonely-runner/LonelyRunner/K4V5.lean` | 主定理 v5：混合行匹配放电（深缺陷 + 均匀型） |
| `lonely-runner/LonelyRunner/K4V6.lean` | 217 | `07-lonely-runner/LonelyRunner/K4V6.lean` | 主定理 v6：开放族放电 |
| `lonely-runner/LonelyRunner/K4V7.lean` | 194 | `07-lonely-runner/LonelyRunner/K4V7.lean` | 主定理 v7 构件：被 5 整除的非锚速度严格小于锚值 |
| `lonely-runner/LonelyRunner/K4V8.lean` | 324 | `07-lonely-runner/LonelyRunner/K4V8.lean` | 主定理 v8 构件：(N,N) 公共因子整除全体 gcd |
| `lonely-runner/LonelyRunner/K4V9.lean` | 215 | `07-lonely-runner/LonelyRunner/K4V9.lean` | 主定理 v9：支 (i) 二阶收窄 |
| `lonely-runner/LonelyRunner/K5.lean` | 1064 | `07-lonely-runner/LonelyRunner/K5.lean` | k=5 骨架：N=6 坏条件、BadF6/Bset6/e6Of、K5FailEq、core_lonely6 与条件组装 h2_5_of_gapfree |
| `lonely-runner/LonelyRunner/K5Affine.lean` | 555 | `07-lonely-runner/LonelyRunner/K5Affine.lean` | 仿射计数引理 K5AffineCount6 无条件证明（S' 链的工具环，M46） |
| `lonely-runner/LonelyRunner/K5B1.lean` | 294 | `07-lonely-runner/LonelyRunner/K5B1.lean` | B1 组装放电：W=6 覆盖构型（正性 + 锚极大性）必有孤独点 w6_lonely_of_fail6（M49） |
| `lonely-runner/LonelyRunner/K5B1C1.lean` | 24 | `07-lonely-runner/LonelyRunner/K5B1C1.lean` | 【核查块】B1 核查分块 1（W=6，checkB1 分片） |
| `lonely-runner/LonelyRunner/K5B1C2.lean` | 23 | `07-lonely-runner/LonelyRunner/K5B1C2.lean` | 【核查块】B1 核查分块 2（W=6，checkB1 分片） |
| `lonely-runner/LonelyRunner/K5B1C3.lean` | 23 | `07-lonely-runner/LonelyRunner/K5B1C3.lean` | 【核查块】B1 核查分块 3（W=6，checkB1 分片） |
| `lonely-runner/LonelyRunner/K5B1Def.lean` | 49 | `07-lonely-runner/LonelyRunner/K5B1Def.lean` | W = 6 坏性的 Bool 读法（供内核 decide 核查的定义层） |
| `lonely-runner/LonelyRunner/K5Balanced.lean` | 434 | `07-lonely-runner/LonelyRunner/K5Balanced.lean` | 平衡型 (0,4,0) 定形、一般下降引理与截面记账恒等式；残差 K5OvBalancedDescent 逐字立项（M53） |
| `lonely-runner/LonelyRunner/K5Class.lean` | 534 | `07-lonely-runner/LonelyRunner/K5Class.lean` | e6Of 全表（奇/偶表）、值域界与 mod-3 同余；F13 移植：成对/三重/四重交的 gcd 量子（M40） |
| `lonely-runner/LonelyRunner/K5Disj.lean` | 676 | `07-lonely-runner/LonelyRunner/K5Disj.lean` | 不交层型分类 disjoint_fail_product_cases：乘积四元组落入 S/D/T/M/N 五族（19 支）（M43） |
| `lonely-runner/LonelyRunner/K5G6.lean` | 865 | `07-lonely-runner/LonelyRunner/K5G6.lean` | G6 救援层：badG6 一般基数闭式、救援桥 exists_lonely_of_badG6_union_lt、W=6 模态类放电 w6_modal_lonely（M42） |
| `lonely-runner/LonelyRunner/K5G6Fib.lean` | 334 | `07-lonely-runner/LonelyRunner/K5G6Fib.lean` | G6 纤维机器（N=6）：纤维 β/σ 判据、纤维分解与并集界 |∪badG6| ≤ 5W（M45） |
| `lonely-runner/LonelyRunner/K5Ov.lean` | 290 | `07-lonely-runner/LonelyRunner/K5Ov.lean` | 交叠层骨架：ovX6 记号层、容斥恒等式、五分支 Prop 与 fail_cases_v1（M48） |
| `lonely-runner/LonelyRunner/K5Ov12.lean` | 586 | `07-lonely-runner/LonelyRunner/K5Ov12.lean` | B2/B4 的 W=12 子层组装放电 quad12_lonely_of_fail12 / paircarr12_lonely_of_fail12（M51） |
| `lonely-runner/LonelyRunner/K5Ov12Bridge.lean` | 136 | `07-lonely-runner/LonelyRunner/K5Ov12Bridge.lean` | 桥引理：载体 ⟺ 坏集为空（carrier_iff_badF6_empty，一般 W）等 |
| `lonely-runner/LonelyRunner/K5Ov12Def.lean` | 80 | `07-lonely-runner/LonelyRunner/K5Ov12Def.lean` | W=12 核查好性定义（B2/B4 共用） |
| `lonely-runner/LonelyRunner/K5Ov12PC1.lean` | 39 | `07-lonely-runner/LonelyRunner/K5Ov12PC1.lean` | 【核查块】B4（纯两两+载体）W=12 类型核查分块 1（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Ov12PC2.lean` | 39 | `07-lonely-runner/LonelyRunner/K5Ov12PC2.lean` | 【核查块】B4（纯两两+载体）W=12 类型核查分块 2（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Ov12PC3.lean` | 39 | `07-lonely-runner/LonelyRunner/K5Ov12PC3.lean` | 【核查块】B4（纯两两+载体）W=12 类型核查分块 3（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Ov12PC4.lean` | 36 | `07-lonely-runner/LonelyRunner/K5Ov12PC4.lean` | 【核查块】B4（纯两两+载体）W=12 类型核查分块 4（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Ov12QC1.lean` | 39 | `07-lonely-runner/LonelyRunner/K5Ov12QC1.lean` | 【核查块】B2（四重）W=12 类型核查分块 1（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Ov12QC2.lean` | 39 | `07-lonely-runner/LonelyRunner/K5Ov12QC2.lean` | 【核查块】B2（四重）W=12 类型核查分块 2（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Ov12QC3.lean` | 39 | `07-lonely-runner/LonelyRunner/K5Ov12QC3.lean` | 【核查块】B2（四重）W=12 类型核查分块 3（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Ov12QC4.lean` | 36 | `07-lonely-runner/LonelyRunner/K5Ov12QC4.lean` | 【核查块】B2（四重）W=12 类型核查分块 4（单代表元定理） |
| `lonely-runner/LonelyRunner/K5PinD.lean` | 816 | `07-lonely-runner/LonelyRunner/K5PinD.lean` | D' 钉 W：d_type_form（W = 12k 且 k 整除全体速度）+ W=12 有限核查 checkD12 + 缩放组装，K5RescueD' 无条件成立（M47） |
| `lonely-runner/LonelyRunner/K5PrimN.lean` | 1738 | `07-lonely-runner/LonelyRunner/K5PrimN.lean` | N' 本原性排除：N 面 + 本原性 ⟹ False（装配口径空虚放电）（M47） |
| `lonely-runner/LonelyRunner/K5Rescue.lean` | 192 | `07-lonely-runner/LonelyRunner/K5Rescue.lean` | S 族残差审计：原 K5RescueS 形式化证伪 not_K5RescueS、修正版 K5RescueS' 登记与放电接线（M44） |
| `lonely-runner/LonelyRunner/K5RescueAudit.lean` | 400 | `07-lonely-runner/LonelyRunner/K5RescueAudit.lean` | T/D/M/N 四族残差审计：T/D/M 原残差证伪、修正版登记接线、K5RescueT' 无条件证明（M45） |
| `lonely-runner/LonelyRunner/K5Scale.lean` | 793 | `07-lonely-runner/LonelyRunner/K5Scale.lean` | 图样周期/缩放引理全量（26 定理）：逐点周期、各基数缩放、三条 W≥18 残差的 prim∧core 约化（M52） |
| `lonely-runner/LonelyRunner/K5Sect.lean` | 229 | `07-lonely-runner/LonelyRunner/K5Sect.lean` | 截面-3 机器：主恒等式 badF6_inter_classP_three_card 与成对交/并集截面下降推论（M49） |
| `lonely-runner/LonelyRunner/K5Tri12.lean` | 432 | `07-lonely-runner/LonelyRunner/K5Tri12.lean` | B3 的 W=12 子层组装放电 tri12_lonely_of_fail12（31 型 × 29,791 类型四元组）（M50） |
| `lonely-runner/LonelyRunner/K5Tri12Bridge.lean` | 288 | `07-lonely-runner/LonelyRunner/K5Tri12Bridge.lean` | 桥引理：Bool 坏性 ⟺ BadF6 12 成员资格 |
| `lonely-runner/LonelyRunner/K5Tri12C1.lean` | 40 | `07-lonely-runner/LonelyRunner/K5Tri12C1.lean` | 【核查块】B3（W=12 子层）类型核查分块 1（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Tri12C2.lean` | 40 | `07-lonely-runner/LonelyRunner/K5Tri12C2.lean` | 【核查块】B3（W=12 子层）类型核查分块 2（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Tri12C3.lean` | 40 | `07-lonely-runner/LonelyRunner/K5Tri12C3.lean` | 【核查块】B3（W=12 子层）类型核查分块 3（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Tri12C4.lean` | 37 | `07-lonely-runner/LonelyRunner/K5Tri12C4.lean` | 【核查块】B3（W=12 子层）类型核查分块 4（单代表元定理） |
| `lonely-runner/LonelyRunner/K5Tri12Def.lean` | 98 | `07-lonely-runner/LonelyRunner/K5Tri12Def.lean` | W = 12 坏性的 Bool 读法（B3 核查定义层） |
| `lonely-runner/LonelyRunner/K5W6.lean` | 506 | `07-lonely-runner/LonelyRunner/K5W6.lean` | W=6 模态类形状关闭：逐杀手 g·e 全表、坏集轨道刚性 w6_modal_rigid 与类型钉死（M41） |
| `lonely-runner/LonelyRunner/Quarter.lean` | 376 | `07-lonely-runner/LonelyRunner/Quarter.lean` | k=3 输送映射的模 4 类分析 |
| `lonely-runner/LonelyRunner/Regression.lean` | 75 | `07-lonely-runner/LonelyRunner/Regression.lean` | 探针回归例 (3,4,7) 的形式化核对 |
| `lonely-runner/LonelyRunner/Split.lean` | 96 | `07-lonely-runner/LonelyRunner/Split.lean` | H2 按 k 的本体定义 H2k（k=3…7 共用陈述层）与 integerCase_implies_h2k |
| `lonely-runner/LonelyRunner/Statement.lean` | 81 | `07-lonely-runner/LonelyRunner/Statement.lean` | 陈述层：母题（孤独跑者猜想本体）、整数情形与站点约化步 H2 本体；含 2 处基线 sorry 占位（行 31、72，站点约化步占位，非本项目缺口）；已证蕴含 integerCase_implies_h2(k) 同在此层 |
| `lonely-runner/LonelyRunner/Tight.lean` | 295 | `07-lonely-runner/LonelyRunner/Tight.lean` | k=3 紧性层辅助（奇数与 2 互素等） |
| `lonely-runner/LonelyRunner/Upgrade.lean` | 1833 | `07-lonely-runner/LonelyRunner/Upgrade.lean` | 通用纤维计数：谓词只依赖 m % n 时 [0, g·n) 上的过滤基数缩放 |
| `lonely-runner/LonelyRunner.lean` | 113 | `07-lonely-runner/LonelyRunner.lean` | 工程根模块：全部子模块的 import 登记（构建入口） |
| `lonely-runner/AxiomsCheck.lean` | 1184 | `07-lonely-runner/AxiomsCheck.lean` | 公理验收文件：934 条 #print axioms 登记（M53 时点）；判读口径见 lonely-runner/README.md |
| `lonely-runner/SpotCheck.lean` | 31 | `07-lonely-runner/SpotCheck.lean` | 抽查文件：关键定理陈述的独立复核点 |
| `lonely-runner/axioms.txt` | 406 | `07-lonely-runner/axioms.txt` | 公理输出存档（较早时点快照；现行判读以 AxiomsCheck.lean 重跑为准） |
| `lonely-runner/lakefile.lean` | 10 | `07-lonely-runner/lakefile.lean` | Lake 工程配置：lean_lib LonelyRunner；Mathlib 依赖 v4.36.0 |
| `lonely-runner/lean-toolchain` | 1 | `07-lonely-runner/lean-toolchain` | 工具链钉版：leanprover/lean4:v4.36.0 |
| `lonely-runner/lake-manifest.json` | 96 | `07-lonely-runner/lake-manifest.json` | 依赖清单（Mathlib 等的版本钉定） |

## 进展报告（reports/）

| 包内路径 | 行数 | 来源（工作区） | 标题 |
|---|---|---|---|
| `lonely-runner/reports/进展-01.md` | 169 | `07-lonely-runner/进展-01.md` | Lonely Runner 第二线 · 进展-01（里程碑 1：题面审计 + 证明路线盘点 + 陈述落地） |
| `lonely-runner/reports/进展-02.md` | 154 | `07-lonely-runner/进展-02.md` | Lonely Runner 第二线 · 进展-02（里程碑 2：上机 + 基础设施层 + H2 分 k 拆分 + C2 纸面论证） |
| `lonely-runner/reports/进展-03.md` | 154 | `07-lonely-runner/进展-03.md` | Lonely Runner 第二线 · 进展-03（里程碑 3a：k=3 纸面证明 + 34 例复核 + 3b 形式化清单） |
| `lonely-runner/reports/进展-04.md` | 142 | `07-lonely-runner/进展-04.md` | Lonely Runner 第二线 · 进展-04（里程碑 4：轨道 A 攻 K1/K2 + 轨道 B k=4 骨架起步） |
| `lonely-runner/reports/进展-05.md` | 114 | `07-lonely-runner/进展-05.md` | 进展-05：里程碑 5 —— 主定理升级（轨道 A）+ K2-iii 纸面闭合（轨道 B） |
| `lonely-runner/reports/进展-06.md` | 96 | `07-lonely-runner/进展-06.md` | Lonely Runner 线 · 进展-06（里程碑 6：F17 形式化 —— K2-iii 全线放电，主定理 v3） |
| `lonely-runner/reports/进展-07.md` | 125 | `07-lonely-runner/进展-07.md` | Lonely Runner 线 · 进展-07（里程碑 7：k=4 推进——骨架形式化 + 模态类刚性） |
| `lonely-runner/reports/进展-08.md` | 172 | `07-lonely-runner/进展-08.md` | Lonely Runner 线 · 进展-08（里程碑 8：k=4 不交失败类放电——K4-4a/4b/4c 落地 + 主定理 v2） |
| `lonely-runner/reports/进展-09.md` | 185 | `07-lonely-runner/进展-09.md` | Lonely Runner 线 · 进展-09（里程碑 9：k=4 重叠型对径失败的救援——K4-1 攻坚） |
| `lonely-runner/reports/进展-10.md` | 199 | `07-lonely-runner/进展-10.md` | Lonely Runner 线 · 进展-10（里程碑 10：k=4 残差子卡点 K4-1a / K4-1b 攻坚 + 主定理 v4） |
| `lonely-runner/reports/进展-11.md` | 182 | `07-lonely-runner/进展-11.md` | Lonely Runner 试点 · 进展-11（里程碑 11：攻 k=4 残差 K4-1d 与 K4-1b′） |
| `lonely-runner/reports/进展-12.md` | 192 | `07-lonely-runner/进展-12.md` | Lonely Runner 试点 · 进展-12（里程碑 12：攻 k=4 残差 K4-1d-L 与 K4-1b′-L） |
| `lonely-runner/reports/进展-13.md` | 233 | `07-lonely-runner/进展-13.md` | Lonely Runner 试点 · 进展-13（里程碑 13：攻 k=4 残差的三个有限型残余） |
| `lonely-runner/reports/进展-14.md` | 201 | `07-lonely-runner/进展-14.md` | 进展-14：形式化组装期——L1/L3/(N,N) 落地与主定理 v5 |
| `lonely-runner/reports/进展-15.md` | 148 | `07-lonely-runner/进展-15.md` | 进展-15：里程碑 15 —— 开放族 K4-1b′-L3∞ 关闭（密度层幽灵），主定理升 v6 |
| `lonely-runner/reports/进展-16.md` | 118 | `07-lonely-runner/进展-16.md` | 进展-16：支 (iv) 有限部分收口——主定理升 v7（K4Mix / K4V7） |
| `lonely-runner/reports/进展-17.md` | 101 | `07-lonely-runner/进展-17.md` | 进展-17：h2 层 (4a) 组装残余关闭——主定理升 v8（K4V8） |
| `lonely-runner/reports/进展-18.md` | 202 | `07-lonely-runner/进展-18.md` | Lonely Runner 线 · 进展-18（里程碑 18：k=4 支 (i) 奇 W 重叠余部——二阶恒等式、二阶间隙与三班分类；主定理升 v9） |
| `lonely-runner/reports/进展-19.md` | 225 | `07-lonely-runner/进展-19.md` | Lonely Runner 线 · 进展-19（里程碑 19：K4-1g 推进——W=75 预测验证、三班分类算术层形式化、A 班刚性纸面分析与子卡点定位；主定理维持 v9） |
| `lonely-runner/reports/进展-20.md` | 129 | `07-lonely-runner/进展-20.md` | 进展-20：K4-1c 本体——O1 的纤维机制分解（里程碑 20） |
| `lonely-runner/reports/进展-21.md` | 78 | `07-lonely-runner/进展-21.md` | 进展-21：支 (iii) K4-4c 组装收口——主定理升 v10 |
| `lonely-runner/reports/进展-22.md` | 79 | `07-lonely-runner/进展-22.md` | 进展-22：K4-4c-P 本体——W=15 近失全解剖、原始普查扩至 120、机制层形式化（里程碑 22） |
| `lonely-runner/reports/进展-23.md` | 67 | `07-lonely-runner/进展-23.md` | 进展-23：里程碑 23 —— K4-4c-P-C 剩余族收口（105 签名族与偶 W₀∈{30,60,90}） |
| `lonely-runner/reports/进展-24.md` | 84 | `07-lonely-runner/进展-24.md` | 进展-24：里程碑 24 —— 支 (ii) K4-1d-L″ 再攻（纤维/台阶 machinery） |
| `lonely-runner/reports/进展-25.md` | 171 | `07-lonely-runner/进展-25.md` | 进展-25：支 (ii) 的 FC0 主层——Diophantine 路线定位（done 定义 (b)） |
| `lonely-runner/reports/进展-26.md` | 157 | `07-lonely-runner/进展-26.md` | 进展-26：支 (ii) 的 FC0 层整体关闭——K4-1d-FC0 证明（20-影子点）+ 主定理升 v11 |
| `lonely-runner/reports/进展-27.md` | 121 | `07-lonely-runner/进展-27.md` | 进展-27：支 (ii) 的 1-FC 层关闭——覆盖层组装（M20 定理 II）+ 主定理升 v12 |
| `lonely-runner/reports/进展-28.md` | 238 | `07-lonely-runner/进展-28.md` | 进展-28：支 (ii) 的 2-FC 层三路线攻坚——缺陷恒等式钉死、残余分裂为 K4-1d-T / K4-1d-B |
| `lonely-runner/reports/进展-29.md` | 288 | `07-lonely-runner/进展-29.md` | 进展-29：支 (ii) 的 2-FC 层收官攻坚——K4-1d-T 与 K4-1d-B 双攻 |
| `lonely-runner/reports/进展-30.md` | 214 | `07-lonely-runner/进展-30.md` | 进展-30：支 (iii) K4-4c-P-C 一般组装攻坚 + residual_v13 路由引理修复 |
| `lonely-runner/reports/进展-31.md` | 93 | `07-lonely-runner/进展-31.md` | 进展-31：支 (iii) P-C 残余四族攻坚（H40 → H50 → 2P → V2） |
| `lonely-runner/reports/进展-32.md` | 168 | `07-lonely-runner/进展-32.md` | 进展-32：V2 族的 2 进机器——估值筛关闭支 (iii) 最后一族 |
| `lonely-runner/reports/进展-33.md` | 85 | `07-lonely-runner/进展-33.md` | 进展-33：v14 装配（支 (iii) 入主定理）+ 支 (i) K4-1g-A 开局 |
| `lonely-runner/reports/进展-34.md` | 82 | `07-lonely-runner/进展-34.md` | 进展-34：支 (i) K4-1g 三层攻坚 + 终局组装语义的决定性核对 |
| `lonely-runner/reports/进展-35.md` | 113 | `07-lonely-runner/进展-35.md` | 进展-35（里程碑 35：终局地形测绘 + K4-2/G5 救援开局） |
| `lonely-runner/reports/进展-36.md` | 189 | `07-lonely-runner/进展-36.md` | 进展-36（里程碑 36：K4-2a 非单位纤维闭式 + K4-2b 成对交集下界） |
| `lonely-runner/reports/进展-37.md` | 234 | `07-lonely-runner/进展-37.md` | 进展-37（里程碑 37：K4-2b 并集界正面攻坚——A 班先行） |
| `lonely-runner/reports/进展-38.md` | 173 | `07-lonely-runner/进展-38.md` | 进展-38（里程碑 38：正面攻 K4_2b_R——子族关闭与残差收窄） |
| `lonely-runner/reports/进展-39.md` | 222 | `07-lonely-runner/进展-39.md` | 进展-39（里程碑 39：k=5 切片探路——侦察 + 骨架） |
| `lonely-runner/reports/进展-40.md` | 143 | `07-lonely-runner/进展-40.md` | 进展-40（里程碑 40：k=5 低垂果实第一批） |
| `lonely-runner/reports/进展-41.md` | 195 | `07-lonely-runner/进展-41.md` | 进展-41（里程碑 41：k=5 果实 4、5——W=6 模态类两层关闭 + 不交层型空间枚举） |
| `lonely-runner/reports/进展-42.md` | 142 | `07-lonely-runner/进展-42.md` | 进展-42（里程碑 42：k=5 果实 6——G6 救援基础 + W=6 模态类放电） |
| `lonely-runner/reports/进展-43.md` | 219 | `07-lonely-runner/进展-43.md` | 进展-43（里程碑 43：k=5 果实 5——不交层型分类形式化关闭） |
| `lonely-runner/reports/进展-44.md` | 251 | `07-lonely-runner/进展-44.md` | 进展-44（里程碑 44：k=5 果实 7——不交层 S 族救援 K5RescueS） |
| `lonely-runner/reports/进展-45.md` | 142 | `07-lonely-runner/进展-45.md` | 进展-45（M45）：k=5 四族残差复核 + K5RescueS' 纤维层攻坚 |
| `lonely-runner/reports/进展-46.md` | 193 | `07-lonely-runner/进展-46.md` | 进展-46（M46）：k=5 关闭 K5RescueS'——仿射计数 + 纤维缺口 |
| `lonely-runner/reports/进展-47.md` | 203 | `07-lonely-runner/进展-47.md` | 进展-47：k=5 小族收尾（N' 本原性排除 + D'/M' 钉 W） |
| `lonely-runner/reports/进展-48.md` | 267 | `07-lonely-runner/进展-48.md` | 进展-48（里程碑 48：k=5 交叠层测绘与骨架） |
| `lonely-runner/reports/进展-49.md` | 190 | `07-lonely-runner/进展-49.md` | 进展-49（里程碑 49：k=5 截面-3 恒等式形式化） |
| `lonely-runner/reports/进展-50.md` | 246 | `07-lonely-runner/进展-50.md` | 进展-50（里程碑 50：k=5 交叠层 B3 分支——W=12 子层钉死） |
| `lonely-runner/reports/进展-51.md` | 223 | `07-lonely-runner/进展-51.md` | 进展-51（里程碑 51：k=5 交叠层小分支 B2+B4 收尾） |
| `lonely-runner/reports/进展-52.md` | 207 | `07-lonely-runner/进展-52.md` | 进展-52（里程碑 52：k=5 交叠残差的图样周期/缩放引理） |
| `lonely-runner/reports/进展-53.md` | 254 | `07-lonely-runner/进展-53.md` | 进展-53（里程碑 53：k=5 交叠层 B5 平衡子族下降装配） |

说明：探针脚本（`07-lonely-runner/notes/`，228 个文件）未随包发布——它们是普查/拟合的证据级工具，其关键计数与双跑 md5 逐期记录在对应进展报告中；本包的定理级结论不依赖探针。
