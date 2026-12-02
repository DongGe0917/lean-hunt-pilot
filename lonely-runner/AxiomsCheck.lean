import LonelyRunner.Statement
import LonelyRunner.Infra
import LonelyRunner.Split
import LonelyRunner.Counting
import LonelyRunner.Tight
import LonelyRunner.Quarter
import LonelyRunner.H23
import LonelyRunner.Regression
import LonelyRunner.K4
import LonelyRunner.Upgrade
import LonelyRunner.F17
import LonelyRunner.K4Main
import LonelyRunner.K4Check
import LonelyRunner.K4Rigid
import LonelyRunner.K4V2
import LonelyRunner.K4Parity
import LonelyRunner.K4V3
import LonelyRunner.K4Odd
import LonelyRunner.K4Odd2
import LonelyRunner.K4Deep
import LonelyRunner.K4V4
import LonelyRunner.K4Half
import LonelyRunner.K4Class
import LonelyRunner.K4Types
import LonelyRunner.K4Closed
import LonelyRunner.K4Band
import LonelyRunner.K4Lift
import LonelyRunner.K4NN
import LonelyRunner.K4V5
import LonelyRunner.K4Inf
import LonelyRunner.K4V6
import LonelyRunner.K4Mix
import LonelyRunner.K4V7
import LonelyRunner.K4V8
import LonelyRunner.K4V9
import LonelyRunner.K4ClassA
import LonelyRunner.K4Fiber
import LonelyRunner.K4Disj
import LonelyRunner.K4V10
import LonelyRunner.K4Prim
import LonelyRunner.K4Sect
import LonelyRunner.K4Close30
import LonelyRunner.K4Close60
import LonelyRunner.K4Close90
import LonelyRunner.K4Close105
import LonelyRunner.K4Even
import LonelyRunner.K4FC0
import LonelyRunner.K4FC0Close
import LonelyRunner.K4V11
import LonelyRunner.K4OneFC
import LonelyRunner.K4V12
import LonelyRunner.K4TwoFC
import LonelyRunner.K4Classif
import LonelyRunner.K4Bad2
import LonelyRunner.K4V13
import LonelyRunner.K4V13Route
import LonelyRunner.K4Descent
import LonelyRunner.K4Close9
import LonelyRunner.K4Close11
import LonelyRunner.K4Close13
import LonelyRunner.K4Close14
import LonelyRunner.K4Close20
import LonelyRunner.K4Close25
import LonelyRunner.K4Close35
import LonelyRunner.K4TypesQ
import LonelyRunner.K4Close40C
import LonelyRunner.K4Close50C
import LonelyRunner.K4Close2pSmall
import LonelyRunner.K4TwoP
import LonelyRunner.K4Close16
import LonelyRunner.K4Pow2
import LonelyRunner.K4PC
import LonelyRunner.K4V14
import LonelyRunner.K4ClassCnt
import LonelyRunner.K4G5
import LonelyRunner.K4G5Gen
import LonelyRunner.K4G5Fib
import LonelyRunner.K4G5Diag
import LonelyRunner.K5
import LonelyRunner.K5Class
import LonelyRunner.K5W6
import LonelyRunner.K5G6
import LonelyRunner.K5Disj
import LonelyRunner.K5Rescue
import LonelyRunner.K5G6Fib
import LonelyRunner.K5RescueAudit
import LonelyRunner.K5Affine
import LonelyRunner.K5PinD
import LonelyRunner.K5PrimN
import LonelyRunner.K5Ov
import LonelyRunner.K5Sect
import LonelyRunner.K5B1
import LonelyRunner.K5Tri12Def
import LonelyRunner.K5Tri12Bridge
import LonelyRunner.K5Tri12C1
import LonelyRunner.K5Tri12C2
import LonelyRunner.K5Tri12C3
import LonelyRunner.K5Tri12C4
import LonelyRunner.K5Tri12
import LonelyRunner.K5Ov12Def
import LonelyRunner.K5Ov12Bridge
import LonelyRunner.K5Ov12QC1
import LonelyRunner.K5Ov12QC2
import LonelyRunner.K5Ov12QC3
import LonelyRunner.K5Ov12QC4
import LonelyRunner.K5Ov12PC1
import LonelyRunner.K5Ov12PC2
import LonelyRunner.K5Ov12PC3
import LonelyRunner.K5Ov12PC4
import LonelyRunner.K5Ov12
import LonelyRunner.K5Scale
import LonelyRunner.K5Balanced

-- 公理口径检查（里程碑 1）：
-- * `integerCase_implies_h2` 与 `dist_zero_eq_abs_sub_round` 应只依赖标准三公理
--   (propext, Classical.choice, Quot.sound)。
-- * `h2_placeholder` 与作对照的母题陈述经 sorry 占位，将如实出现 sorryAx——
--   这正是「占位不计入成果」的机器可检标记。
#print axioms LonelyRunner.integerCase_implies_h2
#print axioms LonelyRunner.dist_zero_eq_abs_sub_round
#print axioms LonelyRunner.h2_placeholder
#print axioms LonelyRunner.lonely_runner_conjecture

-- 公理口径检查（里程碑 2 新增）：基础设施层（A2/A3/A4）与 H2 拆分拼合引理，
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.gcd_dvd_speed
#print axioms LonelyRunner.dvd_gcd_of_forall_dvd
#print axioms LonelyRunner.dvd_speed_of_dvd_gcd
#print axioms LonelyRunner.dist_add_intCast_mul
#print axioms LonelyRunner.dist_add_one_mul
#print axioms LonelyRunner.lonely_pred_add_one
#print axioms LonelyRunner.lonely_pred_fract
#print axioms LonelyRunner.dist_candidate_eq
#print axioms LonelyRunner.dist_candidate_ge_iff
#print axioms LonelyRunner.dist_antipode_anchor
#print axioms LonelyRunner.h2_iff_forall_h2k
#print axioms LonelyRunner.h2_of_parts
#print axioms LonelyRunner.h2_of_le6_k7
#print axioms LonelyRunner.integerCaseK_implies_h2k
#print axioms LonelyRunner.integerCase_implies_h2k

-- 公理口径检查（里程碑 3b 新增）：k=3 计数层（F1–F5）、紧角层（F6/F7）、
-- 四分之一层（F8/F9）、主拼合（F10/F11）与回归核查，全部应只依赖
-- 标准三公理，不得出现 sorryAx（全工程 sorry 仍只许 Statement 的 2 处占位）。
#print axioms LonelyRunner.badF_card_eq
#print axioms LonelyRunner.bset_card_odd
#print axioms LonelyRunner.bset_card_even
#print axioms LonelyRunner.two_mul_badF_card
#print axioms LonelyRunner.eOf_zero_imp
#print axioms LonelyRunner.antipodal_fail_iff
#print axioms LonelyRunner.bad_overlap_even
#print axioms LonelyRunner.zone_swap_of_tight
#print axioms LonelyRunner.zone_swap_rigidity
#print axioms LonelyRunner.quarter_bad_card
#print axioms LonelyRunner.quarter_overlap_card_of_rel
#print axioms LonelyRunner.both_bad_addW
#print axioms LonelyRunner.both_bad_add3W
#print axioms LonelyRunner.both_bad_subW
#print axioms LonelyRunner.both_bad_sub3W
#print axioms LonelyRunner.zone_swap_rigidity_four
#print axioms LonelyRunner.lonely_of_tight
#print axioms LonelyRunner.core_lonely
#print axioms LonelyRunner.h2_3_outside_gaps
#print axioms LonelyRunner.h2_3_of_gapfree
#print axioms LonelyRunner.reg_347
#print axioms LonelyRunner.reg_71320
#print axioms LonelyRunner.rigidity_check_W4
#print axioms LonelyRunner.rigidity_check_W8
#print axioms LonelyRunner.rigidity_check_W12

-- 公理口径检查（里程碑 4 新增）：k=4 计数层起步（F1/F2/F3 的 N=5 类似物）
-- 与平移不变性（N=4/N=5），全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.badF5_card_eq
#print axioms LonelyRunner.five_mul_badF5_card
#print axioms LonelyRunner.bset5_card_odd
#print axioms LonelyRunner.bset5_card_even
#print axioms LonelyRunner.card_odd_small5
#print axioms LonelyRunner.card_fifth
#print axioms LonelyRunner.badF_periodic
#print axioms LonelyRunner.badF5_periodic

-- 公理口径检查（里程碑 5 新增）：主定理升级（F13–F16 + core_lonely_v2），
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.card_filter_mod_fiber_gen
#print axioms LonelyRunner.mem_Bpat
#print axioms LonelyRunner.bpat_card_eq
#print axioms LonelyRunner.mem_badF_mod
#print axioms LonelyRunner.eOf_classify
#print axioms LonelyRunner.four_dvd_gcd_of_eOf_eq_one
#print axioms LonelyRunner.four_dvd_gcd_of_eOf_eq_neg_one
#print axioms LonelyRunner.two_dvd_gcd_of_eOf_eq_neg_two
#print axioms LonelyRunner.gcd_mul_lcm_div
#print axioms LonelyRunner.gcd_dvd_overlap_card
#print axioms LonelyRunner.mem_Qset
#print axioms LonelyRunner.badQ_card_eq
#print axioms LonelyRunner.odd_card_range
#print axioms LonelyRunner.oddZone_card
#print axioms LonelyRunner.mod_sub_mul
#print axioms LonelyRunner.qset_card_odd
#print axioms LonelyRunner.eOf_eq_one_odd_imp
#print axioms LonelyRunner.quarter_bad_card_of_eOf_zero
#print axioms LonelyRunner.quarter_bad_card_of_eOf_one_odd
#print axioms LonelyRunner.eOf_eq_one_even_imp
#print axioms LonelyRunner.mod_inv_mul_gen
#print axioms LonelyRunner.qset_card_even_one
#print axioms LonelyRunner.quarter_bad_card_of_eOf_one_even
#print axioms LonelyRunner.zone_rigidity
#print axioms LonelyRunner.dvd_prime_of_zero_pair
#print axioms LonelyRunner.gcd_eq_of_eOf_zero_pair
#print axioms LonelyRunner.quarter_kill
#print axioms LonelyRunner.lonely_of_quarter_good
#print axioms LonelyRunner.lonely_of_F15
#print axioms LonelyRunner.core_lonely_v2
#print axioms LonelyRunner.h2_3_outside_gaps_v2
#print axioms LonelyRunner.h2_3_of_gapfree_v2
-- 里程碑 6（F17）
#print axioms LonelyRunner.card_filter_mod_eq
#print axioms LonelyRunner.odd_mod_two_mul
#print axioms LonelyRunner.crt_inj
#print axioms LonelyRunner.card_compatible_pairs
#print axioms LonelyRunner.card_filter_antipodal_period
#print axioms LonelyRunner.overlap_card_eq_sum
#print axioms LonelyRunner.badCond_two_mul_iff
#print axioms LonelyRunner.card_odd_class
#print axioms LonelyRunner.bfiber_const
#print axioms LonelyRunner.pfiber_sum_eq_bpat_card
#print axioms LonelyRunner.two_mul_overlap_eq_badF_card
#print axioms LonelyRunner.not_antipodal_fail_of_k2iii
#print axioms LonelyRunner.k2iii_residual_key
#print axioms LonelyRunner.core_lonely_v3
#print axioms LonelyRunner.h2_3_outside_gaps_v3
#print axioms LonelyRunner.h2_3_of_gapfree_v3
-- 里程碑 7（k=4 骨架 F13–F16 的 N=5 版 + K4-4 刚性第一步）
#print axioms LonelyRunner.bpat5_card_eq
#print axioms LonelyRunner.mem_badF5_mod
#print axioms LonelyRunner.gcd_dvd_overlap5_card
#print axioms LonelyRunner.gcd_dvd_overlap5_triple_card
#print axioms LonelyRunner.e5Of_odd_table
#print axioms LonelyRunner.e5Of_even_table
#print axioms LonelyRunner.e5Of_bounds
#print axioms LonelyRunner.e5Of_eq_neg_five_imp
#print axioms LonelyRunner.e5Of_eq_neg_one_imp
#print axioms LonelyRunner.antipodal5_fail_iff
#print axioms LonelyRunner.sum_e5Of_eq_neg_of_disjoint_fail
#print axioms LonelyRunner.eq_five_of_modal
#print axioms LonelyRunner.antipodal5_kill
#print axioms LonelyRunner.core_lonely5
#print axioms LonelyRunner.h2_4_outside_gap
#print axioms LonelyRunner.h2_4_of_gapfree
-- 里程碑 8（K4Check/K4Rigid/K4V2：k=4 不交失败类放电）
#print axioms LonelyRunner.g5_kill
#print axioms LonelyRunner.check5_eq
#print axioms LonelyRunner.check10_eq
#print axioms LonelyRunner.g5_exists_of_check5
#print axioms LonelyRunner.g5_exists_of_check10
#print axioms LonelyRunner.exists_g5_point5
#print axioms LonelyRunner.exists_g5_point10
#print axioms LonelyRunner.badF5_five_mod10
#print axioms LonelyRunner.badF5_five_pattern_b
#print axioms LonelyRunner.badF5_five_pattern_c
#print axioms LonelyRunner.e5Of_eq_neg_five_of_mod
#print axioms LonelyRunner.e5Of_eq_zero_of_mod
#print axioms LonelyRunner.e5Of_eq_zero_of_mod0
#print axioms LonelyRunner.e5Of_eq_neg_four_of_mod2
#print axioms LonelyRunner.e5Of_eq_neg_two_of_mod1
#print axioms LonelyRunner.e5Of_eq_three_of_mod1
#print axioms LonelyRunner.killer5_type
#print axioms LonelyRunner.odd_pair_split
#print axioms LonelyRunner.rigid5
#print axioms LonelyRunner.mem_resA5_of
#print axioms LonelyRunner.mem_resB5_of
#print axioms LonelyRunner.mem_resC5_of
#print axioms LonelyRunner.mem_resNeg10_of
#print axioms LonelyRunner.mem_resA10_of
#print axioms LonelyRunner.mem_resB10_of
#print axioms LonelyRunner.mem_resZero10_of_table
#print axioms LonelyRunner.mem_resNeg10_of_table
#print axioms LonelyRunner.gcd_10_cases
#print axioms LonelyRunner.killer10_table
#print axioms LonelyRunner.rigid10
#print axioms LonelyRunner.anchor_killer_indices
#print axioms LonelyRunner.anchorIdx4_max
#print axioms LonelyRunner.core_lonely5_v2
#print axioms LonelyRunner.h2_4_v2

-- 里程碑 9（K4Parity/K4V3：k=4 反射奇偶性——W 偶间隙与主定理 v3）
#print axioms LonelyRunner.badCond5_sub_mod
#print axioms LonelyRunner.badF5_reflect_mem
#print axioms LonelyRunner.card_even_of_reflect_closed
#print axioms LonelyRunner.overlap5_even_of_even
#print axioms LonelyRunner.overlap5_triple_even_of_even
#print axioms LonelyRunner.fail_ten_dvd_of_even
#print axioms LonelyRunner.core_lonely5_v3
#print axioms LonelyRunner.h2_4_v3

-- 里程碑 10（K4Odd/K4Deep/K4V4：W 奇间隙、深缺陷伴随、主定理 v4）
#print axioms LonelyRunner.killPar_le
#print axioms LonelyRunner.killPar_eq_one_iff
#print axioms LonelyRunner.fixed_mem_badF5_iff
#print axioms LonelyRunner.card_even_of_reflect_closed_of_no_fixed
#print axioms LonelyRunner.card_mod_two_of_reflect_closed_odd
#print axioms LonelyRunner.overlap5_odd_mod_two
#print axioms LonelyRunner.overlap5_triple_odd_mod_two
#print axioms LonelyRunner.fail_odd_gap
#print axioms LonelyRunner.deep_killer_card
#print axioms LonelyRunner.fail_deep_accomp
#print axioms LonelyRunner.triple_card_le_pair
#print axioms LonelyRunner.fail_deep_sum_eq_zero_of_disjoint
#print axioms LonelyRunner.fail_deep_accomp_ge_five_of_overlap
#print axioms LonelyRunner.core_lonely5_v4
#print axioms LonelyRunner.h2_4_v4

-- 里程碑 11（K4Half/K4Class：V4 两偶对公式、深缺陷类结构、CRT 均匀计数）
#print axioms LonelyRunner.badF5_half_add_mem
#print axioms LonelyRunner.half_mem_badF5_iff
#print axioms LonelyRunner.card_eq_two_mul_image_reflect
#print axioms LonelyRunner.overlap5_mod_four_of_even_even
#print axioms LonelyRunner.bpat5_five_even
#print axioms LonelyRunner.deep_badF5_eq_class_two
#print axioms LonelyRunner.deep_overlap_eq_class_count
#print axioms LonelyRunner.card_filter_class_pattern
#print axioms LonelyRunner.class_count_mul_five_of_not_dvd_five
#print axioms LonelyRunner.fail_deep_sum_nonneg_of_uniform

-- 里程碑 12（K4Types：图样奇偶闭式、(★) 图样约化、非均匀类计数、逐类平铺）
#print axioms LonelyRunner.bpat5_reflect_mem
#print axioms LonelyRunner.bpat5_fixed_mem_iff
#print axioms LonelyRunner.bpat5_card_mod_two
#print axioms LonelyRunner.fail_pattern_sum_eq
#print axioms LonelyRunner.class_count_eq_mul_pattern_of_dvd_five
#print axioms LonelyRunner.deep_overlap_eq_mul_pattern_class
#print axioms LonelyRunner.deep_class_tiling

-- 里程碑 13（K4Closed：图样基数闭式——K4-1d-L′ 型表关闭）
#print axioms LonelyRunner.card_filter_odd_range
#print axioms LonelyRunner.badCond5_iff
#print axioms LonelyRunner.mod_two_mod_of_even
#print axioms LonelyRunner.modEq_cancel_of_coprime
#print axioms LonelyRunner.image_range_eq_of_injOn
#print axioms LonelyRunner.bset5_one_card
#print axioms LonelyRunner.bset5_card_eq_of_coprime
#print axioms LonelyRunner.bpat5_card_of_odd
#print axioms LonelyRunner.bpat0_card
#print axioms LonelyRunner.badCond5_two_mul
#print axioms LonelyRunner.eq_of_modEq_two_mul_add_one
#print axioms LonelyRunner.bpat5_card_of_even
#print axioms LonelyRunner.bpat5_card_closed

-- 里程碑 14（K4Band：L1 陪集公式与带界；K4Lift：L3 周期提升与
-- 1088 行见证核查；K4NN：(N,N) 分类与组装；K4V5：主定理 v5）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.pcnt_eq_coset
#print axioms LonelyRunner.pattern_class_band
#print axioms LonelyRunner.mem_badF5_scale
#print axioms LonelyRunner.l3_check
#print axioms LonelyRunner.l3_spec
#print axioms LonelyRunner.l3_spec_lifted
#print axioms LonelyRunner.nVec_weak
#print axioms LonelyRunner.nVec_class
#print axioms LonelyRunner.class_spec
#print axioms LonelyRunner.nn_classification
#print axioms LonelyRunner.deep_nn_disjoint
#print axioms LonelyRunner.deep_nn_common_dvd
#print axioms LonelyRunner.mixed_discharge
#print axioms LonelyRunner.core_lonely5_v5
#print axioms LonelyRunner.h2_4_v5

-- 里程碑 15（K4Inf：开放族 K4-1b′-L3∞ 两支计数恒等式与放电；
-- K4V6：主定理 v6）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.badCond5_mul_iff
#print axioms LonelyRunner.card_filter_blocks
#print axioms LonelyRunner.omega_lift
#print axioms LonelyRunner.inner_fiber_two
#print axioms LonelyRunner.omegaJ_three
#print axioms LonelyRunner.pcnt_eq_q1c_add_q02c
#print axioms LonelyRunner.q1c_sum5
#print axioms LonelyRunner.omegaWn_three_dvd
#print axioms LonelyRunner.q1_filter_eq
#print axioms LonelyRunner.q1_total_bound
#print axioms LonelyRunner.family_discharge
#print axioms LonelyRunner.core_lonely5_v6
#print axioms LonelyRunner.h2_4_v6

-- 里程碑 16（K4Mix：混合密度分类、分带 decide 核查与深缺陷
-- 混合放电；K4V7：主定理 v7，支 (iv) 混合部分全放电）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.mix_class_check_1
#print axioms LonelyRunner.mix_class_check_10
#print axioms LonelyRunner.mix_row_check
#print axioms LonelyRunner.mixed_density_of_coverage
#print axioms LonelyRunner.mixed_density_classification
#print axioms LonelyRunner.mem_badF5_pattern_transfer
#print axioms LonelyRunner.reduced_mod_six
#print axioms LonelyRunner.family_discharge_gen
#print axioms LonelyRunner.mixed_discharge_gen
#print axioms LonelyRunner.deep_mixed_impossible
#print axioms LonelyRunner.core_lonely5_v7
#print axioms LonelyRunner.h2_4_v7

-- 里程碑 17（K4V8：(N,N) 支 h2 层组装放电、主定理 v8、
-- 残差覆盖等价 (4a) 方向）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.nn_common_dvd_gcd
#print axioms LonelyRunner.h2_nn_discharge
#print axioms LonelyRunner.h2_4_v8
#print axioms LonelyRunner.residual_v8_of_residual_v7

-- 里程碑 18（K4Odd2：反射劈分、半线容斥、二阶恒等式与二阶
-- 间隙；K4V9：主定理 v9 支 (i) 二阶收窄、残差覆盖 v8⟹v9）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.card_split_of_reflect_closed
#print axioms LonelyRunner.badF5_card_split
#print axioms LonelyRunner.halfBad5_eq
#print axioms LonelyRunner.overlap5_card_split
#print axioms LonelyRunner.overlap5_triple_card_split
#print axioms LonelyRunner.half_line_inclusion_exclusion
#print axioms LonelyRunner.fail_odd_second_order
#print axioms LonelyRunner.fail_odd_twenty_dvd
#print axioms LonelyRunner.core_lonely5_v9
#print axioms LonelyRunner.h2_4_v9
#print axioms LonelyRunner.residual_v9_of_residual_v8

-- 里程碑 19（K4ClassA：支 (i) 三班分类的算术层——5∣W' 缺陷
-- 奇偶分类、A 班算术、B/C 同伴精确缺陷值与缺陷和恒等式）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.bset5_card_of_dvd_five_odd
#print axioms LonelyRunner.bset5_card_of_dvd_five_even
#print axioms LonelyRunner.e5Of_eq_zero_of_dvd_five_odd
#print axioms LonelyRunner.e5Of_eq_neg_five_of_dvd_five_even
#print axioms LonelyRunner.five_dvd_div_of_e5Of_eq_zero_or_neg_five
#print axioms LonelyRunner.div_mod_five_of_e5Of_eq_four_or_neg_one
#print axioms LonelyRunner.even_div_of_e5Of_eq_neg_five
#print axioms LonelyRunner.even_of_e5Of_eq_neg_five
#print axioms LonelyRunner.a_class_fail_eq
#print axioms LonelyRunner.a_class_anchor_ge
#print axioms LonelyRunner.a_class_five_dvd_divs
#print axioms LonelyRunner.a_class_gcd_add_f_odd
#print axioms LonelyRunner.gcd_self_three_mul
#print axioms LonelyRunner.gcd_two_mul_three_mul
#print axioms LonelyRunner.e5Of_companions
#print axioms LonelyRunner.bc_class_sum

-- 里程碑 20（K4Fiber：观察 O1 / 卡点 K4-1c 的纤维机制分解——
-- FC 纤维恒常性与纤维计数、F2 余集纤维计数 {1,2}、0-FC 鸽笼、
-- 1-FC 不可覆盖、2-FC 的 Ω₀₁₂=0 ⟺ FC 对不交与缺陷和三段论）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.fiber5_card
#print axioms LonelyRunner.fiber5_subset_range
#print axioms LonelyRunner.mem_fiber5_self
#print axioms LonelyRunner.badF5_fiber_const_of_fc
#print axioms LonelyRunner.badF5_card_eq_five_mul_filter_of_fc
#print axioms LonelyRunner.filter_bad_card_f2
#print axioms LonelyRunner.badF5_inter_fiber5_card_of_f2
#print axioms LonelyRunner.sum_inter_fiber_card
#print axioms LonelyRunner.triple_card_eq_zero_of_no_fc
#print axioms LonelyRunner.not_cover_of_one_fc
#print axioms LonelyRunner.fc_pair_fiber_cover_of_two_fc
#print axioms LonelyRunner.triple_card_eq_zero_iff_of_two_fc
#print axioms LonelyRunner.fc_pair_union_card_ge
#print axioms LonelyRunner.fc_pair_sum_ge_of_cards
#print axioms LonelyRunner.fc_pair_sum_eq_of_cards
#print axioms LonelyRunner.fc_pair_sum_ge_of_two_fc
#print axioms LonelyRunner.fc_pair_sum_eq_of_two_fc_o1
#print axioms LonelyRunner.fc_pair_sum_ge25_of_two_fc_triple_pos

-- 里程碑 21（K4Disj + K4V10：支 (iii) K4-4c 组装收口——F2 纤维
-- 基数界与缺陷界、2-FC 不交覆盖不可能（含两置换型）、混合 FC
-- 不交覆盖不可能、膨胀恒等式与膨胀/原始下降；主定理 v10 支
-- (iii) 收窄为小锚 ∨ 混合 ∨ 约化锚，残差覆盖 v9⟹v10）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.badF5_card_eq_sum_fiber
#print axioms LonelyRunner.f2_badF5_card_bounds
#print axioms LonelyRunner.f2_ge_bounds
#print axioms LonelyRunner.not_disjoint_cover_of_two_fc
#print axioms LonelyRunner.not_disjoint_cover_of_two_fc_f2_first
#print axioms LonelyRunner.not_disjoint_cover_of_two_fc_f2_mid
#print axioms LonelyRunner.disjoint_cover_mixed_fc_impossible
#print axioms LonelyRunner.badF5_dilation_iff
#print axioms LonelyRunner.disjoint_cover_dilation_descent
#print axioms LonelyRunner.gcd_div_gcd_div
#print axioms LonelyRunner.disjoint_cover_primitive_descent
#print axioms LonelyRunner.core_lonely5_v10
#print axioms LonelyRunner.h2_4_v10
#print axioms LonelyRunner.residual_v10_of_residual_v9

-- 里程碑 22（K4Prim：K4-4c-P 本体——中心点两偶杀手组装、类 C 缩放
-- 恒等式与不交覆盖的约化层计数、W₀=15 原始不交覆盖的 decide 全量
-- 核查与代表元约化桥）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.inter_card_pos_of_two_even
#print axioms LonelyRunner.card_ne_zero_of_two_even
#print axioms LonelyRunner.badCond5_five_mul
#print axioms LonelyRunner.badF5_inter_classC_card
#print axioms LonelyRunner.classC_card
#print axioms LonelyRunner.sum_bset5_card_eq_of_disjoint_cover
#print axioms LonelyRunner.bad15_eq_true_iff
#print axioms LonelyRunner.bad15_mod_eq_true_iff
#print axioms LonelyRunner.gcd15_reps_dvd
#print axioms LonelyRunner.w15_check
#print axioms LonelyRunner.no_primitive_disjoint_cover_15

-- 里程碑 23（K4Sect + K4Close30/60/90/105：K4-4c-P-C 剩余族收口——
-- 一般 p 截面恒等式与截面算术推论、逐 W₀ decide 组装桥、逐杀手类型
-- 机器（周期性 + gcd 代入 + 类型组装）、W₀ ∈ {30, 60, 90, 105} 的
-- 原始不交覆盖关闭）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.mem_classP
#print axioms LonelyRunner.badCond5_p_mul
#print axioms LonelyRunner.badF5_card_eq_bset5_card
#print axioms LonelyRunner.classP_card
#print axioms LonelyRunner.badF5_inter_classP_card
#print axioms LonelyRunner.sum_bset5_card_eq_of_disjoint_cover_p
#print axioms LonelyRunner.sum_e5Of_section_eq_of_disjoint_cover
#print axioms LonelyRunner.badRep_eq_true_iff
#print axioms LonelyRunner.badRep_mod_eq_true_iff
#print axioms LonelyRunner.gcd_reps_dvd_gen
#print axioms LonelyRunner.no_primitive_disjoint_cover_of_check
#print axioms LonelyRunner.check_of_wCheckB
#print axioms LonelyRunner.badF5_mod_eq
#print axioms LonelyRunner.bset5_mod_eq
#print axioms LonelyRunner.gcd_mod_two_mul
#print axioms LonelyRunner.gcd_gcd_subst
#print axioms LonelyRunner.typeOf_mod
#print axioms LonelyRunner.no_primitive_disjoint_cover_of_types
#print axioms LonelyRunner.check_of_wCheckBFrom
#print axioms LonelyRunner.w30_checkB
#print axioms LonelyRunner.no_primitive_disjoint_cover_30
#print axioms LonelyRunner.w60_types_mem
#print axioms LonelyRunner.w60_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_60
#print axioms LonelyRunner.w90_types_mem
#print axioms LonelyRunner.w90_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_90
#print axioms LonelyRunner.w105_types_mem
#print axioms LonelyRunner.w105_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_105

#print axioms LonelyRunner.card_eq_sum_fiber_inter
#print axioms LonelyRunner.sum_fibS_eq
#print axioms LonelyRunner.fibS_eq_of_cover
#print axioms LonelyRunner.card_inter_fiber_reflect
#print axioms LonelyRunner.fibS_symm
#print axioms LonelyRunner.R5_eq_two_mul_half
#print axioms LonelyRunner.star_iff_four_dvd_R5
#print axioms LonelyRunner.twenty_dvd_iff_fibHalf_even
#print axioms LonelyRunner.inter_fiber_card_of_fc
#print axioms LonelyRunner.two_fc_fibS
#print axioms LonelyRunner.two_fc_R5_eq
#print axioms LonelyRunner.two_fc_four_dvd_iff
#print axioms LonelyRunner.lift_inter_card_eq_zero_iff
#print axioms LonelyRunner.badF5_card_mod_four_of_twenty_dvd
#print axioms LonelyRunner.two_fc_star_iff_of_twenty_dvd
#print axioms LonelyRunner.two_fc_star_of_lift_disjoint_of_twenty_dvd
#print axioms LonelyRunner.five_dvd_div_gcd_of_not_dvd
#print axioms LonelyRunner.e5Of_eq_zero_of_fc0_odd
#print axioms LonelyRunner.e5Of_eq_neg_five_of_fc0_even
#print axioms LonelyRunner.gcd_mul_e5Of_of_fc0
#print axioms LonelyRunner.sum_e5Of_eq_of_fc0
#print axioms LonelyRunner.four_dvd_gcd_of_even_div
#print axioms LonelyRunner.twenty_dvd_of_fc0_of_twenty_dvd
#print axioms LonelyRunner.gcd_mod_four_of_deep
#print axioms LonelyRunner.four_dvd_of_even_div_gcd
#print axioms LonelyRunner.even_div_gcd_of_four_dvd
#print axioms LonelyRunner.even_div_gcd_iff
#print axioms LonelyRunner.deepCount_cast
#print axioms LonelyRunner.twenty_dvd_iff_odd_deep_of_fc0
#print axioms LonelyRunner.R5_eq_of_fc0
#print axioms LonelyRunner.star_iff_fc0S_of_fc0
#print axioms LonelyRunner.fc0_not_all_deep
#print axioms LonelyRunner.fibHalf_even_of_fc0_of_twenty_dvd
#print axioms LonelyRunner.shadow_pt_lt
#print axioms LonelyRunner.mem_badF5_shadow
#print axioms LonelyRunner.not_shadowBad5_of_deep
#print axioms LonelyRunner.not_shadowBad5_five_of_shallow
#print axioms LonelyRunner.not_shadowBad5_137_of_shallow
#print axioms LonelyRunner.fc0_two_deep_absurd
#print axioms LonelyRunner.deepCount_eq_four_dvd_count
#print axioms LonelyRunner.fc0_deepCount_not_zero_two_of_cover
#print axioms LonelyRunner.k4_1d_fc0
#print axioms LonelyRunner.k4_1d_fc0_four_dvd_count
#print axioms LonelyRunner.core_lonely5_v11
#print axioms LonelyRunner.h2_4_v11
#print axioms LonelyRunner.residual_v11_of_residual_v10
#print axioms LonelyRunner.not_cover_of_one_fc_mid
#print axioms LonelyRunner.not_cover_of_one_fc_last
#print axioms LonelyRunner.not_k4FailEq_of_one_fc
#print axioms LonelyRunner.not_k4FailEq_of_one_fc_h2
#print axioms LonelyRunner.core_lonely5_v12
#print axioms LonelyRunner.h2_4_v12
#print axioms LonelyRunner.residual_v12_of_residual_v11

-- 里程碑 28（K4TwoFC：2-FC 缺陷和恒等式、t 与 |Bad₂| 的
-- mod 4 同余层、(★) 类型和形、×2 下降引理）
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.fc_pair_defect_sum_eq
#print axioms LonelyRunner.two_fc_t_mod_four
#print axioms LonelyRunner.four_dvd_t_iff_four_dvd_defect
#print axioms LonelyRunner.badF5_card_sub_mod_four
#print axioms LonelyRunner.two_fc_four_dvd_iff_type_sum
#print axioms LonelyRunner.badCond5_double_iff
#print axioms LonelyRunner.mem_badF5_two_mul
#print axioms LonelyRunner.badF5_card_two_mul
#print axioms LonelyRunner.cover_two_mul_iff

-- 里程碑 29（K4Classif：2-FC 约化对分类——无全类引理、CRT 逐类
-- 全覆盖、t = 0，K4-1d-T 强形式关闭；K4Bad2：K4-1d-B 偶 W 版
-- 关闭；K4V13：支 (ii) 整体关闭装配）2026-12-01 收口验证补登记
-- 全部应只依赖标准三公理，不得出现 sorryAx。
#print axioms LonelyRunner.not_badCond5_of_good_zone
#print axioms LonelyRunner.mul_mod_mul
#print axioms LonelyRunner.bpat5_not_full_class_aux
#print axioms LonelyRunner.bpat5_not_full_class
#print axioms LonelyRunner.class_cover_of_two_fc
#print axioms LonelyRunner.two_le_div_gcd
#print axioms LonelyRunner.bpat5_ne_full_range
#print axioms LonelyRunner.reduced_disjoint_small
#print axioms LonelyRunner.two_fc_classif
#print axioms LonelyRunner.two_fc_t_eq_zero
#print axioms LonelyRunner.bad2_card_four_dvd_of_even
#print axioms LonelyRunner.R5_swap_mid
#print axioms LonelyRunner.R5_cyc
#print axioms LonelyRunner.not_k4FailEq_of_two_fc
#print axioms LonelyRunner.not_k4FailEq_of_two_fc_h2
#print axioms LonelyRunner.core_lonely5_v13
#print axioms LonelyRunner.h2_4_v13
#print axioms LonelyRunner.residual_v13_of_residual_v12

-- 里程碑 30（K4V13Route：residual_v13 路由引理的正确形状——
-- h12 类型含 (ii-d) 在内的 v12 全部支）2026-12-01
#print axioms LonelyRunner.residual_v13_of_residual_v12_full

-- 里程碑 30（K4Descent：截面下降机器 + 失败方程 + 素数层界）2026-12-01
#print axioms LonelyRunner.two_mul_section_pt_add_one
#print axioms LonelyRunner.mem_badF5_div_iff
#print axioms LonelyRunner.disjoint_cover_descent_odd
#print axioms LonelyRunner.gcd_div_dvd_gcd
#print axioms LonelyRunner.primitive_disjoint_cover_descent_odd
#print axioms LonelyRunner.no_primitive_disjoint_cover_15_mul_odd
#print axioms LonelyRunner.no_primitive_disjoint_cover_30_mul_odd
#print axioms LonelyRunner.sum_e5Of_eq_of_disjoint_cover
#print axioms LonelyRunner.five_dvd_of_five_dvd_mul_prime
#print axioms LonelyRunner.prime_arith_impossible
#print axioms LonelyRunner.no_primitive_disjoint_cover_prime

-- 里程碑 30（小层 decide 关闭：9/11/13/14/20/25）2026-12-01
#print axioms LonelyRunner.w9_checkB
#print axioms LonelyRunner.no_primitive_disjoint_cover_9
#print axioms LonelyRunner.w11_checkB
#print axioms LonelyRunner.no_primitive_disjoint_cover_11
#print axioms LonelyRunner.w13_checkB
#print axioms LonelyRunner.no_primitive_disjoint_cover_13
#print axioms LonelyRunner.w14_checkB
#print axioms LonelyRunner.no_primitive_disjoint_cover_14
#print axioms LonelyRunner.w20_checkB
#print axioms LonelyRunner.no_primitive_disjoint_cover_20
#print axioms LonelyRunner.w25_checkB
#print axioms LonelyRunner.no_primitive_disjoint_cover_25

-- 里程碑 30（硬核层 decide 关闭：35 独跑成功；40/50 OOM 未登记）2026-12-01
#print axioms LonelyRunner.w35_checkB
#print axioms LonelyRunner.no_primitive_disjoint_cover_35

-- 里程碑 31（单截面类型组装 + H40/H50 关闭）2026-12-01
#print axioms LonelyRunner.typeOfQ_mod
#print axioms LonelyRunner.no_primitive_disjoint_cover_of_typesQ
#print axioms LonelyRunner.w40_types_mem
#print axioms LonelyRunner.w40_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_40
#print axioms LonelyRunner.no_primitive_disjoint_cover_40_mul_odd
#print axioms LonelyRunner.w50_types_mem
#print axioms LonelyRunner.w50_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_50
#print axioms LonelyRunner.no_primitive_disjoint_cover_50_mul_odd

-- 里程碑 31（2P：小素数类型层 + p ≥ 31 算术关闭 + 全族组装）2026-12-01
#print axioms LonelyRunner.w22_types_mem
#print axioms LonelyRunner.w22_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_22
#print axioms LonelyRunner.w26_types_mem
#print axioms LonelyRunner.w26_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_26
#print axioms LonelyRunner.w34_types_mem
#print axioms LonelyRunner.w34_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_34
#print axioms LonelyRunner.w38_types_mem
#print axioms LonelyRunner.w38_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_38
#print axioms LonelyRunner.w46_types_mem
#print axioms LonelyRunner.w46_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_46
#print axioms LonelyRunner.w58_types_mem
#print axioms LonelyRunner.w58_types_sum
#print axioms LonelyRunner.no_primitive_disjoint_cover_58
#print axioms LonelyRunner.gcd_two_mul_prime_mem
#print axioms LonelyRunner.e5Of_two_mul_prime_eq_of_gcd_eq_p
#print axioms LonelyRunner.e5Of_two_mul_prime_of_gcd_eq_two_mul
#print axioms LonelyRunner.two_mul_prime_arith
#print axioms LonelyRunner.no_primitive_disjoint_cover_two_mul_prime_ge31
#print axioms LonelyRunner.no_primitive_disjoint_cover_two_mul_prime
#print axioms LonelyRunner.no_primitive_disjoint_cover_ten_mul_prime
#print axioms LonelyRunner.no_primitive_disjoint_cover_two_mul_of_five_prime_dvd

-- 里程碑 31（V2 原子层 16 的 decide 关闭；V2 族仍开放）2026-12-01
#print axioms LonelyRunner.w16_checkB
#print axioms LonelyRunner.no_primitive_disjoint_cover_16

-- 里程碑 32（V2 族 2 进估值筛关闭；支 (iii) 整体关闭）2026-12-01
#print axioms LonelyRunner.e5Of_abs_le_four_of_odd
#print axioms LonelyRunner.pow2_killer_cases
#print axioms LonelyRunner.pow2_arith
#print axioms LonelyRunner.no_primitive_disjoint_cover_pow2
#print axioms LonelyRunner.no_primitive_disjoint_cover_pow2_mul_odd
#print axioms LonelyRunner.no_primitive_disjoint_cover_pow2_mul_odd_five
#print axioms LonelyRunner.prim_descent_to_layer
#print axioms LonelyRunner.pc_assembled
#print axioms LonelyRunner.branch_iii_pc
#print axioms LonelyRunner.core_lonely5_v14
#print axioms LonelyRunner.h2_4_v14
#print axioms LonelyRunner.residual_v14_of_residual_v13
-- 里程碑 34（K4ClassCnt：支 (i) 类计数层——类计数缩放、类超额、
-- 精确平铺判据、全偶 e 排除、(75,3) 低类平铺）
#print axioms LonelyRunner.badF5_class_card_eq
#print axioms LonelyRunner.range_mod_class_card
#print axioms LonelyRunner.classCnt_cover_le
#print axioms LonelyRunner.filter_inter_filter
#print axioms LonelyRunner.inter_cards_eq_zero_of_card_sum_eq
#print axioms LonelyRunner.class_tiling_of_excess_zero
#print axioms LonelyRunner.not_all_e5Of_even
#print axioms LonelyRunner.a_class_low_class_tiled_75
-- 里程碑 35（K4G5：K4-2 单位纤维闭式 + 救援桥 + A 班条件救援链）
#print axioms LonelyRunner.mem_badG5
#print axioms LonelyRunner.mem_badAll5
#print axioms LonelyRunner.exists_inv_mod
#print axioms LonelyRunner.mod_mul_cancel_right
#print axioms LonelyRunner.card_filter_comp_mul_mod
#print axioms LonelyRunner.card_bad_residues
#print axioms LonelyRunner.card_T
#print axioms LonelyRunner.five_mul_mod_five_mul
#print axioms LonelyRunner.card_badAll5_of_coprime
#print axioms LonelyRunner.card_badAll5_filter_dvd
#print axioms LonelyRunner.badG5_card_of_coprime
#print axioms LonelyRunner.card_g5_index
#print axioms LonelyRunner.exists_lonely_of_badG5_union_lt
#print axioms LonelyRunner.card_union_three
#print axioms LonelyRunner.coprime_five_mul_of_gcd_eq_one
#print axioms LonelyRunner.a_class_g5_rescue

-- M36（K4-2a 一般闭式 + K4-2b 恒等式层，K4G5Gen.lean）
#print axioms LonelyRunner.card_filter_min_le
#print axioms LonelyRunner.card_scaled_min_le
#print axioms LonelyRunner.bound_main
#print axioms LonelyRunner.bound_fiber
#print axioms LonelyRunner.card_badAll5_general
#print axioms LonelyRunner.card_badAll5_filter_dvd_general
#print axioms LonelyRunner.badG5_card_general
#print axioms LonelyRunner.sum_pairs_sub_triple
#print axioms LonelyRunner.a_class_hinter_iff_union_le
#print axioms LonelyRunner.g5_rescue_of_pairs_ge

-- M37（K4G5Fib：纤维机器 / 计数界 4W / 公共坏点机制 / 锚最大子族 / 残差 K4_2b_R）
#print axioms LonelyRunner.min_fiber_bad_iff
#print axioms LonelyRunner.fiber_value
#print axioms LonelyRunner.mem_fiberBad
#print axioms LonelyRunner.card_eq_sum_fiber
#print axioms LonelyRunner.filter_add_mul_mod_card
#print axioms LonelyRunner.fiberBad_card_eq
#print axioms LonelyRunner.fiberBad_zero
#print axioms LonelyRunner.fiberBadG_eq_fiberBad
#print axioms LonelyRunner.fiberBadG_eq_empty
#print axioms LonelyRunner.fiber_union_badG5
#print axioms LonelyRunner.fiber_union_badAll5
#print axioms LonelyRunner.coprime_five_of_gcd_eq_one
#print axioms LonelyRunner.sigma_ne_zero_of_gcd
#print axioms LonelyRunner.union_badG5_le_four_mul
#print axioms LonelyRunner.union_badAll5_le
#print axioms LonelyRunner.union_badG5_card_lt_of_good
#print axioms LonelyRunner.a_class_g5_rescue_of_good
#print axioms LonelyRunner.hinter_of_good
#print axioms LonelyRunner.exists_good_of_common_bad_point
#print axioms LonelyRunner.a_class_g5_rescue_anchor_max
#print axioms LonelyRunner.a_class_g5_rescue_of_K4_2b_R

-- M38（K4G5Diag：坏集不变性 / 对角子族 / β 条件 / 残差 K4_2b_R2 与装配）
#print axioms LonelyRunner.badAll5_add_mul
#print axioms LonelyRunner.badAll5_mod_five_mul
#print axioms LonelyRunner.badAll5_neg_five_mul
#print axioms LonelyRunner.gcd_mod_five_mul
#print axioms LonelyRunner.gcd_neg_five_mul
#print axioms LonelyRunner.exists_rep
#print axioms LonelyRunner.diagPt_mod
#print axioms LonelyRunner.diagPt_div
#print axioms LonelyRunner.diagSet_card
#print axioms LonelyRunner.diagPt_mem_badAll5_iff
#print axioms LonelyRunner.diag_bad_card_le
#print axioms LonelyRunner.exists_good_of_diag_range
#print axioms LonelyRunner.exists_good_of_beta_condition
#print axioms LonelyRunner.K4_2b_R_of_R2
#print axioms LonelyRunner.a_class_g5_rescue_of_K4_2b_R2

-- M39（K5：k=5 骨架——BadF6/Bset6 闭式 / K5FailEq / core_lonely6 / 第一层 / 装配）
#print axioms LonelyRunner.mem_badF6
#print axioms LonelyRunner.mem_Bset6
#print axioms LonelyRunner.badF6_card_eq
#print axioms LonelyRunner.six_mul_badF6_card
#print axioms LonelyRunner.badF6_periodic
#print axioms LonelyRunner.badCond6_mod_neg
#print axioms LonelyRunner.badF6_antipodal
#print axioms LonelyRunner.card_odd_small6
#print axioms LonelyRunner.bset6_card_odd
#print axioms LonelyRunner.card_fifth6
#print axioms LonelyRunner.bset6_card_even
#print axioms LonelyRunner.card_union_three_int
#print axioms LonelyRunner.antipodal6_fail_iff
#print axioms LonelyRunner.antipodal6_kill
#print axioms LonelyRunner.core_lonely6
#print axioms LonelyRunner.e6Of_even
#print axioms LonelyRunner.sum_e6Of_eq_neg_two_mul_of_disjoint_fail
#print axioms LonelyRunner.six_dvd_sum_e6Of_of_fail
#print axioms LonelyRunner.h2_5_outside_gap
#print axioms LonelyRunner.h2_5_of_gapfree

-- M40（K5Class：e6Of mod-6 分类表 / mod 3 同余 / F13 的 N=6 移植）
#print axioms LonelyRunner.e6Of_odd_table
#print axioms LonelyRunner.e6Of_even_table
#print axioms LonelyRunner.e6Of_bounds
#print axioms LonelyRunner.three_dvd_e6Of_half_add
#print axioms LonelyRunner.sum_e6Of_half_mod_three
#print axioms LonelyRunner.sum_e6Of_half_modEq_three
#print axioms LonelyRunner.mem_Bpat6
#print axioms LonelyRunner.bpat6_card_eq
#print axioms LonelyRunner.mem_badF6_mod
#print axioms LonelyRunner.gcd_dvd_overlap6_card
#print axioms LonelyRunner.gcd_dvd_overlap6_triple_card
#print axioms LonelyRunner.gcd_dvd_overlap6_quad_card

-- M41（K5W6：果实 4——W=6 模态类算术层 + 覆盖层）
#print axioms LonelyRunner.gcd_six_cases
#print axioms LonelyRunner.e6Of_six_of_gcd_eq_one
#print axioms LonelyRunner.e6Of_six_of_gcd_eq_three
#print axioms LonelyRunner.e6Of_six_of_gcd_eq_two_odd
#print axioms LonelyRunner.e6Of_six_of_gcd_eq_two_even
#print axioms LonelyRunner.ge6Of_six_mem
#print axioms LonelyRunner.killer_six_cases
#print axioms LonelyRunner.w6_disjoint_fail_cases
#print axioms LonelyRunner.badF6_six_orbit
#print axioms LonelyRunner.bpat6_congr
#print axioms LonelyRunner.badF6_six_eq_of_gcd_two_even
#print axioms LonelyRunner.badF6_six_of_gcd_one
#print axioms LonelyRunner.w6_modal_rigid
#print axioms LonelyRunner.orbit_three_attain
#print axioms LonelyRunner.w6_modal_orbit14
#print axioms LonelyRunner.w6_modal_has_typeB

-- M42（K5G6：果实 6——G6 救援基础 + W=6 模态类放电）
#print axioms LonelyRunner.mem_badG6
#print axioms LonelyRunner.mem_badAll6
#print axioms LonelyRunner.six_mul_mod_six_mul
#print axioms LonelyRunner.card_bad_residues6
#print axioms LonelyRunner.card_T6
#print axioms LonelyRunner.card_badAll6_of_coprime
#print axioms LonelyRunner.card_badAll6_filter_dvd
#print axioms LonelyRunner.badG6_card_of_coprime
#print axioms LonelyRunner.bound_main6
#print axioms LonelyRunner.bound_fiber6
#print axioms LonelyRunner.card_badAll6_general
#print axioms LonelyRunner.card_badAll6_filter_dvd_general
#print axioms LonelyRunner.badG6_card_general
#print axioms LonelyRunner.card_g6_index
#print axioms LonelyRunner.g6_kill
#print axioms LonelyRunner.exists_lonely_of_badG6_union_lt
#print axioms LonelyRunner.type_empty_of_badF6_eq_empty
#print axioms LonelyRunner.type_cover_of_badF6_card_two
#print axioms LonelyRunner.mem_resA36
#print axioms LonelyRunner.mem_resB36
#print axioms LonelyRunner.mem_resE36
#print axioms LonelyRunner.g6Good_iff
#print axioms LonelyRunner.check6_eq
#print axioms LonelyRunner.g6_exists_of_check6
#print axioms LonelyRunner.w6_modal_lonely_of_types
#print axioms LonelyRunner.mem_resA36_of_cover
#print axioms LonelyRunner.w6_modal_lonely

-- M43（K5Disj：果实 5——不交层型分类）
#print axioms LonelyRunner.killer_cells
#print axioms LonelyRunner.ge6Of_ge
#print axioms LonelyRunner.ge6Of_le_four_mul_g
#print axioms LonelyRunner.six_dvd_ge6Of_add
#print axioms LonelyRunner.ge6Of_pos_cases
#print axioms LonelyRunner.ge6Of_eq_neg_two_mul_cases
#print axioms LonelyRunner.ge6Of_eq_zero_cases
#print axioms LonelyRunner.badF6_eq_empty_of_carrier
#print axioms LonelyRunner.six_mul_badF6_card_of_ge6Of_eq_zero
#print axioms LonelyRunner.ge6Of_eq_four_mul_cases
#print axioms LonelyRunner.badF6_eq_range_of_ge6Of_eq_four_mul
#print axioms LonelyRunner.two_nonpos_of_sum
#print axioms LonelyRunner.ge6Of_companion_of_nonpos
#print axioms LonelyRunner.two_carrier_cases_gen
#print axioms LonelyRunner.disjoint_fail_product_cases
#print axioms LonelyRunner.disjoint_fail_two_nonpos
#print axioms LonelyRunner.single_carrier_shape
#print axioms LonelyRunner.lonely_of_union_bound

-- M44（K5Rescue：S 族残差证伪与修正）
#print axioms LonelyRunner.not_K5RescueS
#print axioms LonelyRunner.gcd_ne_W_of_maximal
#print axioms LonelyRunner.anchor_killer_maximal
#print axioms LonelyRunner.s_type_lonely_of_K5RescueS'

-- M45（K5G6Fib：G6 纤维机器）
#print axioms LonelyRunner.min_fiber_bad6_iff
#print axioms LonelyRunner.fiber_value6
#print axioms LonelyRunner.mem_fiberBadAll6
#print axioms LonelyRunner.card_eq_sum_fiber6
#print axioms LonelyRunner.fiberBad6_eq_fiberBadAll6
#print axioms LonelyRunner.fiberBad6_eq_empty
#print axioms LonelyRunner.fiber_union_badG6
#print axioms LonelyRunner.fiberBadAll6_card_decomp
#print axioms LonelyRunner.card_fiber_dvd6
#print axioms LonelyRunner.union_badG6_le_five_mul

-- M45（K5RescueAudit：四族复核 + S' 纤维缺口约化）
#print axioms LonelyRunner.not_K5RescueT
#print axioms LonelyRunner.not_K5RescueD
#print axioms LonelyRunner.not_K5RescueM
#print axioms LonelyRunner.K5RescueT'_holds
#print axioms LonelyRunner.d_type_lonely_of_K5RescueD'
#print axioms LonelyRunner.m_type_lonely_of_K5RescueM'
#print axioms LonelyRunner.n_type_lonely_of_K5RescueN'
#print axioms LonelyRunner.t_type_lonely_of_maximal
#print axioms LonelyRunner.K5RescueS'_of_fiberGap
-- M46（K5Affine：仿射计数关闭 + 纤维闭式 + 对径恰一 + 重叠约化）
#print axioms LonelyRunner.k5AffineCount6_holds
#print axioms LonelyRunner.fiberBadAll6_card_formula
#print axioms LonelyRunner.mem_badG6_antipodal
#print axioms LonelyRunner.antipodal_exactly_one
#print axioms LonelyRunner.fiberUnionBad6_card_le
#print axioms LonelyRunner.card_badG6_eq_sum_fiber
#print axioms LonelyRunner.card_union_badG6_eq_sum_fiber
#print axioms LonelyRunner.sum_card_badG6_eq
#print axioms LonelyRunner.K5FiberGapS_of_overlap
#print axioms LonelyRunner.K5RescueS'_of_overlap
#print axioms LonelyRunner.s_type_lonely_of_K5FiberOverlapS
-- M47（K5PinD：D' 钉 W=12 放电；K5PrimN：N' 本原性排除）
#print axioms LonelyRunner.K5RescueD'_holds
#print axioms LonelyRunner.d_type_form
#print axioms LonelyRunner.checkD12_eq
#print axioms LonelyRunner.badG6_union_card_mul
#print axioms LonelyRunner.n_type_primitivity_exclusion
#print axioms LonelyRunner.n_type_lonely_of_primitivity
#print axioms LonelyRunner.n_type_exclusion_sparse
#print axioms LonelyRunner.prim_face_of_univ_gcd
#print axioms LonelyRunner.orbit_G_role
#print axioms LonelyRunner.orbit_H_role
#print axioms LonelyRunner.profile_D
#print axioms LonelyRunner.profile_B
#print axioms LonelyRunner.profile_C
#print axioms LonelyRunner.profile_A
#print axioms LonelyRunner.bb_kill
#print axioms LonelyRunner.bc_kill
#print axioms LonelyRunner.bbcd_neg_kill
#print axioms LonelyRunner.bbcd_pos_kill
#print axioms LonelyRunner.ab_kill
-- M48（K5Ov：交叠层骨架——容斥恒等式 + 五分支析取 + v1 骨架）
#print axioms LonelyRunner.k5FailEq_iff_ovX6
#print axioms LonelyRunner.ovX6_eq
#print axioms LonelyRunner.ovX6_eq_sum_sub_union
#print axioms LonelyRunner.ovX6_nonneg_of_fail
#print axioms LonelyRunner.pair_card_le_sum_sub_union
#print axioms LonelyRunner.pair_cards_le_ovX6_of_fail
#print axioms LonelyRunner.pairSum6_eq_zero_of_ovX6_eq_zero_of_fail
#print axioms LonelyRunner.overlap_fail_cases
#print axioms LonelyRunner.fail_cases_v1
-- M49（K5Sect：截面-3 恒等式 + 下降推论）
#print axioms LonelyRunner.badCond6_p_mul
#print axioms LonelyRunner.mem_badF6_section_three
#print axioms LonelyRunner.badF6_inter_classP_three_card
#print axioms LonelyRunner.badF6_pair_inter_classP_three_card
#print axioms LonelyRunner.badF6_union_inter_classP_three_card
#print axioms LonelyRunner.ovX6_section_three
-- M49（K5B1：B1 分支有限核查与放电）
#print axioms LonelyRunner.checkB1From_0_3
#print axioms LonelyRunner.checkB1From_3_6
#print axioms LonelyRunner.checkB1From_6_9
#print axioms LonelyRunner.checkB1From_9_12
#print axioms LonelyRunner.checkB1From_12_15
#print axioms LonelyRunner.checkB1From_15_18
#print axioms LonelyRunner.checkB1From_18_21
#print axioms LonelyRunner.checkB1From_21_24
#print axioms LonelyRunner.checkB1From_24_27
#print axioms LonelyRunner.checkB1From_27_30
#print axioms LonelyRunner.checkB1From_30_33
#print axioms LonelyRunner.checkB1From_33_36
#print axioms LonelyRunner.badRep6_eq_true_iff
#print axioms LonelyRunner.cover6B_eq_true_iff
#print axioms LonelyRunner.badF6_six_mod36
#print axioms LonelyRunner.calib6_of_maximal
#print axioms LonelyRunner.exists_good_of_checkB1From
#print axioms LonelyRunner.exists_good_of_checkB1
#print axioms LonelyRunner.w6_lonely_of_g6Good
#print axioms LonelyRunner.w6_lonely_of_cover
#print axioms LonelyRunner.w6_lonely_of_fail6
-- M50（K5Tri12：B3 分支 W=12 子层有限核查与放电 + 截面分量形）
#print axioms LonelyRunner.checkTri12From_1
#print axioms LonelyRunner.checkTri12From_2
#print axioms LonelyRunner.checkTri12From_3
#print axioms LonelyRunner.checkTri12From_4
#print axioms LonelyRunner.checkTri12From_5
#print axioms LonelyRunner.checkTri12From_6
#print axioms LonelyRunner.checkTri12From_7
#print axioms LonelyRunner.checkTri12From_8
#print axioms LonelyRunner.checkTri12From_9
#print axioms LonelyRunner.checkTri12From_10
#print axioms LonelyRunner.checkTri12From_11
#print axioms LonelyRunner.checkTri12From_13
#print axioms LonelyRunner.checkTri12From_14
#print axioms LonelyRunner.checkTri12From_15
#print axioms LonelyRunner.checkTri12From_16
#print axioms LonelyRunner.checkTri12From_17
#print axioms LonelyRunner.checkTri12From_19
#print axioms LonelyRunner.checkTri12From_20
#print axioms LonelyRunner.checkTri12From_21
#print axioms LonelyRunner.checkTri12From_22
#print axioms LonelyRunner.checkTri12From_23
#print axioms LonelyRunner.checkTri12From_25
#print axioms LonelyRunner.checkTri12From_26
#print axioms LonelyRunner.checkTri12From_27
#print axioms LonelyRunner.checkTri12From_28
#print axioms LonelyRunner.checkTri12From_29
#print axioms LonelyRunner.checkTri12From_31
#print axioms LonelyRunner.checkTri12From_32
#print axioms LonelyRunner.checkTri12From_33
#print axioms LonelyRunner.checkTri12From_34
#print axioms LonelyRunner.checkTri12From_35
#print axioms LonelyRunner.checkTri12From_of_mem
#print axioms LonelyRunner.typeCover12_eq
#print axioms LonelyRunner.badRep12_eq_true_iff
#print axioms LonelyRunner.cntB12_eq_ind
#print axioms LonelyRunner.one_le_cntB12_iff
#print axioms LonelyRunner.three_le_cntB12_iff
#print axioms LonelyRunner.cntB12_eq_four_iff
#print axioms LonelyRunner.covB12_eq_true_iff
#print axioms LonelyRunner.triB12_eq_true_iff
#print axioms LonelyRunner.quadB12_eq_true_iff
#print axioms LonelyRunner.calib12_of_maximal
#print axioms LonelyRunner.badF6_twelve_mod72
#print axioms LonelyRunner.badG6_twelve_mod72
#print axioms LonelyRunner.exists_rep_of_calib12
#print axioms LonelyRunner.triGood_of_mem
#print axioms LonelyRunner.union_card_lt_of_checkTri12
#print axioms LonelyRunner.tri12_union_bound
#print axioms LonelyRunner.tri12_lonely_of_cover
#print axioms LonelyRunner.tri12_lonely_of_fail12
#print axioms LonelyRunner.badF6_triple_inter_classP_three_card
#print axioms LonelyRunner.badF6_quad_inter_classP_three_card
#print axioms LonelyRunner.tripSum6_section_three_eq
#print axioms LonelyRunner.quadCard6_section_three_eq
#print axioms LonelyRunner.good12_not_mem
#print axioms LonelyRunner.ambient12_card

-- M51（K5Ov12：B2/B4 分支 W=12 子层有限核查与放电 + W=6 接线）
#print axioms LonelyRunner.carrier_iff_badF6_empty
#print axioms LonelyRunner.noTriB12_eq_true_iff
#print axioms LonelyRunner.carrB12_eq_true_iff
#print axioms LonelyRunner.checkQuad12From_1
#print axioms LonelyRunner.checkQuad12From_2
#print axioms LonelyRunner.checkQuad12From_3
#print axioms LonelyRunner.checkQuad12From_4
#print axioms LonelyRunner.checkQuad12From_5
#print axioms LonelyRunner.checkQuad12From_6
#print axioms LonelyRunner.checkQuad12From_7
#print axioms LonelyRunner.checkQuad12From_8
#print axioms LonelyRunner.checkQuad12From_9
#print axioms LonelyRunner.checkQuad12From_10
#print axioms LonelyRunner.checkQuad12From_11
#print axioms LonelyRunner.checkQuad12From_13
#print axioms LonelyRunner.checkQuad12From_14
#print axioms LonelyRunner.checkQuad12From_15
#print axioms LonelyRunner.checkQuad12From_16
#print axioms LonelyRunner.checkQuad12From_17
#print axioms LonelyRunner.checkQuad12From_19
#print axioms LonelyRunner.checkQuad12From_20
#print axioms LonelyRunner.checkQuad12From_21
#print axioms LonelyRunner.checkQuad12From_22
#print axioms LonelyRunner.checkQuad12From_23
#print axioms LonelyRunner.checkQuad12From_25
#print axioms LonelyRunner.checkQuad12From_26
#print axioms LonelyRunner.checkQuad12From_27
#print axioms LonelyRunner.checkQuad12From_28
#print axioms LonelyRunner.checkQuad12From_29
#print axioms LonelyRunner.checkQuad12From_31
#print axioms LonelyRunner.checkQuad12From_32
#print axioms LonelyRunner.checkQuad12From_33
#print axioms LonelyRunner.checkQuad12From_34
#print axioms LonelyRunner.checkQuad12From_35
#print axioms LonelyRunner.checkPc12From_1
#print axioms LonelyRunner.checkPc12From_2
#print axioms LonelyRunner.checkPc12From_3
#print axioms LonelyRunner.checkPc12From_4
#print axioms LonelyRunner.checkPc12From_5
#print axioms LonelyRunner.checkPc12From_6
#print axioms LonelyRunner.checkPc12From_7
#print axioms LonelyRunner.checkPc12From_8
#print axioms LonelyRunner.checkPc12From_9
#print axioms LonelyRunner.checkPc12From_10
#print axioms LonelyRunner.checkPc12From_11
#print axioms LonelyRunner.checkPc12From_13
#print axioms LonelyRunner.checkPc12From_14
#print axioms LonelyRunner.checkPc12From_15
#print axioms LonelyRunner.checkPc12From_16
#print axioms LonelyRunner.checkPc12From_17
#print axioms LonelyRunner.checkPc12From_19
#print axioms LonelyRunner.checkPc12From_20
#print axioms LonelyRunner.checkPc12From_21
#print axioms LonelyRunner.checkPc12From_22
#print axioms LonelyRunner.checkPc12From_23
#print axioms LonelyRunner.checkPc12From_25
#print axioms LonelyRunner.checkPc12From_26
#print axioms LonelyRunner.checkPc12From_27
#print axioms LonelyRunner.checkPc12From_28
#print axioms LonelyRunner.checkPc12From_29
#print axioms LonelyRunner.checkPc12From_31
#print axioms LonelyRunner.checkPc12From_32
#print axioms LonelyRunner.checkPc12From_33
#print axioms LonelyRunner.checkPc12From_34
#print axioms LonelyRunner.checkPc12From_35
#print axioms LonelyRunner.checkQuad12From_of_mem
#print axioms LonelyRunner.quadGood_of_mem
#print axioms LonelyRunner.union_card_lt_of_checkQuad12
#print axioms LonelyRunner.quad12_union_bound
#print axioms LonelyRunner.quad12_lonely_of_cover
#print axioms LonelyRunner.quad12_lonely_of_fail12
#print axioms LonelyRunner.checkPc12From_of_mem
#print axioms LonelyRunner.pcGood_of_mem
#print axioms LonelyRunner.union_card_lt_of_checkPc12
#print axioms LonelyRunner.paircarr12_union_bound
#print axioms LonelyRunner.paircarr12_lonely_of_cover
#print axioms LonelyRunner.paircarr12_lonely_of_fail12
#print axioms LonelyRunner.quad6_lonely_of_fail6
#print axioms LonelyRunner.paircarr6_lonely_of_fail6
#print axioms LonelyRunner.mem_badF6_mul
#print axioms LonelyRunner.card_eq_mul_of_mem_iff
#print axioms LonelyRunner.badF6_card_mul
#print axioms LonelyRunner.badF6_inter_card_mul
#print axioms LonelyRunner.badF6_triple_inter_card_mul
#print axioms LonelyRunner.badF6_quad_inter_card_mul
#print axioms LonelyRunner.badF6_union_card_mul
#print axioms LonelyRunner.pairSum6_mul
#print axioms LonelyRunner.tripSum6_mul
#print axioms LonelyRunner.quadCard6_mul
#print axioms LonelyRunner.ovX6_mul
#print axioms LonelyRunner.mem_badF6_union_mul
#print axioms LonelyRunner.badF6_union_eq_range_mul_iff
#print axioms LonelyRunner.k5UnionBound_mul_iff
#print axioms LonelyRunner.carrier_prod_mul_iff
#print axioms LonelyRunner.k5OvCarrier_mul_iff
#print axioms LonelyRunner.k5OvTri_mul_iff
#print axioms LonelyRunner.k5OvQuad_mul_iff
#print axioms LonelyRunner.k5OvPairCarr_mul_iff
#print axioms LonelyRunner.mul_mod36_of_mod36_aux
#print axioms LonelyRunner.union_bound_six_of_cover
#print axioms LonelyRunner.core_gcd_eq_one
#print axioms LonelyRunner.resid_of_prim_core
#print axioms LonelyRunner.K5OvTriResid_of_prim_core
#print axioms LonelyRunner.K5OvQuadResid_of_prim_core
#print axioms LonelyRunner.K5OvPairCarrResid_of_prim_core
#print axioms LonelyRunner.three_dvd_W_of_ge6Of_eq_zero
#print axioms LonelyRunner.three_dvd_W_of_balanced
#print axioms LonelyRunner.not_carrier_of_balanced
#print axioms LonelyRunner.k5OvPair_of_balanced
#print axioms LonelyRunner.three_mul_ovX6_of_balanced
#print axioms LonelyRunner.fail_descent_three
#print axioms LonelyRunner.mem_secMod3
#print axioms LonelyRunner.classP_three_eq_secMod3_one
#print axioms LonelyRunner.card_eq_sum_card_inter_secMod3
#print axioms LonelyRunner.secOv6_nonneg
#print axioms LonelyRunner.card_inter_secMod3_zero_eq_two
#print axioms LonelyRunner.card_badF6_inter_secMod3_zero_eq_two
#print axioms LonelyRunner.card_union_inter_secMod3_zero_eq_two
#print axioms LonelyRunner.ovX6_eq_secOv3_add
#print axioms LonelyRunner.fail_descent_terminal
#print axioms LonelyRunner.balanced_descent_terminal
#print axioms LonelyRunner.balanced_lonely_of_resid
#print axioms LonelyRunner.balanced_lonely_at_six
