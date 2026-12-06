/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubeRoot6Map.PaperDraft2

/-!
# Complete Unified Pure-Kernel Axiom Verification for `CubeRoot6Map` (Draft 2)

Verifies that 100% of public theorems and lemmas across `CubeRoot6Map` (`177` upstream core
theorems across `Defs`, `Hidden3n`, `CycleBound`, `WeylTorus`, `OddRunDensity`, and `Examples`
+ `17` Draft 2 alignment and helper theorems in `PaperDraft2` = `194` audited declarations)
depend strictly on a subset of Lean 4's three standard foundational axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `Lean.trustCompiler`, zero custom axioms).
-/

-- Defs.lean (43 public theorems)
#print axioms CubeRoot6Map.icbrt_le
#print axioms CubeRoot6Map.lt_succ_icbrt
#print axioms CubeRoot6Map.icbrt_eq_iff
#print axioms CubeRoot6Map.T_even
#print axioms CubeRoot6Map.T_odd
#print axioms CubeRoot6Map.T_two_mul
#print axioms CubeRoot6Map.T_one
#print axioms CubeRoot6Map.T_two
#print axioms CubeRoot6Map.beta_pos
#print axioms CubeRoot6Map.beta_nonneg
#print axioms CubeRoot6Map.beta_cube
#print axioms CubeRoot6Map.one_lt_beta
#print axioms CubeRoot6Map.beta_lt_eleven_sixths
#print axioms CubeRoot6Map.beta_lt_two
#print axioms CubeRoot6Map.linIndep_one_beta_betaSq
#print axioms CubeRoot6Map.irrational_beta
#print axioms CubeRoot6Map.fortyEight_mul_cube_ne_cube
#print axioms CubeRoot6Map.fortyEight_mul_cube_ne_odd_cube
#print axioms CubeRoot6Map.mul_beta_ne_half_int
#print axioms CubeRoot6Map.oddStep_eq_iff_cube
#print axioms CubeRoot6Map.oddStep_ge_two
#print axioms CubeRoot6Map.oddStep_pos
#print axioms CubeRoot6Map.T_odd_eq_iff_cube
#print axioms CubeRoot6Map.T_odd_eq_iff_real
#print axioms CubeRoot6Map.T_odd_eq_round
#print axioms CubeRoot6Map.T_pos
#print axioms CubeRoot6Map.T_iterate_pos
#print axioms CubeRoot6Map.T_odd_eq_beta_mul_add_err
#print axioms CubeRoot6Map.abs_err_lt_half
#print axioms CubeRoot6Map.err_gt_neg_half
#print axioms CubeRoot6Map.err_lt_half
#print axioms CubeRoot6Map.err_ne_zero
#print axioms CubeRoot6Map.T_odd_lt_beta_mul_add_half
#print axioms CubeRoot6Map.T_odd_gt_beta_mul_sub_half
#print axioms CubeRoot6Map.T_odd_gt_self
#print axioms CubeRoot6Map.reachesOne_one
#print axioms CubeRoot6Map.reachesOne_two
#print axioms CubeRoot6Map.reachesOne_of_step
#print axioms CubeRoot6Map.reachesOne_of_iterate
#print axioms CubeRoot6Map.T_iterate_one_even
#print axioms CubeRoot6Map.T_iterate_one_odd
#print axioms CubeRoot6Map.reaches_one_of_stopping_sweep
#print axioms CubeRoot6Map.reaches_one_of_odd_stopping_sweep

-- Hidden3n.lean (17 public theorems)
#print axioms CubeRoot6Map.beta_error_sum_lt
#print axioms CubeRoot6Map.three_odd_steps_error_eq
#print axioms CubeRoot6Map.abs_three_odd_offset_lt_beta_bound
#print axioms CubeRoot6Map.three_odd_steps_offset_abs_le_three
#print axioms CubeRoot6Map.three_odd_steps_offset_mem
#print axioms CubeRoot6Map.three_odd_steps_d_zero
#print axioms CubeRoot6Map.three_odd_steps_odd_iff_offset_odd
#print axioms CubeRoot6Map.three_odd_steps_offset_eq_round
#print axioms CubeRoot6Map.IsTriplingBlock.step4
#print axioms CubeRoot6Map.executesTriplingPasses_orbit
#print axioms CubeRoot6Map.executesTriplingPasses_of_orbit
#print axioms CubeRoot6Map.tripling_passes_scaling
#print axioms CubeRoot6Map.tripling_passes_error_bound
#print axioms CubeRoot6Map.tripling_passes_length_bound
#print axioms CubeRoot6Map.no_infinite_3n_channel
#print axioms CubeRoot6Map.easy_descent_two_steps
#print axioms CubeRoot6Map.easy_descent_four_steps

-- CycleBound.lean (40 public theorems)
#print axioms CubeRoot6Map.NontrivialCycle.odd_union_even
#print axioms CubeRoot6Map.NontrivialCycle.odd_disjoint_even
#print axioms CubeRoot6Map.NontrivialCycle.a_add_b
#print axioms CubeRoot6Map.NontrivialCycle.iterate_mod
#print axioms CubeRoot6Map.NontrivialCycle.min_le_iterate
#print axioms CubeRoot6Map.NontrivialCycle.m_odd
#print axioms CubeRoot6Map.NontrivialCycle.three_le_m
#print axioms CubeRoot6Map.NontrivialCycle.a_pos
#print axioms CubeRoot6Map.NontrivialCycle.b_pos
#print axioms CubeRoot6Map.NontrivialCycle.not_reachesOne
#print axioms CubeRoot6Map.NontrivialCycle.sweep_lt_m
#print axioms CubeRoot6Map.six_pow_ne_two_pow
#print axioms CubeRoot6Map.mul_log_beta_ne_mul_log_two
#print axioms CubeRoot6Map.abs_log_one_add_lt
#print axioms CubeRoot6Map.cycle_log_sum_identity
#print axioms CubeRoot6Map.cycle_abs_log_diff_lt
#print axioms CubeRoot6Map.cycle_min_lt_bound
#print axioms CubeRoot6Map.cycle_diff_lt_of_sweep
#print axioms CubeRoot6Map.inv_one_sub_exp_neg_le
#print axioms CubeRoot6Map.exp_neg_le_quadratic
#print axioms CubeRoot6Map.cycle_non_nearest_bound
#print axioms CubeRoot6Map.log_one_add_div_one_sub_bounds
#print axioms CubeRoot6Map.log_two_bounds
#print axioms CubeRoot6Map.log_three_bounds
#print axioms CubeRoot6Map.log_beta_eq
#print axioms CubeRoot6Map.log_beta_bounds
#print axioms CubeRoot6Map.beta_tight_bounds
#print axioms CubeRoot6Map.unimodular_linear_form_lower_bound
#print axioms CubeRoot6Map.cycle_min_lt_of_ratio_ge
#print axioms CubeRoot6Map.cycle_min_lt_of_length_le_20
#print axioms CubeRoot6Map.cycle_min_le_88_of_length_le_20
#print axioms CubeRoot6Map.cycle_min_lt_of_length_le_400
#print axioms CubeRoot6Map.cycle_min_lt_of_length_le_3000
#print axioms CubeRoot6Map.cycle_min_lt_of_length_lt_88369
#print axioms CubeRoot6Map.cycle_length_ge_88369_of_min_gt
#print axioms CubeRoot6Map.cycle_min_lt_of_length_lt_266345
#print axioms CubeRoot6Map.cycle_length_ge_266345_of_min_gt
#print axioms CubeRoot6Map.cycle_length_ge_266345_of_sweep
#print axioms CubeRoot6Map.mutation_control_88369_bracket
#print axioms CubeRoot6Map.cubeRoot6Conjecture_iff_no_nontrivial_cycle_and_bounded

-- WeylTorus.lean (5 public theorems)
#print axioms CubeRoot6Map.weyl_mFourier
#print axioms CubeRoot6Map.weyl_continuous_complex
#print axioms CubeRoot6Map.weyl_continuous_real
#print axioms CubeRoot6Map.weyl_open_nullFrontier_indicator
#print axioms CubeRoot6Map.weyl_open_nullFrontier

-- OddRunDensity.lean (30 public theorems)
#print axioms CubeRoot6Map.OddDigit.toInt_odd
#print axioms CubeRoot6Map.OddDigit.toInt_injective
#print axioms CubeRoot6Map.OddDigit.exists_of_odd_abs_le_three
#print axioms CubeRoot6Map.cellErr_three_step_identity
#print axioms CubeRoot6Map.cellErr_affine
#print axioms CubeRoot6Map.cellSet_subset_openErrSquare
#print axioms CubeRoot6Map.oddRunRegion_subset_openErrSquare
#print axioms CubeRoot6Map.cellSet_eq_three_strips
#print axioms CubeRoot6Map.cellSet_isOpen
#print axioms CubeRoot6Map.cellSet_convex
#print axioms CubeRoot6Map.oddRunRegion_isOpen
#print axioms CubeRoot6Map.cellSet_pairwiseDisjoint
#print axioms CubeRoot6Map.oddRunRegion_zero
#print axioms CubeRoot6Map.oddRunArea_zero
#print axioms CubeRoot6Map.oddRunArea_eq_sum_cells
#print axioms CubeRoot6Map.volume_frontier_cellSet
#print axioms CubeRoot6Map.volume_frontier_oddRunRegion
#print axioms CubeRoot6Map.torusEmbed_apply_zero
#print axioms CubeRoot6Map.torusEmbed_apply_one
#print axioms CubeRoot6Map.torusEmbed_continuous
#print axioms CubeRoot6Map.torusEmbed_isOpenMap
#print axioms CubeRoot6Map.torusEmbed_injOn_closedErrSquare
#print axioms CubeRoot6Map.torusMeasure_torusEmbed_image
#print axioms CubeRoot6Map.torusMeasure_frontier_torusEmbed_oddRunRegion
#print axioms CubeRoot6Map.kroneckerPt_odd_zero
#print axioms CubeRoot6Map.kroneckerPt_odd_one
#print axioms CubeRoot6Map.hasOddRun_iff_err_mem_oddRunRegion
#print axioms CubeRoot6Map.hasOddRun_iff_mem_torusEmbed
#print axioms CubeRoot6Map.odd_run_density_law
#print axioms CubeRoot6Map.odd_run_density_three

-- Examples.lean (42 public theorems)
#print axioms CubeRoot6Map.T_odd_eq_of_cube
#print axioms CubeRoot6Map.T_floor_odd_eq_of_cube
#print axioms CubeRoot6Map.T_ceil_odd_eq_of_cube
#print axioms CubeRoot6Map.T_floor_two_mul
#print axioms CubeRoot6Map.T_ceil_two_mul
#print axioms CubeRoot6Map.T_3
#print axioms CubeRoot6Map.T_5
#print axioms CubeRoot6Map.T_7
#print axioms CubeRoot6Map.T_9
#print axioms CubeRoot6Map.T_11
#print axioms CubeRoot6Map.T_13
#print axioms CubeRoot6Map.T_15
#print axioms CubeRoot6Map.T_17
#print axioms CubeRoot6Map.T_19
#print axioms CubeRoot6Map.T_table_1_to_20
#print axioms CubeRoot6Map.orbit_start_3
#print axioms CubeRoot6Map.T_27
#print axioms CubeRoot6Map.T_49
#print axioms CubeRoot6Map.T_89
#print axioms CubeRoot6Map.T_81
#print axioms CubeRoot6Map.T_147
#print axioms CubeRoot6Map.T_267
#print axioms CubeRoot6Map.T_485
#print axioms CubeRoot6Map.T_881
#print axioms CubeRoot6Map.T_1601
#print axioms CubeRoot6Map.orbit_start_15_prefix
#print axioms CubeRoot6Map.orbit_start_27_tripling
#print axioms CubeRoot6Map.T_51
#print axioms CubeRoot6Map.T_93
#print axioms CubeRoot6Map.T_169
#print axioms CubeRoot6Map.T_307
#print axioms CubeRoot6Map.T_279
#print axioms CubeRoot6Map.T_507
#print axioms CubeRoot6Map.T_921
#print axioms CubeRoot6Map.orbit_start_51_pos_one
#print axioms CubeRoot6Map.orbit_start_93_double_tripling
#print axioms CubeRoot6Map.smallest_triplingBlock_27
#print axioms CubeRoot6Map.smallest_double_triplingPass_93
#print axioms CubeRoot6Map.mutation_control_1_floor_cycles
#print axioms CubeRoot6Map.mutation_control_2_ceil_cycles
#print axioms CubeRoot6Map.mutation_control_3_cube_bracket
#print axioms CubeRoot6Map.mutation_control_4_offset_pos_three

-- PaperDraft2.lean (17 public theorems)
#print axioms CubeRoot6Map.icbrt_eq_natFloor_rpow
#print axioms CubeRoot6Map.T_odd_eq_natFloor_formula
#print axioms CubeRoot6Map.T_odd_unique_nearest_int
#print axioms CubeRoot6Map.no_infinite_3n_channel_orbit
#print axioms CubeRoot6Map.smallest_neg_one_block_15
#print axioms CubeRoot6Map.smallest_pos_one_block_51
#print axioms CubeRoot6Map.cycle_floor_266345_critical_pair
#print axioms CubeRoot6Map.floor_cycle_11_least_period_24
#print axioms CubeRoot6Map.cycle_bound_free_pair_floor_266345
#print axioms CubeRoot6Map.oddRunArea_pos
#print axioms CubeRoot6Map.paper_prop1_cube_criterion
#print axioms CubeRoot6Map.paper_thm2_hidden_3n
#print axioms CubeRoot6Map.paper_prop3_easy_descents
#print axioms CubeRoot6Map.paper_thm4_cycle_bound
#print axioms CubeRoot6Map.paper_thm5_odd_run_density
#print axioms CubeRoot6Map.paper_prop6_kernel_checks
#print axioms CubeRoot6Map.paper_prop7_committed_sweep
