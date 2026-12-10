/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.GapDeg

/-!
# Axiom audit of WP-P5c

Acceptance check A3 of BLUEPRINT.md Section 7.1 for package WP-P5c (`Prob/Poisson/GapDeg`
and its helper modules): every theorem of the package, public or helper (95 theorems),
uses only `propext`, `Classical.choice` and `Quot.sound`; no theorem depends on an unproved
frozen statement. The build fails if one of these lists changes.
-/

/-! ### `Prob/Poisson/GapDeg/Count` -/

/-- info: 'TSPConstant.WP_P5c.sum_pw_equiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.sum_pw_equiv

/-- info: 'TSPConstant.tendsto_torPi_countFun_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_countFun_free

/-- info: 'TSPConstant.tendsto_torPi_countFun' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_countFun

/-- info: 'TSPConstant.WP_P5c.eventually_subset_cubeQ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.eventually_subset_cubeQ

/-- info: 'TSPConstant.tendsto_torPi_torLift_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_torLift_free

/-- info: 'TSPConstant.WP_P5c.toReal_inter_sdiff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.toReal_inter_sdiff

/-- info: 'TSPConstant.WP_P5c.inter_iInter_fin_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.inter_iInter_fin_three

/-- info: 'TSPConstant.WP_P5c.toReal_slot0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.toReal_slot0

/-- info: 'TSPConstant.WP_P5c.toReal_slot1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.toReal_slot1

/-- info: 'TSPConstant.toReal_inter_iInter_sdiff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.toReal_inter_iInter_sdiff

/-! ### `Prob/Poisson/GapDeg/Marked` -/

/-- info: 'TSPConstant.WP_P5c.countIn_inter_add_sdiff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.countIn_inter_add_sdiff

/-- info: 'TSPConstant.WP_P5c.countIn_add_sdiff_of_subset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.countIn_add_sdiff_of_subset

/-- info: 'TSPConstant.WP_P5c.countIn_le_of_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.countIn_le_of_subset

/-- info: 'TSPConstant.WP_P5c.mem_map_erase_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.mem_map_erase_iff

/-- info: 'TSPConstant.lt_kth_marked_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lt_kth_marked_iff

/-- info: 'TSPConstant.WP_P5c.euclidDist_origin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.euclidDist_origin

/-- info: 'TSPConstant.WP_P5c.torBall_zero_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.torBall_zero_eq

/-- info: 'TSPConstant.WP_P5c.torBall_eq_preimage' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.torBall_eq_preimage

/-- info: 'TSPConstant.WP_P5c.tendsto_size' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.tendsto_size

/-- info: 'TSPConstant.WP_P5c.eventually_torBall_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.eventually_torBall_eq

/-- info: 'TSPConstant.WP_P5c.eventually_mem_cubeQ_size' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.eventually_mem_cubeQ_size

/-- info: 'TSPConstant.lt_kth_marked_one_origin_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lt_kth_marked_one_origin_iff

/-- info: 'TSPConstant.lt_kth_marked_one_point_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lt_kth_marked_one_point_iff

/-- info: 'TSPConstant.lt_kth_marked_zero_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lt_kth_marked_zero_iff

/-! ### `Prob/Poisson/GapDeg/Gap` -/

/-- info: 'TSPConstant.WP_P5c.isBounded_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.isBounded_cdisk

/-- info: 'TSPConstant.WP_P5c.cdisk_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.cdisk_mono

/-- info: 'TSPConstant.WP_P5c.area_sdiff_add_inter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.area_sdiff_add_inter

/-- info: 'TSPConstant.WP_P5c.area_sdiff_of_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.area_sdiff_of_subset

/-- info: 'TSPConstant.WP_P5c.area_cdisk_origin_inter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.area_cdisk_origin_inter

/-- info: 'TSPConstant.WP_P5c.lt_three_of_mem_guEvent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.lt_three_of_mem_guEvent

/-- info: 'TSPConstant.sum_guEvent_eq_Gu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_guEvent_eq_Gu

/-- info: 'TSPConstant.WP_P5c.area_ring3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.area_ring3

/-- info: 'TSPConstant.WP_P5c.area_ring3_inter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.area_ring3_inter

/-- info: 'TSPConstant.WP_P5c.volume_ring3_ne_top' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.volume_ring3_ne_top

/-- info: 'TSPConstant.WP_P5c.measurableSet_ring3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.measurableSet_ring3

/-- info: 'TSPConstant.WP_P5c.isBounded_ring3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.isBounded_ring3

/-- info: 'TSPConstant.WP_P5c.area_guAtom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.area_guAtom

/-- info: 'TSPConstant.WP_P5c.measurableSet_guAtom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.measurableSet_guAtom

/-- info: 'TSPConstant.WP_P5c.isBounded_guAtom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.isBounded_guAtom

/-- info: 'TSPConstant.WP_P5c.guLabel_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.guLabel_eq

/-- info: 'TSPConstant.WP_P5c.pairwise_disjoint_guAtom' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.pairwise_disjoint_guAtom

/-- info: 'TSPConstant.WP_P5c.guAtom_inl_castSucc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.guAtom_inl_castSucc

/-- info: 'TSPConstant.WP_P5c.countIn_ring3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.countIn_ring3

/-- info: 'TSPConstant.WP_P5c.countIn_disk_eq_rings' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.countIn_disk_eq_rings

/-- info: 'TSPConstant.WP_P5c.sum_filter_le_fin_three' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.sum_filter_le_fin_three

/-- info: 'TSPConstant.WP_P5c.guEvent_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.guEvent_iff

/-- info: 'TSPConstant.WP_P5c.runMax_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.runMax_mono

/-- info: 'TSPConstant.tendsto_torPi_Gu_count' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_Gu_count

/-- info: 'TSPConstant.WP_P5c.runMax_count_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.runMax_count_iff

/-- info: 'TSPConstant.WP_P5c.monotone_countIn_disk_add' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.monotone_countIn_disk_add

/-- info: 'TSPConstant.WP_P5c.monotone_countIn_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.monotone_countIn_disk

/-- info: 'TSPConstant.tendsto_torPi_Gu' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_Gu

/-- info: 'TSPConstant.WP_P5c.lt_three_of_mem_g0Event' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.lt_three_of_mem_g0Event

/-- info: 'TSPConstant.WP_P5c.g0Event_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.g0Event_iff

/-- info: 'TSPConstant.WP_P5c.pairwise_disjoint_ring3' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.pairwise_disjoint_ring3

/-- info: 'TSPConstant.sum_g0Event_eq_G0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_g0Event_eq_G0

/-- info: 'TSPConstant.tendsto_torPi_G0_count' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_G0_count

/-- info: 'TSPConstant.tendsto_torPi_G0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_G0

/-- info: 'TSPConstant.G0_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.G0_nonneg

/-- info: 'TSPConstant.Gu_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gu_nonneg

/-- info: 'TSPConstant.toReal_cell_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.toReal_cell_eq

/-- info: 'TSPConstant.toReal_cell_and_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.toReal_cell_and_eq

/-- info: 'TSPConstant.tendsto_torPi_cell_G0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_cell_G0

/-- info: 'TSPConstant.tendsto_torPi_cell_Gu' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_cell_Gu

/-! ### `Prob/Poisson/GapDeg/Degree` -/

/-- info: 'TSPConstant.WP_P5c.mem_venn_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.mem_venn_iff

/-- info: 'TSPConstant.WP_P5c.disjoint_venn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.disjoint_venn

/-- info: 'TSPConstant.WP_P5c.venn_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.venn_subset

/-- info: 'TSPConstant.WP_P5c.measurableSet_venn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.measurableSet_venn

/-- info: 'TSPConstant.WP_P5c.countIn_eq_sum_venn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.countIn_eq_sum_venn

/-- info: 'TSPConstant.WP_P5c.area_iUnion_eq_sum_venn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.area_iUnion_eq_sum_venn

/-- info: 'TSPConstant.WP_P5c.lt_three_of_mem_threeEvent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.lt_three_of_mem_threeEvent

/-- info: 'TSPConstant.sum_threeEvent_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_threeEvent_eq

/-- info: 'TSPConstant.tendsto_torPi_threeSets' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_threeSets

/-- info: 'TSPConstant.WP_P5c.preimage_mSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.preimage_mSet

/-- info: 'TSPConstant.WP_P5c.area_venn_mSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.area_venn_mSet

/-- info: 'TSPConstant.WP_P5c.measurableSet_set' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.measurableSet_set

/-- info: 'TSPConstant.WP_P5c.volume_set_ne_top' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.volume_set_ne_top

/-- info: 'TSPConstant.WP_P5c.Ueps_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.Ueps_eq

/-- info: 'TSPConstant.WP_P5c.measurableSet_mSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.measurableSet_mSet

/-- info: 'TSPConstant.WP_P5c.isBounded_mSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.isBounded_mSet

/-- info: 'TSPConstant.WP_P5c.disjoint_mSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.disjoint_mSet

/-- info: 'TSPConstant.tendsto_torPi_mSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_mSet

/-- info: 'TSPConstant.WP_P5c.countIn_sdiff_of_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.countIn_sdiff_of_eq_zero

/-- info: 'TSPConstant.WP_P5c.measurableSet_countIn_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.measurableSet_countIn_le

/-- info: 'TSPConstant.WP_P5c.mSet_of_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.mSet_of_eq

/-- info: 'TSPConstant.WP_P5c.mSet_false_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.mSet_false_subset

/-- info: 'TSPConstant.tendsto_toReal_torPi_mEvent' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_toReal_torPi_mEvent

/-- info: 'TSPConstant.MDisks.probE_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.MDisks.probE_nonneg

/-- info: 'TSPConstant.tendsto_torPi_MDisks' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_MDisks

/-- info: 'TSPConstant.WP_P5c.Ueps_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.Ueps_pos

/-- info: 'TSPConstant.WP_P5c.two_mul_pow_six_mul_probE' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.two_mul_pow_six_mul_probE

/-- info: 'TSPConstant.lintegral_bin_probE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_bin_probE

/-- info: 'TSPConstant.WP_P5c.markedPts_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5c.markedPts_eq

/-- info: 'TSPConstant.eventually_lt_kth_marked_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_lt_kth_marked_iff

/-- info: 'TSPConstant.MDisks.Admissible.limits' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.MDisks.Admissible.limits
