/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Pair
import TSPConstant.Limit.PairFacts

/-!
# Axiom audit of WP-T2

Every declaration of `TSPConstant/Limit/PairFacts.lean` and `TSPConstant/Terms/Pair.lean` (112
declarations: the frozen `Ew_le_tail`, `integrableOn_Ew` and `limsup_pair_le` of Proposition 5.1
and Lemma 5.2, and the helpers in `TSPConstant.WP_T2`) uses only `propext`, `Classical.choice`
and `Quot.sound`, or fewer; no `sorryAx` appears. The build fails if one of these lists changes
(BLUEPRINT.md Section 7.1, check A3).
-/

/-- info: 'TSPConstant.WP_T2.pw_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.pw_nonneg

/-- info: 'TSPConstant.WP_T2.poiCdf_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiCdf_nonneg

/-- info: 'TSPConstant.WP_T2.poiCdf_le_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiCdf_le_one

/-- info: 'TSPConstant.WP_T2.poiCdf_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiCdf_mono

/-- info: 'TSPConstant.WP_T2.continuous_pw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.continuous_pw

/-- info: 'TSPConstant.WP_T2.continuous_poiCdf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.continuous_poiCdf

/-- info: 'TSPConstant.WP_T2.poiCdf_neg_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiCdf_neg_one

/-- info: 'TSPConstant.WP_T2.poiCdf_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiCdf_zero

/-- info: 'TSPConstant.WP_T2.poiCdf_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiCdf_one

/-- info: 'TSPConstant.WP_T2.poiCdf_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiCdf_two

/-- info: 'TSPConstant.WP_T2.pw_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.pw_zero

/-- info: 'TSPConstant.WP_T2.pw_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.pw_one

/-- info: 'TSPConstant.WP_T2.pw_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.pw_two

/-- info: 'TSPConstant.WP_T2.sum_pw_mul_poiCdf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.sum_pw_mul_poiCdf

/-- info: 'TSPConstant.WP_T2.tail1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tail1

/-- info: 'TSPConstant.WP_T2.tail2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tail2

/-- info: 'TSPConstant.WP_T2.tail1_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tail1_eq

/-- info: 'TSPConstant.WP_T2.tail2_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tail2_eq

/-- info: 'TSPConstant.WP_T2.tail1_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tail1_nonneg

/-- info: 'TSPConstant.WP_T2.tail2_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tail2_nonneg

/-- info: 'TSPConstant.WP_T2.tail1_le_tail2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tail1_le_tail2

/-- info: 'TSPConstant.WP_T2.tail2_le_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tail2_le_one

/-- info: 'TSPConstant.WP_T2.tail2_le_gauss' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tail2_le_gauss

/-- info: 'TSPConstant.WP_T2.continuous_tail1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.continuous_tail1

/-- info: 'TSPConstant.WP_T2.continuous_tail2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.continuous_tail2

/-- info: 'TSPConstant.WP_T2.integrable_tail2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.integrable_tail2

/-- info: 'TSPConstant.WP_T2.integrable_tail1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.integrable_tail1

/-- info: 'TSPConstant.WP_T2.Theta_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.Theta_eq

/-- info: 'TSPConstant.WP_T2.Theta_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.Theta_nonneg

/-- info: 'TSPConstant.WP_T2.Theta_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.Theta_le

/-- info: 'TSPConstant.WP_T2.antitone_Theta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.antitone_Theta

/-- info: 'TSPConstant.WP_T2.measurable_Theta' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_Theta

/-- info: 'TSPConstant.WP_T2.lens_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.lens_nonneg

/-- info: 'TSPConstant.WP_T2.volume_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.volume_cdisk

/-- info: 'TSPConstant.WP_T2.lens_le_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.lens_le_left

/-- info: 'TSPConstant.WP_T2.lens_le_right' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.lens_le_right

/-- info: 'TSPConstant.WP_T2.measurable_lens' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_lens

/-- info: 'TSPConstant.WP_T2.GJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.GJ_eq

/-- info: 'TSPConstant.WP_T2.GJ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.GJ_nonneg

/-- info: 'TSPConstant.WP_T2.ite_one_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.ite_one_two

/-- info: 'TSPConstant.WP_T2.ite_one_two_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.ite_one_two_le

/-- info: 'TSPConstant.WP_T2.GJ_le_tail2_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.GJ_le_tail2_left

/-- info: 'TSPConstant.WP_T2.GJ_le_tail2_right' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.GJ_le_tail2_right

/-- info: 'TSPConstant.WP_T2.GJ_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.GJ_le_one

/-- info: 'TSPConstant.WP_T2.poiCdf_ite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiCdf_ite

/-- info: 'TSPConstant.WP_T2.measurable_GJ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_GJ

/-- info: 'TSPConstant.WP_T2.measurable_GJ_comp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_GJ_comp

/-- info: 'TSPConstant.WP_T2.aJ_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.aJ_pos

/-- info: 'TSPConstant.WP_T2.lt_aJ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.lt_aJ

/-- info: 'TSPConstant.WP_T2.measurable_aJ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_aJ

/-- info: 'TSPConstant.WP_T2.measurable_setIntegral_Ioc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_setIntegral_Ioc

/-- info: 'TSPConstant.WP_T2.measurable_intervalIntegral_param' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_intervalIntegral_param

/-- info: 'TSPConstant.WP_T2.Ew_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.Ew_eq

/-- info: 'TSPConstant.WP_T2.measurable_Ew' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_Ew

/-- info: 'TSPConstant.WP_T2.Ew_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.Ew_nonneg

/-- info: 'TSPConstant.WP_T2.measurable_GJ_diag' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_GJ_diag

/-- info: 'TSPConstant.WP_T2.intervalIntegrable_GJ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.intervalIntegrable_GJ

/-- info: 'TSPConstant.WP_T2.integral_GJ_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.integral_GJ_le

/-- info: 'TSPConstant.WP_T2.Ew_le_tail2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.Ew_le_tail2

/-- info: 'TSPConstant.WP_T2.setIntegral_tail2_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.setIntegral_tail2_le

/-- info: 'TSPConstant.WP_T2.integrableOn_Ew'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.integrableOn_Ew'

/-- info: 'TSPConstant.Ew_le_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ew_le_tail

/-- info: 'TSPConstant.integrableOn_Ew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.integrableOn_Ew

/-- info: 'TSPConstant.WP_T2.lt_third_marked_one_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.lt_third_marked_one_iff

/-- info: 'TSPConstant.WP_T2.marked_stdTuple_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.marked_stdTuple_one

/-- info: 'TSPConstant.WP_T2.Dn_marked_one_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.Dn_marked_one_zero

/-- info: 'TSPConstant.WP_T2.countIn_diff_add_inter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.countIn_diff_add_inter

/-- info: 'TSPConstant.WP_T2.tball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tball

/-- info: 'TSPConstant.WP_T2.measurableSet_tball' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurableSet_tball

/-- info: 'TSPConstant.WP_T2.regions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.regions

/-- info: 'TSPConstant.WP_T2.regions_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.regions_zero

/-- info: 'TSPConstant.WP_T2.regions_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.regions_one

/-- info: 'TSPConstant.WP_T2.regions_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.regions_two

/-- info: 'TSPConstant.WP_T2.measurableSet_regions' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurableSet_regions

/-- info: 'TSPConstant.WP_T2.pairwise_disjoint_regions' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.pairwise_disjoint_regions

/-- info: 'TSPConstant.WP_T2.jointSet' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.jointSet

/-- info: 'TSPConstant.WP_T2.setOf_joint_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.setOf_joint_eq

/-- info: 'TSPConstant.WP_T2.planeRegions' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.planeRegions

/-- info: 'TSPConstant.WP_T2.planeArea' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.planeArea

/-- info: 'TSPConstant.WP_T2.measurableSet_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurableSet_cdisk

/-- info: 'TSPConstant.WP_T2.volume_planeRegions_ne_top' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.volume_planeRegions_ne_top

/-- info: 'TSPConstant.WP_T2.eventually_area_regions' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.eventually_area_regions

/-- info: 'TSPConstant.WP_T2.euclidDist_zero_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.euclidDist_zero_left

/-- info: 'TSPConstant.WP_T2.euclidDist_zero_axis' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.euclidDist_zero_axis

/-- info: 'TSPConstant.WP_T2.volume_cdisk_inter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.volume_cdisk_inter

/-- info: 'TSPConstant.WP_T2.planeArea_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.planeArea_one

/-- info: 'TSPConstant.WP_T2.planeArea_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.planeArea_zero

/-- info: 'TSPConstant.WP_T2.planeArea_two' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.planeArea_two

/-- info: 'TSPConstant.WP_T2.poissonMeasure_le_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poissonMeasure_le_eq

/-- info: 'TSPConstant.WP_T2.jointBox' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.jointBox

/-- info: 'TSPConstant.WP_T2.mem_jointBox' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.mem_jointBox

/-- info: 'TSPConstant.WP_T2.jointSet_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.jointSet_eq

/-- info: 'TSPConstant.WP_T2.poiVec_jointBox' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiVec_jointBox

/-- info: 'TSPConstant.WP_T2.poiVec_jointSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiVec_jointSet

/-- info: 'TSPConstant.WP_T2.cast_ite_one_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.cast_ite_one_two

/-- info: 'TSPConstant.WP_T2.poiVec_planeArea' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.poiVec_planeArea

/-- info: 'TSPConstant.WP_T2.tendsto_torPi_joint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tendsto_torPi_joint

/-- info: 'TSPConstant.WP_T2.ofReal_max_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.ofReal_max_zero

/-- info: 'TSPConstant.WP_T2.lintegral_posPart_sub_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.lintegral_posPart_sub_eq

/-- info: 'TSPConstant.WP_T2.lintegral_joint_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.lintegral_joint_eq

/-- info: 'TSPConstant.WP_T2.measurable_third_marked' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.measurable_third_marked

/-- info: 'TSPConstant.WP_T2.wPair_marked_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.wPair_marked_eq

/-- info: 'TSPConstant.WP_T2.condMean_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.condMean_eq

/-- info: 'TSPConstant.WP_T2.tendsto_lintegral_Ioi_third' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tendsto_lintegral_Ioi_third

/-- info: 'TSPConstant.WP_T2.tendsto_lintegral_joint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tendsto_lintegral_joint

/-- info: 'TSPConstant.WP_T2.tendsto_condMean' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tendsto_condMean

/-- info: 'TSPConstant.WP_T2.lintegral_ofReal_Ew' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.lintegral_ofReal_Ew

/-- info: 'TSPConstant.WP_T2.tupleOfPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tupleOfPair

/-- info: 'TSPConstant.WP_T2.sum_tuple_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.sum_tuple_one

/-- info: 'TSPConstant.WP_T2.ofReal_pairSum_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.ofReal_pairSum_eq

/-- info: 'TSPConstant.WP_T2.tendsto_perPoint_pair' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T2.tendsto_perPoint_pair

/-- info: 'TSPConstant.limsup_pair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.limsup_pair_le
