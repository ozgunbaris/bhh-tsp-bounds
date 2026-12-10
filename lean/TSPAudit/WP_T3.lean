/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Closed

/-!
# Axiom audit of WP-T3

Every theorem of `TSPConstant/Terms/Closed.lean` and of its helper modules below
`TSPConstant/Terms/Closed/` (113 declarations: the frozen theorems
`TSPConstant.le_liminf_closedSum_fun` and `TSPConstant.le_liminf_closedSum` and the facts in
`TSPConstant.WP_T3`). 102 of them use exactly `propext`, `Classical.choice` and `Quot.sound`,
the others a subset; none uses `sorryAx`. The build fails if one of these lists changes.
-/

/-- info: 'TSPConstant.WP_T3.measurableSet_closedSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurableSet_closedSet

/-- info: 'TSPConstant.WP_T3.measurable_closedF' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurable_closedF

/-- info: 'TSPConstant.WP_T3.closedF_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.closedF_perm

/-- info: 'TSPConstant.WP_T3.closedF_trans' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.closedF_trans

/-- info: 'TSPConstant.WP_T3.fin3_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_cases

/-- info: 'TSPConstant.WP_T3.sortedT_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.sortedT_inj

/-- info: 'TSPConstant.WP_T3.sum_closedF_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.sum_closedF_le

/-- info: 'TSPConstant.WP_T3.measurableSet_closedEv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurableSet_closedEv

/-- info: 'TSPConstant.WP_T3.ofReal_eq_lintegral_Iio' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.ofReal_eq_lintegral_Iio

/-- info: 'TSPConstant.WP_T3.closedF_eq_lintegral' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.closedF_eq_lintegral

/-- info: 'TSPConstant.WP_T3.measurableSet_closedP_set' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurableSet_closedP_set

/-- info: 'TSPConstant.WP_T3.measurable_closedP' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurable_closedP

/-- info: 'TSPConstant.WP_T3.measurable_closedP_level' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurable_closedP_level

/-- info: 'TSPConstant.WP_T3.condInt_closedF_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.condInt_closedF_eq

/-- info: 'TSPConstant.WP_T3.measurable_closedLam' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurable_closedLam

/-- info: 'TSPConstant.WP_T3.measurable_closedPhi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurable_closedPhi

/-- info: 'TSPConstant.WP_T3.closedPhi_le_liminf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.closedPhi_le_liminf

/-- info: 'TSPConstant.WP_T3.vert_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.vert_zero

/-- info: 'TSPConstant.WP_T3.vert_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.vert_one

/-- info: 'TSPConstant.WP_T3.vert_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.vert_two

/-- info: 'TSPConstant.WP_T3.marked_std' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.marked_std

/-- info: 'TSPConstant.WP_T3.marked_freeIdx' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.marked_freeIdx

/-- info: 'TSPConstant.WP_T3.val_freeIdx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.val_freeIdx

/-- info: 'TSPConstant.WP_T3.freeIdx_notMem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.freeIdx_notMem

/-- info: 'TSPConstant.WP_T3.exists_freeIdx' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.exists_freeIdx

/-- info: 'TSPConstant.WP_T3.card_std' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.card_std

/-- info: 'TSPConstant.WP_T3.eventually_le_sqrt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.eventually_le_sqrt

/-- info: 'TSPConstant.WP_T3.eventually_Dn_std' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.eventually_Dn_std

/-- info: 'TSPConstant.WP_T3.eventually_lt_Dn_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.eventually_lt_Dn_free

/-- info: 'TSPConstant.WP_T3.eventually_Dn_free_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.eventually_Dn_free_le

/-- info: 'TSPConstant.WP_T3.voidT_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.voidT_anti

/-- info: 'TSPConstant.WP_T3.measurableSet_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurableSet_cdisk

/-- info: 'TSPConstant.WP_T3.isBounded_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.isBounded_cdisk

/-- info: 'TSPConstant.WP_T3.measurableSet_iUnion_cdisk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurableSet_iUnion_cdisk

/-- info: 'TSPConstant.WP_T3.isBounded_iUnion_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.isBounded_iUnion_cdisk

/-- info: 'TSPConstant.WP_T3.eventually_subset_cubeQ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.eventually_subset_cubeQ

/-- info: 'TSPConstant.WP_T3.measurableSet_voidT' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurableSet_voidT

/-- info: 'TSPConstant.WP_T3.eventually_measurableSet_voidT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.eventually_measurableSet_voidT

/-- info: 'TSPConstant.WP_T3.tendsto_voidT' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.tendsto_voidT

/-- info: 'TSPConstant.WP_T3.eventually_voidT_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.eventually_voidT_subset

/-- info: 'TSPConstant.WP_T3.list_sum_measure_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.list_sum_measure_le

/-- info: 'TSPConstant.WP_T3.measure_pieces_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measure_pieces_le

/-- info: 'TSPConstant.WP_T3.fin3_ne_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_ne_cases

/-- info: 'TSPConstant.WP_T3.fin3_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_pair

/-- info: 'TSPConstant.WP_T3.fin3_cases_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_cases_at

/-- info: 'TSPConstant.WP_T3.fin3_add_one_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_add_one_ne

/-- info: 'TSPConstant.WP_T3.fin3_add_two_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_add_two_ne

/-- info: 'TSPConstant.WP_T3.fin3_add_two_ne_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_add_two_ne_one

/-- info: 'TSPConstant.WP_T3.fin3_one_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_one_one

/-- info: 'TSPConstant.WP_T3.fin3_one_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_one_two

/-- info: 'TSPConstant.WP_T3.fin3_two_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_two_one

/-- info: 'TSPConstant.WP_T3.fin3_two_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.fin3_two_two

/-- info: 'TSPConstant.WP_T3.radii_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.radii_self

/-- info: 'TSPConstant.WP_T3.radii_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.radii_one

/-- info: 'TSPConstant.WP_T3.radii_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.radii_two

/-- info: 'TSPConstant.WP_T3.hiRadii_self' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.hiRadii_self

/-- info: 'TSPConstant.WP_T3.hiRadii_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.hiRadii_one

/-- info: 'TSPConstant.WP_T3.hiRadii_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.hiRadii_two

/-- info: 'TSPConstant.WP_T3.hiRadii_of_ne' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.hiRadii_of_ne

/-- info: 'TSPConstant.WP_T3.tauBar_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.tauBar_add

/-- info: 'TSPConstant.WP_T3.side_le_longSide' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.side_le_longSide

/-- info: 'TSPConstant.WP_T3.side_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.side_symm

/-- info: 'TSPConstant.WP_T3.tauBar_le_radii' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.tauBar_le_radii

/-- info: 'TSPConstant.WP_T3.tauPlus_conds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.tauPlus_conds

/-- info: 'TSPConstant.WP_T3.strip_conds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.strip_conds

/-- info: 'TSPConstant.WP_T3.vert_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.vert_V

/-- info: 'TSPConstant.WP_T3.measurable_V' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurable_V

/-- info: 'TSPConstant.WP_T3.abs_conds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.abs_conds

/-- info: 'TSPConstant.WP_T3.triV_abs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.triV_abs_eq

/-- info: 'TSPConstant.WP_T3.side_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.side_abs

/-- info: 'TSPConstant.WP_T3.longSide_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.longSide_abs

/-- info: 'TSPConstant.WP_T3.unionArea_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.unionArea_abs

/-- info: 'TSPConstant.WP_T3.ring_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.ring_abs

/-- info: 'TSPConstant.WP_T3.cdisk_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.cdisk_mono

/-- info: 'TSPConstant.WP_T3.boxSet_three' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.boxSet_three

/-- info: 'TSPConstant.WP_T3.measurableSet_annulus' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurableSet_annulus

/-- info: 'TSPConstant.WP_T3.boxSet_hiRadii' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.boxSet_hiRadii

/-- info: 'TSPConstant.WP_T3.disjoint_boxSet_ringSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.disjoint_boxSet_ringSet

/-- info: 'TSPConstant.WP_T3.measurableSet_ringSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurableSet_ringSet

/-- info: 'TSPConstant.WP_T3.area_boxSet_hiRadii' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.area_boxSet_hiRadii

/-- info: 'TSPConstant.WP_T3.avoid_of_mem_voidT' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.avoid_of_mem_voidT

/-- info: 'TSPConstant.WP_T3.hit_of_mem_strip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.hit_of_mem_strip

/-- info: 'TSPConstant.WP_T3.disjoint_box_strip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.disjoint_box_strip

/-- info: 'TSPConstant.WP_T3.disjoint_strip_strip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.disjoint_strip_strip

/-- info: 'TSPConstant.WP_T3.Ioc_disjoint_cases' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.Ioc_disjoint_cases

/-- info: 'TSPConstant.WP_T3.ofReal_list_sum_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.ofReal_list_sum_le

/-- info: 'TSPConstant.WP_T3.exp_mul_le_exp_sub' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.exp_mul_le_exp_sub

/-- info: 'TSPConstant.WP_T3.ofReal_hval_le_closedLam' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.ofReal_hval_le_closedLam

/-- info: 'TSPConstant.WP_T3.ofReal_list_sum_of_nonneg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.ofReal_list_sum_of_nonneg

/-- info: 'TSPConstant.WP_T3.measurable_list_sum_fun' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurable_list_sum_fun

/-- info: 'TSPConstant.WP_T3.lintegral_list_sum_fun' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.lintegral_list_sum_fun

/-- info: 'TSPConstant.WP_T3.le_liminf_add_nat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.le_liminf_add_nat

/-- info: 'TSPConstant.WP_T3.lintegral_box_term' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.lintegral_box_term

/-- info: 'TSPConstant.WP_T3.lintegral_strip_term' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.lintegral_strip_term

/-- info: 'TSPConstant.WP_T3.gS_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.gS_nonneg

/-- info: 'TSPConstant.WP_T3.lintegral_hval' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.lintegral_hval

/-- info: 'TSPConstant.WP_T3.Uplus_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.Uplus_pos

/-- info: 'TSPConstant.WP_T3.strip_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.strip_pos

/-- info: 'TSPConstant.WP_T3.measurable_levelInt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurable_levelInt

/-- info: 'TSPConstant.WP_T3.ofReal_mul_lintegral_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.ofReal_mul_lintegral_eq

/-- info: 'TSPConstant.WP_T3.lintegral_rmin_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.lintegral_rmin_le

/-- info: 'TSPConstant.WP_T3.le_lintegral_of_level' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.le_lintegral_of_level

/-- info: 'TSPConstant.WP_T3.closed_level_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.closed_level_bound

/-- info: 'TSPConstant.WP_T3.le_lintegral_closedPhi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.le_lintegral_closedPhi

/-- info: 'TSPConstant.WP_T3.measurableSet_region' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.measurableSet_region

/-- info: 'TSPConstant.WP_T3.list_cells_cases' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.list_cells_cases

/-- info: 'TSPConstant.WP_T3.cellFun_adm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.cellFun_adm

/-- info: 'TSPConstant.WP_T3.region_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.region_subset

/-- info: 'TSPConstant.WP_T3.volume_region' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.volume_region

/-- info: 'TSPConstant.WP_T3.ofReal_value_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.ofReal_value_le

/-- info: 'TSPConstant.le_liminf_closedSum_fun' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_closedSum_fun

/-- info: 'TSPConstant.le_liminf_closedSum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_closedSum

/-- info: 'TSPConstant.WP_T3.condInt_closedF_eq.measurable_marked_left' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T3.condInt_closedF_eq.measurable_marked_left
