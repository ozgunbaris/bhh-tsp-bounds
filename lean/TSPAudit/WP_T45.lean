/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Family

/-!
# Axiom audit of WP-T45

Every theorem of `TSPConstant/Terms/{Open1,Open2,Family}.lean` and of the helper modules below
`TSPConstant/Terms/Open1/` and `TSPConstant/Terms/Open2/` (110 declarations: the frozen
theorem `TSPConstant.le_liminf_famSum` and the facts in `TSPConstant.WP_T45`).
107 of them use exactly `propext`, `Classical.choice` and `Quot.sound`,
the others a subset; none uses `sorryAx`. The build fails if one of these lists changes.
-/

/-- info: 'TSPConstant.WP_T45.measurable_evF' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurable_evF

/-- info: 'TSPConstant.WP_T45.evF_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.evF_perm

/-- info: 'TSPConstant.WP_T45.evF_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.evF_trans

/-- info: 'TSPConstant.WP_T45.measurableSet_evEv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurableSet_evEv

/-- info: 'TSPConstant.WP_T45.evF_eq_lintegral' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.evF_eq_lintegral

/-- info: 'TSPConstant.WP_T45.measurable_evP' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurable_evP

/-- info: 'TSPConstant.WP_T45.measurable_evP_level' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurable_evP_level

/-- info: 'TSPConstant.WP_T45.condInt_evF_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.condInt_evF_eq

/-- info: 'TSPConstant.WP_T45.measurable_evLam' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurable_evLam

/-- info: 'TSPConstant.WP_T45.measurable_evPhi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurable_evPhi

/-- info: 'TSPConstant.WP_T45.evPhi_le_liminf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.evPhi_le_liminf

/-- info: 'TSPConstant.WP_T45.measurableSet_sortedT' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurableSet_sortedT

/-- info: 'TSPConstant.WP_T45.measurableSet_openSet2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurableSet_openSet2

/-- info: 'TSPConstant.WP_T45.measurableSet_openSet3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurableSet_openSet3

/-- info: 'TSPConstant.WP_T45.map_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.map_trans

/-- info: 'TSPConstant.WP_T45.openSet2_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.openSet2_perm

/-- info: 'TSPConstant.WP_T45.openSet3_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.openSet3_perm

/-- info: 'TSPConstant.WP_T45.openSet2_trans' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.openSet2_trans

/-- info: 'TSPConstant.WP_T45.openSet3_trans' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.openSet3_trans

/-- info: 'TSPConstant.WP_T45.measurable_famF' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurable_famF

/-- info: 'TSPConstant.WP_T45.famF_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.famF_perm

/-- info: 'TSPConstant.WP_T45.famF_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.famF_trans

/-- info: 'TSPConstant.WP_T45.ite_nonneg_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.ite_nonneg_of

/-- info: 'TSPConstant.WP_T45.famF_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.famF_eq

/-- info: 'TSPConstant.WP_T45.sum_famF_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.sum_famF_le

/-- info: 'TSPConstant.WP_T45.le_liminf_sum_fin3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.le_liminf_sum_fin3

/-- info: 'TSPConstant.WP_T45.measurable_famPhi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurable_famPhi

/-- info: 'TSPConstant.WP_T45.famPhi_le_liminf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.famPhi_le_liminf

/-- info: 'TSPConstant.WP_T45.lintegral_famPhi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.lintegral_famPhi

/-- info: 'TSPConstant.WP_T45.freeIdx_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.freeIdx_injective

/-- info: 'TSPConstant.WP_T45.eventually_card_near' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_card_near

/-- info: 'TSPConstant.WP_T45.nearV_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.nearV_ne

/-- info: 'TSPConstant.WP_T45.farV_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.farV_ne

/-- info: 'TSPConstant.WP_T45.nearV_ne_farV' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.nearV_ne_farV

/-- info: 'TSPConstant.WP_T45.fin3_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.fin3_cover

/-- info: 'TSPConstant.WP_T45.pair_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.pair_cases

/-- info: 'TSPConstant.WP_T45.pairs_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.pairs_of

/-- info: 'TSPConstant.WP_T45.sides_D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.sides_D

/-- info: 'TSPConstant.WP_T45.side_far_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.side_far_eq

/-- info: 'TSPConstant.WP_T45.side_near_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.side_near_le

/-- info: 'TSPConstant.WP_T45.pairOK_symm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.pairOK_symm

/-- info: 'TSPConstant.WP_T45.lt_minExcess_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.lt_minExcess_of

/-- info: 'TSPConstant.WP_T45.lt_minOn_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.lt_minOn_free

/-- info: 'TSPConstant.WP_T45.eventually_open2_subset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_open2_subset

/-- info: 'TSPConstant.WP_T45.area_free_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_free_abs

/-- info: 'TSPConstant.WP_T45.area_union_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_union_abs

/-- info: 'TSPConstant.WP_T45.area_ring_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_ring_abs

/-- info: 'TSPConstant.WP_T45.area_ringIn_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_ringIn_abs

/-- info: 'TSPConstant.WP_T45.area_le_area' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_le_area

/-- info: 'TSPConstant.WP_T45.area_union3_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_union3_pos

/-- info: 'TSPConstant.WP_T45.g2Strip_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.g2Strip_nonneg

/-- info: 'TSPConstant.WP_T45.stripEv_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.stripEv_subset

/-- info: 'TSPConstant.WP_T45.disjoint_quad_strip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.disjoint_quad_strip

/-- info: 'TSPConstant.WP_T45.disjoint_stripEv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.disjoint_stripEv

/-- info: 'TSPConstant.WP_T45.vert_V_apply' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.vert_V_apply

/-- info: 'TSPConstant.WP_T45.dist_V' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.dist_V

/-- info: 'TSPConstant.WP_T45.shapeD_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.shapeD_abs

/-- info: 'TSPConstant.WP_T45.eventually_quadEv_subset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_quadEv_subset

/-- info: 'TSPConstant.WP_T45.area_free_V' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_free_V

/-- info: 'TSPConstant.WP_T45.area_union_V' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_union_V

/-- info: 'TSPConstant.WP_T45.area_ring_V' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_ring_V

/-- info: 'TSPConstant.WP_T45.area_ringIn_V' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.area_ringIn_V

/-- info: 'TSPConstant.WP_T45.ofReal_h2val_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.ofReal_h2val_le

/-- info: 'TSPConstant.WP_T45.lintegral_two_mul_pow_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.lintegral_two_mul_pow_exp

/-- info: 'TSPConstant.WP_T45.lintegral_two_mul_pow_exp_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.lintegral_two_mul_pow_exp_sub

/-- info: 'TSPConstant.WP_T45.lintegral_h2val' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.lintegral_h2val

/-- info: 'TSPConstant.WP_T45.U0_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.U0_pos

/-- info: 'TSPConstant.WP_T45.strip2_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.strip2_pos

/-- info: 'TSPConstant.WP_T45.open2_level_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.open2_level_bound

/-- info: 'TSPConstant.WP_T45.measurableSet_region2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurableSet_region2

/-- info: 'TSPConstant.WP_T45.list_cells2_cases' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.list_cells2_cases

/-- info: 'TSPConstant.WP_T45.cellFun2_adm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.cellFun2_adm

/-- info: 'TSPConstant.WP_T45.volume_region2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.volume_region2

/-- info: 'TSPConstant.WP_T45.lintegral_cellFun2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.lintegral_cellFun2

/-- info: 'TSPConstant.WP_T45.ofReal_value2_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.ofReal_value2_le

/-- info: 'TSPConstant.WP_T45.le_lintegral_open2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.le_lintegral_open2

/-- info: 'TSPConstant.WP_T45.std_eq_triple' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.std_eq_triple

/-- info: 'TSPConstant.WP_T45.eventually_open3_core' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_open3_core

/-- info: 'TSPConstant.WP_T45.eventually_high_bin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_high_bin

/-- info: 'TSPConstant.WP_T45.eventually_low_bin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_low_bin

/-- info: 'TSPConstant.WP_T45.eventually_core3_subset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_core3_subset

/-- info: 'TSPConstant.WP_T45.disjoint_coreHigh' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.disjoint_coreHigh

/-- info: 'TSPConstant.WP_T45.disjoint_coreHigh_coreLow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.disjoint_coreHigh_coreLow

/-- info: 'TSPConstant.WP_T45.disjoint_coreLow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.disjoint_coreLow

/-- info: 'TSPConstant.WP_T45.one_le_of_pieces3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.one_le_of_pieces3

/-- info: 'TSPConstant.WP_T45.disjoint_quad3_pieces3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.disjoint_quad3_pieces3

/-- info: 'TSPConstant.WP_T45.disjoint_pieces3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.disjoint_pieces3

/-- info: 'TSPConstant.WP_T45.voidEF_inter_coreHigh' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.voidEF_inter_coreHigh

/-- info: 'TSPConstant.WP_T45.voidEF_inter_coreLow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.voidEF_inter_coreLow

/-- info: 'TSPConstant.WP_T45.eventually_measurableSet_coreHigh' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_measurableSet_coreHigh

/-- info: 'TSPConstant.WP_T45.eventually_measurableSet_coreLow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_measurableSet_coreLow

/-- info: 'TSPConstant.WP_T45.eventually_measurableSet_voidEF' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_measurableSet_voidEF

/-- info: 'TSPConstant.WP_T45.measurableSet_evSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurableSet_evSet

/-- info: 'TSPConstant.WP_T45.eventually_high_core' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_high_core

/-- info: 'TSPConstant.WP_T45.eventually_low_core' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.eventually_low_core

/-- info: 'TSPConstant.WP_T45.measure_bins_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measure_bins_le

/-- info: 'TSPConstant.WP_T45.ofReal_h3val_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.ofReal_h3val_le

/-- info: 'TSPConstant.WP_T45.ups_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.ups_nonneg

/-- info: 'TSPConstant.WP_T45.ups3_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.ups3_nonneg

/-- info: 'TSPConstant.WP_T45.lintegral_h3val' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.lintegral_h3val

/-- info: 'TSPConstant.WP_T45.t3Pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.t3Pos

/-- info: 'TSPConstant.WP_T45.open3_level_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.open3_level_bound

/-- info: 'TSPConstant.WP_T45.measurableSet_region3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.measurableSet_region3

/-- info: 'TSPConstant.WP_T45.list_cells3_cases' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.list_cells3_cases

/-- info: 'TSPConstant.WP_T45.cellFun3_adm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.cellFun3_adm

/-- info: 'TSPConstant.WP_T45.volume_region3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.volume_region3

/-- info: 'TSPConstant.WP_T45.lintegral_cellFun3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.lintegral_cellFun3

/-- info: 'TSPConstant.WP_T45.ofReal_value3_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.ofReal_value3_le

/-- info: 'TSPConstant.WP_T45.le_lintegral_open3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T45.le_lintegral_open3

/-- info: 'TSPConstant.le_liminf_famSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_famSum
