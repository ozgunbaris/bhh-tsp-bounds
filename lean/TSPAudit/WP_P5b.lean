/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.Open

/-!
# Axiom audit of WP-P5b

Acceptance check A3 of BLUEPRINT.md Section 7.1 for package WP-P5b (`Prob/Poisson/Open` and its
helper modules `Prob/Poisson/Open/Regions`, `Laws`, `Scale` and `Path`): the axioms of every
theorem of the package, public or helper: 76 theorems (25 in `Regions`, 11 in `Laws`,
6 in `Scale`, 8 in `Path`, 26 in `Open`), of which 76 use exactly `propext`,
`Classical.choice` and `Quot.sound`. No theorem depends on an
unproved frozen statement (no `sorryAx`). The build fails if one of these lists changes.
-/

/-! ### `Prob/Poisson/Open/Regions` -/

/-- info: 'TSPConstant.WP_P5b.eventually_subset_cubeQ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.eventually_subset_cubeQ

/-- info: 'TSPConstant.WP_P5b.tendsto_size' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.tendsto_size

/-- info: 'TSPConstant.WP_P5b.eventually_subset_cubeQ_size' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.eventually_subset_cubeQ_size

/-- info: 'TSPConstant.WP_P5b.countIn_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.countIn_mono

/-- info: 'TSPConstant.WP_P5b.countIn_union' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.countIn_union

/-- info: 'TSPConstant.WP_P5b.countIn_union_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.countIn_union_eq_zero_iff

/-- info: 'TSPConstant.WP_P5b.torImage_union' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.torImage_union

/-- info: 'TSPConstant.WP_P5b.torImage_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.torImage_mono

/-- info: 'TSPConstant.WP_P5b.disjoint_torImage' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.disjoint_torImage

/-- info: 'TSPConstant.WP_P5b.countIn_torImage_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.countIn_torImage_mono

/-- info: 'TSPConstant.WP_P5b.countIn_torImage_union_eq_zero_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.countIn_torImage_union_eq_zero_iff

/-- info: 'TSPConstant.WP_P5b.countIn_torImage_split' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.countIn_torImage_split

/-- info: 'TSPConstant.WP_P5b.countIn_torImage_sdiff_of_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.countIn_torImage_sdiff_of_zero

/-- info: 'TSPConstant.WP_P5b.tendsto_torPi_regions' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.tendsto_torPi_regions

/-- info: 'TSPConstant.WP_P5b.coe_toNNReal_volume' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.coe_toNNReal_volume

/-- info: 'TSPConstant.WP_P5b.area_union_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.area_union_eq

/-- info: 'TSPConstant.WP_P5b.area_eq_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.area_eq_add

/-- info: 'TSPConstant.WP_P5b.measurableSet_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.measurableSet_cdisk

/-- info: 'TSPConstant.WP_P5b.isBounded_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.isBounded_cdisk

/-- info: 'TSPConstant.WP_P5b.cdisk_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.cdisk_mono

/-- info: 'TSPConstant.WP_P5b.annulus_eq_sdiff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.annulus_eq_sdiff

/-- info: 'TSPConstant.WP_P5b.measurableSet_annulus' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.measurableSet_annulus

/-- info: 'TSPConstant.WP_P5b.isBounded_annulus' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.isBounded_annulus

/-- info: 'TSPConstant.WP_P5b.eventually_measurable_countIn' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.eventually_measurable_countIn

/-- info: 'TSPConstant.WP_P5b.eventually_measurableSet_count' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.eventually_measurableSet_count


/-! ### `Prob/Poisson/Open/Laws` -/

/-- info: 'TSPConstant.WP_P5b.one_sub_exp_neg_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.one_sub_exp_neg_nonneg

/-- info: 'TSPConstant.poiVec_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_law

/-- info: 'TSPConstant.poiVec_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_strip

/-- info: 'TSPConstant.poiVec_law3_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_law3_high

/-- info: 'TSPConstant.poiVec_law3_low' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_law3_low

/-- info: 'TSPConstant.poiVec_pieces3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_pieces3

/-- info: 'TSPConstant.law_value_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.law_value_le

/-- info: 'TSPConstant.strip_value_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strip_value_le

/-- info: 'TSPConstant.law3High_value_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.law3High_value_le

/-- info: 'TSPConstant.law3Low_value_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.law3Low_value_le

/-- info: 'TSPConstant.pieces3_value_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pieces3_value_le


/-! ### `Prob/Poisson/Open/Scale` -/

/-- info: 'TSPConstant.WP_P5b.area_free_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.area_free_rotScale

/-- info: 'TSPConstant.WP_P5b.area_union_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.area_union_rotScale

/-- info: 'TSPConstant.WP_P5b.area_ringIn_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.area_ringIn_rotScale

/-- info: 'TSPConstant.WP_P5b.area_free_reflect' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.area_free_reflect

/-- info: 'TSPConstant.WP_P5b.area_union_reflect' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.area_union_reflect

/-- info: 'TSPConstant.WP_P5b.area_ringIn_reflect' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.area_ringIn_reflect


/-! ### `Prob/Poisson/Open/Path` -/

/-- info: 'TSPConstant.WP_P5b.third_le_iff_outside' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.third_le_iff_outside

/-- info: 'TSPConstant.WP_P5b.outside_card_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.outside_card_mono

/-- info: 'TSPConstant.WP_P5b.third_le_of_high_bin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.third_le_of_high_bin

/-- info: 'TSPConstant.WP_P5b.le_third_of_high_bin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.le_third_of_high_bin

/-- info: 'TSPConstant.WP_P5b.lt_third_of_high_bin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.lt_third_of_high_bin

/-- info: 'TSPConstant.WP_P5b.third_le_of_low_bin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.third_le_of_low_bin

/-- info: 'TSPConstant.WP_P5b.lt_third_of_low_bin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.lt_third_of_low_bin

/-- info: 'TSPConstant.WP_P5b.le_openCount' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.le_openCount


/-! ### `Prob/Poisson/Open` -/

/-- info: 'TSPConstant.tendsto_torPi_law' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_law

/-- info: 'TSPConstant.tendsto_torPi_strip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_strip

/-- info: 'TSPConstant.WP_P5b.law3_regions' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.law3_regions

/-- info: 'TSPConstant.WP_P5b.law3_areas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.law3_areas

/-- info: 'TSPConstant.WP_P5b.law3_counts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.law3_counts

/-- info: 'TSPConstant.tendsto_torPi_law3_high' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_law3_high

/-- info: 'TSPConstant.tendsto_torPi_law3_low' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_law3_low

/-- info: 'TSPConstant.tendsto_torPi_pieces3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_pieces3

/-- info: 'TSPConstant.WP_P5b.pieces3_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.pieces3_subset

/-- info: 'TSPConstant.le_liminf_torPi_pieces3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_torPi_pieces3

/-- info: 'TSPConstant.WP_P5b.sdiff_strip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.sdiff_strip

/-- info: 'TSPConstant.WP_P5b.ring_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.ring_sdiff

/-- info: 'TSPConstant.WP_P5b.ring_inter_sdiff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5b.ring_inter_sdiff

/-- info: 'TSPConstant.tendsto_torPi_law_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_law_disk

/-- info: 'TSPConstant.tendsto_torPi_strip_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_strip_disk

/-- info: 'TSPConstant.tendsto_torPi_law3_high_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_law3_high_disk

/-- info: 'TSPConstant.tendsto_torPi_law3_low_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_law3_low_disk

/-- info: 'TSPConstant.tendsto_torPi_pieces3_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_pieces3_disk

/-- info: 'TSPConstant.eventually_pieces3_disk_subset' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_pieces3_disk_subset

/-- info: 'TSPConstant.le_liminf_torPi_pieces3_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_torPi_pieces3_disk

/-- info: 'TSPConstant.eventually_measurableSet_law_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_measurableSet_law_disk

/-- info: 'TSPConstant.eventually_measurableSet_strip_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_measurableSet_strip_disk

/-- info: 'TSPConstant.eventually_measurableSet_law3_high_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_measurableSet_law3_high_disk

/-- info: 'TSPConstant.eventually_measurableSet_law3_low_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_measurableSet_law3_low_disk

/-- info: 'TSPConstant.eventually_measurableSet_pieces3_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_measurableSet_pieces3_disk

/-- info: 'TSPConstant.eventually_measurableSet_pieces3_event_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_measurableSet_pieces3_event_disk
