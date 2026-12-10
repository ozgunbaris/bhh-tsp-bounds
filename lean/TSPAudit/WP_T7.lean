/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Degree

/-!
# Axiom audit of WP-T7

Acceptance check A3 of BLUEPRINT.md Section 7.1 for package WP-T7 (`Terms/Degree`
and its helper modules): every theorem of the package, public or helper (49 theorems),
uses only `propext`, `Classical.choice` and `Quot.sound` (`WP_T7.fin3_ne_cases` only `propext`);
no theorem depends on an unproved frozen statement. The build fails if one of these lists changes.
-/

/-! ### `Terms/Degree` -/

/-- info: 'TSPConstant.le_liminf_degSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_degSum

/-! ### `Terms/Degree/Basic` -/

/-- info: 'TSPConstant.WP_T7.minSix_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.minSix_le

/-- info: 'TSPConstant.WP_T7.le_minSix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.le_minSix

/-- info: 'TSPConstant.WP_T7.le_two_mul_degV' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.le_two_mul_degV

/-- info: 'TSPConstant.WP_T7.degV_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.degV_nonneg

/-- info: 'TSPConstant.WP_T7.nearest_eq_of_degE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.nearest_eq_of_degE

/-- info: 'TSPConstant.WP_T7.third_eq_of_degE' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.third_eq_of_degE

/-- info: 'TSPConstant.WP_T7.degV_le_degTerm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.degV_le_degTerm

/-- info: 'TSPConstant.WP_T7.degE_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.degE_inj

/-- info: 'TSPConstant.WP_T7.sum_degF_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.sum_degF_le

/-- info: 'TSPConstant.WP_T7.measurableSet_degSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.measurableSet_degSet

/-- info: 'TSPConstant.WP_T7.measurable_degV' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.measurable_degV

/-- info: 'TSPConstant.WP_T7.measurable_degF' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.measurable_degF

/-- info: 'TSPConstant.WP_T7.degE_comp_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.degE_comp_perm

/-- info: 'TSPConstant.WP_T7.degF_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.degF_perm

/-- info: 'TSPConstant.WP_T7.degF_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.degF_trans

/-- info: 'TSPConstant.WP_T7.measurableSet_degEv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.measurableSet_degEv

/-- info: 'TSPConstant.WP_T7.degF_eq_lintegral' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.degF_eq_lintegral

/-- info: 'TSPConstant.WP_T7.measurable_degP' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.measurable_degP

/-- info: 'TSPConstant.WP_T7.measurable_degP_level' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.measurable_degP_level

/-- info: 'TSPConstant.WP_T7.measurable_marked_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.measurable_marked_left

/-- info: 'TSPConstant.WP_T7.condInt_degF_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.condInt_degF_eq

/-- info: 'TSPConstant.WP_T7.measurable_degLam' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.measurable_degLam

/-- info: 'TSPConstant.WP_T7.degPhi_le_liminf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.degPhi_le_liminf

/-! ### `Terms/Degree/Event` -/

/-- info: 'TSPConstant.WP_T7.vPt_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.vPt_apply

/-- info: 'TSPConstant.WP_T7.cons_vPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.cons_vPt

/-- info: 'TSPConstant.WP_T7.cdisk_rotScale_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.cdisk_rotScale_subset

/-- info: 'TSPConstant.WP_T7.card_erase_filter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.card_erase_filter

/-- info: 'TSPConstant.WP_T7.card_filter_vPt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.card_filter_vPt

/-- info: 'TSPConstant.WP_T7.pair_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.pair_ineq

/-- info: 'TSPConstant.WP_T7.fin3_ne_cases' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.fin3_ne_cases

/-- info: 'TSPConstant.WP_T7.eventually_Dn_marked' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.eventually_Dn_marked

/-- info: 'TSPConstant.WP_T7.exists_freeIdx' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.exists_freeIdx

/-- info: 'TSPConstant.WP_T7.eventually_subset_degEv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.eventually_subset_degEv

/-- info: 'TSPConstant.WP_T7.probE_le_degLam' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.probE_le_degLam

/-! ### `Terms/Degree/Cells` -/

/-- info: 'TSPConstant.WP_T7.list_sum_indicator_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.list_sum_indicator_le

/-- info: 'TSPConstant.WP_T7.list_sum_le_lintegral' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.list_sum_le_lintegral

/-- info: 'TSPConstant.WP_T7.list_sum_le_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.list_sum_le_sum

/-- info: 'TSPConstant.WP_T7.ofReal_list_sum_le_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.ofReal_list_sum_le_sum

/-- info: 'TSPConstant.WP_T7.list_mul_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.list_mul_sum

/-- info: 'TSPConstant.WP_T7.cellDisks_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.cellDisks_spec

/-- info: 'TSPConstant.WP_T7.sqr_subset_csqr' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.sqr_subset_csqr

/-- info: 'TSPConstant.WP_T7.cond_of_mem_region' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.cond_of_mem_region

/-- info: 'TSPConstant.WP_T7.cellFun_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.cellFun_le

/-- info: 'TSPConstant.WP_T7.gFun_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.gFun_le

/-- info: 'TSPConstant.WP_T7.le_lintegral_cellFun' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.le_lintegral_cellFun

/-- info: 'TSPConstant.WP_T7.measurableSet_sqr' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.measurableSet_sqr

/-- info: 'TSPConstant.WP_T7.lintegral_cell_indicator' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.lintegral_cell_indicator

/-- info: 'TSPConstant.WP_T7.value_le_integral' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T7.value_le_integral
