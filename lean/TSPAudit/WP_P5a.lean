/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.Basic

/-!
# Axiom audit of WP-P5a

Acceptance check A3 of BLUEPRINT.md Section 7.1 for package WP-P5a (`Prob/Poisson/Basic` and its
torus-free helper module `Prob/Poisson/Basic/Weights`): every theorem of the package, public or
helper, uses only `propext`, `Classical.choice` and `Quot.sound` (94 theorems: 63 in
`Prob/Poisson/Basic/Weights`, 31 in `Prob/Poisson/Basic`). No theorem depends on an unproved
frozen statement. The build fails if one of these lists changes.
-/

/-! ### `Prob/Poisson/Basic/Weights` -/

/-- info: 'TSPConstant.pw_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_nonneg

/-- info: 'TSPConstant.pw_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_pos

/-- info: 'TSPConstant.pw_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_zero

/-- info: 'TSPConstant.pw_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_one

/-- info: 'TSPConstant.pw_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_two

/-- info: 'TSPConstant.pw_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_three

/-- info: 'TSPConstant.pw_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_zero_left

/-- info: 'TSPConstant.pw_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_succ

/-- info: 'TSPConstant.hasSum_pw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.hasSum_pw

/-- info: 'TSPConstant.summable_pw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.summable_pw

/-- info: 'TSPConstant.tsum_pw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tsum_pw

/-- info: 'TSPConstant.sum_pw_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_pw_le_one

/-- info: 'TSPConstant.pw_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_le_one

/-- info: 'TSPConstant.continuous_pw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.continuous_pw

/-- info: 'TSPConstant.pw_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pw_add

/-- info: 'TSPConstant.prod_pw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.prod_pw

/-- info: 'TSPConstant.prod_pw_mul_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.prod_pw_mul_left

/-- info: 'TSPConstant.sum_range_pw_mul_pw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_range_pw_mul_pw

/-- info: 'TSPConstant.sum_range_two_pw_mul_pw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_range_two_pw_mul_pw

/-- info: 'TSPConstant.sum_range_three_pw_mul_pw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_range_three_pw_mul_pw

/-- info: 'TSPConstant.ups_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ups_nonneg

/-- info: 'TSPConstant.ups3_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ups3_nonneg

/-- info: 'TSPConstant.ups_le_ups' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ups_le_ups

/-- info: 'TSPConstant.ups3_le_ups3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ups3_le_ups3

/-- info: 'TSPConstant.sum_pw_mul_le_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_pw_mul_le_of_le

/-- info: 'TSPConstant.poiCdf_of_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_of_neg

/-- info: 'TSPConstant.poiCdf_natCast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_natCast

/-- info: 'TSPConstant.poiCdf_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_nonneg

/-- info: 'TSPConstant.poiCdf_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_le_one

/-- info: 'TSPConstant.poiCdf_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_mono

/-- info: 'TSPConstant.continuous_poiCdf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.continuous_poiCdf

/-- info: 'TSPConstant.poiCdf_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_neg_one

/-- info: 'TSPConstant.poiCdf_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_zero

/-- info: 'TSPConstant.poiCdf_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_one

/-- info: 'TSPConstant.poiCdf_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_two

/-- info: 'TSPConstant.poiCdf_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_three

/-- info: 'TSPConstant.poiCdf_add_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_add_one

/-- info: 'TSPConstant.poiCdf_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_anti

/-- info: 'TSPConstant.antitoneOn_poiCdf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.antitoneOn_poiCdf

/-- info: 'TSPConstant.poiCdf_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiCdf_add

/-- info: 'TSPConstant.one_sub_poiCdf_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.one_sub_poiCdf_nonneg

/-- info: 'TSPConstant.GJ_eq_poiTri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GJ_eq_poiTri

/-- info: 'TSPConstant.poiTri_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiTri_eq

/-- info: 'TSPConstant.poiTri_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiTri_nonneg

/-- info: 'TSPConstant.poiTri_le_poiCdf_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiTri_le_poiCdf_left

/-- info: 'TSPConstant.poiTri_le_poiCdf_right' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiTri_le_poiCdf_right

/-- info: 'TSPConstant.poiTri_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiTri_le_one

/-- info: 'TSPConstant.poiTri_le_poiTri' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiTri_le_poiTri

/-- info: 'TSPConstant.continuous_poiTri' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.continuous_poiTri

/-- info: 'TSPConstant.poissonMeasure_singleton_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_singleton_eq

/-- info: 'TSPConstant.poissonMeasure_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_zero

/-- info: 'TSPConstant.poissonMeasure_finset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_finset

/-- info: 'TSPConstant.poissonMeasure_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_le

/-- info: 'TSPConstant.poissonMeasure_Iic' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_Iic

/-- info: 'TSPConstant.poissonMeasure_gt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_gt

/-- info: 'TSPConstant.poissonMeasure_Ioi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_Ioi

/-- info: 'TSPConstant.poissonMeasure_Ici_succ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_Ici_succ

/-- info: 'TSPConstant.poissonMeasure_Ici_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_Ici_one

/-- info: 'TSPConstant.poissonMeasure_singleton_toReal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_singleton_toReal

/-- info: 'TSPConstant.poissonMeasure_le_toReal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_le_toReal

/-- info: 'TSPConstant.poissonMeasure_Iic_toReal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_Iic_toReal

/-- info: 'TSPConstant.poissonMeasure_gt_toReal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_gt_toReal

/-- info: 'TSPConstant.poissonMeasure_Ici_succ_toReal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poissonMeasure_Ici_succ_toReal

/-! ### `Prob/Poisson/Basic` -/

/-- info: 'TSPConstant.measurableSet_countVecs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_countVecs

/-- info: 'TSPConstant.poiVec_univ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_univ

/-- info: 'TSPConstant.poiVec_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_le_one

/-- info: 'TSPConstant.poiVec_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_ne_top

/-- info: 'TSPConstant.poiVec_compl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_compl

/-- info: 'TSPConstant.poiVec_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_pi

/-- info: 'TSPConstant.poiVec_pi_toReal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_pi_toReal

/-- info: 'TSPConstant.poiVec_coord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_coord

/-- info: 'TSPConstant.poiVec_singleton_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_singleton_eq

/-- info: 'TSPConstant.poiVec_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_finset

/-- info: 'TSPConstant.poiVec_eq_sum_of_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_eq_sum_of_lt

/-- info: 'TSPConstant.poiVec_toReal_eq_sum_of_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_toReal_eq_sum_of_lt

/-- info: 'TSPConstant.sum_pi_fin_succ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_pi_fin_succ

/-- info: 'TSPConstant.sum_pi_fin_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_pi_fin_zero

/-- info: 'TSPConstant.poiVec_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_void

/-- info: 'TSPConstant.poiVec_coord_eq_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_coord_eq_zero

/-- info: 'TSPConstant.poiVec_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_zero

/-- info: 'TSPConstant.poiVec_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_add

/-- info: 'TSPConstant.poiVec_anti_of_isLowerSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_anti_of_isLowerSet

/-- info: 'TSPConstant.poiVec_mono_of_isUpperSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_mono_of_isUpperSet

/-- info: 'TSPConstant.poiVec_trinom_int' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_trinom_int

/-- info: 'TSPConstant.poiVec_trinom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_trinom

/-- info: 'TSPConstant.poiVec_trinom_toReal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_trinom_toReal

/-- info: 'TSPConstant.GJ_eq_poiTri_nat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GJ_eq_poiTri_nat

/-- info: 'TSPConstant.tendsto_torPi_trinom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_trinom

/-- info: 'TSPConstant.tendsto_torPi_trinom_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_trinom_free

/-- info: 'TSPConstant.WP_P5a.coe_areasJ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P5a.coe_areasJ

/-- info: 'TSPConstant.tendsto_torPi_GJ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_GJ

/-- info: 'TSPConstant.tendsto_torPi_GJ_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_GJ_free

/-- info: 'TSPConstant.tendsto_torPi_void_vec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_void_vec

/-- info: 'TSPConstant.tendsto_torPi_void_vec_free' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_void_vec_free
