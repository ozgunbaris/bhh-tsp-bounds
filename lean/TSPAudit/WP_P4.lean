/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Counts

/-!
# Axiom audit of WP-P4

Acceptance check A3 of BLUEPRINT.md Section 7.1 for package WP-P4 (`Prob/Counts` and its helper
module `Prob/Counts/Hist`): the frozen theorems `torPi_countVec_eq` and `tendsto_torPi_countVec`,
the public special cases for the term packages, and every helper theorem use only `propext`,
`Classical.choice` and `Quot.sound` (43 theorems). The build fails if one of these lists changes.
-/

/-- info: 'TSPConstant.WP_P4.sum_hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.sum_hist

/-- info: 'TSPConstant.WP_P4.card_hist_mul_fact' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.card_hist_mul_fact

/-- info: 'TSPConstant.measurable_countIn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_countIn

/-- info: 'TSPConstant.measurable_countVec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_countVec

/-- info: 'TSPConstant.countIn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.countIn_le

/-- info: 'TSPConstant.countIn_eq_zero_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.countIn_eq_zero_iff

/-- info: 'TSPConstant.poiVec_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.poiVec_singleton

/-- info: 'TSPConstant.isProbabilityMeasure_poiVec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.isProbabilityMeasure_poiVec

/-- info: 'TSPConstant.WP_P4.tendsto_descFactorial_sub_div_pow' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.tendsto_descFactorial_sub_div_pow

/-- info: 'TSPConstant.WP_P4.tendsto_one_sub_div_pow_sub' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.tendsto_one_sub_div_pow_sub

/-- info: 'TSPConstant.WP_P4.eventually_lt_measure' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.eventually_lt_measure

/-- info: 'TSPConstant.WP_P4.tendsto_measure_of_tendsto_singleton' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.tendsto_measure_of_tendsto_singleton

/-- info: 'TSPConstant.WP_P4.tendsto_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.tendsto_free

/-- info: 'TSPConstant.WP_P4.cellIdx_eq_castSucc_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.cellIdx_eq_castSucc_iff

/-- info: 'TSPConstant.WP_P4.cellIdx_eq_last_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.cellIdx_eq_last_iff

/-- info: 'TSPConstant.WP_P4.measurable_cellIdx' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.measurable_cellIdx

/-- info: 'TSPConstant.WP_P4.countVec_eq_hist' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.countVec_eq_hist

/-- info: 'TSPConstant.WP_P4.sum_fullHist' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.sum_fullHist

/-- info: 'TSPConstant.WP_P4.prod_factorial_fullHist' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.prod_factorial_fullHist

/-- info: 'TSPConstant.WP_P4.hist_castSucc_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.hist_castSucc_iff

/-- info: 'TSPConstant.WP_P4.prod_eq_prod_pow_hist' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.prod_eq_prod_pow_hist

/-- info: 'TSPConstant.WP_P4.cellLaw_castSucc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.cellLaw_castSucc

/-- info: 'TSPConstant.WP_P4.sum_volume_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.sum_volume_eq

/-- info: 'TSPConstant.WP_P4.cellLaw_last' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.cellLaw_last

/-- info: 'TSPConstant.WP_P4.torPi_countVec_eq_card' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.torPi_countVec_eq_card

/-- info: 'TSPConstant.WP_P4.torPi_countVec_eq_aux' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.torPi_countVec_eq_aux

/-- info: 'TSPConstant.WP_P4.tendsto_torPi_countVec_singleton' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.tendsto_torPi_countVec_singleton

/-- info: 'TSPConstant.WP_P4.tendsto_torPi_countVec_aux' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.tendsto_torPi_countVec_aux

/-- info: 'TSPConstant.WP_P4.countVec_const_eq_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.countVec_const_eq_iff

/-- info: 'TSPConstant.WP_P4.setOf_countIn_le_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P4.setOf_countIn_le_eq

/-- info: 'TSPConstant.torPi_countVec_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_countVec_eq

/-- info: 'TSPConstant.tendsto_torPi_countVec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_countVec

/-- info: 'TSPConstant.torPi_countIn_eq_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_countIn_eq_zero

/-- info: 'TSPConstant.torPi_void_toReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_void_toReal

/-- info: 'TSPConstant.torPi_countIn_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_countIn_eq

/-- info: 'TSPConstant.torPi_countIn_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_countIn_le

/-- info: 'TSPConstant.tendsto_torPi_countIn_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_countIn_eq

/-- info: 'TSPConstant.tendsto_torPi_void' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_void

/-- info: 'TSPConstant.tendsto_torPi_countIn_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_countIn_le

/-- info: 'TSPConstant.tendsto_torPi_countVec_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_countVec_free

/-- info: 'TSPConstant.tendsto_torPi_countIn_eq_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_countIn_eq_free

/-- info: 'TSPConstant.tendsto_torPi_void_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_void_free

/-- info: 'TSPConstant.tendsto_torPi_countIn_le_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_torPi_countIn_le_free
