/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Coupling

/-!
# Axiom audit of WP-U4

Acceptance check A3 of BLUEPRINT.md Section 7.1 for `TSPConstant/Upper/Superposition.lean`,
`TSPConstant/Upper/Coupling.lean`, `TSPConstant/Upper/Coupling/Serpentine.lean` and
`TSPConstant/Upper/Coupling/Finite.lean`: `#print axioms` of every declaration of the package,
among them the frozen `expectedTourLength_div_sqrt_le_of_cert_noSpur` (Theorem 9.1(a)). No
declaration uses an unproved frozen statement of another package, so every declaration depends at
most on `propext`, `Classical.choice` and `Quot.sound`.
-/

/-- info: 'TSPConstant.WP_U4.gapLaw_eq_withDensity' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.gapLaw_eq_withDensity

/-- info: 'TSPConstant.WP_U4.measurable_gapDensity' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.measurable_gapDensity

/-- info: 'TSPConstant.WP_U4.gapLaw_Ioi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.gapLaw_Ioi

/-- info: 'TSPConstant.WP_U4.lintegral_pi_withDensity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.lintegral_pi_withDensity

/-- info: 'TSPConstant.WP_U4.map_heightLaw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.map_heightLaw

/-- info: 'TSPConstant.WP_U4.unitPt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.unitPt

/-- info: 'TSPConstant.WP_U4.arrEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.arrEvent

/-- info: 'TSPConstant.WP_U4.arrPts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.arrPts

/-- info: 'TSPConstant.WP_U4.continuous_unitPt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.continuous_unitPt

/-- info: 'TSPConstant.WP_U4.measurable_arrPts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.measurable_arrPts

/-- info: 'TSPConstant.WP_U4.measurableSet_arrEvent' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.measurableSet_arrEvent

/-- info: 'TSPConstant.WP_U4.stripPoint_fst_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.stripPoint_fst_eq

/-- info: 'TSPConstant.WP_U4.sum_range_succ_eq_sum_ite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.sum_range_succ_eq_sum_ite

/-- info: 'TSPConstant.WP_U4.gapEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.gapEvent

/-- info: 'TSPConstant.WP_U4.measurableSet_gapEvent' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.measurableSet_gapEvent

/-- info: 'TSPConstant.WP_U4.mapY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.mapY

/-- info: 'TSPConstant.WP_U4.measurable_mapY' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.measurable_mapY

/-- info: 'TSPConstant.WP_U4.lintegral_arrEvent_eq_proj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.lintegral_arrEvent_eq_proj

/-- info: 'TSPConstant.WP_U4.splitLast_last' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.splitLast_last

/-- info: 'TSPConstant.WP_U4.splitLast_castSucc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.splitLast_castSucc

/-- info: 'TSPConstant.WP_U4.lintegral_gapEvent' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.lintegral_gapEvent

/-- info: 'TSPConstant.WP_U4.lintegral_orderedSimplex_heights' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.lintegral_orderedSimplex_heights

/-- info: 'TSPConstant.WP_U4.measurable_projIntegrand' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.measurable_projIntegrand

/-- info: 'TSPConstant.WP_U4.lintegral_arrEvent' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.lintegral_arrEvent

/-- info: 'TSPConstant.WP_U4.measurePreserving_pi_sum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.measurePreserving_pi_sum

/-- info: 'TSPConstant.WP_U4.lintegral_multiStrip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.lintegral_multiStrip

/-- info: 'TSPConstant.WP_U4.multiStrip_hist_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.multiStrip_hist_sum

/-- info: 'TSPConstant.WP_U4.ae_gapLaw_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.ae_gapLaw_nonneg

/-- info: 'TSPConstant.WP_U4.cond_gapLaw_Ici_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.cond_gapLaw_Ici_zero

/-- info: 'TSPConstant.WP_U4.variance_gapLaw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.variance_gapLaw

/-- info: 'TSPConstant.WP_U4.moments_sum_gaps' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.moments_sum_gaps

/-- info: 'TSPConstant.WP_U4.endDev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.endDev

/-- info: 'TSPConstant.WP_U4.measurable_endDev' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.measurable_endDev

/-- info: 'TSPConstant.WP_U4.endDev_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.endDev_nonneg

/-- info: 'TSPConstant.WP_U4.abs_sub_one_le_endDev' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.abs_sub_one_le_endDev

/-- info: 'TSPConstant.WP_U4.integral_endDev_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.integral_endDev_le

/-- info: 'TSPConstant.WP_U4.flatten_finRange_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.flatten_finRange_length

/-- info: 'TSPConstant.WP_U4.flatten_finRange_getElem' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.flatten_finRange_getElem

/-- info: 'TSPConstant.WP_U4.serpentine_tourLength_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.serpentine_tourLength_le

/-- info: 'TSPConstant.WP_U4.euclidDist_unitPt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.euclidDist_unitPt

/-- info: 'TSPConstant.WP_U4.listPathLen_map_unitPt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.listPathLen_map_unitPt

/-- info: 'TSPConstant.WP_U4.unitPt_snd_mem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.unitPt_snd_mem

/-- info: 'TSPConstant.WP_U4.serpentine_cycleLen_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.serpentine_cycleLen_le

/-- info: 'TSPConstant.WP_U4.arrEvent_disjoint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.arrEvent_disjoint

/-- info: 'TSPConstant.WP_U4.ae_strips' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.ae_strips

/-- info: 'TSPConstant.WP_U4.getLast_le_of_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.getLast_le_of_perm

/-- info: 'TSPConstant.WP_U4.ae_mem_stripBoxMeasure' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.ae_mem_stripBoxMeasure

/-- info: 'TSPConstant.WP_U4.expectedTourLength_finite_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.expectedTourLength_finite_bound

/-- info: 'TSPConstant.WP_U4.termA_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.termA_le

/-- info: 'TSPConstant.WP_U4.termB_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.termB_le

/-- info: 'TSPConstant.WP_U4.termC_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.termC_le

/-- info: 'TSPConstant.WP_U4.final_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U4.final_le

/-- info: 'TSPConstant.expectedTourLength_div_sqrt_le_of_cert_noSpur' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.expectedTourLength_div_sqrt_le_of_cert_noSpur
