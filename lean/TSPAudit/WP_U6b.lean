/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.TablesSound
import TSPMainSmall.UpperSpur

/-!
# Audit of WP-U6b and WP-U6e

`#print axioms` of every theorem of WP-U6b and of the helpers `TSPConstant.WP_U6e.*` that WP-U6e
added to `TablesSound/Data.lean` (BLUEPRINT.md Section 7.1, check A3). WP-U6e proved
`TSPConstant.WP_U6b.pieceAreaLo_le` and `TSPConstant.WP_U6b.rowRlo_le`, so
`TSPConstant.certOp_le_of_certifySpur` uses the three standard axioms only. `sorryAx` remains in
`expectedTourLength_le_of_certifySpur`, `upper_of_certifySpur`,
`TSPMain.expectedTourLength_le_08489` and `TSPMain.upper_08489`; it comes from Theorem 9.11
`TSPConstant.expectedTourLength_div_sqrt_le_of_cert` (`TSPConstant/Upper/Spur/Forest.lean`,
WP-U6a, continued by WP-U6c and WP-U6d).
-/

/-- info: 'TSPConstant.WP_U6b.term_le_best' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.term_le_best

/-- info: 'TSPConstant.WP_U6b.term_le_J' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.term_le_J

/-- info: 'TSPConstant.certOp_le_of_certifySpur' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.certOp_le_of_certifySpur

/-- info: 'TSPConstant.expectedTourLength_le_of_certifySpur' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.expectedTourLength_le_of_certifySpur

/-- info: 'TSPConstant.upper_of_certifySpur' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.upper_of_certifySpur

/-- info: 'TSPConstant.represents_08489' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.represents_08489

/-- info: 'TSPConstant.represents_08356' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.represents_08356

/-- info: 'TSPConstant.WP_U6b.continuous_spurF' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.continuous_spurF

/-- info: 'TSPConstant.WP_U6b.hasDerivAt_spurF' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.hasDerivAt_spurF

/-- info: 'TSPConstant.WP_U6b.area_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.area_ge

/-- info: 'TSPConstant.WP_U6b.eqGrid_oneP' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.eqGrid_oneP

/-- info: 'TSPConstant.WP_U6b.eqSub_oneSub' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.eqSub_oneSub

/-- info: 'TSPConstant.WP_U6b.classMom_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.classMom_spec

/-- info: 'TSPConstant.WP_U6b.hi_scaled2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.hi_scaled2

/-- info: 'TSPConstant.WP_U6b.hi_scaled' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.hi_scaled

/-- info: 'TSPConstant.WP_U6b.h_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.h_eq_of

/-- info: 'TSPConstant.WP_U6b.hi_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.hi_h

/-- info: 'TSPConstant.WP_U6b.lo_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.lo_h

/-- info: 'TSPConstant.WP_U6b.lo_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.lo_q

/-- info: 'TSPConstant.WP_U6b.hi_yo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.hi_yo

/-- info: 'TSPConstant.WP_U6b.sideDist_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.sideDist_nonneg

/-- info: 'TSPConstant.WP_U6b.hi_tau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.hi_tau

/-- info: 'TSPConstant.WP_U6b.lo_h2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.lo_h2

/-- info: 'TSPConstant.WP_U6b.lo_thetaSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.lo_thetaSq

/-- info: 'TSPConstant.WP_U6b.fix_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.fix_val

/-- info: 'TSPConstant.WP_U6b.fix_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.fix_le

/-- info: 'TSPConstant.WP_U6b.fix_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.fix_nonneg

/-- info: 'TSPConstant.WP_U6b.fix_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.fix_pos

/-- info: 'TSPConstant.WP_U6b.fix_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.fix_zero

/-- info: 'TSPConstant.WP_U6b.fix_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.fix_add

/-- info: 'TSPConstant.WP_U6b.lo_bigF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.lo_bigF

/-- info: 'TSPConstant.WP_U6b.hi_bigF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.hi_bigF

/-- info: 'TSPConstant.WP_U6b.pieceEnd_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.pieceEnd_spec

/-- info: 'TSPConstant.WP_U6b.pieceLo_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.pieceLo_le

/-- info: 'TSPConstant.WP_U6b.all_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.all_range

/-- info: 'TSPConstant.WP_U6b.spurData_ok' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.spurData_ok

/-- info: 'TSPConstant.WP_U6b.sd_mu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.sd_mu

/-- info: 'TSPConstant.WP_U6b.sd_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.sd_var

/-- info: 'TSPConstant.WP_U6b.sd_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.sd_q

/-- info: 'TSPConstant.WP_U6b.sd_yo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.sd_yo

/-- info: 'TSPConstant.WP_U6b.theta_eq_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.theta_eq_of

/-- info: 'TSPConstant.WP_U6b.RJ_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.RJ_mem

/-- info: 'TSPConstant.WP_U6e.spurData_eq_mkSD' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6e.spurData_eq_mkSD

/-- info: 'TSPConstant.WP_U6e.mkSD_tau' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6e.mkSD_tau

/-- info: 'TSPConstant.WP_U6e.sd_tau' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6e.sd_tau

/-- info: 'TSPConstant.WP_U6e.sd_h2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6e.sd_h2

/-- info: 'TSPConstant.WP_U6e.rlo_le_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6e.rlo_le_aux

/-- info: 'TSPConstant.WP_U6b.pieceAreaLo_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.pieceAreaLo_le

/-- info: 'TSPConstant.WP_U6b.rowRlo_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.rowRlo_le

/-- info: 'TSPConstant.WP_U6b.cast_tsub_ge' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.cast_tsub_ge

/-- info: 'TSPConstant.WP_U6b.list_range_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.list_range_sum

/-- info: 'TSPConstant.WP_U6b.stepNumDen_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.stepNumDen_eq

/-- info: 'TSPConstant.WP_U6b.rowEntries_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.rowEntries_sound

/-- info: 'TSPConstant.WP_U6b.thetaJ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.thetaJ_eq

/-- info: 'TSPConstant.WP_U6b.spurTerm_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.spurTerm_le

/-- info: 'TSPConstant.WP_U6b.sumABS_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.sumABS_eq

/-- info: 'TSPConstant.WP_U6b.stateSumS_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.stateSumS_eq

/-- info: 'TSPConstant.WP_U6b.checkFS_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.checkFS_spec

/-- info: 'TSPConstant.WP_U6b.checkHiS_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.checkHiS_spec

/-- info: 'TSPConstant.WP_U6b.checkLS_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.checkLS_spec

/-- info: 'TSPConstant.WP_U6b.checkParS_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.checkParS_spec

/-- info: 'TSPConstant.WP_U6b.thetaScaled_ge' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.thetaScaled_ge

/-- info: 'TSPConstant.WP_U6b.fin_congr'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.fin_congr'

/-- info: 'TSPConstant.WP_U6b.dirN_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.dirN_spec

/-- info: 'TSPConstant.WP_U6b.ext_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.ext_eq

/-- info: 'TSPConstant.WP_U6b.rowOf_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.rowOf_spec

/-- info: 'TSPConstant.WP_U6b.rowCode_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.rowCode_lt

/-- info: 'TSPConstant.WP_U6b.divmod_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.divmod_flat

/-- info: 'TSPConstant.WP_U6b.flat_getD_fst' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.flat_getD_fst

/-- info: 'TSPConstant.WP_U6b.flat_getD_snd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.flat_getD_snd

/-- info: 'TSPConstant.WP_U6b.rowTable_getD' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6b.rowTable_getD

/-- info: 'TSPMain.expectedTourLength_le_08489' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Upper.certifySpur_08489._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.expectedTourLength_le_08489

/-- info: 'TSPMain.upper_08489' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Upper.certifySpur_08489._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.upper_08489

/-- info: 'TSPShardsSmall.Upper.certifySpur_08489' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Upper.certifySpur_08489._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall.Upper.certifySpur_08489
