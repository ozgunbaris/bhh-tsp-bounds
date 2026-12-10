/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.IntervalSound

/-!
# Axiom audit of WP-N1

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the declarations that WP-N1 proves: the
`Fix p` model `instDirArithModelFix` with its helper lemmas and facts
(`TSPConstant/Num/FixSound.lean`) and the lemmas of the interval layer
(`TSPConstant/Num/IntervalSound.lean`). Every one uses at most the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`; none uses `sorryAx`.
The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N1.int_ediv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.int_ediv_le

/-- info: 'TSPConstant.WP_N1.le_neg_ediv_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.le_neg_ediv_neg

/-- info: 'TSPConstant.WP_N1.ofDyadicDn_aux' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.ofDyadicDn_aux

/-- info: 'TSPConstant.WP_N1.le_ofDyadicUp_aux' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.le_ofDyadicUp_aux

/-- info: 'TSPConstant.WP_N1.pos_of_val_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.pos_of_val_pos

/-- info: 'TSPConstant.WP_N1.nonneg_of_val_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.nonneg_of_val_nonneg

/-- info: 'TSPConstant.WP_N1.divDn_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.divDn_aux

/-- info: 'TSPConstant.WP_N1.le_divUp_aux' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.le_divUp_aux

/-- info: 'TSPConstant.WP_N1.cast_toNat_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.cast_toNat_mul

/-- info: 'TSPConstant.WP_N1.sqrtDn_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.sqrtDn_aux

/-- info: 'TSPConstant.WP_N1.le_sqrtUp_aux' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.le_sqrtUp_aux

/-- info: 'TSPConstant.instDirArithModelFix' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.instDirArithModelFix

/-- info: 'TSPConstant.fix_val_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.fix_val_eq

/-- info: 'TSPConstant.fix_isFin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.fix_isFin

/-- info: 'TSPConstant.fix_le_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.fix_le_iff

/-- info: 'TSPConstant.fix_le_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.fix_le_total

/-- info: 'TSPConstant.WP_N1.mul_pp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.mul_pp

/-- info: 'TSPConstant.WP_N1.mul_pn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.mul_pn

/-- info: 'TSPConstant.WP_N1.mul_pm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.mul_pm

/-- info: 'TSPConstant.WP_N1.mul_np' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.mul_np

/-- info: 'TSPConstant.WP_N1.mul_nn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.mul_nn

/-- info: 'TSPConstant.WP_N1.mul_nm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.mul_nm

/-- info: 'TSPConstant.WP_N1.mul_mp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.mul_mp

/-- info: 'TSPConstant.WP_N1.mul_mn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.mul_mn

/-- info: 'TSPConstant.WP_N1.mul_mm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N1.mul_mm

/-- info: 'TSPConstant.DirArithModel.val_zeroDn_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.val_zeroDn_le

/-- info: 'TSPConstant.DirArithModel.zero_le_val_zeroUp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.zero_le_val_zeroUp

/-- info: 'TSPConstant.DirArithModel.val_oneDn_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.val_oneDn_le

/-- info: 'TSPConstant.DirArithModel.one_le_val_oneUp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.one_le_val_oneUp

/-- info: 'TSPConstant.DirArithModel.val_ofIntDn_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.val_ofIntDn_le

/-- info: 'TSPConstant.DirArithModel.le_val_ofIntUp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_val_ofIntUp

/-- info: 'TSPConstant.DirArithModel.val_ofDyadicUp_one_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.val_ofDyadicUp_one_pos

/-- info: 'TSPConstant.DirArithModel.val_tiny_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.val_tiny_pos

/-- info: 'TSPConstant.DirArithModel.leFin_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.leFin_sound

/-- info: 'TSPConstant.DirArithModel.isNonneg_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.isNonneg_sound

/-- info: 'TSPConstant.DirArithModel.isNonpos_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.isNonpos_sound

/-- info: 'TSPConstant.DirArithModel.isPos_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.isPos_sound

/-- info: 'TSPConstant.DirArithModel.minChk_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.minChk_spec

/-- info: 'TSPConstant.DirArithModel.maxChk_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.maxChk_spec

/-- info: 'TSPConstant.DirArithModel.subDn_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.subDn_le

/-- info: 'TSPConstant.DirArithModel.le_subUp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_subUp

/-- info: 'TSPConstant.DirArithModel.addDn_le_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.addDn_le_of_le

/-- info: 'TSPConstant.DirArithModel.le_addUp_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_addUp_of_le

/-- info: 'TSPConstant.DirArithModel.subDn_le_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.subDn_le_of_le

/-- info: 'TSPConstant.DirArithModel.le_subUp_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_subUp_of_le

/-- info: 'TSPConstant.DirArithModel.mulDn_le_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.mulDn_le_of_le

/-- info: 'TSPConstant.DirArithModel.le_mulUp_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_mulUp_of_le

/-- info: 'TSPConstant.DirArithModel.divDn_le_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.divDn_le_of_le

/-- info: 'TSPConstant.DirArithModel.le_divUp_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_divUp_of_le

/-- info: 'TSPConstant.DirArithModel.sqrtDn_le_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.sqrtDn_le_of_le

/-- info: 'TSPConstant.DirArithModel.le_sqrtUp_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_sqrtUp_of_le

/-- info: 'TSPConstant.DirArithModel.sumDnLoop_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.sumDnLoop_le

/-- info: 'TSPConstant.DirArithModel.le_sumUpLoop' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_sumUpLoop

/-- info: 'TSPConstant.DirArithModel.sumDn_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.sumDn_le

/-- info: 'TSPConstant.DirArithModel.le_sumUp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_sumUp

/-- info: 'TSPConstant.Encl.lo_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.lo_le

/-- info: 'TSPConstant.Encl.le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.le_hi

/-- info: 'TSPConstant.Encl.fin_lo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.fin_lo

/-- info: 'TSPConstant.Encl.fin_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.fin_hi

/-- info: 'TSPConstant.Encl.lo_le_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.lo_le_hi

/-- info: 'TSPConstant.Encl.congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.congr

/-- info: 'TSPConstant.Encl.of_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.of_not_ok

/-- info: 'TSPConstant.Encl.mkChk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.mkChk

/-- info: 'TSPConstant.Encl.ofDyadic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.ofDyadic

/-- info: 'TSPConstant.Encl.ofInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.ofInt

/-- info: 'TSPConstant.Encl.ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.ofNat

/-- info: 'TSPConstant.Encl.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.zero

/-- info: 'TSPConstant.Encl.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.one

/-- info: 'TSPConstant.Encl.point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.point

/-- info: 'TSPConstant.Encl.neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.neg

/-- info: 'TSPConstant.Encl.bounds2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.bounds2

/-- info: 'TSPConstant.Encl.add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.add

/-- info: 'TSPConstant.Encl.sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.sub

/-- info: 'TSPConstant.Encl.sgn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.sgn_nonneg

/-- info: 'TSPConstant.Encl.sgn_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.sgn_nonpos

/-- info: 'TSPConstant.Encl.sgn_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.sgn_mixed

/-- info: 'TSPConstant.Encl.mkChk_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.mkChk_mul

/-- info: 'TSPConstant.Encl.mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.mul

/-- info: 'TSPConstant.Encl.sqr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.sqr

/-- info: 'TSPConstant.Encl.npow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.npow

/-- info: 'TSPConstant.Encl.divLo_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.divLo_spec

/-- info: 'TSPConstant.Encl.divHi_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.divHi_spec

/-- info: 'TSPConstant.Encl.div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.div

/-- info: 'TSPConstant.Encl.inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.inv

/-- info: 'TSPConstant.Encl.ofRat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.ofRat

/-- info: 'TSPConstant.Encl.sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.sqrt

/-- info: 'TSPConstant.Encl.abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.abs

/-- info: 'TSPConstant.Encl.min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.min

/-- info: 'TSPConstant.Encl.max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.max

/-- info: 'TSPConstant.Encl.meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.meet

/-- info: 'TSPConstant.Encl.hull_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.hull_left

/-- info: 'TSPConstant.Encl.hull_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.hull_right

/-- info: 'TSPConstant.Encl.sumLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.sumLoop

/-- info: 'TSPConstant.Encl.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.sum

/-- info: 'TSPConstant.Encl.le_of_certLe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.le_of_certLe

/-- info: 'TSPConstant.Encl.ge_of_certGe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.ge_of_certGe

/-- info: 'TSPConstant.Encl.le_of_certLeIv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.le_of_certLeIv

/-- info: 'TSPConstant.Encl.nonneg_of_certNonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.nonneg_of_certNonneg

/-- info: 'TSPConstant.Encl.nonpos_of_certNonpos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.nonpos_of_certNonpos

/-- info: 'TSPConstant.Encl.pos_of_certPos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Encl.pos_of_certPos
