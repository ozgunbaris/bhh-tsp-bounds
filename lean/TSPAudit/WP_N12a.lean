/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T2RingSound

/-!
# Axiom audit of WP-N12a

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N12a proves: Lemma 8.11
(`lem:ringin`) in `TSPConstant/Geom/RingIn.lean`, the soundness of the check of Proposition 8.12
with the ring term (`TSPConstant.T2Cells_of_rangesRing`, `TSPConstant.T2Cells_of_rangesRingFloat`)
and the helpers in `TSPConstant/Cert/T2RingSound/{Horner,Fast,RingTerm,Vertex,Family}.lean`. Every
one uses at most the three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and none
uses `sorryAx`. The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.RingIn.bracket_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.RingIn.bracket_mono

/-- info: 'TSPConstant.RingIn.ringPsi_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.RingIn.ringPsi_le_of_le

/-- info: 'TSPConstant.WP_N12a.area_le_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.area_le_add

/-- info: 'TSPConstant.WP_N12a.annulus_inter_cone_subset_cdisk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.annulus_inter_cone_subset_cdisk

/-- info: 'TSPConstant.WP_N12a.area_annulus_inter_cone_ge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.area_annulus_inter_cone_ge

/-- info: 'TSPConstant.WP_N12a.angle_ofReal_mul_right'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.angle_ofReal_mul_right

/-- info: 'TSPConstant.WP_N12a.angle_polar'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.angle_polar

/-- info: 'TSPConstant.WP_N12a.eq_mul_polar'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.eq_mul_polar

/-- info: 'TSPConstant.WP_N12a.exists_piece'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.exists_piece

/-- info: 'TSPConstant.WP_N12a.abs_sub_mid_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.abs_sub_mid_le

/-- info: 'TSPConstant.WP_N12a.area_annulus_inter_two_cones_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.area_annulus_inter_two_cones_le

/-- info: 'TSPConstant.RingIn.area_ge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.RingIn.area_ge

/-- info: 'TSPConstant.RingIn.area_ge_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.RingIn.area_ge_of_le

/-- info: 'TSPConstant.WP_N12a.getD_map_range''
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.getD_map_range'

/-- info: 'TSPConstant.WP_N12a.invOddLoQ_eq''
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.invOddLoQ_eq'

/-- info: 'TSPConstant.WP_N12a.invOddHiQ_eq''
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.invOddHiQ_eq'

/-- info: 'TSPConstant.WP_N12a.hornerQ_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.hornerQ_eq

/-- info: 'TSPConstant.WP_N12a.arctan_add_red'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.arctan_add_red

/-- info: 'TSPConstant.WP_N12a.atanSer4_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.atanSer4_sound

/-- info: 'TSPConstant.WP_N12a.atanSer5_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.atanSer5_sound

/-- info: 'TSPConstant.WP_N12a.half_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.half_spec

/-- info: 'TSPConstant.WP_N12a.atanSmallLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.atanSmallLo_sound

/-- info: 'TSPConstant.WP_N12a.atanSmallHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.atanSmallHi_sound

/-- info: 'TSPConstant.WP_N12a.atanTabLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.atanTabLo_sound

/-- info: 'TSPConstant.WP_N12a.atanTabHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.atanTabHi_sound

/-- info: 'TSPConstant.WP_N12a.atanLoU_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.atanLoU_sound

/-- info: 'TSPConstant.WP_N12a.atanHiU_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.atanHiU_sound

/-- info: 'TSPConstant.WP_N12a.unit_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.unit_spec

/-- info: 'TSPConstant.WP_N12a.acosLoT_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.acosLoT_sound

/-- info: 'TSPConstant.WP_N12a.acosHiT_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.acosHiT_sound

/-- info: 'TSPConstant.WP_N12a.lo_div_nn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.lo_div_nn

/-- info: 'TSPConstant.WP_N12a.hi_div_nn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.hi_div_nn

/-- info: 'TSPConstant.WP_N12a.lo_neg_div_np'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.lo_neg_div_np

/-- info: 'TSPConstant.WP_N12a.hi_neg_div_np'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.hi_neg_div_np

/-- info: 'TSPConstant.WP_N12a.cosLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.cosLo_sound

/-- info: 'TSPConstant.WP_N12a.cosHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.cosHi_sound

/-- info: 'TSPConstant.WP_N12a.ringPsi_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.ringPsi_eq

/-- info: 'TSPConstant.WP_N12a.psiHiD_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.psiHiD_sound

/-- info: 'TSPConstant.WP_N12a.psiLoD_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.psiLoD_sound

/-- info: 'TSPConstant.WP_N12a.maxHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.maxHi_sound

/-- info: 'TSPConstant.WP_N12a.minHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.minHi_sound

/-- info: 'TSPConstant.WP_N12a.arcOmega_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.arcOmega_eq

/-- info: 'TSPConstant.WP_N12a.thetaLoD_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.thetaLoD_sound

/-- info: 'TSPConstant.WP_N12a.ringLoD_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.ringLoD_sound

/-- info: 'TSPConstant.WP_N12a.stripRingLoD_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.stripRingLoD_sound

/-- info: 'TSPConstant.WP_N12a.ringLoopD_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.ringLoopD_sound

/-- info: 'TSPConstant.WP_N12a.freeLoD_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.freeLoD_sound

/-- info: 'TSPConstant.WP_N12a.freeKD_sound''
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.freeKD_sound'

/-- info: 'TSPConstant.WP_N12a.vAngle_near'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.vAngle_near

/-- info: 'TSPConstant.WP_N12a.ringKD_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.ringKD_sound

/-- info: 'TSPConstant.WP_N12a.angleLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.angleLo_sound

/-- info: 'TSPConstant.WP_N12a.omegaLoAt_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.omegaLoAt_sound

/-- info: 'TSPConstant.WP_N12a.posPartHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.posPartHi_sound

/-- info: 'TSPConstant.WP_N12a.ringInLo_flags'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.ringInLo_flags

/-- info: 'TSPConstant.WP_N12a.ringInLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.ringInLo_sound

/-- info: 'TSPConstant.WP_N12a.ringInK_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.ringInK_sound

/-- info: 'TSPConstant.WP_N12a.addIfPos_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.addIfPos_lo

/-- info: 'TSPConstant.WP_N12a.ringTerm_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.ringTerm_lo

/-- info: 'TSPConstant.WP_N12a.diffTerm_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.diffTerm_lo

/-- info: 'TSPConstant.WP_N12a.stripLoop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.stripLoop_sound

/-- info: 'TSPConstant.WP_N12a.kPsi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.kPsi_sound

/-- info: 'TSPConstant.WP_N12a.psiR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.psiR_nonneg

/-- info: 'TSPConstant.WP_N12a.kPsiNN_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.kPsiNN_lo

/-- info: 'TSPConstant.WP_N12a.cellPsi_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.cellPsi_lo

/-- info: 'TSPConstant.WP_N12a.termR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.termR_nonneg

/-- info: 'TSPConstant.WP_N12a.cellTerm_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.cellTerm_lo

/-- info: 'TSPConstant.WP_N12a.levelVal_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.levelVal_lo

/-- info: 'TSPConstant.WP_N12a.levelR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.levelR_nonneg

/-- info: 'TSPConstant.WP_N12a.rangeVal_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.rangeVal_lo

/-- info: 'TSPConstant.WP_N12a.range_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.range_sound

/-- info: 'TSPConstant.WP_N12a.kPsi_cell_ok'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.kPsi_cell_ok

/-- info: 'TSPConstant.WP_N12a.mem_cellOpt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.mem_cellOpt

/-- info: 'TSPConstant.WP_N12a.cellOpt_value'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.cellOpt_value

/-- info: 'TSPConstant.WP_N12a.disj_of_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.disj_of_lt

/-- info: 'TSPConstant.WP_N12a.disj_same'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.disj_same

/-- info: 'TSPConstant.WP_N12a.mem_levelCells'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.mem_levelCells

/-- info: 'TSPConstant.WP_N12a.levelCells_pairwise'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.levelCells_pairwise

/-- info: 'TSPConstant.WP_N12a.allCells_pairwise'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.allCells_pairwise

/-- info: 'TSPConstant.WP_N12a.allCells_value'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12a.allCells_value

/-- info: 'TSPConstant.T2Cells_of_rangesRing'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T2Cells_of_rangesRing

/-- info: 'TSPConstant.T2Ring_rangeFloat_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T2Ring_rangeFloat_eq

/-- info: 'TSPConstant.T2Ring_rangeValFloat_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T2Ring_rangeValFloat_eq

/-- info: 'TSPConstant.T2Cells_of_rangesRingFloat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T2Cells_of_rangesRingFloat
