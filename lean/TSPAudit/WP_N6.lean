/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T2Sound
import TSPConstant.Cert.T3Sound

/-!
# Axiom audit of WP-N6

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N6 proves: the frozen
`TSPConstant.T2Cells_of_ranges` (Proposition 8.12) and `TSPConstant.T3Cells_of_ranges`
(Proposition 8.18), and the helpers in `TSPConstant/Geom/FreeArea.lean`,
`TSPConstant/Cert/T2Sound/{Vertex,Family}.lean` and `TSPConstant/Cert/T3Sound/{Bins,Loops,Family}.lean`.
Every one uses at most the three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and
none uses `sorryAx`. The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N6.measurableSet_annulus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.measurableSet_annulus

/-- info: 'TSPConstant.WP_N6.area_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.area_nonneg

/-- info: 'TSPConstant.WP_N6.area_annulus_split'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.area_annulus_split

/-- info: 'TSPConstant.WP_N6.measurableSet_disks'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.measurableSet_disks

/-- info: 'TSPConstant.WP_N6.ringPsi_anti'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.ringPsi_anti

/-- info: 'TSPConstant.WP_N6.stripRingLo_shift'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.stripRingLo_shift

/-- info: 'TSPConstant.WP_N6.addPos_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.addPos_lo

/-- info: 'TSPConstant.WP_N6.ringLoop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.ringLoop_sound

/-- info: 'TSPConstant.WP_N6.ringsLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.ringsLo_sound

/-- info: 'TSPConstant.FreeArea.freeLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.FreeArea.freeLo_sound

/-- info: 'TSPConstant.FreeArea.shiftLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.FreeArea.shiftLo_sound

/-- info: 'TSPConstant.WP_N6.nearI_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.nearI_eq

/-- info: 'TSPConstant.WP_N6.farI_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.farI_eq

/-- info: 'TSPConstant.WP_N6.side_ef'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.side_ef

/-- info: 'TSPConstant.WP_N6.side_ek_le_long_e'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.side_ek_le_long_e

/-- info: 'TSPConstant.WP_N6.side_fk_le_long_f'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.side_fk_le_long_f

/-- info: 'TSPConstant.WP_N6.side_ef_le_long_f'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.side_ef_le_long_f

/-- info: 'TSPConstant.WP_N6.side_ek_le_long_k'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.side_ek_le_long_k

/-- info: 'TSPConstant.WP_N6.longSide_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.longSide_nonneg

/-- info: 'TSPConstant.WP_N6.sideEK_encl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.sideEK_encl

/-- info: 'TSPConstant.WP_N6.maxIv_hi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.maxIv_hi

/-- info: 'TSPConstant.WP_N6.kNum_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.kNum_ok

/-- info: 'TSPConstant.WP_N6.rbarOf_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.rbarOf_ok

/-- info: 'TSPConstant.WP_N6.mem_cdisk_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.mem_cdisk_mono

/-- info: 'TSPConstant.WP_N6.area_union3_le_unionArea'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.area_union3_le_unionArea

/-- info: 'TSPConstant.WP_N6.unionK_sound''
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.unionK_sound'

/-- info: 'TSPConstant.WP_N6.unionK_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.unionK_sound

/-- info: 'TSPConstant.WP_N6.dist_triV'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.dist_triV

/-- info: 'TSPConstant.WP_N6.freeK_sound''
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.freeK_sound'

/-- info: 'TSPConstant.WP_N6.freeK_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.freeK_sound

/-- info: 'TSPConstant.WP_N6.ringK_sound''
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.ringK_sound'

/-- info: 'TSPConstant.WP_N6.ringK_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.ringK_sound

/-- info: 'TSPConstant.WP_N6.stepAt_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.stepAt_spec

/-- info: 'TSPConstant.WP_N6.stripTerm_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.stripTerm_lo

/-- info: 'TSPConstant.WP_N6.stripLoop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.stripLoop_sound

/-- info: 'TSPConstant.WP_N6.exists_T2Data_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.exists_T2Data_zero

/-- info: 'TSPConstant.WP_N6.kPsi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.kPsi_sound

/-- info: 'TSPConstant.WP_N6.levelAt_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.levelAt_ok

/-- info: 'TSPConstant.WP_N6.edge2_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.edge2_mono

/-- info: 'TSPConstant.WP_N6.psiR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.psiR_nonneg

/-- info: 'TSPConstant.WP_N6.kPsiNN_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.kPsiNN_lo

/-- info: 'TSPConstant.WP_N6.cellPsi_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.cellPsi_lo

/-- info: 'TSPConstant.WP_N6.termR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.termR_nonneg

/-- info: 'TSPConstant.WP_N6.cellTerm_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.cellTerm_lo

/-- info: 'TSPConstant.WP_N6.levelVal_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.levelVal_lo

/-- info: 'TSPConstant.WP_N6.levelR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.levelR_nonneg

/-- info: 'TSPConstant.WP_N6.rangeVal_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.rangeVal_lo

/-- info: 'TSPConstant.WP_N6.range_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.range_sound

/-- info: 'TSPConstant.WP_N6.kPsi_cell_ok'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.kPsi_cell_ok

/-- info: 'TSPConstant.WP_N6.mem_cellOpt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.mem_cellOpt

/-- info: 'TSPConstant.WP_N6.cellOpt_value'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.cellOpt_value

/-- info: 'TSPConstant.WP_N6.disj_of_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.disj_of_lt

/-- info: 'TSPConstant.WP_N6.disj_same'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.disj_same

/-- info: 'TSPConstant.WP_N6.mem_levelCells'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.mem_levelCells

/-- info: 'TSPConstant.WP_N6.levelCells_pairwise'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.levelCells_pairwise

/-- info: 'TSPConstant.WP_N6.allCells_pairwise'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.allCells_pairwise

/-- info: 'TSPConstant.WP_N6.allCells_value'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.allCells_value

/-- info: 'TSPConstant.T2Cells_of_ranges'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T2Cells_of_ranges

/-- info: 'TSPConstant.WP_N6.Lam3_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.Lam3_mono

/-- info: 'TSPConstant.WP_N6.Lam3_sub_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.Lam3_sub_eq

/-- info: 'TSPConstant.WP_N6.Lam3_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.Lam3_zero

/-- info: 'TSPConstant.WP_N6.ups_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.ups_nonneg

/-- info: 'TSPConstant.WP_N6.ups3_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.ups3_nonneg

/-- info: 'TSPConstant.WP_N6.disks_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.disks_eq

/-- info: 'TSPConstant.WP_N6.freePair_dist'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.freePair_dist

/-- info: 'TSPConstant.WP_N6.shiftK_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.shiftK_sound

/-- info: 'TSPConstant.WP_N6.upsLo_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.upsLo_spec

/-- info: 'TSPConstant.WP_N6.ups3Lo_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.ups3Lo_spec

/-- info: 'TSPConstant.WP_N6.lrK_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.lrK_sound

/-- info: 'TSPConstant.WP_N6.stripTerm3_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.stripTerm3_lo

/-- info: 'TSPConstant.WP_N6.stripLoop3_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.stripLoop3_sound

/-- info: 'TSPConstant.WP_N6.quadTerm_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.quadTerm_eq

/-- info: 'TSPConstant.WP_N6.binVal_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.binVal_sound

/-- info: 'TSPConstant.WP_N6.addPos_bin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.addPos_bin

/-- info: 'TSPConstant.WP_N6.kNum3_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.kNum3_ok

/-- info: 'TSPConstant.WP_N6.thr_hi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.thr_hi

/-- info: 'TSPConstant.WP_N6.thr_flag'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.thr_flag

/-- info: 'TSPConstant.WP_N6.zeroUp_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.zeroUp_nonneg

/-- info: 'TSPConstant.WP_N6.kinv_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.kinv_mul

/-- info: 'TSPConstant.WP_N6.ratio_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.ratio_mul

/-- info: 'TSPConstant.WP_N6.binI_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.binI_spec

/-- info: 'TSPConstant.WP_N6.hiLoop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.hiLoop_sound

/-- info: 'TSPConstant.WP_N6.lowTerm_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.lowTerm_sound

/-- info: 'TSPConstant.WP_N6.loLoop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.loLoop_sound

/-- info: 'TSPConstant.WP_N6.exists_T3Data_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.exists_T3Data_zero

/-- info: 'TSPConstant.WP_N6.bin0_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.bin0_spec

/-- info: 'TSPConstant.WP_N6.kPsi3_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.kPsi3_sound

/-- info: 'TSPConstant.WP_N6.psiR_nonneg3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.psiR_nonneg3

/-- info: 'TSPConstant.WP_N6.kPsiNN_lo3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.kPsiNN_lo3

/-- info: 'TSPConstant.WP_N6.cellPsi_lo3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.cellPsi_lo3

/-- info: 'TSPConstant.WP_N6.termR_nonneg3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.termR_nonneg3

/-- info: 'TSPConstant.WP_N6.cellTerm_lo3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.cellTerm_lo3

/-- info: 'TSPConstant.WP_N6.levelVal_lo3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.levelVal_lo3

/-- info: 'TSPConstant.WP_N6.levelR_nonneg3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.levelR_nonneg3

/-- info: 'TSPConstant.WP_N6.rangeVal_lo3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.rangeVal_lo3

/-- info: 'TSPConstant.WP_N6.range_sound3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.range_sound3

/-- info: 'TSPConstant.WP_N6.kPsi_cell_ok3'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.kPsi_cell_ok3

/-- info: 'TSPConstant.WP_N6.mem_cellOpt3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.mem_cellOpt3

/-- info: 'TSPConstant.WP_N6.cellOpt_value3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.cellOpt_value3

/-- info: 'TSPConstant.WP_N6.disj_of_lt3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.disj_of_lt3

/-- info: 'TSPConstant.WP_N6.disj_same3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.disj_same3

/-- info: 'TSPConstant.WP_N6.mem_levelCells3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.mem_levelCells3

/-- info: 'TSPConstant.WP_N6.levelCells_pairwise3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.levelCells_pairwise3

/-- info: 'TSPConstant.WP_N6.allCells_pairwise3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.allCells_pairwise3

/-- info: 'TSPConstant.WP_N6.allCells_value3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N6.allCells_value3

/-- info: 'TSPConstant.T3Cells_of_ranges'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3Cells_of_ranges
