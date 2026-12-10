/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Union3Lo
import TSPConstant.Geom.FreeExact
import TSPConstant.Cert.T3BSound

/-!
# Axiom audit of WP-N12b

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N12b proves: the lower
bounds of three-disk unions (Lemma A.2, `TSPConstant/Geom/Union3Lo.lean`), Lemma 8.17 with the
part of Lemma 8.16(a) that it uses (`TSPConstant/Geom/FreeExact.lean`), and the soundness of the
check of `T₃` with choice (B) of Proposition 8.18 (vii) (`TSPConstant/Cert/T3BSound.lean` and its
helpers in `TSPConstant/Cert/T3BSound/`), among them `TSPConstant.T3Cells_of_rangesFloatB` and
`TSPConstant.T3Cells_of_blocksFloatB`. Every one uses at most the three standard axioms `propext`,
`Classical.choice`, `Quot.sound`, and none uses `sorryAx`. The library `TSPAudit` is not a default
target.
-/

/-- info: 'TSPConstant.WP_N12b.interS_three'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.interS_three

/-- info: 'TSPConstant.WP_N12b.interC_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.interC_sound

/-- info: 'TSPConstant.WP_N12b.radOK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.radOK_spec

/-- info: 'TSPConstant.WP_N12b.sdiff2C_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.sdiff2C_sound

/-- info: 'TSPConstant.WP_N12b.lens2S_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.lens2S_sound

/-- info: 'TSPConstant.WP_N12b.sdiff2S_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.sdiff2S_sound

/-- info: 'TSPConstant.WP_N12b.union3C_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.union3C_sound

/-- info: 'TSPConstant.WP_N12b.exactOK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.exactOK_spec

/-- info: 'TSPConstant.WP_N12b.union3LoHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.union3LoHi_sound

/-- info: 'TSPConstant.WP_N12b.union3Lo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.union3Lo_sound

/-- info: 'TSPConstant.WP_N12b.euclidDist_eq_norm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.euclidDist_eq_norm

/-- info: 'TSPConstant.WP_N12b.area_annulus_sdiff_shift'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.area_annulus_sdiff_shift

/-- info: 'TSPConstant.WP_N12b.star_cdisk_union'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.star_cdisk_union

/-- info: 'TSPConstant.WP_N12b.volume_ring_sdiff_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.volume_ring_sdiff_ne_top

/-- info: 'TSPConstant.WP_N12b.area_ring_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.area_ring_le_of_near

/-- info: 'TSPConstant.WP_N12b.cdisk_eq_annulus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.cdisk_eq_annulus

/-- info: 'TSPConstant.WP_N12b.freeexact_a'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.freeexact_a

/-- info: 'TSPConstant.WP_N12b.freeexact_b'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.freeexact_b

/-- info: 'TSPConstant.WP_N12b.U3_eq_add_Lam3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.U3_eq_add_Lam3

/-- info: 'TSPConstant.WP_N12b.freeexact_a_union'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.freeexact_a_union

/-- info: 'TSPConstant.WP_N12b.freeexact_b_union'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.freeexact_b_union

/-- info: 'TSPConstant.WP_N12b.vdk_dsk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.vdk_dsk

/-- info: 'TSPConstant.WP_N12b.lamHat_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.lamHat_sound

/-- info: 'TSPConstant.WP_N12b.side_hat_near'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.side_hat_near

/-- info: 'TSPConstant.WP_N12b.side_hat_far'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.side_hat_far

/-- info: 'TSPConstant.WP_N12b.plus_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.plus_spec

/-- info: 'TSPConstant.WP_N12b.freeB_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.freeB_sound

/-- info: 'TSPConstant.WP_N12b.lrKB_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.lrKB_sound

/-- info: 'TSPConstant.WP_N12b.stripLoop3_soundB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.stripLoop3_soundB

/-- info: 'TSPConstant.WP_N12b.quadTerm_eqB'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.quadTerm_eqB

/-- info: 'TSPConstant.WP_N12b.binVal_soundB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.binVal_soundB

/-- info: 'TSPConstant.WP_N12b.hiLoop_soundB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.hiLoop_soundB

/-- info: 'TSPConstant.WP_N12b.lowTerm_soundB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.lowTerm_soundB

/-- info: 'TSPConstant.WP_N12b.loLoop_soundB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.loLoop_soundB

/-- info: 'TSPConstant.WP_N12b.kPsi3_soundB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.kPsi3_soundB

/-- info: 'TSPConstant.WP_N12b.psiR_nonneg3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.psiR_nonneg3B

/-- info: 'TSPConstant.WP_N12b.kPsiNN_lo3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.kPsiNN_lo3B

/-- info: 'TSPConstant.WP_N12b.cellPsi_lo3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.cellPsi_lo3B

/-- info: 'TSPConstant.WP_N12b.termR_nonneg3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.termR_nonneg3B

/-- info: 'TSPConstant.WP_N12b.cellTerm_lo3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.cellTerm_lo3B

/-- info: 'TSPConstant.WP_N12b.levelVal_lo3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.levelVal_lo3B

/-- info: 'TSPConstant.WP_N12b.levelR_nonneg3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.levelR_nonneg3B

/-- info: 'TSPConstant.WP_N12b.rangeVal_lo3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.rangeVal_lo3B

/-- info: 'TSPConstant.WP_N12b.range_sound3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.range_sound3B

/-- info: 'TSPConstant.WP_N12b.kPsi_cell_ok3B'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.kPsi_cell_ok3B

/-- info: 'TSPConstant.WP_N12b.mem_cellOpt3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.mem_cellOpt3B

/-- info: 'TSPConstant.WP_N12b.cellOpt_value3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.cellOpt_value3B

/-- info: 'TSPConstant.WP_N12b.disj_of_lt3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.disj_of_lt3B

/-- info: 'TSPConstant.WP_N12b.disj_same3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.disj_same3B

/-- info: 'TSPConstant.WP_N12b.mem_levelCells3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.mem_levelCells3B

/-- info: 'TSPConstant.WP_N12b.levelCells_pairwise3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.levelCells_pairwise3B

/-- info: 'TSPConstant.WP_N12b.allCells_pairwise3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.allCells_pairwise3B

/-- info: 'TSPConstant.WP_N12b.allCells_value3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.allCells_value3B

/-- info: 'TSPConstant.WP_N12b.rowR_nonneg3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.rowR_nonneg3B

/-- info: 'TSPConstant.WP_N12b.rowVal_lo3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.rowVal_lo3B

/-- info: 'TSPConstant.WP_N12b.blockVal_lo3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.blockVal_lo3B

/-- info: 'TSPConstant.WP_N12b.block_sound3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.block_sound3B

/-- info: 'TSPConstant.WP_N12b.mem_rowCells3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.mem_rowCells3B

/-- info: 'TSPConstant.WP_N12b.rowCells_pairwise3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.rowCells_pairwise3B

/-- info: 'TSPConstant.WP_N12b.rowCells_disj3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.rowCells_disj3B

/-- info: 'TSPConstant.WP_N12b.mem_blockCells3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.mem_blockCells3B

/-- info: 'TSPConstant.WP_N12b.allBlockCells_pairwise3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.allBlockCells_pairwise3B

/-- info: 'TSPConstant.WP_N12b.rowCells_value3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.rowCells_value3B

/-- info: 'TSPConstant.WP_N12b.allBlockCells_value3B'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N12b.allBlockCells_value3B

/-- info: 'TSPConstant.T3Cells_of_rangesB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3Cells_of_rangesB

/-- info: 'TSPConstant.T3B_rangeFloat_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3B_rangeFloat_eq

/-- info: 'TSPConstant.T3B_rangeValFloat_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3B_rangeValFloat_eq

/-- info: 'TSPConstant.T3Cells_of_rangesFloatB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3Cells_of_rangesFloatB

/-- info: 'TSPConstant.T3Cells_of_blocksB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3Cells_of_blocksB

/-- info: 'TSPConstant.T3B_blockFloat_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3B_blockFloat_eq

/-- info: 'TSPConstant.T3B_blockValFloat_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3B_blockValFloat_eq

/-- info: 'TSPConstant.T3Cells_of_blocksFloatB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3Cells_of_blocksFloatB
