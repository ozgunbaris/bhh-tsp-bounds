/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.TSound

/-!
# Axiom audit of WP-N5

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N5 proves: the frozen
`TSPConstant.TCells_of_ranges` (Proposition 6.7) in `TSPConstant/Cert/TSound.lean` and the
helpers in `TSPConstant/Cert/TSound/{Level,Strip,Cell,Family}.lean`. Every one uses at most the
three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and none uses `sorryAx`. The
library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N5.edgeR_succ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.edgeR_succ

/-- info: 'TSPConstant.WP_N5.edgeR_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.edgeR_mono

/-- info: 'TSPConstant.WP_N5.edgeStep_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.edgeStep_ok

/-- info: 'TSPConstant.WP_N5.edgeIter_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.edgeIter_ok

/-- info: 'TSPConstant.WP_N5.edgeAt_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.edgeAt_ok

/-- info: 'TSPConstant.WP_N5.levelAt_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.levelAt_ok

/-- info: 'TSPConstant.WP_N5.stepAt_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.stepAt_spec

/-- info: 'TSPConstant.WP_N5.stepAt_th'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.stepAt_th

/-- info: 'TSPConstant.WP_N5.radii_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.radii_eq

/-- info: 'TSPConstant.WP_N5.stripC_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.stripC_spec

/-- info: 'TSPConstant.WP_N5.stripLoop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.stripLoop_sound

/-- info: 'TSPConstant.WP_N5.side_two_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.side_two_zero

/-- info: 'TSPConstant.WP_N5.side_one_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.side_one_zero

/-- info: 'TSPConstant.WP_N5.side_two_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.side_two_one

/-- info: 'TSPConstant.WP_N5.sideP_encl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.sideP_encl

/-- info: 'TSPConstant.WP_N5.sideQ_encl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.sideQ_encl

/-- info: 'TSPConstant.WP_N5.sideOpp_encl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.sideOpp_encl

/-- info: 'TSPConstant.WP_N5.omegaAt_hi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.omegaAt_hi

/-- info: 'TSPConstant.WP_N5.muIv_encl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.muIv_encl

/-- info: 'TSPConstant.WP_N5.side_le_longSide_succ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.side_le_longSide_succ

/-- info: 'TSPConstant.WP_N5.side_le_longSide_add_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.side_le_longSide_add_two

/-- info: 'TSPConstant.WP_N5.cellPsi_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.cellPsi_eq

/-- info: 'TSPConstant.WP_N5.side_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.side_nonneg

/-- info: 'TSPConstant.WP_N5.cellPsi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.cellPsi_sound

/-- info: 'TSPConstant.WP_N5.pairwise_flatMap_range'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.pairwise_flatMap_range

/-- info: 'TSPConstant.WP_N5.sum_map_flatMap_range'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.sum_map_flatMap_range

/-- info: 'TSPConstant.WP_N5.cut_lt'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.cut_lt

/-- info: 'TSPConstant.WP_N5.Ico_disjoint_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.Ico_disjoint_of_ne

/-- info: 'TSPConstant.WP_N5.sqr_disjoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.sqr_disjoint

/-- info: 'TSPConstant.WP_N5.termR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.termR_nonneg

/-- info: 'TSPConstant.WP_N5.cellTerm_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.cellTerm_lo

/-- info: 'TSPConstant.WP_N5.levelVal_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.levelVal_lo

/-- info: 'TSPConstant.WP_N5.levelR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.levelR_nonneg

/-- info: 'TSPConstant.WP_N5.rangeVal_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.rangeVal_lo

/-- info: 'TSPConstant.WP_N5.range_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.range_sound

/-- info: 'TSPConstant.WP_N5.cellOK_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.cellOK_spec

/-- info: 'TSPConstant.WP_N5.cell_ok_of_psi'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.cell_ok_of_psi

/-- info: 'TSPConstant.WP_N5.mem_cellOpt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.mem_cellOpt

/-- info: 'TSPConstant.WP_N5.cellOpt_value'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.cellOpt_value

/-- info: 'TSPConstant.WP_N5.disj_of_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.disj_of_lt

/-- info: 'TSPConstant.WP_N5.disj_same'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.disj_same

/-- info: 'TSPConstant.WP_N5.mem_levelCells'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.mem_levelCells

/-- info: 'TSPConstant.WP_N5.levelCells_pairwise'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.levelCells_pairwise

/-- info: 'TSPConstant.WP_N5.allCells_pairwise'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.allCells_pairwise

/-- info: 'TSPConstant.WP_N5.allCells_value'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N5.allCells_value

/-- info: 'TSPConstant.TCells_of_ranges'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TCells_of_ranges
