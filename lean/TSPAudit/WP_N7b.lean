/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.GapFastSound.Float

/-!
# Axiom audit of WP-N7b

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N7b proves: the block
forms of Proposition 8.24 with (8.15) for the fast gap check, `TSPConstant.GapData_of_fastBlocks`,
`GapData_of_fastBlockLevels` in `TSPConstant/Cert/GapFastSound.lean`, their `Float` forms in
`TSPConstant/Cert/GapFastSound/Float.lean`, and the helpers in
`TSPConstant/Cert/GapFastSound/{Poly,Cell,Shared,Block}.lean`. Every one uses at
most the three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and none uses
`sorryAx`. The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N7b.fIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.fIv_sound

/-- info: 'TSPConstant.WP_N7b.mulF_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.mulF_sound

/-- info: 'TSPConstant.WP_N7b.mulQ_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.mulQ_sound

/-- info: 'TSPConstant.WP_N7b.encl_ite'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.encl_ite

/-- info: 'TSPConstant.WP_N7b.polyIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.polyIv_sound

/-- info: 'TSPConstant.WP_N7b.adm000_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.adm000_eq

/-- info: 'TSPConstant.WP_N7b.adm001_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.adm001_eq

/-- info: 'TSPConstant.WP_N7b.adm010_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.adm010_eq

/-- info: 'TSPConstant.WP_N7b.adm011_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.adm011_eq

/-- info: 'TSPConstant.WP_N7b.adm100_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.adm100_eq

/-- info: 'TSPConstant.WP_N7b.adm101_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.adm101_eq

/-- info: 'TSPConstant.WP_N7b.adm110_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.adm110_eq

/-- info: 'TSPConstant.WP_N7b.adm111_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.adm111_eq

/-- info: 'TSPConstant.WP_N7b.polyR_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.polyR_eq

/-- info: 'TSPConstant.WP_N7b.mkEnt_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.mkEnt_ok

/-- info: 'TSPConstant.WP_N7b.selMaxE_n'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.selMaxE_n

/-- info: 'TSPConstant.WP_N7b.selMaxE_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.selMaxE_ok

/-- info: 'TSPConstant.WP_N7b.guIvF_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.guIvF_sound

/-- info: 'TSPConstant.WP_N7b.cornerF_gu'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.cornerF_gu

/-- info: 'TSPConstant.WP_N7b.binIvF_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.binIvF_sound

/-- info: 'TSPConstant.WP_N7b.finIvF_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.finIvF_sound

/-- info: 'TSPConstant.WP_N7b.nbarIvF_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.nbarIvF_sound

/-- info: 'TSPConstant.WP_N7b.contribF_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.contribF_lo

/-- info: 'TSPConstant.WP_N7b.entLook_ofFn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.entLook_ofFn

/-- info: 'TSPConstant.WP_N7b.mkTab_cor'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.mkTab_cor

/-- info: 'TSPConstant.WP_N7b.tabAt_ofFn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.tabAt_ofFn

/-- info: 'TSPConstant.WP_N7b.binOfTab_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.binOfTab_eq

/-- info: 'TSPConstant.WP_N7b.edge_eq_mul'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.edge_eq_mul

/-- info: 'TSPConstant.WP_N7b.ringStep_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.ringStep_eq

/-- info: 'TSPConstant.WP_N7b.stepCell_fst'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.stepCell_fst

/-- info: 'TSPConstant.WP_N7b.ringLoop_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.ringLoop_eq

/-- info: 'TSPConstant.WP_N7b.sumLoop_succ'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.sumLoop_succ

/-- info: 'TSPConstant.WP_N7b.sumLoop_succ0'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.sumLoop_succ0

/-- info: 'TSPConstant.WP_N7b.loopAcc_eq'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.loopAcc_eq

/-- info: 'TSPConstant.WP_N7b.findLLoop_shift'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.findLLoop_shift

/-- info: 'TSPConstant.WP_N7b.findL_shift'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.findL_shift

/-- info: 'TSPConstant.WP_N7b.foldl_min_le'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.foldl_min_le

/-- info: 'TSPConstant.WP_N7b.sliceContribs_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.sliceContribs_eq

/-- info: 'TSPConstant.WP_N7b.levelEvalS_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.levelEvalS_eq

/-- info: 'TSPConstant.WP_N7b.levelEvalF_snd'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.levelEvalF_snd

/-- info: 'TSPConstant.WP_N7b.levelEvalF_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.levelEvalF_lo

/-- info: 'TSPConstant.WP_N7b.runS_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.runS_lo

/-- info: 'TSPConstant.WP_N7b.loSum_lo_gen'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.loSum_lo_gen

/-- info: 'TSPConstant.WP_N7b.list_sum_range'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.list_sum_range

/-- info: 'TSPConstant.WP_N7b.mem_fastCells'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.mem_fastCells

/-- info: 'TSPConstant.WP_N7b.mem_allCells'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.mem_allCells

/-- info: 'TSPConstant.WP_N7b.fastCells_nodup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.fastCells_nodup

/-- info: 'TSPConstant.WP_N7b.fastCells_perm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.fastCells_perm

/-- info: 'TSPConstant.WP_N7b.mem_fastSlice'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.mem_fastSlice

/-- info: 'TSPConstant.WP_N7b.sum_filter_slices'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.sum_filter_slices

/-- info: 'TSPConstant.WP_N7b.blockVal_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.blockVal_lo

/-- info: 'TSPConstant.WP_N7b.blockLevels_ok'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.blockLevels_ok

/-- info: 'TSPConstant.WP_N7b.blockLevels_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.blockLevels_bound

/-- info: 'TSPConstant.WP_N7b.fast_slice_append'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.fast_slice_append

/-- info: 'TSPConstant.WP_N7b.sum_fastSlices'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.sum_fastSlices

/-- info: 'TSPConstant.WP_N7b.sum_fast_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.sum_fast_eq

/-- info: 'TSPConstant.WP_N7b.gapData_of_fastBlocks'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.gapData_of_fastBlocks

/-- info: 'TSPConstant.GapData_of_fastBlockLevels'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_fastBlockLevels

/-- info: 'TSPConstant.GapData_of_fastBlocks'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_fastBlocks

/-- info: 'TSPConstant.WP_N7b.val_kappa0F'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.val_kappa0F

/-- info: 'TSPConstant.WP_N7b.val_c0F'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7b.val_c0F

/-- info: 'TSPConstant.GapData_of_fastBlockLevelsFloat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_fastBlockLevelsFloat

/-- info: 'TSPConstant.GapData_of_fastBlocksFloat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_fastBlocksFloat
