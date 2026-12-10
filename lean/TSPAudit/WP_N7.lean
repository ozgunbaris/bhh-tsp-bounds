/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.GapSound

/-!
# Axiom audit of WP-N7

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N7 proves: the frozen
`TSPConstant.GapData_of_levels` (Proposition 8.24 with (8.15)) and the block forms
`GapData_of_cellLevels`, `GapData_of_cells` in `TSPConstant/Cert/GapSound.lean` and the helpers
in `TSPConstant/Geom/GapRegions.lean` and
`TSPConstant/Cert/GapSound/{Cell,Family,Cells}.lean`. Every one uses at most the
three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and none uses `sorryAx`. The
library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N7.sum_pi_succ'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_pi_succ

/-- info: 'TSPConstant.WP_N7.sum_pi_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_pi_zero

/-- info: 'TSPConstant.WP_N7.sum_fin3_list'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_fin3_list

/-- info: 'TSPConstant.WP_N7.sum_map_flatMap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_map_flatMap

/-- info: 'TSPConstant.WP_N7.sum_p4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_p4

/-- info: 'TSPConstant.WP_N7.sum_q3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_q3

/-- info: 'TSPConstant.WP_N7.sum_pq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_pq

/-- info: 'TSPConstant.WP_N7.expIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.expIv_sound

/-- info: 'TSPConstant.WP_N7.halfIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.halfIv_sound

/-- info: 'TSPConstant.WP_N7.fac_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.fac_sound

/-- info: 'TSPConstant.WP_N7.mulPw_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.mulPw_sound

/-- info: 'TSPConstant.WP_N7.listSum_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.listSum_sound

/-- info: 'TSPConstant.WP_N7.termIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.termIv_sound

/-- info: 'TSPConstant.WP_N7.Gu_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.Gu_eq

/-- info: 'TSPConstant.WP_N7.cond_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.cond_iff

/-- info: 'TSPConstant.WP_N7.sum_map_ite_filter'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_map_ite_filter

/-- info: 'TSPConstant.WP_N7.guSum_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.guSum_eq

/-- info: 'TSPConstant.WP_N7.adm_eq'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.adm_eq

/-- info: 'TSPConstant.WP_N7.filter_true_nil'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.filter_true_nil

/-- info: 'TSPConstant.WP_N7.guIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.guIv_sound

/-- info: 'TSPConstant.WP_N7.g0Iv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.g0Iv_sound

/-- info: 'TSPConstant.WP_N7.cornerSum_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.cornerSum_eq

/-- info: 'TSPConstant.WP_N7.cornerIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.cornerIv_sound

/-- info: 'TSPConstant.WP_N7.ud_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.ud_nonneg

/-- info: 'TSPConstant.WP_N7.ud_le_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.ud_le_iff

/-- info: 'TSPConstant.WP_N7.ud_lt_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.ud_lt_iff

/-- info: 'TSPConstant.WP_N7.ud_max'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.ud_max

/-- info: 'TSPConstant.WP_N7.ud_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.ud_add

/-- info: 'TSPConstant.WP_N7.ud_mul_nat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.ud_mul_nat

/-- info: 'TSPConstant.WP_N7.encl_rad'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.encl_rad

/-- info: 'TSPConstant.WP_N7.uC_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.uC_pos

/-- info: 'TSPConstant.WP_N7.hN_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.hN_pos

/-- info: 'TSPConstant.WP_N7.edge_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.edge_nonneg

/-- info: 'TSPConstant.WP_N7.edge_succ'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.edge_succ

/-- info: 'TSPConstant.WP_N7.gridOk_spec'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.gridOk_spec

/-- info: 'TSPConstant.WP_N7.uC_eq'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.uC_eq

/-- info: 'TSPConstant.WP_N7.cellOf_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.cellOf_ok

/-- info: 'TSPConstant.WP_N7.thrR_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.thrR_spec

/-- info: 'TSPConstant.WP_N7.selMax_fst'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.selMax_fst

/-- info: 'TSPConstant.WP_N7.selMax_prop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.selMax_prop

/-- info: 'TSPConstant.WP_N7.plowIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.plowIv_sound

/-- info: 'TSPConstant.WP_N7.exists_L'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.exists_L

/-- info: 'TSPConstant.WP_N7.tailIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.tailIv_sound

/-- info: 'TSPConstant.WP_N7.gpos_of_nbar'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.gpos_of_nbar

/-- info: 'TSPConstant.WP_N7.encl_lens'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.encl_lens

/-- info: 'TSPConstant.WP_N7.corner_gu'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.corner_gu

/-- info: 'TSPConstant.WP_N7.binIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.binIv_sound

/-- info: 'TSPConstant.WP_N7.ringW_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.ringW_sound

/-- info: 'TSPConstant.WP_N7.finIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.finIv_sound

/-- info: 'TSPConstant.WP_N7.nbData_value'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.nbData_value

/-- info: 'TSPConstant.WP_N7.nbarIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.nbarIv_sound

/-- info: 'TSPConstant.WP_N7.stepAt_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.stepAt_pos

/-- info: 'TSPConstant.WP_N7.xiNum_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.xiNum_pos

/-- info: 'TSPConstant.WP_N7.xiNum_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.xiNum_lt

/-- info: 'TSPConstant.WP_N7.xi_step'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.xi_step

/-- info: 'TSPConstant.WP_N7.termC_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.termC_nonneg

/-- info: 'TSPConstant.WP_N7.plowR_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.plowR_eq

/-- info: 'TSPConstant.WP_N7.contrib_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.contrib_lo

/-- info: 'TSPConstant.WP_N7.loSum_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.loSum_lo

/-- info: 'TSPConstant.WP_N7.levelEval_fst'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.levelEval_fst

/-- info: 'TSPConstant.WP_N7.levelEval_snd'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.levelEval_snd

/-- info: 'TSPConstant.WP_N7.levelEval_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.levelEval_lo

/-- info: 'TSPConstant.WP_N7.levD_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.levD_nonneg

/-- info: 'TSPConstant.WP_N7.sum_shift'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_shift

/-- info: 'TSPConstant.WP_N7.run_step'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.run_step

/-- info: 'TSPConstant.WP_N7.run_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.run_lo

/-- info: 'TSPConstant.WP_N7.levels_ok'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.levels_ok

/-- info: 'TSPConstant.WP_N7.levels_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.levels_bound

/-- info: 'TSPConstant.WP_N7.allCells_nodup'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.allCells_nodup

/-- info: 'TSPConstant.WP_N7.ioc_disj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.ioc_disj

/-- info: 'TSPConstant.WP_N7.box_disj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.box_disj

/-- info: 'TSPConstant.WP_N7.gapData_value'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.gapData_value

/-- info: 'TSPConstant.WP_N7.sum_ranges'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_ranges

/-- info: 'TSPConstant.WP_N7.sliceCells_sublist'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sliceCells_sublist

/-- info: 'TSPConstant.WP_N7.slice_append'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.slice_append

/-- info: 'TSPConstant.WP_N7.sum_slices'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_slices

/-- info: 'TSPConstant.WP_N7.sum_termC_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.sum_termC_nonneg

/-- info: 'TSPConstant.WP_N7.levDU_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.levDU_nonneg

/-- info: 'TSPConstant.WP_N7.run_loU'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.run_loU

/-- info: 'TSPConstant.WP_N7.cellLevels_ok'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.cellLevels_ok

/-- info: 'TSPConstant.WP_N7.cellLevels_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.cellLevels_bound

/-- info: 'TSPConstant.WP_N7.gapData_of_blocks'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N7.gapData_of_blocks

/-- info: 'TSPConstant.GapData_of_levels'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_levels

/-- info: 'TSPConstant.GapData_of_cellLevels'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_cellLevels

/-- info: 'TSPConstant.GapData_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_cells
