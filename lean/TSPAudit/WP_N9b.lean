/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.WFastSound

/-!
# Axiom audit of WP-N9b

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N9b proves in
`TSPConstant/Cert/WFastSound.lean` and its helpers `TSPConstant/Cert/WFastSound/Model.lean`,
`FineL.lean`, `Cell.lean` and `Abs.lean`, among them `TSPConstant.W_def_ge_of_rangesFast`
(Proposition 8.47 for the kernel `TSPCheck.WFast`). No entry lists `sorryAx` or
`Lean.ofReduceBool`. The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N9b.unpack_nonfin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.unpack_nonfin

/-- info: 'TSPConstant.WP_N9b.pack_nan_bits'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.pack_nan_bits

/-- info: 'TSPConstant.WP_N9b.pack_nonfin'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.pack_nonfin

/-- info: 'TSPConstant.WP_N9b.add_nf_left'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.add_nf_left

/-- info: 'TSPConstant.WP_N9b.add_nf_right'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.add_nf_right

/-- info: 'TSPConstant.WP_N9b.mul_nf_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.mul_nf_left

/-- info: 'TSPConstant.WP_N9b.mul_nf_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.mul_nf_right

/-- info: 'TSPConstant.WP_N9b.neg_nf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.neg_nf

/-- info: 'TSPConstant.WP_N9b.nf_of_not_fin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.nf_of_not_fin

/-- info: 'TSPConstant.WP_N9b.not_fin_of_nf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.not_fin_of_nf

/-- info: 'TSPConstant.WP_N9b.fin_of_add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fin_of_add

/-- info: 'TSPConstant.WP_N9b.fin_of_mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fin_of_mul

/-- info: 'TSPConstant.WP_N9b.fin_of_neg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fin_of_neg

/-- info: 'TSPConstant.WP_N9b.fin_of_nextDown'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fin_of_nextDown

/-- info: 'TSPConstant.WP_N9b.fin_of_nextUp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fin_of_nextUp

/-- info: 'TSPConstant.WP_N9b.fin_of_addDn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fin_of_addDn

/-- info: 'TSPConstant.WP_N9b.fin_of_addUp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fin_of_addUp

/-- info: 'TSPConstant.WP_N9b.fin_of_mulDn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fin_of_mulDn

/-- info: 'TSPConstant.WP_N9b.fin_of_mulUp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fin_of_mulUp

/-- info: 'TSPConstant.WP_N9b.LF.mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.LF.mono

/-- info: 'TSPConstant.WP_N9b.HF.mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.HF.mono

/-- info: 'TSPConstant.WP_N9b.lf_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_self

/-- info: 'TSPConstant.WP_N9b.hf_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.hf_self

/-- info: 'TSPConstant.WP_N9b.lf_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_zero

/-- info: 'TSPConstant.WP_N9b.hf_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.hf_zero

/-- info: 'TSPConstant.WP_N9b.lf_addDn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_addDn

/-- info: 'TSPConstant.WP_N9b.hf_addUp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.hf_addUp

/-- info: 'TSPConstant.WP_N9b.lf_neg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_neg

/-- info: 'TSPConstant.WP_N9b.hf_neg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.hf_neg

/-- info: 'TSPConstant.WP_N9b.lf_subDn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_subDn

/-- info: 'TSPConstant.WP_N9b.hf_subUp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.hf_subUp

/-- info: 'TSPConstant.WP_N9b.posLo_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.posLo_nonneg

/-- info: 'TSPConstant.WP_N9b.lf_posLo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_posLo

/-- info: 'TSPConstant.WP_N9b.hf_posHi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.hf_posHi

/-- info: 'TSPConstant.WP_N9b.minS_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.minS_spec

/-- info: 'TSPConstant.WP_N9b.lf_minS'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_minS

/-- info: 'TSPConstant.WP_N9b.hf_mulUp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.hf_mulUp

/-- info: 'TSPConstant.WP_N9b.lf_mulDn'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_mulDn

/-- info: 'TSPConstant.WP_N9b.lf_ent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_ent

/-- info: 'TSPConstant.WP_N9b.hf_ent'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.hf_ent

/-- info: 'TSPConstant.WP_N9b.lo_chk_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lo_chk_iff

/-- info: 'TSPConstant.WP_N9b.half_fin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.half_fin

/-- info: 'TSPConstant.WP_N9b.half_val'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.half_val

/-- info: 'TSPConstant.WP_N9b.pick2_mem'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.pick2_mem

/-- info: 'TSPConstant.WP_N9b.pick3_mem'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.pick3_mem

/-- info: 'TSPConstant.WP_N9b.subDn_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.subDn_spec

/-- info: 'TSPConstant.WP_N9b.addUp_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.addUp_spec

/-- info: 'TSPConstant.WP_N9b.sQ_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.sQ_spec

/-- info: 'TSPConstant.WP_N9b.cost_one''
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.cost_one'

/-- info: 'TSPConstant.WP_N9b.cost_two''
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.cost_two'

/-- info: 'TSPConstant.WP_N9b.c0_val'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.c0_val

/-- info: 'TSPConstant.WP_N9b.c0_fin'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.c0_fin

/-- info: 'TSPConstant.WP_N9b.c1_val'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.c1_val

/-- info: 'TSPConstant.WP_N9b.c1_fin'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.c1_fin

/-- info: 'TSPConstant.WP_N9b.pathV_lf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.pathV_lf

/-- info: 'TSPConstant.WP_N9b.minSL_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.minSL_le

/-- info: 'TSPConstant.WP_N9b.dT_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.dT_eq

/-- info: 'TSPConstant.WP_N9b.inv_start'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.inv_start

/-- info: 'TSPConstant.WP_N9b.inv_step'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.inv_step

/-- info: 'TSPConstant.WP_N9b.dAll_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.dAll_le

/-- info: 'TSPConstant.WP_N9b.degY_hf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.degY_hf

/-- info: 'TSPConstant.WP_N9b.degSum_hf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.degSum_hf

/-- info: 'TSPConstant.WP_N9b.tbit_ofRec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.tbit_ofRec

/-- info: 'TSPConstant.WP_N9b.core_lf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.core_lf

/-- info: 'TSPConstant.WP_N9b.lo_get_ofRec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lo_get_ofRec

/-- info: 'TSPConstant.WP_N9b.hi_get_ofRec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.hi_get_ofRec

/-- info: 'TSPConstant.WP_N9b.fineLF_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fineLF_sound

/-- info: 'TSPConstant.WP_N9b.IpBin_corr'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.IpBin_corr

/-- info: 'TSPConstant.WP_N9b.mem_mkRows'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.mem_mkRows

/-- info: 'TSPConstant.WP_N9b.findRow_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.findRow_spec

/-- info: 'TSPConstant.WP_N9b.rowOk_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.rowOk_spec

/-- info: 'TSPConstant.WP_N9b.ipv_lf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.ipv_lf

/-- info: 'TSPConstant.WP_N9b.vF_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.vF_nonneg

/-- info: 'TSPConstant.WP_N9b.lf_vF'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_vF

/-- info: 'TSPConstant.WP_N9b.vF_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.vF_le

/-- info: 'TSPConstant.WP_N9b.fineLF_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fineLF_nonneg

/-- info: 'TSPConstant.WP_N9b.lf_nat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.lf_nat

/-- info: 'TSPConstant.WP_N9b.recSum_lf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.recSum_lf

/-- info: 'TSPConstant.WP_N9b.sum_nonneg''
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.sum_nonneg'

/-- info: 'TSPConstant.WP_N9b.cellBins_lf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.cellBins_lf

/-- info: 'TSPConstant.WP_N9b.gR_lower_abs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.gR_lower_abs

/-- info: 'TSPConstant.WP_N9b.fine_lower_abs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fine_lower_abs

/-- info: 'TSPConstant.WP_N9b.cell_lower_abs'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.cell_lower_abs

/-- info: 'TSPConstant.WP_N9b.bin_levels'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.bin_levels

/-- info: 'TSPConstant.WP_N9b.fineRecF_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.fineRecF_sound

/-- info: 'TSPConstant.WP_N9b.psiF_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.psiF_nonneg

/-- info: 'TSPConstant.WP_N9b.cellTF_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.cellTF_nonneg

/-- info: 'TSPConstant.WP_N9b.cellF_lf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.cellF_lf

/-- info: 'TSPConstant.WP_N9b.cellTF_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.cellTF_le

/-- info: 'TSPConstant.WP_N9b.vsTF_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.vsTF_nonneg

/-- info: 'TSPConstant.WP_N9b.sumNA_lf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.sumNA_lf

/-- info: 'TSPConstant.WP_N9b.vsquareF_lf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.vsquareF_lf

/-- info: 'TSPConstant.WP_N9b.shardsF_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9b.shardsF_le

/-- info: 'TSPConstant.W_def_ge_of_rangesFast'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.W_def_ge_of_rangesFast
