/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound.Exp
import TSPConstant.Num.ElemSound.Trig
import TSPConstant.Num.ElemSound.Gauss
import TSPConstant.Num.ElemSound.Log
import TSPConstant.Num.ElemSound

/-!
# Axiom audit of WP-N2a

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N2a proves
(`TSPConstant/Num/ElemSound/*.lean`): every one uses at most the three standard axioms
`propext`, `Classical.choice`, `Quot.sound`, and none uses `sorryAx`, because the proofs use only
the fields of `TSPConstant.DirArithModel` and Mathlib. The last two entries are the conversions
`lo_hi_of_encl` and `encl_of_lo_hi` of `TSPConstant/Num/ElemSound.lean` (added by FIX2b), which
also use WP-N1's proved lemmas about `Encl`. The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.Elem.Lo.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Lo.mono

/-- info: 'TSPConstant.Elem.Hi.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Hi.mono

/-- info: 'TSPConstant.Elem.lo_chk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_chk

/-- info: 'TSPConstant.Elem.hi_chk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_chk

/-- info: 'TSPConstant.Elem.lo_withFlag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_withFlag

/-- info: 'TSPConstant.Elem.hi_withFlag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_withFlag

/-- info: 'TSPConstant.Elem.lo_cDn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_cDn

/-- info: 'TSPConstant.Elem.hi_cUp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_cUp

/-- info: 'TSPConstant.Elem.lo_zLo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_zLo

/-- info: 'TSPConstant.Elem.hi_zHi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_zHi

/-- info: 'TSPConstant.Elem.nonneg_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.nonneg_spec

/-- info: 'TSPConstant.Elem.nonpos_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.nonpos_spec

/-- info: 'TSPConstant.Elem.pos_of_le_tiny' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.pos_of_le_tiny

/-- info: 'TSPConstant.Elem.pos_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.pos_spec

/-- info: 'TSPConstant.Elem.leC_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.leC_spec

/-- info: 'TSPConstant.Elem.lo_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_add

/-- info: 'TSPConstant.Elem.hi_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_add

/-- info: 'TSPConstant.Elem.lo_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_neg

/-- info: 'TSPConstant.Elem.hi_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_neg

/-- info: 'TSPConstant.Elem.lo_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_sub

/-- info: 'TSPConstant.Elem.hi_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_sub

/-- info: 'TSPConstant.Elem.lo_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_mul

/-- info: 'TSPConstant.Elem.hi_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_mul

/-- info: 'TSPConstant.Elem.lo_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_div

/-- info: 'TSPConstant.Elem.hi_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_div

/-- info: 'TSPConstant.Elem.lo_divNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_divNat

/-- info: 'TSPConstant.Elem.hi_divNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_divNat

/-- info: 'TSPConstant.Elem.lo_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_sqrt

/-- info: 'TSPConstant.Elem.hi_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_sqrt

/-- info: 'TSPConstant.Elem.lo_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_max

/-- info: 'TSPConstant.Elem.hi_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_min

/-- info: 'TSPConstant.Elem.lo_dbl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_dbl

/-- info: 'TSPConstant.Elem.hi_dbl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.hi_dbl

/-- info: 'TSPConstant.Elem.dirAfter_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.dirAfter_succ

/-- info: 'TSPConstant.Elem.mulHi_flag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.mulHi_flag

/-- info: 'TSPConstant.Elem.WP_N2a.hornR_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hornR_eq

/-- info: 'TSPConstant.Elem.WP_N2a.hornR_step_mem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hornR_step_mem

/-- info: 'TSPConstant.Elem.WP_N2a.exp_neg_sub_sum_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.exp_neg_sub_sum_le

/-- info: 'TSPConstant.Elem.WP_N2a.exp_neg_cut_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.exp_neg_cut_le

/-- info: 'TSPConstant.Elem.WP_N2a.two_pow_mul_exp_neg_le_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.two_pow_mul_exp_neg_le_one

/-- info: 'TSPConstant.Elem.expHalve_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expHalve_sound

/-- info: 'TSPConstant.Elem.expHorner_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expHorner_sound

/-- info: 'TSPConstant.Elem.expSqLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expSqLo_sound

/-- info: 'TSPConstant.Elem.expSqHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expSqHi_sound

/-- info: 'TSPConstant.Elem.expScLoAt_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expScLoAt_sound

/-- info: 'TSPConstant.Elem.expScHiAt_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expScHiAt_sound

/-- info: 'TSPConstant.Elem.expNegScLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expNegScLo_sound

/-- info: 'TSPConstant.Elem.expNegScHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expNegScHi_sound

/-- info: 'TSPConstant.Elem.expNegLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expNegLo_sound

/-- info: 'TSPConstant.Elem.expNegHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.expNegHi_sound

/-- info: 'TSPConstant.Elem.WP_N2a.hornA_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hornA_eq

/-- info: 'TSPConstant.Elem.WP_N2a.hornA_step_mem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hornA_step_mem

/-- info: 'TSPConstant.Elem.WP_N2a.hornA_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hornA_nonneg

/-- info: 'TSPConstant.Elem.WP_N2a.mul_hornA_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.mul_hornA_eq

/-- info: 'TSPConstant.Elem.WP_N2a.arctan_alt_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.arctan_alt_bounds

/-- info: 'TSPConstant.Elem.WP_N2a.arctan_eq_two_mul_arctan_red' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.arctan_eq_two_mul_arctan_red

/-- info: 'TSPConstant.Elem.WP_N2a.arccos_eq_two_mul_arctan' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.arccos_eq_two_mul_arctan

/-- info: 'TSPConstant.Elem.WP_N2a.arcsin_le_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.arcsin_le_mul

/-- info: 'TSPConstant.Elem.WP_N2a.pi_bounds_dyadic' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.pi_bounds_dyadic

/-- info: 'TSPConstant.Elem.piLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.piLo_sound

/-- info: 'TSPConstant.Elem.piHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.piHi_sound

/-- info: 'TSPConstant.Elem.piHalfLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.piHalfLo_sound

/-- info: 'TSPConstant.Elem.piHalfHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.piHalfHi_sound

/-- info: 'TSPConstant.Elem.atanHorner_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.atanHorner_sound

/-- info: 'TSPConstant.Elem.atanSerLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.atanSerLo_sound

/-- info: 'TSPConstant.Elem.atanSerHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.atanSerHi_sound

/-- info: 'TSPConstant.Elem.atanRedLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.atanRedLo_sound

/-- info: 'TSPConstant.Elem.atanRedHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.atanRedHi_sound

/-- info: 'TSPConstant.Elem.atanLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.atanLo_sound

/-- info: 'TSPConstant.Elem.atanHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.atanHi_sound

/-- info: 'TSPConstant.Elem.acosArgOk_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.acosArgOk_spec

/-- info: 'TSPConstant.Elem.acosLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.acosLo_sound

/-- info: 'TSPConstant.Elem.acosHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.acosHi_sound

/-- info: 'TSPConstant.Elem.asinLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.asinLo_sound

/-- info: 'TSPConstant.Elem.asinHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.asinHi_sound

/-- info: 'TSPConstant.Elem.asinHiLin_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.asinHiLin_sound

/-- info: 'TSPConstant.Elem.WP_N2a.integrable_exp_neg_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.integrable_exp_neg_sq

/-- info: 'TSPConstant.Elem.WP_N2a.integrable_pow_mul_exp_neg_mul_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.integrable_pow_mul_exp_neg_mul_sq

/-- info: 'TSPConstant.Elem.WP_N2a.tendsto_pow_mul_exp_neg_sq_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.tendsto_pow_mul_exp_neg_sq_mul

/-- info: 'TSPConstant.Elem.gaussTail_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.gaussTail_nonneg

/-- info: 'TSPConstant.Elem.gaussTail_anti' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.gaussTail_anti

/-- info: 'TSPConstant.Elem.gaussTail_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.gaussTail_eq

/-- info: 'TSPConstant.Elem.gaussTail_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.gaussTail_zero

/-- info: 'TSPConstant.Elem.gaussTail_le_div' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.gaussTail_le_div

/-- info: 'TSPConstant.Elem.erfCoef_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erfCoef_pos

/-- info: 'TSPConstant.Elem.erfTerm_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erfTerm_succ

/-- info: 'TSPConstant.Elem.erfTerm_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erfTerm_nonneg

/-- info: 'TSPConstant.Elem.WP_N2a.erfD_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.erfD_nonneg

/-- info: 'TSPConstant.Elem.WP_N2a.erfD_succ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.erfD_succ

/-- info: 'TSPConstant.Elem.WP_N2a.hasDerivAt_erfTerm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hasDerivAt_erfTerm

/-- info: 'TSPConstant.Elem.WP_N2a.hasDerivAt_erfSum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hasDerivAt_erfSum

/-- info: 'TSPConstant.Elem.WP_N2a.sum_erfD_sub' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.sum_erfD_sub

/-- info: 'TSPConstant.Elem.WP_N2a.hasDerivAt_exp_neg_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hasDerivAt_exp_neg_sq

/-- info: 'TSPConstant.Elem.erf_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erf_lower

/-- info: 'TSPConstant.Elem.erf_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erf_upper

/-- info: 'TSPConstant.Elem.integral_exp_neg_mul_sq_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.integral_exp_neg_mul_sq_Ioi

/-- info: 'TSPConstant.Elem.Theta_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Theta_eq

/-- info: 'TSPConstant.Elem.Theta_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Theta_anti

/-- info: 'TSPConstant.Elem.Theta_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Theta_nonneg

/-- info: 'TSPConstant.Elem.integrable_pow_mul_exp_neg_sq_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.integrable_pow_mul_exp_neg_sq_mul

/-- info: 'TSPConstant.Elem.Ip_five_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Ip_five_eq

/-- info: 'TSPConstant.Elem.Ip_five_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Ip_five_anti

/-- info: 'TSPConstant.Elem.sqrtPiHalfLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.sqrtPiHalfLo_sound

/-- info: 'TSPConstant.Elem.sqrtPiHalfHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.sqrtPiHalfHi_sound

/-- info: 'TSPConstant.Elem.erfSumLoLoop_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erfSumLoLoop_sound

/-- info: 'TSPConstant.Elem.erfSumHiLoop_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erfSumHiLoop_sound

/-- info: 'TSPConstant.Elem.erfIntLoAt_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erfIntLoAt_sound

/-- info: 'TSPConstant.Elem.erfIntHiAt_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erfIntHiAt_sound

/-- info: 'TSPConstant.Elem.gaussTailHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.gaussTailHi_sound

/-- info: 'TSPConstant.Elem.gaussTailLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.gaussTailLo_sound

/-- info: 'TSPConstant.Elem.erfcLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erfcLo_sound

/-- info: 'TSPConstant.Elem.erfcHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.erfcHi_sound

/-- info: 'TSPConstant.Elem.thetaHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.thetaHi_sound

/-- info: 'TSPConstant.Elem.thetaLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.thetaLo_sound

/-- info: 'TSPConstant.Elem.Ip_five_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Ip_five_nonneg

/-- info: 'TSPConstant.Elem.ip5Lo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.ip5Lo_sound

/-- info: 'TSPConstant.Elem.ip5Hi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.ip5Hi_sound

/-- info: 'TSPConstant.Elem.gamma52Lo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.gamma52Lo_sound

/-- info: 'TSPConstant.Elem.gamma52Hi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.gamma52Hi_sound

/-- info: 'TSPConstant.Elem.WP_N2a.hornL_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hornL_eq

/-- info: 'TSPConstant.Elem.WP_N2a.hornL_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.hornL_nonneg

/-- info: 'TSPConstant.Elem.WP_N2a.mul_hornL_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.mul_hornL_eq

/-- info: 'TSPConstant.Elem.WP_N2a.log_one_sub_series' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.log_one_sub_series

/-- info: 'TSPConstant.Elem.WP_N2a.log_two_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.log_two_eq

/-- info: 'TSPConstant.Elem.WP_N2a.log_logScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.log_logScale

/-- info: 'TSPConstant.Elem.WP_N2a.logReduce_eq' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.WP_N2a.logReduce_eq

/-- info: 'TSPConstant.Elem.logHornLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logHornLo_sound

/-- info: 'TSPConstant.Elem.logHornHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logHornHi_sound

/-- info: 'TSPConstant.Elem.logOneSubLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logOneSubLo_sound

/-- info: 'TSPConstant.Elem.logOneSubHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logOneSubHi_sound

/-- info: 'TSPConstant.Elem.log2Lo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.log2Lo_sound

/-- info: 'TSPConstant.Elem.log2Hi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.log2Hi_sound

/-- info: 'TSPConstant.Elem.log_reduced_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.log_reduced_eq

/-- info: 'TSPConstant.Elem.logZLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logZLo_sound

/-- info: 'TSPConstant.Elem.logZHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logZHi_sound

/-- info: 'TSPConstant.Elem.logKLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logKLo_sound

/-- info: 'TSPConstant.Elem.logKHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logKHi_sound

/-- info: 'TSPConstant.Elem.logRatLo_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logRatLo_sound

/-- info: 'TSPConstant.Elem.logRatHi_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.logRatHi_sound

/-- info: 'TSPConstant.Elem.Ip_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Ip_add_two

/-- info: 'TSPConstant.Elem.Ip_one_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Ip_one_eq

/-- info: 'TSPConstant.Elem.lo_hi_of_encl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_hi_of_encl

/-- info: 'TSPConstant.Elem.encl_of_lo_hi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.encl_of_lo_hi
