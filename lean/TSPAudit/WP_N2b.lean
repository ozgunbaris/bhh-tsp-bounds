/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.GammaSound

/-!
# Axiom audit of WP-N2b

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N2b proves
(`TSPConstant/Num/GammaSound.lean`, `TSPConstant/Num/GammaSound/Real.lean`): every one uses at
most the three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and none uses
`sorryAx`; the proofs use the fields of `TSPConstant.DirArithModel`, WP-N2a's proved enclosures
and Mathlib, and no frozen statement of another package. The library `TSPAudit` is not a default
target.
-/

/-- info: 'TSPConstant.WP_N2b.rLoop_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N2b.rLoop_nonneg

/-- info: 'TSPConstant.WP_N2b.rLoop_Ip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N2b.rLoop_Ip

/-- info: 'TSPConstant.Gamma.Ip_zero_eq_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_zero_eq_one

/-- info: 'TSPConstant.Gamma.Ip_two_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_two_eq

/-- info: 'TSPConstant.Gamma.Ip_six_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_six_eq

/-- info: 'TSPConstant.Gamma.Ip_six_one_sqrt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_six_one_sqrt

/-- info: 'TSPConstant.Gamma.Ip_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_one_le

/-- info: 'TSPConstant.Gamma.Ip_nonneg_of_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_nonneg_of_nonneg

/-- info: 'TSPConstant.Gamma.Ip_anti_UR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_anti_UR

/-- info: 'TSPConstant.Gamma.Ip_sub_eq_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_sub_eq_integral

/-- info: 'TSPConstant.Gamma.IpBin_none' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.IpBin_none

/-- info: 'TSPConstant.Gamma.IpBin_some' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.IpBin_some

/-- info: 'TSPConstant.Gamma.IpBin_eq_integral' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.IpBin_eq_integral

/-- info: 'TSPConstant.Gamma.IpBin_anti' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.IpBin_anti

/-- info: 'TSPConstant.Gamma.IpBin_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.IpBin_nonneg

/-- info: 'TSPConstant.Gamma.Ip_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_scale

/-- info: 'TSPConstant.Gamma.exp_le_sum_add_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.exp_le_sum_add_two

/-- info: 'TSPConstant.Gamma.le_gaussTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.le_gaussTail

/-- info: 'TSPConstant.Gamma.le_Ip_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.le_Ip_one

/-- info: 'TSPConstant.Gamma.scDownLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.scDownLo_sound

/-- info: 'TSPConstant.Gamma.scDownHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.scDownHi_sound

/-- info: 'TSPConstant.Gamma.scDownLo_mul_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.scDownLo_mul_sound

/-- info: 'TSPConstant.Gamma.scDownHi_mul_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.scDownHi_mul_sound

/-- info: 'TSPConstant.Gamma.coefLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.coefLo_sound

/-- info: 'TSPConstant.Gamma.coefHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.coefHi_sound

/-- info: 'TSPConstant.Gamma.expPosHiLoop_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.expPosHiLoop_sound

/-- info: 'TSPConstant.Gamma.expPosLoLoop_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.expPosLoLoop_sound

/-- info: 'TSPConstant.Gamma.expNegPrecLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.expNegPrecLo_sound

/-- info: 'TSPConstant.Gamma.expNegPrecHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.expNegPrecHi_sound

/-- info: 'TSPConstant.Gamma.erfIntPrecLoAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.erfIntPrecLoAt_sound

/-- info: 'TSPConstant.Gamma.erfIntPrecHiAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.erfIntPrecHiAt_sound

/-- info: 'TSPConstant.Gamma.gaussTailPrecLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gaussTailPrecLo_sound

/-- info: 'TSPConstant.Gamma.gaussTailPrecHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gaussTailPrecHi_sound

/-- info: 'TSPConstant.Gamma.ipStart_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipStart_eq

/-- info: 'TSPConstant.Gamma.ipStart_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipStart_add

/-- info: 'TSPConstant.Gamma.Ip_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_start

/-- info: 'TSPConstant.Gamma.Ip_decomp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.Ip_decomp

/-- info: 'TSPConstant.Gamma.combLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.combLo_sound

/-- info: 'TSPConstant.Gamma.combHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.combHi_sound

/-- info: 'TSPConstant.Gamma.seqLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.seqLo_sound

/-- info: 'TSPConstant.Gamma.seqHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.seqHi_sound

/-- info: 'TSPConstant.Gamma.ipSeqLoAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipSeqLoAt_sound

/-- info: 'TSPConstant.Gamma.ipSeqHiAt_flag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipSeqHiAt_flag

/-- info: 'TSPConstant.Gamma.ipSeqHiAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipSeqHiAt_sound

/-- info: 'TSPConstant.Gamma.ipLoAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipLoAt_sound

/-- info: 'TSPConstant.Gamma.ipHiAt_flag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipHiAt_flag

/-- info: 'TSPConstant.Gamma.ipHiAt_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipHiAt_sound

/-- info: 'TSPConstant.Gamma.ipLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipLo_sound

/-- info: 'TSPConstant.Gamma.ipHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipHi_sound

/-- info: 'TSPConstant.Gamma.ipHi_flag' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipHi_flag

/-- info: 'TSPConstant.Gamma.ipSeqLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipSeqLo_sound

/-- info: 'TSPConstant.Gamma.ipSeqHi_flag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipSeqHi_flag

/-- info: 'TSPConstant.Gamma.ipSeqHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipSeqHi_sound

/-- info: 'TSPConstant.Gamma.ipBinLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipBinLo_sound

/-- info: 'TSPConstant.Gamma.ipBinHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipBinHi_sound

/-- info: 'TSPConstant.Gamma.ipBinOptLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipBinOptLo_sound

/-- info: 'TSPConstant.Gamma.ipBinOptHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipBinOptHi_sound

/-- info: 'TSPConstant.Gamma.ipBinSeqLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipBinSeqLo_sound

/-- info: 'TSPConstant.Gamma.ipBinSeqHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipBinSeqHi_sound

/-- info: 'TSPConstant.Gamma.ipBinSeqOptLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipBinSeqOptLo_sound

/-- info: 'TSPConstant.Gamma.ipBinSeqOptHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.ipBinSeqOptHi_sound

/-- info: 'TSPConstant.Gamma.gammaLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gammaLo_sound

/-- info: 'TSPConstant.Gamma.gammaHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gammaHi_sound

/-- info: 'TSPConstant.Gamma.gammaSeqLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gammaSeqLo_sound

/-- info: 'TSPConstant.Gamma.gammaSeqHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gammaSeqHi_sound

/-- info: 'TSPConstant.Gamma.gamma72Lo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gamma72Lo_sound

/-- info: 'TSPConstant.Gamma.gamma72Hi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gamma72Hi_sound

/-- info: 'TSPConstant.Gamma.gamma92Lo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gamma92Lo_sound

/-- info: 'TSPConstant.Gamma.gamma92Hi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gamma92Hi_sound

/-- info: 'TSPConstant.Gamma.gamma112Lo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gamma112Lo_sound

/-- info: 'TSPConstant.Gamma.gamma112Hi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gamma112Hi_sound

/-- info: 'TSPConstant.Gamma.gammaHalfLo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gammaHalfLo_sound

/-- info: 'TSPConstant.Gamma.gammaHalfHi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gammaHalfHi_sound

/-- info: 'TSPConstant.Gamma.gamma3Lo_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gamma3Lo_sound

/-- info: 'TSPConstant.Gamma.gamma3Hi_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Gamma.gamma3Hi_sound
