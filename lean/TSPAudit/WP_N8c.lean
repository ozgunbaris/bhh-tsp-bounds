/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarQuickSound

/-!
# Axiom audit of WP-N8c

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the 294 theorems that WP-N8c proves: the
equality of the copied area and size-integral functions with those of WP-N2a, WP-N2b, WP-N3a and
WP-N8b (`TSPConstant/Cert/MbarQuickSound/Area.lean`, `Gamma.lean`), the equality of their
monomorphic `Float` forms with them at `FloatDir.instFast` (`Mono.lean`, `MonoGamma.lean`), the
equality of the cells of the quick check with the reference cells of `Mbar.range` (`Cell.lean`),
the soundness of its loops (`Pair.lean`, `Range.lean`) and the `Float` theorems
`MCells_of_rangesQuick` and `MCells_of_rangesQuickCut` (`TSPConstant/Cert/MbarQuickSound.lean`) for
Proposition 8.32. Every one uses at most the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`; none uses `sorryAx`. The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N8c.getD_map_range' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.getD_map_range

/-- info: 'TSPConstant.WP_N8c.invOddLoQ_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.invOddLoQ_eq

/-- info: 'TSPConstant.WP_N8c.invOddHiQ_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.invOddHiQ_eq

/-- info: 'TSPConstant.WP_N8c.atanHornerQ_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanHornerQ_eq

/-- info: 'TSPConstant.WP_N8c.atanSerLoQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanSerLoQ_fun

/-- info: 'TSPConstant.WP_N8c.atanSerHiQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanSerHiQ_fun

/-- info: 'TSPConstant.WP_N8c.atanLoQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanLoQ_fun

/-- info: 'TSPConstant.WP_N8c.atanHiQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanHiQ_fun

/-- info: 'TSPConstant.WP_N8c.acosLoQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.acosLoQ_fun

/-- info: 'TSPConstant.WP_N8c.acosHiQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.acosHiQ_fun

/-- info: 'TSPConstant.WP_N8c.acosIvQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.acosIvQ_fun

/-- info: 'TSPConstant.WP_N8c.formIvQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.formIvQ_fun

/-- info: 'TSPConstant.WP_N8c.lensSideQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lensSideQ_fun

/-- info: 'TSPConstant.WP_N8c.lens2Q_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lens2Q_fun

/-- info: 'TSPConstant.WP_N8c.capIvQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.capIvQ_fun

/-- info: 'TSPConstant.WP_N8c.formulaIvQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.formulaIvQ_fun

/-- info: 'TSPConstant.WP_N8c.fallbackIvQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.fallbackIvQ_fun

/-- info: 'TSPConstant.WP_N8c.generalIvQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.generalIvQ_fun

/-- info: 'TSPConstant.WP_N8c.interIvQ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.interIvQ_eq

/-- info: 'TSPConstant.WP_N8c.pow2Up_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pow2Up_eq

/-- info: 'TSPConstant.WP_N8c.pow2Dn_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pow2Dn_eq

/-- info: 'TSPConstant.WP_N8c.scDownLoQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.scDownLoQ_fun

/-- info: 'TSPConstant.WP_N8c.scDownHiQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.scDownHiQ_fun

/-- info: 'TSPConstant.WP_N8c.combLoQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.combLoQ_fun

/-- info: 'TSPConstant.WP_N8c.combHiQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.combHiQ_fun

/-- info: 'TSPConstant.WP_N8c.seqLoQ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.seqLoQ_eq

/-- info: 'TSPConstant.WP_N8c.seqHiQ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.seqHiQ_eq

/-- info: 'TSPConstant.WP_N8c.expSmallQ_fun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expSmallQ_fun

/-- info: 'TSPConstant.WP_N8c.erfSmallQ_fun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.erfSmallQ_fun

/-- info: 'TSPConstant.WP_N8c.expPosHiLoopQ_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expPosHiLoopQ_eq

/-- info: 'TSPConstant.WP_N8c.expPosLoLoopQ_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expPosLoLoopQ_eq

/-- info: 'TSPConstant.WP_N8c.log2UpQ_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.log2UpQ_eq

/-- info: 'TSPConstant.WP_N8c.expNegPrecLoQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expNegPrecLoQ_fun

/-- info: 'TSPConstant.WP_N8c.expNegPrecHiQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expNegPrecHiQ_fun

/-- info: 'TSPConstant.WP_N8c.erfSumLoLoopQ_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.erfSumLoLoopQ_eq

/-- info: 'TSPConstant.WP_N8c.erfSumHiLoopQ_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.erfSumHiLoopQ_eq

/-- info: 'TSPConstant.WP_N8c.erfIntPrecLoAtQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.erfIntPrecLoAtQ_fun

/-- info: 'TSPConstant.WP_N8c.erfIntPrecHiAtQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.erfIntPrecHiAtQ_fun

/-- info: 'TSPConstant.WP_N8c.gaussTailPrecLoQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.gaussTailPrecLoQ_fun

/-- info: 'TSPConstant.WP_N8c.gaussTailPrecHiQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.gaussTailPrecHiQ_fun

/-- info: 'TSPConstant.WP_N8c.ipSeqLoAtQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipSeqLoAtQ_fun

/-- info: 'TSPConstant.WP_N8c.ipSeqHiAtQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipSeqHiAtQ_fun

/-- info: 'TSPConstant.WP_N8c.ipSeqLoQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipSeqLoQ_fun

/-- info: 'TSPConstant.WP_N8c.ipSeqHiQ_fun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipSeqHiQ_fun

/-- info: 'TSPConstant.WP_N8c.ipBinSeqOptLoQ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipBinSeqOptLoQ_eq

/-- info: 'TSPConstant.WP_N8c.ipBinSeqOptHiQ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipBinSeqOptHiQ_eq

/-- info: 'TSPConstant.WP_N8c.toD_ofD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toD_ofD

/-- info: 'TSPConstant.WP_N8c.toD_x' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toD_x

/-- info: 'TSPConstant.WP_N8c.toD_y' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toD_y

/-- info: 'TSPConstant.WP_N8c.toD_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toD_r

/-- info: 'TSPConstant.WP_N8c.toI_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toI_lo

/-- info: 'TSPConstant.WP_N8c.toI_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toI_hi

/-- info: 'TSPConstant.WP_N8c.toI_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toI_ok

/-- info: 'TSPConstant.WP_N8c.toV_i' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toV_i

/-- info: 'TSPConstant.WP_N8c.toV_j' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toV_j

/-- info: 'TSPConstant.WP_N8c.toV_px' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toV_px

/-- info: 'TSPConstant.WP_N8c.toV_py' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toV_py

/-- info: 'TSPConstant.WP_N8c.toP_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toP_fst

/-- info: 'TSPConstant.WP_N8c.toP_snd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toP_snd

/-- info: 'TSPConstant.WP_N8c.zeroDn_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.zeroDn_F

/-- info: 'TSPConstant.WP_N8c.zeroUp_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.zeroUp_F

/-- info: 'TSPConstant.WP_N8c.addDn_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.addDn_F

/-- info: 'TSPConstant.WP_N8c.addUp_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.addUp_F

/-- info: 'TSPConstant.WP_N8c.mulDn_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mulDn_F

/-- info: 'TSPConstant.WP_N8c.mulUp_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mulUp_F

/-- info: 'TSPConstant.WP_N8c.divDn_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.divDn_F

/-- info: 'TSPConstant.WP_N8c.divUp_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.divUp_F

/-- info: 'TSPConstant.WP_N8c.le_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.le_F

/-- info: 'TSPConstant.WP_N8c.isFin_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.isFin_F

/-- info: 'TSPConstant.WP_N8c.neg_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.neg_F

/-- info: 'TSPConstant.WP_N8c.ofDyadicDn_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ofDyadicDn_F

/-- info: 'TSPConstant.WP_N8c.ofDyadicUp_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ofDyadicUp_F

/-- info: 'TSPConstant.WP_N8c.subDn_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.subDn_F

/-- info: 'TSPConstant.WP_N8c.subUp_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.subUp_F

/-- info: 'TSPConstant.WP_N8c.isPos_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.isPos_F

/-- info: 'TSPConstant.WP_N8c.point_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.point_F

/-- info: 'TSPConstant.WP_N8c.pt_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pt_F

/-- info: 'TSPConstant.WP_N8c.mkChk_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mkChk_F

/-- info: 'TSPConstant.WP_N8c.ofDyadic_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ofDyadic_F

/-- info: 'TSPConstant.WP_N8c.zero_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.zero_F

/-- info: 'TSPConstant.WP_N8c.one_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.one_F

/-- info: 'TSPConstant.WP_N8c.neg_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.neg_I

/-- info: 'TSPConstant.WP_N8c.add_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.add_I

/-- info: 'TSPConstant.WP_N8c.sub_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sub_I

/-- info: 'TSPConstant.WP_N8c.sgn_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sgn_I

/-- info: 'TSPConstant.WP_N8c.mul_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mul_I

/-- info: 'TSPConstant.WP_N8c.sqr_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sqr_I

/-- info: 'TSPConstant.WP_N8c.div_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.div_I

/-- info: 'TSPConstant.WP_N8c.sqrt_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sqrt_I

/-- info: 'TSPConstant.WP_N8c.abs_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.abs_I

/-- info: 'TSPConstant.WP_N8c.min_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.min_I

/-- info: 'TSPConstant.WP_N8c.max_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.max_I

/-- info: 'TSPConstant.WP_N8c.meet_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.meet_I

/-- info: 'TSPConstant.WP_N8c.certLeIv_I' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.certLeIv_I

/-- info: 'TSPConstant.WP_N8c.certNonneg_I' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.certNonneg_I

/-- info: 'TSPConstant.WP_N8c.certNonpos_I' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.certNonpos_I

/-- info: 'TSPConstant.WP_N8c.certPos_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.certPos_I

/-- info: 'TSPConstant.WP_N8c.crossIv_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.crossIv_I

/-- info: 'TSPConstant.WP_N8c.sumLoop_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sumLoop_I

/-- info: 'TSPConstant.WP_N8c.sum_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sum_I

/-- info: 'TSPConstant.WP_N8c.chk_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.chk_P

/-- info: 'TSPConstant.WP_N8c.withFlag_P' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.withFlag_P

/-- info: 'TSPConstant.WP_N8c.cDn_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.cDn_P

/-- info: 'TSPConstant.WP_N8c.cUp_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.cUp_P

/-- info: 'TSPConstant.WP_N8c.zLo_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.zLo_P

/-- info: 'TSPConstant.WP_N8c.zHi_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.zHi_P

/-- info: 'TSPConstant.WP_N8c.nonneg_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.nonneg_P

/-- info: 'TSPConstant.WP_N8c.nonpos_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.nonpos_P

/-- info: 'TSPConstant.WP_N8c.pos_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pos_P

/-- info: 'TSPConstant.WP_N8c.leC_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.leC_P

/-- info: 'TSPConstant.WP_N8c.addLo_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.addLo_P

/-- info: 'TSPConstant.WP_N8c.addHi_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.addHi_P

/-- info: 'TSPConstant.WP_N8c.subLo_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.subLo_P

/-- info: 'TSPConstant.WP_N8c.subHi_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.subHi_P

/-- info: 'TSPConstant.WP_N8c.mulLo_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mulLo_P

/-- info: 'TSPConstant.WP_N8c.mulHi_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mulHi_P

/-- info: 'TSPConstant.WP_N8c.divLo_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.divLo_P

/-- info: 'TSPConstant.WP_N8c.divHi_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.divHi_P

/-- info: 'TSPConstant.WP_N8c.divNatLo_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.divNatLo_P

/-- info: 'TSPConstant.WP_N8c.divNatHi_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.divNatHi_P

/-- info: 'TSPConstant.WP_N8c.sqrtLo_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sqrtLo_P

/-- info: 'TSPConstant.WP_N8c.sqrtHi_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sqrtHi_P

/-- info: 'TSPConstant.WP_N8c.maxLo_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.maxLo_P

/-- info: 'TSPConstant.WP_N8c.minHi_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.minHi_P

/-- info: 'TSPConstant.WP_N8c.dblLo_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.dblLo_P

/-- info: 'TSPConstant.WP_N8c.dblHi_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.dblHi_P

/-- info: 'TSPConstant.WP_N8c.eighthUpF_def' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.eighthUpF_def

/-- info: 'TSPConstant.WP_N8c.halfDnF_def' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.halfDnF_def

/-- info: 'TSPConstant.WP_N8c.mOneDnF_def' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mOneDnF_def

/-- info: 'TSPConstant.WP_N8c.acosMinF_def' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.acosMinF_def

/-- info: 'TSPConstant.WP_N8c.oneDnF_def' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.oneDnF_def

/-- info: 'TSPConstant.WP_N8c.oneUpF_def' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.oneUpF_def

/-- info: 'TSPConstant.WP_N8c.piLo_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.piLo_P

/-- info: 'TSPConstant.WP_N8c.piHi_P' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.piHi_P

/-- info: 'TSPConstant.WP_N8c.piHalfHi_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.piHalfHi_P

/-- info: 'TSPConstant.WP_N8c.piIv_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.piIv_F

/-- info: 'TSPConstant.WP_N8c.halfIv_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.halfIv_F

/-- info: 'TSPConstant.WP_N8c.halfIvF_def' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.halfIvF_def

/-- info: 'TSPConstant.WP_N8c.invOddLoQ_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.invOddLoQ_P

/-- info: 'TSPConstant.WP_N8c.invOddHiQ_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.invOddHiQ_P

/-- info: 'TSPConstant.WP_N8c.atanHornerF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanHornerF_P

/-- info: 'TSPConstant.WP_N8c.atanSerLoQ_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanSerLoQ_P

/-- info: 'TSPConstant.WP_N8c.atanSerHiQ_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanSerHiQ_P

/-- info: 'TSPConstant.WP_N8c.atanRedLoF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanRedLoF_P

/-- info: 'TSPConstant.WP_N8c.atanRedHiF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanRedHiF_P

/-- info: 'TSPConstant.WP_N8c.atanLoQ_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanLoQ_P

/-- info: 'TSPConstant.WP_N8c.atanHiQ_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.atanHiQ_P

/-- info: 'TSPConstant.WP_N8c.acosLoQ_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.acosLoQ_P

/-- info: 'TSPConstant.WP_N8c.acosHiQ_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.acosHiQ_P

/-- info: 'TSPConstant.WP_N8c.acosIvQ_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.acosIvQ_F

/-- info: 'TSPConstant.WP_N8c.lensCap_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lensCap_F

/-- info: 'TSPConstant.WP_N8c.formIvQ_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.formIvQ_F

/-- info: 'TSPConstant.WP_N8c.lensSideQ_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lensSideQ_F

/-- info: 'TSPConstant.WP_N8c.default_DkF' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.default_DkF

/-- info: 'TSPConstant.WP_N8c.default_VtF' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.default_VtF

/-- info: 'TSPConstant.WP_N8c.getElem!_toD' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.getElem!_toD

/-- info: 'TSPConstant.WP_N8c.map_eraseIdx'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.map_eraseIdx'

/-- info: 'TSPConstant.WP_N8c.getElem!_toV' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.getElem!_toV

/-- info: 'TSPConstant.WP_N8c.pwIv_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pwIv_F

/-- info: 'TSPConstant.WP_N8c.d2Iv_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.d2Iv_F

/-- info: 'TSPConstant.WP_N8c.inside_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.inside_F

/-- info: 'TSPConstant.WP_N8c.diskIv_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.diskIv_F

/-- info: 'TSPConstant.WP_N8c.lens2Q_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lens2Q_F

/-- info: 'TSPConstant.WP_N8c.pruneStep_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pruneStep_F

/-- info: 'TSPConstant.WP_N8c.prune_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.prune_F

/-- info: 'TSPConstant.WP_N8c.vtxIv_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.vtxIv_F

/-- info: 'TSPConstant.WP_N8c.sptIv_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sptIv_F

/-- info: 'TSPConstant.WP_N8c.keptVerts_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.keptVerts_F

/-- info: 'TSPConstant.WP_N8c.splitAfter_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.splitAfter_F

/-- info: 'TSPConstant.WP_N8c.structVerts_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.structVerts_F

/-- info: 'TSPConstant.WP_N8c.sumLo_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sumLo_F

/-- info: 'TSPConstant.WP_N8c.centre_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.centre_F

/-- info: 'TSPConstant.WP_N8c.before_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.before_F

/-- info: 'TSPConstant.WP_N8c.mergeSort_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mergeSort_F

/-- info: 'TSPConstant.WP_N8c.coneOK_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.coneOK_F

/-- info: 'TSPConstant.WP_N8c.kktOK_none' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.kktOK_none

/-- info: 'TSPConstant.WP_N8c.kktOK_some' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.kktOK_some

/-- info: 'TSPConstant.WP_N8c.kktOK_ite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.kktOK_ite

/-- info: 'TSPConstant.WP_N8c.parOK_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.parOK_F

/-- info: 'TSPConstant.WP_N8c.slabOK_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.slabOK_F

/-- info: 'TSPConstant.WP_N8c.diskOK_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.diskOK_F

/-- info: 'TSPConstant.WP_N8c.capOK_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.capOK_F

/-- info: 'TSPConstant.WP_N8c.sepOK_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sepOK_F

/-- info: 'TSPConstant.WP_N8c.sepDir_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sepDir_F

/-- info: 'TSPConstant.WP_N8c.certAll_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.certAll_F

/-- info: 'TSPConstant.WP_N8c.capIvQ_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.capIvQ_F

/-- info: 'TSPConstant.WP_N8c.formulaIvQ_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.formulaIvQ_F

/-- info: 'TSPConstant.WP_N8c.emptySums_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.emptySums_F

/-- info: 'TSPConstant.WP_N8c.emptyOK_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.emptyOK_F

/-- info: 'TSPConstant.WP_N8c.radWeights_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.radWeights_F

/-- info: 'TSPConstant.WP_N8c.emptyOK3_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.emptyOK3_F

/-- info: 'TSPConstant.WP_N8c.emptyAny_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.emptyAny_F

/-- info: 'TSPConstant.WP_N8c.fallbackFold_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.fallbackFold_F

/-- info: 'TSPConstant.WP_N8c.fallbackIvQ_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.fallbackIvQ_F

/-- info: 'TSPConstant.WP_N8c.generalIvQ_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.generalIvQ_F

/-- info: 'TSPConstant.WP_N8c.interIvQ_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.interIvQ_F

/-- info: 'TSPConstant.WP_N8c.interIvQ_eq_F' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.interIvQ_eq_F

/-- info: 'TSPConstant.WP_N8c.toS_a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toS_a

/-- info: 'TSPConstant.WP_N8c.toS_b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toS_b

/-- info: 'TSPConstant.WP_N8c.toS_p' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toS_p

/-- info: 'TSPConstant.WP_N8c.toS_mk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toS_mk

/-- info: 'TSPConstant.WP_N8c.ofDyadicDnF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ofDyadicDnF_P

/-- info: 'TSPConstant.WP_N8c.ofDyadicUpF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ofDyadicUpF_P

/-- info: 'TSPConstant.WP_N8c.pow2Up_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pow2Up_P

/-- info: 'TSPConstant.WP_N8c.pow2Dn_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pow2Dn_P

/-- info: 'TSPConstant.WP_N8c.twoPow66_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.twoPow66_P

/-- info: 'TSPConstant.WP_N8c.twoPow72_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.twoPow72_P

/-- info: 'TSPConstant.WP_N8c.sqrtPiHalfLo_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sqrtPiHalfLo_P

/-- info: 'TSPConstant.WP_N8c.sqrtPiHalfHi_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sqrtPiHalfHi_P

/-- info: 'TSPConstant.WP_N8c.pair_P' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pair_P

/-- info: 'TSPConstant.WP_N8c.mk_P' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mk_P

/-- info: 'TSPConstant.WP_N8c.expHalveF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expHalveF_P

/-- info: 'TSPConstant.WP_N8c.expHornerF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expHornerF_P

/-- info: 'TSPConstant.WP_N8c.expSqLoF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expSqLoF_P

/-- info: 'TSPConstant.WP_N8c.expSqHiF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expSqHiF_P

/-- info: 'TSPConstant.WP_N8c.expScLoAtF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expScLoAtF_P

/-- info: 'TSPConstant.WP_N8c.expScHiAtF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expScHiAtF_P

/-- info: 'TSPConstant.WP_N8c.expNegScLoF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expNegScLoF_P

/-- info: 'TSPConstant.WP_N8c.expNegScHiF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expNegScHiF_P

/-- info: 'TSPConstant.WP_N8c.coefLoF_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.coefLoF_P

/-- info: 'TSPConstant.WP_N8c.coefHiF_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.coefHiF_P

/-- info: 'TSPConstant.WP_N8c.combLoF_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.combLoF_P

/-- info: 'TSPConstant.WP_N8c.combHiF_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.combHiF_P

/-- info: 'TSPConstant.WP_N8c.seqLoF_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.seqLoF_P

/-- info: 'TSPConstant.WP_N8c.seqHiF_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.seqHiF_P

/-- info: 'TSPConstant.WP_N8c.expPosHiLoopF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expPosHiLoopF_P

/-- info: 'TSPConstant.WP_N8c.expPosLoLoopF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expPosLoLoopF_P

/-- info: 'TSPConstant.WP_N8c.log2UpF_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.log2UpF_eq

/-- info: 'TSPConstant.WP_N8c.expNegPrecLoF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expNegPrecLoF_P

/-- info: 'TSPConstant.WP_N8c.expNegPrecHiF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.expNegPrecHiF_P

/-- info: 'TSPConstant.WP_N8c.erfSumLoLoopF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.erfSumLoLoopF_P

/-- info: 'TSPConstant.WP_N8c.erfSumHiLoopF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.erfSumHiLoopF_P

/-- info: 'TSPConstant.WP_N8c.erfIntPrecLoAtF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.erfIntPrecLoAtF_P

/-- info: 'TSPConstant.WP_N8c.erfIntPrecHiAtF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.erfIntPrecHiAtF_P

/-- info: 'TSPConstant.WP_N8c.gaussTailPrecLoF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.gaussTailPrecLoF_P

/-- info: 'TSPConstant.WP_N8c.gaussTailPrecHiF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.gaussTailPrecHiF_P

/-- info: 'TSPConstant.WP_N8c.rep_P' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.rep_P

/-- info: 'TSPConstant.WP_N8c.withFlag_comp' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.withFlag_comp

/-- info: 'TSPConstant.WP_N8c.ipSeqLoAtF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipSeqLoAtF_P

/-- info: 'TSPConstant.WP_N8c.ipSeqHiAtF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipSeqHiAtF_P

/-- info: 'TSPConstant.WP_N8c.ipSeqLoF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipSeqLoF_P

/-- info: 'TSPConstant.WP_N8c.ipSeqHiF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipSeqHiF_P

/-- info: 'TSPConstant.WP_N8c.zipWith_P' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.zipWith_P

/-- info: 'TSPConstant.WP_N8c.ipBinSeqOptLoF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipBinSeqOptLoF_P

/-- info: 'TSPConstant.WP_N8c.ipBinSeqOptHiF_P' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.ipBinSeqOptHiF_P

/-- info: 'TSPConstant.WP_N8c.optP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.optP

/-- info: 'TSPConstant.WP_N8c.gLoQuick_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.gLoQuick_eq

/-- info: 'TSPConstant.WP_N8c.gHiQuick_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.gHiQuick_eq

/-- info: 'TSPConstant.WP_N8c.radiiV_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.radiiV_eq

/-- info: 'TSPConstant.WP_N8c.range3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.range3

/-- info: 'TSPConstant.WP_N8c.radiiV_fst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.radiiV_fst

/-- info: 'TSPConstant.WP_N8c.radiiV_snd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.radiiV_snd

/-- info: 'TSPConstant.WP_N8c.codeDisks_ext' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.codeDisks_ext

/-- info: 'TSPConstant.WP_N8c.refEntry_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.refEntry_eq

/-- info: 'TSPConstant.WP_N8c.codeVal_ext' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.codeVal_ext

/-- info: 'TSPConstant.WP_N8c.up_digit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.up_digit

/-- info: 'TSPConstant.WP_N8c.low_digit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.low_digit

/-- info: 'TSPConstant.WP_N8c.levTab_get' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.levTab_get

/-- info: 'TSPConstant.WP_N8c.lowTab_get' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lowTab_get

/-- info: 'TSPConstant.WP_N8c.cellTab_get' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.cellTab_get

/-- info: 'TSPConstant.WP_N8c.code_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.code_eq

/-- info: 'TSPConstant.WP_N8c.code1_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.code1_lt

/-- info: 'TSPConstant.WP_N8c.termQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.termQ_eq

/-- info: 'TSPConstant.WP_N8c.cellQ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.cellQ_eq

/-- info: 'TSPConstant.WP_N8c.rlo_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.rlo_hi

/-- info: 'TSPConstant.WP_N8c.memoInv_replicate' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.memoInv_replicate

/-- info: 'TSPConstant.WP_N8c.memoGet_spec' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.memoGet_spec

/-- info: 'TSPConstant.WP_N8c.sel3_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.sel3_lt

/-- info: 'TSPConstant.WP_N8c.binLoopQ_succ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.binLoopQ_succ

/-- info: 'TSPConstant.WP_N8c.binLoopQ_sound' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.binLoopQ_sound

/-- info: 'TSPConstant.WP_N8c.levelLoopQ_succ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.levelLoopQ_succ

/-- info: 'TSPConstant.WP_N8c.levelLoopQ_sound' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.levelLoopQ_sound

/-- info: 'TSPConstant.WP_N8c.pairValQ_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pairValQ_eq

/-- info: 'TSPConstant.WP_N8c.pairValQ_sound' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pairValQ_sound

/-- info: 'TSPConstant.WP_N8c.exists_LSpecQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.exists_LSpecQ

/-- info: 'TSPConstant.WP_N8c.pairSum_L_nonnegQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.pairSum_L_nonnegQ

/-- info: 'TSPConstant.WP_N8c.gsum_eqQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.gsum_eqQ

/-- info: 'TSPConstant.WP_N8c.keyed_cellsOfQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.keyed_cellsOfQ

/-- info: 'TSPConstant.WP_N8c.etaD_cellsOfQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.etaD_cellsOfQ

/-- info: 'TSPConstant.WP_N8c.rangeSum_eqQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.rangeSum_eqQ

/-- info: 'TSPConstant.WP_N8c.gsum_nonnegQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.gsum_nonnegQ

/-- info: 'TSPConstant.WP_N8c.Ssum_nonnegQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.Ssum_nonnegQ

/-- info: 'TSPConstant.WP_N8c.lo_oneFQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lo_oneFQ

/-- info: 'TSPConstant.WP_N8c.lo_stepFQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lo_stepFQ

/-- info: 'TSPConstant.WP_N8c.lo_rangeSumQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lo_rangeSumQ

/-- info: 'TSPConstant.WP_N8c.lo_rangeValQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.lo_rangeValQ

/-- info: 'TSPConstant.WP_N8c.mcells_of_rangesQ' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.mcells_of_rangesQ

/-- info: 'TSPConstant.WP_N8c.toBits_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.toBits_inj

/-- info: 'TSPConstant.WP_N8c.interQuick_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.interQuick_eq

/-- info: 'TSPConstant.WP_N8c.opsQuick_ok' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.opsQuick_ok

/-- info: 'TSPConstant.WP_N8c.rangeQuickCut_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.rangeQuickCut_eq

/-- info: 'TSPConstant.WP_N8c.rangeValQuickCut_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.rangeValQuickCut_eq

/-- info: 'TSPConstant.WP_N8c.MCells_of_rangesQuickCut' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.MCells_of_rangesQuickCut

/-- info: 'TSPConstant.WP_N8c.MCells_of_rangesQuick' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8c.MCells_of_rangesQuick
