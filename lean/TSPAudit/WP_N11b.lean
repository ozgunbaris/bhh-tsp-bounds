/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel.Fast
import TSPConstant.Cert.JFastSound
import TSPConstant.Cert.TFastSound

/-!
# Axiom audit of WP-N11b

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N11b proves: the equality
of the fast `Float` instance `TSPCheck.FloatDir.instFast` with WP-N11's `instDirArithFloat`
(`TSPConstant/Num/FloatModel/Fast.lean`), the equalities of the restructured J and T code with the
generic checkers and the soundness of the fast J and T checks (`TSPConstant/Cert/JFastSound.lean`,
`TSPConstant/Cert/TFastSound.lean`). Every one uses at most the three standard axioms `propext`,
`Classical.choice` and `Quot.sound`; none uses `sorryAx`. The library `TSPAudit` is not a default
target.
-/

/-- info: 'TSPConstant.WP_N11b.shr53_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.shr53_iff

/-- info: 'TSPConstant.WP_N11b.scaled_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.scaled_bounds

/-- info: 'TSPConstant.WP_N11b.dyExactF_bits' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.dyExactF_bits

/-- info: 'TSPConstant.WP_N11b.dyExactF_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.dyExactF_eq

/-- info: 'TSPConstant.WP_N11b.dyDnNat_small' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.dyDnNat_small

/-- info: 'TSPConstant.WP_N11b.dyUpNat_small' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.dyUpNat_small

/-- info: 'TSPConstant.WP_N11b.fast_cond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.fast_cond

/-- info: 'TSPConstant.WP_N11b.ofDyadicDnF_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.ofDyadicDnF_eq

/-- info: 'TSPConstant.WP_N11b.ofDyadicUpF_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.ofDyadicUpF_eq

/-- info: 'TSPConstant.WP_N11b.instFast_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.instFast_eq

/-- info: 'TSPConstant.WP_N11b.val_kappa0Fast' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.val_kappa0Fast

/-- info: 'TSPConstant.WP_N11b.val_c0Fast' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.val_c0Fast

/-- info: 'TSPConstant.WP_N11b.mulI_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.mulI_eq

/-- info: 'TSPConstant.WP_N11b.sqrI_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.sqrI_eq

/-- info: 'TSPConstant.WP_N11b.divI_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.divI_eq

/-- info: 'TSPConstant.WP_N11b.sqrtI_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.sqrtI_eq

/-- info: 'TSPConstant.WP_N11b.absI_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.absI_eq

/-- info: 'TSPConstant.WP_N11b.dblLoU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.dblLoU_eq

/-- info: 'TSPConstant.WP_N11b.dblHiU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.dblHiU_eq

/-- info: 'TSPConstant.WP_N11b.expHalveU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.expHalveU_eq

/-- info: 'TSPConstant.WP_N11b.expHornerU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.expHornerU_eq

/-- info: 'TSPConstant.WP_N11b.expSqHiU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.expSqHiU_eq

/-- info: 'TSPConstant.WP_N11b.expScHiAtU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.expScHiAtU_eq

/-- info: 'TSPConstant.WP_N11b.expNegScHiU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.expNegScHiU_eq

/-- info: 'TSPConstant.WP_N11b.atanHornerU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.atanHornerU_eq

/-- info: 'TSPConstant.WP_N11b.atanSerLoU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.atanSerLoU_eq

/-- info: 'TSPConstant.WP_N11b.atanSerHiU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.atanSerHiU_eq

/-- info: 'TSPConstant.WP_N11b.atanRedLoU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.atanRedLoU_eq

/-- info: 'TSPConstant.WP_N11b.atanRedHiU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.atanRedHiU_eq

/-- info: 'TSPConstant.WP_N11b.atanLoU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.atanLoU_eq

/-- info: 'TSPConstant.WP_N11b.atanHiU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.atanHiU_eq

/-- info: 'TSPConstant.WP_N11b.acosLoU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.acosLoU_eq

/-- info: 'TSPConstant.WP_N11b.acosHiU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.acosHiU_eq

/-- info: 'TSPConstant.WP_N11b.acosIvU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.acosIvU_eq

/-- info: 'TSPConstant.WP_N11b.capIvU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.capIvU_eq

/-- info: 'TSPConstant.WP_N11b.formIvU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.formIvU_eq

/-- info: 'TSPConstant.WP_N11b.lensSideU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.lensSideU_eq

/-- info: 'TSPConstant.WP_N11b.lensLoU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.lensLoU_eq

/-- info: 'TSPConstant.WP_N11b.diffLoU_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.diffLoU_eq

/-- info: 'TSPConstant.WP_N11b.pow2Dn_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.pow2Dn_eq

/-- info: 'TSPConstant.WP_N11b.gHiU_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.gHiU_eq

/-- info: 'TSPConstant.WP_N11b.cellHiU_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.cellHiU_eq

/-- info: 'TSPConstant.WP_N11b.rowHiU_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.rowHiU_eq

/-- info: 'TSPConstant.WP_N11b.rowsValU_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.rowsValU_eq

/-- info: 'TSPConstant.WP_N11b.rowsU_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.rowsU_eq

/-- info: 'TSPConstant.J_rowsFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.J_rowsFast_eq

/-- info: 'TSPConstant.J_rowsValFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.J_rowsValFast_eq

/-- info: 'TSPConstant.J_def_le_of_rowsFast' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.J_def_le_of_rowsFast

/-- info: 'TSPConstant.WP_N11b.erfSmallT_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.erfSmallT_eq

/-- info: 'TSPConstant.WP_N11b.erfSumLoLoopT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.erfSumLoLoopT_eq

/-- info: 'TSPConstant.WP_N11b.erfSumHiLoopT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.erfSumHiLoopT_eq

/-- info: 'TSPConstant.WP_N11b.erfIntLoAtT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.erfIntLoAtT_eq

/-- info: 'TSPConstant.WP_N11b.erfIntHiAtT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.erfIntHiAtT_eq

/-- info: 'TSPConstant.WP_N11b.gaussTailHiT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.gaussTailHiT_eq

/-- info: 'TSPConstant.WP_N11b.gaussTailLoT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.gaussTailLoT_eq

/-- info: 'TSPConstant.WP_N11b.ip5LoT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.ip5LoT_eq

/-- info: 'TSPConstant.WP_N11b.ip5HiT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.ip5HiT_eq

/-- info: 'TSPConstant.WP_N11b.stripCT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.stripCT_eq

/-- info: 'TSPConstant.WP_N11b.stripLoopT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.stripLoopT_eq

/-- info: 'TSPConstant.WP_N11b.cellPsiT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.cellPsiT_eq

/-- info: 'TSPConstant.WP_N11b.cellTermT_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.cellTermT_eq

/-- info: 'TSPConstant.WP_N11b.levelValT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.levelValT_eq

/-- info: 'TSPConstant.WP_N11b.rangeValT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.rangeValT_eq

/-- info: 'TSPConstant.WP_N11b.rangeT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11b.rangeT_eq

/-- info: 'TSPConstant.T_rangeFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T_rangeFast_eq

/-- info: 'TSPConstant.T_rangeValFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T_rangeValFast_eq

/-- info: 'TSPConstant.TCells_of_rangesFast' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TCells_of_rangesFast
