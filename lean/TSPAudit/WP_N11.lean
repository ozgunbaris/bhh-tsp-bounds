/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.FloatModel
import TSPConstant.Num.FloatModel.Lower

/-!
# Axiom audit of WP-N11

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the declarations that WP-N11 proves: the
faithful rounding of `Float.Model` addition and multiplication
(`TSPConstant/Num/FloatModel/Core.lean`) and the `Float` model `instDirArithModelFloat` with its
lemmas (`TSPConstant/Num/FloatModel.lean`), and the `Float` J check
(`TSPConstant/Num/FloatModel/Lower.lean`). Every one uses at most the three standard axioms
`propext`, `Classical.choice` and `Quot.sound`; none uses `sorryAx`.
The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N11.mag_idx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.mag_idx

/-- info: 'TSPConstant.WP_N11.mag_strictMono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.mag_strictMono

/-- info: 'TSPConstant.WP_N11.rounded_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.rounded_cases

/-- info: 'TSPConstant.WP_N11.rwa_cases' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.rwa_cases

/-- info: 'TSPConstant.WP_N11.pack_fin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.pack_fin

/-- info: 'TSPConstant.WP_N11.unpack_fin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.unpack_fin

/-- info: 'TSPConstant.WP_N11.ofBits_toBits' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.ofBits_toBits

/-- info: 'TSPConstant.WP_N11.rwa_faith' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.rwa_faith

/-- info: 'TSPConstant.WP_N11.round_faith' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.round_faith

/-- info: 'TSPConstant.WP_N11.normalize_faith' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.normalize_faith

/-- info: 'TSPConstant.WP_N11.add_faith' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.add_faith

/-- info: 'TSPConstant.WP_N11.mul_faith' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.mul_faith

/-- info: 'TSPConstant.WP_N11.isFin_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.isFin_iff

/-- info: 'TSPConstant.WP_N11.le_nextUp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.le_nextUp

/-- info: 'TSPConstant.WP_N11.nextDown_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.nextDown_le

/-- info: 'TSPConstant.WP_N11.le_sound'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.le_sound'

/-- info: 'TSPConstant.WP_N11.neg_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.neg_fin

/-- info: 'TSPConstant.WP_N11.pow2neg_val' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.pow2neg_val

/-- info: 'TSPConstant.WP_N11.toFloat_faith' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.toFloat_faith

/-- info: 'TSPConstant.WP_N11.ofDyadicDn_le'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.ofDyadicDn_le'

/-- info: 'TSPConstant.WP_N11.le_ofDyadicUp'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.le_ofDyadicUp'

/-- info: 'TSPConstant.WP_N11.divUpAux_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.divUpAux_sound

/-- info: 'TSPConstant.WP_N11.divDnAux_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.divDnAux_sound

/-- info: 'TSPConstant.WP_N11.sqrtUpAux_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.sqrtUpAux_sound

/-- info: 'TSPConstant.WP_N11.sqrtDnAux_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.sqrtDnAux_sound

/-- info: 'TSPConstant.instDirArithModelFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.instDirArithModelFloat

/-- info: 'TSPConstant.WP_N11.dyExact_spec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.dyExact_spec

/-- info: 'TSPConstant.WP_N11.pow2pos_val' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.pow2pos_val

/-- info: 'TSPConstant.WP_N11.dyDnNat_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.dyDnNat_le

/-- info: 'TSPConstant.WP_N11.le_dyUpNat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.le_dyUpNat

/-- info: 'TSPConstant.WP_N11.val_kappa0Float' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.val_kappa0Float

/-- info: 'TSPConstant.WP_N11.val_c0Float' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N11.val_c0Float

/-- info: 'TSPConstant.J_def_le_of_rowsFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.J_def_le_of_rowsFloat

/-- info: 'TSPConstant.TCells_of_rangesFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TCells_of_rangesFloat

/-- info: 'TSPConstant.T2Cells_of_rangesFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T2Cells_of_rangesFloat

/-- info: 'TSPConstant.T3Cells_of_rangesFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.T3Cells_of_rangesFloat

/-- info: 'TSPConstant.GapData_of_levelsFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_levelsFloat

/-- info: 'TSPConstant.GapData_of_cellLevelsFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_cellLevelsFloat

/-- info: 'TSPConstant.GapData_of_cellsFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.GapData_of_cellsFloat

/-- info: 'TSPConstant.MCells_of_rangesFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.MCells_of_rangesFloat

/-- info: 'TSPConstant.W_def_ge_of_rangesFloat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.W_def_ge_of_rangesFloat
