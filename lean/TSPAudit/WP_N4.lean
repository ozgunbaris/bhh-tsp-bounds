/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.JSound

/-!
# Axiom audit of WP-N4

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N4 proves: the frozen
`TSPConstant.J_def_le_of_rows` (Proposition 5.3 with Lemma 5.2) in `TSPConstant/Cert/JSound.lean`
and the helpers in `TSPConstant/Cert/JSound/{Poisson,Cell,Row,Tail}.lean`. Every one uses at most
the three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and none uses `sorryAx`:
the frozen statements of WP-T2 that the proof uses (`Ew_le_tail`, `integrableOn_Ew`) are proved.
The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N4.GJ_eq_Gfun'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.GJ_eq_Gfun

/-- info: 'TSPConstant.WP_N4.poiCdf_anti'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.poiCdf_anti

/-- info: 'TSPConstant.WP_N4.Gfun_abel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.Gfun_abel

/-- info: 'TSPConstant.WP_N4.Gfun_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.Gfun_le

/-- info: 'TSPConstant.WP_N4.Gfun_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.Gfun_le_one

/-- info: 'TSPConstant.WP_N4.polyR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.polyR_nonneg

/-- info: 'TSPConstant.WP_N4.Gfun_eq_polyR'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.Gfun_eq_polyR

/-- info: 'TSPConstant.WP_N4.hi_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.hi_one

/-- info: 'TSPConstant.WP_N4.hi_half'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.hi_half

/-- info: 'TSPConstant.WP_N4.hi_self_of_hi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.hi_self_of_hi

/-- info: 'TSPConstant.WP_N4.lo_self_of_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.lo_self_of_lo

/-- info: 'TSPConstant.WP_N4.hi_self_of_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.hi_self_of_lo

/-- info: 'TSPConstant.WP_N4.polyHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.polyHi_sound

/-- info: 'TSPConstant.WP_N4.gHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.gHi_sound

/-- info: 'TSPConstant.WP_N4.lo_frac'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.lo_frac

/-- info: 'TSPConstant.WP_N4.hi_frac'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.hi_frac

/-- info: 'TSPConstant.WP_N4.lim_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.lim_le

/-- info: 'TSPConstant.WP_N4.cellHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.cellHi_sound

/-- info: 'TSPConstant.WP_N4.integral_GJ_le_cells'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.integral_GJ_le_cells

/-- info: 'TSPConstant.WP_N4.row_integral_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.row_integral_le

/-- info: 'TSPConstant.WP_N4.tail2_le_nine'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.tail2_le_nine

/-- info: 'TSPConstant.WP_N4.setIntegral_tail2_le_nine'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.setIntegral_tail2_le_nine

/-- info: 'TSPConstant.WP_N4.integrand_le_gauss'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.integrand_le_gauss

/-- info: 'TSPConstant.WP_N4.exp_neg_64_lt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.exp_neg_64_lt

/-- info: 'TSPConstant.WP_N4.tail_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.tail_le

/-- info: 'TSPConstant.WP_N4.rowHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.rowHi_sound

/-- info: 'TSPConstant.WP_N4.rows_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.rows_sound

/-- info: 'TSPConstant.WP_N4.sum_range_cut'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.sum_range_cut

/-- info: 'TSPConstant.WP_N4.setIntegral_Ioc_six_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N4.setIntegral_Ioc_six_eq

/-- info: 'TSPConstant.J_def_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.J_def_le_of_rows
