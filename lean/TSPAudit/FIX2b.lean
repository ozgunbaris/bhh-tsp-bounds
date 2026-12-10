/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.IntervalSound
import TSPConstant.Num.ElemSound
import TSPConstant.Upper.EdgeBound

/-!
# Axiom audit of FIX2b

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that FIX2b renamed, reordered or
added (records `lean_work/wp/FIX2b.md`): WP-N1's `DirArithModel.le_sumUpLoop` (formerly
`sumUpLoop_le`), WP-N2a's `Elem.Ip_add_two` with the argument order of WP-P7a's
`TSPConstant.Ip_add_two`, the conversions `Elem.lo_hi_of_encl` and `Elem.encl_of_lo_hi` of
`TSPConstant/Num/ElemSound.lean`, and the eight class-law facts that FIX2b added to
`TSPConstant/Upper/EdgeBound/Moments.lean`. Each uses only `propext`, `Classical.choice` and
`Quot.sound`. The same entries stand in the audit files of the owning packages
(`TSPAudit/WP_N1.lean`, `TSPAudit/WP_N2a.lean`, `TSPAudit/WP_U1.lean`). The library `TSPAudit` is
not a default target.
-/

/-- info: 'TSPConstant.DirArithModel.le_sumUpLoop' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.DirArithModel.le_sumUpLoop

/-- info: 'TSPConstant.Elem.Ip_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.Ip_add_two

/-- info: 'TSPConstant.Elem.lo_hi_of_encl' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.lo_hi_of_encl

/-- info: 'TSPConstant.Elem.encl_of_lo_hi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Elem.encl_of_lo_hi

/-- info: 'TSPConstant.WP_U1.isProbabilityMeasure_gapClassLaw' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.isProbabilityMeasure_gapClassLaw

/-- info: 'TSPConstant.WP_U1.isProbabilityMeasure_heightLaw' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.isProbabilityMeasure_heightLaw

/-- info: 'TSPConstant.WP_U1.isProbabilityMeasure_heightClassLaw' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.isProbabilityMeasure_heightClassLaw

/-- info: 'TSPConstant.WP_U1.gapLaw_Ici_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapLaw_Ici_zero

/-- info: 'TSPConstant.WP_U1.gapLaw_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapLaw_eq_sum

/-- info: 'TSPConstant.WP_U1.heightSet_disjoint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.heightSet_disjoint

/-- info: 'TSPConstant.WP_U1.iUnion_heightSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.iUnion_heightSet

/-- info: 'TSPConstant.WP_U1.heightLaw_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.heightLaw_eq_sum

/-- The argument order `(p : ℕ) {U : ℝ} (hU : 0 < U) (r : ℝ)` of `Elem.Ip_add_two`, the order of
WP-P7a's `TSPConstant.Ip_add_two` (review of WP-N2a, finding 1). -/
example {U : ℝ} (hU : 0 < U) (r : ℝ) :
    TSPConstant.Ip 7 U r = r ^ 5 * Real.exp (-(r ^ 2 * U)) / U +
      (5 : ℕ) / (2 * U) * TSPConstant.Ip 5 U r :=
  TSPConstant.Elem.Ip_add_two 5 hU r
