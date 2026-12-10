/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.Lower
import TSPMainSmall

/-!
# Axiom audit of the package FIX

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that the integrator package FIX
proved (REVIEW_1.md finding 2): the eventual form `eventually_lower_of_checks` and
`lower_of_checks` (`TSPConstant/Cert/Lower.lean`), `expectedTourLength_lower` (AP:1016,
`TSPConstant/Lower/Assembly.lean`) and the L forms `TSPMain.lower_064`, `TSPMain.upper_08544`
(`TSPMainSmall`). Each proof is complete, and `sorryAx` enters only through frozen statements of
other packages: `J_def_le_of_rows` (WP-N4), `TCells_of_ranges` (WP-N5), `eventually_lower_M1` and
`eventually_lower_B5` (WP-T9), `expectedTourLength_ge_064` (WP-N10) and
`expectedTourLength_le_08544` (WP-U5). The L forms of `TSPMain` are audited in `TSPMain/Audit.lean`,
because `TSPAudit` must not import `TSPMain` and with it the shards of `TSPShards`.
-/

/-- info: 'TSPConstant.eventually_lower_of_checks' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_lower_of_checks

/-- info: 'TSPConstant.lower_of_checks' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lower_of_checks

/-- info: 'TSPConstant.expectedTourLength_lower' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.expectedTourLength_lower

/-- info: 'TSPMain.lower_064' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Lower.J768.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.J768.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s2._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s3._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.lower_064

/-- info: 'TSPMain.upper_08544' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Upper.certify_08544._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.upper_08544
