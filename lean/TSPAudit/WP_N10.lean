/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPMainSmall.Lower

/-!
# Axiom audit of the package WP-N10

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems of WP-N10's files
`TSPConstant/Cert/Lower.lean`, `TSPShardsSmall/Lower/*.lean` and `TSPMainSmall/Lower.lean` (the
first four were proved by WP0 and FIX in the file that WP-N10 owns). No entry lists `sorryAx`. The
shard theorems and every theorem built on them list one axiom
`<shard>._native.native_decide.ax_1_1` per `native_decide` (BLUEPRINT.md Section 2.2). Written by
`scratch/WP-N10/gen_audit.py` from the probe `scratch/WP-N10/AxProbe.lean`.
-/

/-- info: 'TSPConstant.val_kappa0Fix64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.val_kappa0Fix64

/-- info: 'TSPConstant.val_c0Fix64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.val_c0Fix64

/-- info: 'TSPConstant.eventually_lower_of_checks' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_lower_of_checks

/-- info: 'TSPConstant.lower_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lower_of_checks

/-- info: 'TSPConstant.WP_N10.monotone_getD' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10.monotone_getD

/-- info: 'TSPConstant.WP_N10.sum_val_getD' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10.sum_val_getD

/-- info: 'TSPShardsSmall.Lower.J768.s0' depends on axioms: [propext,
TSPShardsSmall.Lower.J768.s0._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall.Lower.J768.s0

/-- info: 'TSPShardsSmall.Lower.J768.s1' depends on axioms: [propext,
TSPShardsSmall.Lower.J768.s1._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall.Lower.J768.s1

/-- info: 'TSPShardsSmall.Lower.Ta.s0' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Lower.Ta.s0._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall.Lower.Ta.s0

/-- info: 'TSPShardsSmall.Lower.Ta.s1' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Lower.Ta.s1._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall.Lower.Ta.s1

/-- info: 'TSPShardsSmall.Lower.Ta.s2' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Lower.Ta.s2._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall.Lower.Ta.s2

/-- info: 'TSPShardsSmall.Lower.Ta.s3' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Lower.Ta.s3._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall.Lower.Ta.s3

/-- info: 'TSPConstant.WP_N10.ci064CutJ_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10.ci064CutJ_mono

/-- info: 'TSPConstant.WP_N10.ci064CutT_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10.ci064CutT_mono

/-- info: 'TSPConstant.WP_N10.ci064_hJ' depends on axioms: [propext,
TSPShardsSmall.Lower.J768.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.J768.s1._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10.ci064_hJ

/-- info: 'TSPConstant.WP_N10.ci064_hT' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Lower.Ta.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s2._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s3._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10.ci064_hT

/-- info: 'TSPConstant.WP_N10.ci064_value' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10.ci064_value

/-- info: 'TSPConstant.WP_N10.ci064_eventually' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Lower.J768.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.J768.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s2._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s3._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10.ci064_eventually

/-- info: 'TSPMain.expectedTourLength_ge_064' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Lower.J768.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.J768.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s2._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s3._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.expectedTourLength_ge_064

/-- info: 'TSPMain.lower_064' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall.Lower.J768.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.J768.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s2._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Ta.s3._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.lower_064
