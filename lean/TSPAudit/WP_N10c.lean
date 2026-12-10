/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.Lower
import TSPMainSmall.Lower

/-!
# Axiom audit of the package WP-N10c

Acceptance check A3 of BLUEPRINT.md Section 7.1 for WP-N10c: the combinations of the checked lower
bounds on doubles in `TSPConstant/Cert/Lower.lean` (namespace `TSPConstant.WP_N10c`), which use
only the three standard axioms, and the CI instance `ci0653` of `TSPMainSmall/Lower.lean`, which
adds one axiom `<shard>._native.native_decide.ax_1_1` for each of its nine shards in
`TSPShardsSmall/Lower/`. The instance 0.663 of `TSPMain/Lower.lean` is audited in
`TSPMain/Audit.lean`, because `TSPAudit` must not import `TSPMain`.
-/

/-- info: 'TSPConstant.WP_N10c.eventually_lower_M1_of_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.eventually_lower_M1_of_bounds

/-- info: 'TSPConstant.WP_N10c.eventually_lower_M2_of_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.eventually_lower_M2_of_bounds

/-- info: 'TSPConstant.WP_N10c.eventually_lower_M3_of_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.eventually_lower_M3_of_bounds

/-- info: 'TSPConstant.WP_N10c.eventually_lower_B5_of_bounds' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.eventually_lower_B5_of_bounds

/-- info: 'TSPConstant.WP_N10c.eventually_lower_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.eventually_lower_mono

/-- info: 'TSPConstant.WP_N10c.fval_ofBits_dyNum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.fval_ofBits_dyNum

/-- info: 'TSPConstant.WP_N10c.sum_fval_getD' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.sum_fval_getD

/-- info: 'TSPConstant.WP_N10c.sum_fval_ge' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.sum_fval_ge

/-- info: 'TSPConstant.WP_N10c.sum_fval_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.sum_fval_le

/-- info: 'TSPConstant.WP_N10c.ci0653_eventually' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Lower.Ah6.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.JF3072.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.JF3072.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Mh3.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Mh3.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.T2h4.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.T3h4.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.TFa.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Wn10.s0._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.ci0653_eventually

/-- info: 'TSPConstant.WP_N10c.ci0653_lower' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShardsSmall.Lower.Ah6.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.JF3072.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.JF3072.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Mh3.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Mh3.s1._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.T2h4.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.T3h4.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.TFa.s0._native.native_decide.ax_1_1,
TSPShardsSmall.Lower.Wn10.s0._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N10c.ci0653_lower
