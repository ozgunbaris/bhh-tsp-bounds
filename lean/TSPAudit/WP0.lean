/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Bounds
import TSPConstant.Upper.Statements
import TSPShardsSmall.Test.FloatJ

/-!
# Axiom audit of WP0

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the declarations that WP0 proves: the exact
arithmetic of `κ₀`, `c₀` (`Limit/Bounds`) and the `Decidable` instance of
`FrontierAutomaton.Sound` (`Upper/Statements`) use only the three standard axioms; the
`native_decide` test of the precompiled library adds one named axiom, as every shard theorem will
(BLUEPRINT.md Section 2.2). The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.first_term_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.first_term_bound

/-- info: 'TSPConstant.kappa0_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kappa0_pos

/-- info: 'TSPConstant.kappa0_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kappa0_lt_one

/-- info: 'TSPConstant.c0_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.c0_neg

/-- info: 'TSPConstant.instDecSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.instDecSound

/-- info: 'TSPCheck.Test.FloatJ.check_100000' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPCheck.Test.FloatJ.check_100000._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPCheck.Test.FloatJ.check_100000
