/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Sample
import TSPConstant.Prob.Tail
import TSPConstant.Prob.Plane.Polar

/-!
# Axiom audit of FIX2a

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the declarations that package FIX2a added or
whose proof it changed: the event `strictC` of `Prob/Sample/Matrix` with its instance and the four
statements with it (review of WP-P2a, finding 2), WP-P6's deprecated `measurable_third_Dn`, now a
call of WP-P2a's lemma (review of WP-P6, finding 3), and the `fun_prop` lemmas `continuous_rot`,
`measurable_rot` of `Prob/Plane/Polar` (review of WP-P7a, finding 1). The same entries are in
`TSPAudit/WP_P2a.lean`, `TSPAudit/WP_P6.lean` and `TSPAudit/WP_P7a.lean`. Every one depends only
on `propext`, `Classical.choice` and `Quot.sound`.
-/

/-- info: 'TSPConstant.strictC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictC

/-- info: 'TSPConstant.decidableStrictC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.decidableStrictC

/-- info: 'TSPConstant.strictC_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictC_comp_perm

/-- info: 'TSPConstant.measurableSet_strictC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictC

/-- info: 'TSPConstant.sum_strictC_le_closedSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_strictC_le_closedSum

/-- info: 'TSPConstant.measurableSet_strictC_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictC_Dn

/-- info: 'TSPConstant.WP_P6.measurable_third_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.measurable_third_Dn

/-- info: 'TSPConstant.continuous_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.continuous_rot

/-- info: 'TSPConstant.measurable_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_rot
