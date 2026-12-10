/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Lower.Assembly

/-!
# Axiom audit of WP-T9b (milestones M2 to M4)

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the part of `TSPConstant/Lower/Assembly.lean`
proved by WP-T9b: the frozen `eventually_lower_M2` (Lemma 8.1), `eventually_lower_M3`
(Lemma 8.19), `eventually_lower_B5` (Theorem 8.49), the three helpers in `TSPConstant.WP_T9b`,
and the users `le_beta_of_bounds_M2`, `le_beta_of_bounds_M3`, `le_beta_of_bounds`,
`lower_B3_of_numbers`, `lower_B4_of_numbers`, `lower_B5_of_numbers` and
`expectedTourLength_lower` of the same file. All list only `propext`, `Classical.choice` and
`Quot.sound`.
-/

/-- info: 'TSPConstant.WP_T9b.perPoint_add_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9b.perPoint_add_le

/-- info: 'TSPConstant.WP_T9b.eventually_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9b.eventually_add

/-- info: 'TSPConstant.WP_T9b.half_gapSum_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9b.half_gapSum_nonneg

/-- info: 'TSPConstant.eventually_lower_M2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_lower_M2

/-- info: 'TSPConstant.eventually_lower_M3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_lower_M3

/-- info: 'TSPConstant.eventually_lower_B5' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_lower_B5

/-- info: 'TSPConstant.le_beta_of_bounds_M2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_beta_of_bounds_M2

/-- info: 'TSPConstant.le_beta_of_bounds_M3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_beta_of_bounds_M3

/-- info: 'TSPConstant.le_beta_of_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_beta_of_bounds

/-- info: 'TSPConstant.lower_B3_of_numbers' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lower_B3_of_numbers

/-- info: 'TSPConstant.lower_B4_of_numbers' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lower_B4_of_numbers

/-- info: 'TSPConstant.lower_B5_of_numbers' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lower_B5_of_numbers

/-- info: 'TSPConstant.expectedTourLength_lower' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.expectedTourLength_lower
