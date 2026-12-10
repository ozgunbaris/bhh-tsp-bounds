/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Lower.Assembly

/-!
# Axiom audit of WP-T9, part M1

Acceptance check A3 of BLUEPRINT.md Section 7.1 for `TSPConstant/Lower/Assembly.lean`: the frozen
`eventually_lower_M1` (AP:950), the 17 helpers in `TSPConstant.WP_T9`, and the M1 users
`le_beta_of_bounds_M1` and `lower_prop71` of the same file. The helpers list only `propext`,
`Classical.choice` and `Quot.sound`, except `WP_T9.eventually_lower_of_perPoint`, whose `sorryAx`
comes from the unproved frozen statements `le_liminf_first` (WP-T1) and `limsup_pair_le` (WP-T2).
`eventually_lower_M1`, `le_beta_of_bounds_M1` and `lower_prop71` show `sorryAx` from these two and
from `le_liminf_closedSum` (WP-T3) only (`scratch/WP-T9/SorrySources.lean`). When WP-T1 to WP-T3
are proved, the four lines with `sorryAx` change to the three standard axioms and are regenerated.
-/

/-- info: 'TSPConstant.WP_T9.pw_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.pw_nonneg

/-- info: 'TSPConstant.WP_T9.poiCdf_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.poiCdf_nonneg

/-- info: 'TSPConstant.WP_T9.lens_le_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.lens_le_left

/-- info: 'TSPConstant.WP_T9.lens_le_right' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.lens_le_right

/-- info: 'TSPConstant.WP_T9.GJ_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.GJ_nonneg

/-- info: 'TSPConstant.WP_T9.Theta_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.Theta_nonneg

/-- info: 'TSPConstant.WP_T9.Ew_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.Ew_nonneg

/-- info: 'TSPConstant.WP_T9.J_def_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.J_def_nonneg

/-- info: 'TSPConstant.WP_T9.sum_third_Dn_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.sum_third_Dn_nonneg

/-- info: 'TSPConstant.WP_T9.measurable_sum_third_Dn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.measurable_sum_third_Dn

/-- info: 'TSPConstant.WP_T9.ofReal_pathwise' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.ofReal_pathwise

/-- info: 'TSPConstant.WP_T9.ofReal_sqrt_mul_lintegral_div_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.ofReal_sqrt_mul_lintegral_div_le

/-- info: 'TSPConstant.WP_T9.perPoint_pathwise' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.perPoint_pathwise

/-- info: 'TSPConstant.WP_T9.perPoint_pathwise_M1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.perPoint_pathwise_M1

/-- info: 'TSPConstant.WP_T9.eventually_ofReal_sub_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.eventually_ofReal_sub_le

/-- info: 'TSPConstant.WP_T9.eventually_lt_ofReal_add' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.eventually_lt_ofReal_add

/-- info: 'TSPConstant.WP_T9.eventually_lower_of_perPoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T9.eventually_lower_of_perPoint

/-- info: 'TSPConstant.eventually_lower_M1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_lower_M1

/-- info: 'TSPConstant.le_beta_of_bounds_M1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_beta_of_bounds_M1

/-- info: 'TSPConstant.lower_prop71' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lower_prop71
