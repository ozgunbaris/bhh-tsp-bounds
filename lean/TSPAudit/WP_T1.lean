/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.First

/-!
# Axiom audit of WP-T1

Acceptance check A3 of BLUEPRINT.md Section 7.1 for `TSPConstant/Terms/First.lean` and its helper
modules `TSPConstant/Terms/First/LayerCake.lean` and `TSPConstant/Terms/First/Void.lean`:
`#print axioms` of the frozen theorem `le_liminf_first` (AP:892, Theorem 4.1) and of the helpers
in the namespace `TSPConstant.WP_T1`. Every declaration depends at most on `propext`,
`Classical.choice` and `Quot.sound`; no `sorryAx` enters, so no unproved frozen statement of
another package is used.
-/

/-- info: 'TSPConstant.le_liminf_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_first

/-- info: 'TSPConstant.WP_T1.F1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.F1

/-- info: 'TSPConstant.WP_T1.F1_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.F1_perm

/-- info: 'TSPConstant.WP_T1.F1_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.F1_trans

/-- info: 'TSPConstant.WP_T1.F1_meas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.F1_meas

/-- info: 'TSPConstant.WP_T1.sum_F1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.sum_F1

/-- info: 'TSPConstant.WP_T1.thirdTail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.thirdTail

/-- info: 'TSPConstant.WP_T1.thirdTail_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.thirdTail_nonneg

/-- info: 'TSPConstant.WP_T1.thirdTail_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.thirdTail_eq

/-- info: 'TSPConstant.WP_T1.integral_pow_mul_exp_eq_Ip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.integral_pow_mul_exp_eq_Ip

/-- info: 'TSPConstant.WP_T1.Ip_one_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.Ip_one_pi

/-- info: 'TSPConstant.WP_T1.Ip_three_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.Ip_three_pi

/-- info: 'TSPConstant.WP_T1.Ip_five_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.Ip_five_pi

/-- info: 'TSPConstant.WP_T1.integrableOn_thirdTail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.integrableOn_thirdTail

/-- info: 'TSPConstant.WP_T1.integral_thirdTail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.integral_thirdTail

/-- info: 'TSPConstant.WP_T1.lintegral_thirdTail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.lintegral_thirdTail

/-- info: 'TSPConstant.WP_T1.tendsto_torPi_third_marked_zero_gt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.tendsto_torPi_third_marked_zero_gt

/-- info: 'TSPConstant.WP_T1.le_liminf_lintegral_F1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.le_liminf_lintegral_F1

/-- info: 'TSPConstant.WP_T1.lt_max_sub_zero_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.lt_max_sub_zero_iff

/-- info: 'TSPConstant.WP_T1.lintegral_Ioi_zero_add' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.lintegral_Ioi_zero_add

/-- info: 'TSPConstant.WP_T1.lintegral_posPart_eq_tail' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.lintegral_posPart_eq_tail

/-- info: 'TSPConstant.WP_T1.lintegral_ofReal_eq_tail' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.lintegral_ofReal_eq_tail

/-- info: 'TSPConstant.WP_T1.measurable_tail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.measurable_tail

/-- info: 'TSPConstant.WP_T1.le_liminf_lintegral_posPart' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.le_liminf_lintegral_posPart

/-- info: 'TSPConstant.WP_T1.le_liminf_lintegral_ofReal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.le_liminf_lintegral_ofReal

/-- info: 'TSPConstant.WP_T1.tendsto_lintegral_posPart' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.tendsto_lintegral_posPart

/-- info: 'TSPConstant.WP_T1.tendsto_lintegral_ofReal' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.tendsto_lintegral_ofReal

/-- info: 'TSPConstant.WP_T1.measurableSet_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.measurableSet_cdisk

/-- info: 'TSPConstant.WP_T1.isBounded_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.isBounded_cdisk

/-- info: 'TSPConstant.WP_T1.eventually_subset_cubeQ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.eventually_subset_cubeQ

/-- info: 'TSPConstant.WP_T1.eventually_torBall_eq_torImage' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.eventually_torBall_eq_torImage

/-- info: 'TSPConstant.WP_T1.tendsto_add_add_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.tendsto_add_add_one

/-- info: 'TSPConstant.WP_T1.measurableSet_torBall' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.measurableSet_torBall

/-- info: 'TSPConstant.WP_T1.torPi_void_torBall' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.torPi_void_torBall

/-- info: 'TSPConstant.WP_T1.tendsto_torPi_void_torBall' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.tendsto_torPi_void_torBall

/-- info: 'TSPConstant.WP_T1.torPi_void_torImage' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.torPi_void_torImage

/-- info: 'TSPConstant.WP_T1.tendsto_torPi_void_torImage' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.tendsto_torPi_void_torImage

/-- info: 'TSPConstant.WP_T1.tendsto_torPi_countVec_torImage' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.tendsto_torPi_countVec_torImage

/-- info: 'TSPConstant.WP_T1.tendsto_torPi_void_disks' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T1.tendsto_torPi_void_disks
