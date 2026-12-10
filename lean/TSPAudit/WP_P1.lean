/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Torus

/-!
# Axiom audit of WP-P1

Acceptance check A3 of BLUEPRINT.md Section 7.1 for `TSPConstant/Prob/Torus.lean` (REVIEW_1.md
finding 10), written by the integrator package FIX: `#print axioms` of the 14 frozen declarations
of AP:30-43, :81, :86, :223-236, :269 and FX:219, :222, of the frozen instance
`instIsAddLeftInvariantTor`, and of the further results that INTEGRATION.md Section 6 and
REVIEW_1.md part (c) list for the other packages (the comparison `L_torus ≤ L_square`, measure
preservation, the rescaled quotient map and the torus balls). Every one of them depends only on
`propext`, `Classical.choice` and `Quot.sound`.
-/

/-- info: 'TSPConstant.Tor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Tor

/-- info: 'TSPConstant.torDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torDist

/-- info: 'TSPConstant.toTor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.toTor

/-- info: 'TSPConstant.torPi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi

/-- info: 'TSPConstant.torTourLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torTourLength

/-- info: 'TSPConstant.iota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.iota

/-- info: 'TSPConstant.torImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torImage

/-- info: 'TSPConstant.cubeQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.cubeQ

/-- info: 'TSPConstant.integral_torTourLength_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.integral_torTourLength_le

/-- info: 'TSPConstant.torDist_triangle' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torDist_triangle

/-- info: 'TSPConstant.volume_torImage' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_torImage

/-- info: 'TSPConstant.torDist_iota_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torDist_iota_eq

/-- info: 'TSPConstant.instProbUnitAddCircle' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.instProbUnitAddCircle

/-- info: 'TSPConstant.instProbTorPi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.instProbTorPi

/-- info: 'TSPConstant.instIsAddLeftInvariantTor' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.instIsAddLeftInvariantTor

/-- info: 'TSPConstant.torTourLength_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torTourLength_le

/-- info: 'TSPConstant.measurePreserving_toTorPi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurePreserving_toTorPi

/-- info: 'TSPConstant.measurePreserving_torPi_perm' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurePreserving_torPi_perm

/-- info: 'TSPConstant.measurePreserving_torPi_add_const' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurePreserving_torPi_add_const

/-- info: 'TSPConstant.lintegral_fix_first' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_fix_first

/-- info: 'TSPConstant.torPi_void' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_void

/-- info: 'TSPConstant.torDist_iota_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torDist_iota_le

/-- info: 'TSPConstant.measurePreserving_iota' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurePreserving_iota

/-- info: 'TSPConstant.lintegral_comp_iota' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_comp_iota

/-- info: 'TSPConstant.volume_torLift_preimage' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_torLift_preimage

/-- info: 'TSPConstant.volume_torImage_of_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_torImage_of_subset

/-- info: 'TSPConstant.volume_torBall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_torBall

/-- info: 'TSPConstant.volume_torBall_of_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_torBall_of_lt

/-- info: 'TSPConstant.torBall_eq_torImage' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torBall_eq_torImage

/-- info: 'TSPConstant.torBallLt_eq_torImage' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torBallLt_eq_torImage

/-- info: 'TSPConstant.measurePreserving_torLift' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurePreserving_torLift

/-- info: 'TSPConstant.torDist_toTor_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torDist_toTor_le

/-- info: 'TSPConstant.torDist_le_sqrt_half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torDist_le_sqrt_half
