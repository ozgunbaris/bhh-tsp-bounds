/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Sample

/-!
# Axiom audit of WP-P2a

Acceptance check A3 of BLUEPRINT.md Section 7.1 for `TSPConstant/Prob/Sample.lean` and its helper
module `TSPConstant/Prob/Sample/Matrix.lean`: `#print axioms` of the 6 frozen declarations (`Dn`,
`perPoint`, `pathwise_M1`, `nearest_eq_of_strict`, `closed_of_strict`, `posPart_add_eq`) and of
the 87 further declarations of the two files (61 public facts for the term packages, among them
the event `strictC` with its instance `decidableStrictC` and four statements with `strictC`, which
FIX2a added at the end of this file, and 26 helpers in `TSPConstant.WP_P2a`). Every one of them
depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

/-- info: 'TSPConstant.Dn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Dn

/-- info: 'TSPConstant.perPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.perPoint

/-- info: 'TSPConstant.pathwise_M1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pathwise_M1

/-- info: 'TSPConstant.nearest_eq_of_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.nearest_eq_of_strict

/-- info: 'TSPConstant.closed_of_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.closed_of_strict

/-- info: 'TSPConstant.posPart_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.posPart_add_eq

/-- info: 'TSPConstant.Dn_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Dn_apply

/-- info: 'TSPConstant.Dn_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Dn_symm

/-- info: 'TSPConstant.Dn_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Dn_self

/-- info: 'TSPConstant.Dn_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Dn_nonneg

/-- info: 'TSPConstant.Dn_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Dn_triangle

/-- info: 'TSPConstant.Dn_le_sqrt_half' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Dn_le_sqrt_half

/-- info: 'TSPConstant.WP_P2a.sum_pot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.sum_pot

/-- info: 'TSPConstant.WP_P2a.pathwise_of_tourLen' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.pathwise_of_tourLen

/-- info: 'TSPConstant.WP_P2a.nearest_two_eq_of_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.nearest_two_eq_of_strict

/-- info: 'TSPConstant.sum_strict_le_closedSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_strict_le_closedSum

/-- info: 'TSPConstant.third_Dn_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.third_Dn_nonneg

/-- info: 'TSPConstant.wPair_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.wPair_symm

/-- info: 'TSPConstant.wPair_Dn_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.wPair_Dn_symm

/-- info: 'TSPConstant.closedSum_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.closedSum_nonneg

/-- info: 'TSPConstant.famSum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.famSum_nonneg

/-- info: 'TSPConstant.pairSum_wPair_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pairSum_wPair_nonneg

/-- info: 'TSPConstant.Dn_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Dn_add_const

/-- info: 'TSPConstant.third_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.third_Dn_add_const

/-- info: 'TSPConstant.wPair_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.wPair_Dn_add_const

/-- info: 'TSPConstant.closedSum_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.closedSum_Dn_add_const

/-- info: 'TSPConstant.famSum_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.famSum_Dn_add_const

/-- info: 'TSPConstant.pairSum_wPair_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pairSum_wPair_Dn_add_const

/-- info: 'TSPConstant.Dn_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Dn_comp_perm

/-- info: 'TSPConstant.WP_P2a.nearest_three_eq_of_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.nearest_three_eq_of_lt

/-- info: 'TSPConstant.WP_P2a.third_le_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.third_le_of_forall

/-- info: 'TSPConstant.WP_P2a.third_of_not_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.third_of_not_nonempty

/-- info: 'TSPConstant.WP_P2a.third_eq_of_nearest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.third_eq_of_nearest

/-- info: 'TSPConstant.third_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.third_comp_perm

/-- info: 'TSPConstant.pot_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pot_comp_perm

/-- info: 'TSPConstant.wPair_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.wPair_comp_perm

/-- info: 'TSPConstant.WP_P2a.minOn_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.minOn_map

/-- info: 'TSPConstant.WP_P2a.offDiag_map_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.offDiag_map_perm

/-- info: 'TSPConstant.minExcess_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.minExcess_comp_perm

/-- info: 'TSPConstant.minExcess_pot_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.minExcess_pot_comp_perm

/-- info: 'TSPConstant.pairSum_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pairSum_comp_perm

/-- info: 'TSPConstant.third_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.third_Dn_comp_perm

/-- info: 'TSPConstant.pot_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pot_Dn_comp_perm

/-- info: 'TSPConstant.wPair_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.wPair_Dn_comp_perm

/-- info: 'TSPConstant.minExcess_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.minExcess_Dn_comp_perm

/-- info: 'TSPConstant.pairSum_wPair_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pairSum_wPair_Dn_comp_perm

/-- info: 'TSPConstant.strict_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strict_comp_perm

/-- info: 'TSPConstant.WP_P2a.before_comp_perm_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.before_comp_perm_iff

/-- info: 'TSPConstant.WP_P2a.rank_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.rank_comp_perm

/-- info: 'TSPConstant.WP_P2a.mem_nearest_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.mem_nearest_comp_perm

/-- info: 'TSPConstant.WP_P2a.nearest_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.nearest_comp_perm

/-- info: 'TSPConstant.WP_P2a.isClosedIn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.isClosedIn_comp_perm

/-- info: 'TSPConstant.WP_P2a.mem_closedTriples_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.mem_closedTriples_comp_perm

/-- info: 'TSPConstant.WP_P2a.mem_famPlus_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.mem_famPlus_comp_perm

/-- info: 'TSPConstant.closedSum_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.closedSum_comp_perm

/-- info: 'TSPConstant.famSum_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.famSum_comp_perm

/-- info: 'TSPConstant.closedSum_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.closedSum_Dn_comp_perm

/-- info: 'TSPConstant.famSum_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.famSum_Dn_comp_perm

/-- info: 'TSPConstant.WP_P2a.measurable_entry' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurable_entry

/-- info: 'TSPConstant.WP_P2a.measurableSet_setOf_of_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurableSet_setOf_of_fibers

/-- info: 'TSPConstant.WP_P2a.measurable_of_fibers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurable_of_fibers

/-- info: 'TSPConstant.WP_P2a.measurableSet_fiber_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurableSet_fiber_of_mem

/-- info: 'TSPConstant.WP_P2a.measurable_inf'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurable_inf'

/-- info: 'TSPConstant.WP_P2a.measurable_sup'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurable_sup'

/-- info: 'TSPConstant.WP_P2a.measurableSet_before' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurableSet_before

/-- info: 'TSPConstant.WP_P2a.measurableSet_rank_lt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurableSet_rank_lt

/-- info: 'TSPConstant.WP_P2a.measurableSet_mem_nearest' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurableSet_mem_nearest

/-- info: 'TSPConstant.measurableSet_nearest_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_nearest_eq

/-- info: 'TSPConstant.WP_P2a.measurableSet_nearestFun_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2a.measurableSet_nearestFun_eq

/-- info: 'TSPConstant.measurable_third' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_third

/-- info: 'TSPConstant.measurable_pot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_pot

/-- info: 'TSPConstant.measurable_wPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_wPair

/-- info: 'TSPConstant.measurable_minExcess_pot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_minExcess_pot

/-- info: 'TSPConstant.measurable_closedSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_closedSum

/-- info: 'TSPConstant.measurable_famSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_famSum

/-- info: 'TSPConstant.measurable_pairSum_wPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_pairSum_wPair

/-- info: 'TSPConstant.measurableSet_strict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strict

/-- info: 'TSPConstant.measurable_Dn_apply' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_Dn_apply

/-- info: 'TSPConstant.measurable_Dn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_Dn

/-- info: 'TSPConstant.measurable_third_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_third_Dn

/-- info: 'TSPConstant.measurable_pot_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_pot_Dn

/-- info: 'TSPConstant.measurable_wPair_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_wPair_Dn

/-- info: 'TSPConstant.measurable_minExcess_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_minExcess_Dn

/-- info: 'TSPConstant.measurable_closedSum_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_closedSum_Dn

/-- info: 'TSPConstant.measurable_famSum_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_famSum_Dn

/-- info: 'TSPConstant.measurable_pairSum_wPair_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_pairSum_wPair_Dn

/-- info: 'TSPConstant.measurableSet_strict_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strict_Dn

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
