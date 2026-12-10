/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.OKeefe.Upper.Automaton
import TSPConstant.OKeefe.Upper.AutomatonSound
import TSPConstant.OKeefe.Upper.DP
import TSPConstant.OKeefe.Upper.Costs
import TSPConstant.OKeefe.Upper.ExpBins
import TSPConstant.OKeefe.Upper.TourHelpers
import TSPConstant.OKeefe.Upper.StripDPGeneric
import TSPConstant.OKeefe.Upper.PoissonRenewal
import TSPConstant.OKeefe.Upper.PoissonSuperposition

/-!
# Axiom audit of WP1b

Every non-private declaration of the nine modules that WP1b copied from O'Keefe's BHHBounds
(`OKeefe/Upper/Automaton`, `OKeefe/Upper/AutomatonSound`, `OKeefe/Upper/DP`, `OKeefe/Upper/Costs`,
`OKeefe/Upper/ExpBins`, `OKeefe/Upper/TourHelpers`, `OKeefe/Upper/StripDPGeneric`,
`OKeefe/Upper/PoissonRenewal`, `OKeefe/Upper/PoissonSuperposition`; 189 declarations) uses at most
`propext`, `Classical.choice` and `Quot.sound` (BLUEPRINT.md Section 7.1, check A3). The build fails
if one of these lists changes. Written by `lean_work/wp/WP1b_files/audit.py`.
-/

/-- info: 'BHHBounds.Upper.pathLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.pathLen

/-- info: 'BHHBounds.Upper.pathLen_append_singleton' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.pathLen_append_singleton

/-- info: 'BHHBounds.Upper.pathLen_append' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.pathLen_append

/-- info: 'BHHBounds.Upper.pathLen_reverse' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.pathLen_reverse

/-- info: 'BHHBounds.Upper.Mate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.Mate

/-- info: 'BHHBounds.Upper.initState' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.initState

/-- info: 'BHHBounds.Upper.addIsolated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.addIsolated

/-- info: 'BHHBounds.Upper.connectToNew' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.connectToNew

/-- info: 'BHHBounds.Upper.shiftWindow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.shiftWindow

/-- info: 'BHHBounds.Upper.stepState' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.stepState

/-- info: 'BHHBounds.Upper.LinearForest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.LinearForest

/-- info: 'BHHBounds.Upper.slotGlobal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.slotGlobal

/-- info: 'BHHBounds.Upper.LinearForest.totalLen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.LinearForest.totalLen

/-- info: 'BHHBounds.Upper.Matches' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.Matches

/-- info: 'BHHBounds.Upper.slotGlobal_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.slotGlobal_injective

/-- info: 'BHHBounds.Upper.slotGlobal_castSucc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.slotGlobal_castSucc

/-- info: 'BHHBounds.Upper.slotGlobal_last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.slotGlobal_last

/-- info: 'BHHBounds.Upper.slotGlobal_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.slotGlobal_succ

/-- info: 'BHHBounds.Upper.LinearForest.nodup_all' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.LinearForest.nodup_all

/-- info: 'BHHBounds.Upper.LinearForest.mem_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.LinearForest.mem_le

/-- info: 'BHHBounds.Upper.initForest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.initForest

/-- info: 'BHHBounds.Upper.init_matches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.init_matches

/-- info: 'BHHBounds.Upper.final_matches_hamiltonian' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.final_matches_hamiltonian

/-- info: 'BHHBounds.Upper.addIsolated_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.addIsolated_sound

/-- info: 'BHHBounds.Upper.shiftWindow_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.shiftWindow_sound

/-- info: 'BHHBounds.Upper.perm_extract' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.perm_extract

/-- info: 'BHHBounds.Upper.perm_extract_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.perm_extract_two

/-- info: 'BHHBounds.Upper.perm_flatten' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.perm_flatten

/-- info: 'BHHBounds.Upper.perm_map_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.perm_map_sum

/-- info: 'BHHBounds.Upper.LinearForest.free_singleton_of_head_eq_last' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.LinearForest.free_singleton_of_head_eq_last

/-- info: 'BHHBounds.Upper.LinearForest.free_eq_of_mem_inter' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.LinearForest.free_eq_of_mem_inter

/-- info: 'BHHBounds.Upper.LinearForest.disjoint_anchor_free' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.LinearForest.disjoint_anchor_free

/-- info: 'BHHBounds.Upper.orientStart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientStart

/-- info: 'BHHBounds.Upper.orientStart_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientStart_ne

/-- info: 'BHHBounds.Upper.orientStart_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientStart_perm

/-- info: 'BHHBounds.Upper.orientStart_len' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientStart_len

/-- info: 'BHHBounds.Upper.orientStart_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientStart_ends

/-- info: 'BHHBounds.Upper.orientEnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientEnd

/-- info: 'BHHBounds.Upper.orientEnd_ne' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientEnd_ne

/-- info: 'BHHBounds.Upper.orientEnd_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientEnd_perm

/-- info: 'BHHBounds.Upper.orientEnd_len' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientEnd_len

/-- info: 'BHHBounds.Upper.orientEnd_ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orientEnd_ends

/-- info: 'BHHBounds.Upper.slotGlobal_nonneg_of_active' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.slotGlobal_nonneg_of_active

/-- info: 'BHHBounds.Upper.Matches.free_path_at' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.Matches.free_path_at

/-- info: 'BHHBounds.Upper.LinearForest.other_free_disjoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.LinearForest.other_free_disjoint

/-- info: 'BHHBounds.Upper.anchor_ne_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.anchor_ne_free

/-- info: 'BHHBounds.Upper.merge_anchor_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.merge_anchor_free

/-- info: 'BHHBounds.Upper.merge_free_free' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.merge_free_free

/-- info: 'BHHBounds.Upper.free_ne_of_not_mate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.free_ne_of_not_mate

/-- info: 'BHHBounds.Upper.connectToNew_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.connectToNew_sound

/-- info: 'BHHBounds.Upper.stepCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.stepCost

/-- info: 'BHHBounds.Upper.slotGlobal_toNat_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.slotGlobal_toNat_eq

/-- info: 'BHHBounds.Upper.foldlM_connectToNew_sound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.foldlM_connectToNew_sound

/-- info: 'BHHBounds.Upper.stepState_sound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.stepState_sound

/-- info: 'BHHBounds.Upper.walk_to_hamiltonian_path' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.walk_to_hamiltonian_path

/-- info: 'BHHBounds.Upper.Label' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.Label

/-- info: 'BHHBounds.Upper.Window' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.Window

/-- info: 'BHHBounds.Upper.snocND' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.snocND

/-- info: 'BHHBounds.Upper.snocND_castSucc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.snocND_castSucc

/-- info: 'BHHBounds.Upper.snocND_last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.snocND_last

/-- info: 'BHHBounds.Upper.fullGaps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.fullGaps

/-- info: 'BHHBounds.Upper.fullHeights' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.fullHeights

/-- info: 'BHHBounds.Upper.advanceWindow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.advanceWindow

/-- info: 'BHHBounds.Upper.oldestLabel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.oldestLabel

/-- info: 'BHHBounds.Upper.newestLabel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.newestLabel

/-- info: 'BHHBounds.Upper.prevWindow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.prevWindow

/-- info: 'BHHBounds.Upper.fullGapsOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.fullGapsOf

/-- info: 'BHHBounds.Upper.fullHeightsOf' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.fullHeightsOf

/-- info: 'BHHBounds.Upper.prevWindow_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.prevWindow_advance

/-- info: 'BHHBounds.Upper.newestLabel_advance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.newestLabel_advance

/-- info: 'BHHBounds.Upper.advance_prevWindow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.advance_prevWindow

/-- info: 'BHHBounds.Upper.oldest_prevWindow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.oldest_prevWindow

/-- info: 'BHHBounds.Upper.fullGaps_eq_fullGapsOf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.fullGaps_eq_fullGapsOf

/-- info: 'BHHBounds.Upper.fullHeights_eq_fullHeightsOf' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.fullHeights_eq_fullHeightsOf

/-- info: 'BHHBounds.Upper.runWindow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.runWindow

/-- info: 'BHHBounds.Upper.AutomatonGraph' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.AutomatonGraph

/-- info: 'BHHBounds.Upper.listMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listMin

/-- info: 'BHHBounds.Upper.listMin_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listMin_le

/-- info: 'BHHBounds.Upper.le_listMin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.le_listMin

/-- info: 'BHHBounds.Upper.listMin_exists' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listMin_exists

/-- info: 'BHHBounds.Upper.listMin_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listMin_mono

/-- info: 'BHHBounds.Upper.listMin_add_const' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listMin_add_const

/-- info: 'BHHBounds.Upper.sum_listMin_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.sum_listMin_le

/-- info: 'BHHBounds.Upper.chosenTableCost' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.chosenTableCost

/-- info: 'BHHBounds.Upper.walkTableCost' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.walkTableCost

/-- info: 'BHHBounds.Upper.optDP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.optDP

/-- info: 'BHHBounds.Upper.optDP_achieved' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.optDP_achieved

/-- info: 'BHHBounds.Upper.dpOp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.dpOp

/-- info: 'BHHBounds.Upper.wordsEndingAt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.wordsEndingAt

/-- info: 'BHHBounds.Upper.wordsEndingAtEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.wordsEndingAtEquiv

/-- info: 'BHHBounds.Upper.card_wordsEndingAt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.card_wordsEndingAt

/-- info: 'BHHBounds.Upper.sum_wordsEndingAt_succ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.sum_wordsEndingAt_succ

/-- info: 'BHHBounds.Upper.concave_dp_conditional_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.concave_dp_conditional_bound

/-- info: 'BHHBounds.Upper.concave_dp_total_bound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.concave_dp_total_bound

/-- info: 'BHHBounds.Upper.geom_sum_real' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.geom_sum_real

/-- info: 'BHHBounds.Upper.atanhTrunc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.atanhTrunc

/-- info: 'BHHBounds.Upper.hasDerivAt_atanhTrunc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.hasDerivAt_atanhTrunc

/-- info: 'BHHBounds.Upper.hasDerivAt_log_ratio' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.hasDerivAt_log_ratio

/-- info: 'BHHBounds.Upper.log_atanh_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.log_atanh_bounds

/-- info: 'BHHBounds.Upper.log_bounds_of_ge_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.log_bounds_of_ge_one

/-- info: 'BHHBounds.Upper.hasDerivAt_exp_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.hasDerivAt_exp_neg

/-- info: 'BHHBounds.Upper.integral_exp_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integral_exp_neg

/-- info: 'BHHBounds.Upper.integral_mul_exp_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integral_mul_exp_neg

/-- info: 'BHHBounds.Upper.integral_sq_mul_exp_neg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integral_sq_mul_exp_neg

/-- info: 'BHHBounds.Upper.integral_uniform_diff_sq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integral_uniform_diff_sq

/-- info: 'BHHBounds.Upper.integral_sqrt_le_sqrt_of_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integral_sqrt_le_sqrt_of_le

/-- info: 'BHHBounds.Upper.tendsto_exp_neg_atTop' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.tendsto_exp_neg_atTop

/-- info: 'BHHBounds.Upper.tendsto_mul_exp_neg_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.tendsto_mul_exp_neg_atTop

/-- info: 'BHHBounds.Upper.tendsto_sq_mul_exp_neg_atTop' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.tendsto_sq_mul_exp_neg_atTop

/-- info: 'BHHBounds.Upper.integrableOn_exp_neg_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integrableOn_exp_neg_Ioi

/-- info: 'BHHBounds.Upper.integral_Ioi_exp_neg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integral_Ioi_exp_neg

/-- info: 'BHHBounds.Upper.integrableOn_mul_exp_neg_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integrableOn_mul_exp_neg_Ioi

/-- info: 'BHHBounds.Upper.integral_Ioi_mul_exp_neg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integral_Ioi_mul_exp_neg

/-- info: 'BHHBounds.Upper.integrableOn_sq_mul_exp_neg_Ioi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integrableOn_sq_mul_exp_neg_Ioi

/-- info: 'BHHBounds.Upper.integral_Ioi_sq_mul_exp_neg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.integral_Ioi_sq_mul_exp_neg

/-- info: 'BHHBounds.Upper.expCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.expCut

/-- info: 'BHHBounds.Upper.expCut_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.expCut_nonneg

/-- info: 'BHHBounds.Upper.exp_neg_expCut' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.exp_neg_expCut

/-- info: 'BHHBounds.Upper.expCut_le_succ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.expCut_le_succ

/-- info: 'BHHBounds.Upper.expBinSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.expBinSet

/-- info: 'BHHBounds.Upper.measurableSet_expBinSet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.measurableSet_expBinSet

/-- info: 'BHHBounds.Upper.setIntegral_exp_neg_bin' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.setIntegral_exp_neg_bin

/-- info: 'BHHBounds.Upper.setIntegral_mul_exp_neg_bin' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.setIntegral_mul_exp_neg_bin

/-- info: 'BHHBounds.Upper.setIntegral_sq_mul_exp_neg_bin' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.setIntegral_sq_mul_exp_neg_bin

/-- info: 'BHHBounds.Upper.euclidDist_scale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.euclidDist_scale

/-- info: 'BHHBounds.Upper.euclidDist_translate' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.euclidDist_translate

/-- info: 'BHHBounds.Upper.listPathLen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listPathLen

/-- info: 'BHHBounds.Upper.listPathLen_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listPathLen_nonneg

/-- info: 'BHHBounds.Upper.listPathLen_map_eq_pathLen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listPathLen_map_eq_pathLen

/-- info: 'BHHBounds.Upper.listPathLen_append_singleton' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listPathLen_append_singleton

/-- info: 'BHHBounds.Upper.listPathLen_append' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listPathLen_append

/-- info: 'BHHBounds.Upper.listPathLen_reverse' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listPathLen_reverse

/-- info: 'BHHBounds.Upper.cycleLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen

/-- info: 'BHHBounds.Upper.cycleLen_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen_nonneg

/-- info: 'BHHBounds.Upper.cycleLen_eq_pathLen_add_close' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen_eq_pathLen_add_close

/-- info: 'BHHBounds.Upper.cycleLen_rotate' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen_rotate

/-- info: 'BHHBounds.Upper.cycleLen_append_comm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen_append_comm

/-- info: 'BHHBounds.Upper.cycleLen_cons_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen_cons_le

/-- info: 'BHHBounds.Upper.cycleLen_middle_drop' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen_middle_drop

/-- info: 'BHHBounds.Upper.cycleLen_sublist_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen_sublist_le

/-- info: 'BHHBounds.Upper.listPathLen_finRange' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.listPathLen_finRange

/-- info: 'BHHBounds.Upper.cycleLen_finRange' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen_finRange

/-- info: 'BHHBounds.Upper.tourLength_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.tourLength_perm

/-- info: 'BHHBounds.Upper.tourLength_le_cycleLen_of_inj' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.tourLength_le_cycleLen_of_inj

/-- info: 'BHHBounds.Upper.serpentineConcat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.serpentineConcat

/-- info: 'BHHBounds.Upper.serpentine_listPathLen_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.serpentine_listPathLen_le

/-- info: 'BHHBounds.Upper.cycleLen_serpentine' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.cycleLen_serpentine

/-- info: 'BHHBounds.Upper.pi_avg_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.pi_avg_eq_sum

/-- info: 'BHHBounds.Upper.measurePreserving_pi_emb' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.measurePreserving_pi_emb

/-- info: 'BHHBounds.Upper.tourLength_mono_castLE' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.tourLength_mono_castLE

/-- info: 'BHHBounds.Upper.measurePreserving_pi_emb_gen' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.measurePreserving_pi_emb_gen

/-- info: 'BHHBounds.Upper.measurePreserving_pi_equiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.measurePreserving_pi_equiv

/-- info: 'BHHBounds.Upper.ae_mem_unitSquarePi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.ae_mem_unitSquarePi

/-- info: 'BHHBounds.Upper.tourLength_integrable' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.tourLength_integrable

/-- info: 'BHHBounds.Upper.expectedTourLength_mono' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.expectedTourLength_mono

/-- info: 'BHHBounds.Upper.poissonProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.poissonProb

/-- info: 'BHHBounds.Upper.poissonProb_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.poissonProb_nonneg

/-- info: 'BHHBounds.Upper.hasSum_poissonProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.hasSum_poissonProb

/-- info: 'BHHBounds.Upper.summable_poissonProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.summable_poissonProb

/-- info: 'BHHBounds.Upper.sum_poissonProb_le_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.sum_poissonProb_le_one

/-- info: 'BHHBounds.Upper.hasSum_mul_poissonProb' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.hasSum_mul_poissonProb

/-- info: 'BHHBounds.Upper.hasSum_mul_pred_poissonProb' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.hasSum_mul_pred_poissonProb

/-- info: 'BHHBounds.Upper.hasSum_sq_sub_poissonProb' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.hasSum_sq_sub_poissonProb

/-- info: 'BHHBounds.Upper.poisson_chebyshev' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.poisson_chebyshev

/-- info: 'BHHBounds.Upper.exp_le_one_add_add_sq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.exp_le_one_add_add_sq

/-- info: 'BHHBounds.Upper.poisson_chernoff_upper' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.poisson_chernoff_upper

/-- info: 'BHHBounds.Upper.orderedSimplex' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.orderedSimplex

/-- info: 'BHHBounds.Upper.gapSimplex' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.gapSimplex

/-- info: 'BHHBounds.Upper.partialSumsDiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.partialSumsDiv

/-- info: 'BHHBounds.Upper.measurableSet_orderedSimplex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.measurableSet_orderedSimplex

/-- info: 'BHHBounds.Upper.measurableSet_gapSimplex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.measurableSet_gapSimplex

/-- info: 'BHHBounds.Upper.measurable_partialSumsDiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.measurable_partialSumsDiv

/-- info: 'BHHBounds.Upper.lintegral_comp_mul_left_pos' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.lintegral_comp_mul_left_pos

/-- info: 'BHHBounds.Upper.lintegral_Ioc_shift_div' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.lintegral_Ioc_shift_div

/-- info: 'BHHBounds.Upper.lintegral_gapSimplex_eq_orderedSimplex' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.lintegral_gapSimplex_eq_orderedSimplex

/-- info: 'BHHBounds.Upper.volume_not_injective_eq_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.volume_not_injective_eq_zero

/-- info: 'BHHBounds.Upper.lintegral_orderedSimplex_mul_factorial' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.lintegral_orderedSimplex_mul_factorial

/-- info: 'BHHBounds.Upper.stripBoxMeasure' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.stripBoxMeasure

/-- info: 'BHHBounds.Upper.isFiniteMeasure_stripBoxMeasure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.isFiniteMeasure_stripBoxMeasure

/-- info: 'BHHBounds.Upper.stripBoxMeasure_univ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.stripBoxMeasure_univ

/-- info: 'BHHBounds.Upper.Ioc_zero_one_eq_union_strips' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.Ioc_zero_one_eq_union_strips

/-- info: 'BHHBounds.Upper.stripIoc_pairwiseDisjoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.stripIoc_pairwiseDisjoint

/-- info: 'BHHBounds.Upper.unitSquareMeasure_eq_sum_stripBox' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.unitSquareMeasure_eq_sum_stripBox

/-- info: 'BHHBounds.Upper.unitSquarePi_eq_sum_assignments' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.unitSquarePi_eq_sum_assignments

/-- info: 'BHHBounds.Upper.hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.hist

/-- info: 'BHHBounds.Upper.sum_hist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.sum_hist

/-- info: 'BHHBounds.Upper.card_hist_mul_fact' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.card_hist_mul_fact

/-- info: 'BHHBounds.Upper.card_hist_single' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.card_hist_single

/-- info: 'BHHBounds.Upper.bad_assignments_poisson_sum_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Upper.bad_assignments_poisson_sum_le
