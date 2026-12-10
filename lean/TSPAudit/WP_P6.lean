/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Tail

/-!
# Axiom audit of WP-P6

Every declaration of `TSPConstant/Prob/Tail.lean` (80 declarations: the frozen
`binom_le_two_le`, the torus-ball bounds, the binomial law of counts, the uniform tail bound of
`d₃` and the dominating functions of the pair term and of the gap tail) uses only `propext`,
`Classical.choice` and `Quot.sound`, or fewer. The build fails if one of these lists changes
(BLUEPRINT.md Section 7.1, check A3).
-/

/-- info: 'TSPConstant.WP_P6.binom_term_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.binom_term_le

/-- info: 'TSPConstant.binom_le_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.binom_le_two_le

/-- info: 'TSPConstant.WP_P6.volume_halfDisk_inter_cubeQ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.volume_halfDisk_inter_cubeQ

/-- info: 'TSPConstant.volume_torBall_half' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_torBall_half

/-- info: 'TSPConstant.ofReal_pi_div_four_le_volume_torBall' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ofReal_pi_div_four_le_volume_torBall

/-- info: 'TSPConstant.ballProb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ballProb

/-- info: 'TSPConstant.volume_torBall_eq_ballProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_torBall_eq_ballProb

/-- info: 'TSPConstant.ballProb_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ballProb_nonneg

/-- info: 'TSPConstant.ballProb_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ballProb_le_one

/-- info: 'TSPConstant.monotone_ballProb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.monotone_ballProb

/-- info: 'TSPConstant.measurable_ballProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_ballProb

/-- info: 'TSPConstant.ballProb_eq_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ballProb_eq_of_lt

/-- info: 'TSPConstant.pi_div_four_le_ballProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pi_div_four_le_ballProb

/-- info: 'TSPConstant.ballProb_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ballProb_eq_one

/-- info: 'TSPConstant.ballProb_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ballProb_eq_zero

/-- info: 'TSPConstant.binTail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.binTail

/-- info: 'TSPConstant.binTail_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.binTail_nonneg

/-- info: 'TSPConstant.binTail_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.binTail_zero

/-- info: 'TSPConstant.binTail_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.binTail_one

/-- info: 'TSPConstant.continuous_binTail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.continuous_binTail

/-- info: 'TSPConstant.binTail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.binTail_le

/-- info: 'TSPConstant.binCdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.binCdf

/-- info: 'TSPConstant.binTail_eq_binCdf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.binTail_eq_binCdf

/-- info: 'TSPConstant.continuous_binCdf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.continuous_binCdf

/-- info: 'TSPConstant.WP_P6.exactSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.exactSet

/-- info: 'TSPConstant.WP_P6.mem_exactSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.mem_exactSet

/-- info: 'TSPConstant.WP_P6.measurableSet_exactSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.measurableSet_exactSet

/-- info: 'TSPConstant.WP_P6.torPi_exactSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.torPi_exactSet

/-- info: 'TSPConstant.WP_P6.card_le_eq_biUnion' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.card_le_eq_biUnion

/-- info: 'TSPConstant.WP_P6.pairwiseDisjoint_exactSet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.pairwiseDisjoint_exactSet

/-- info: 'TSPConstant.torPi_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_card_le

/-- info: 'TSPConstant.torPi_card_le_eq_binCdf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_card_le_eq_binCdf

/-- info: 'TSPConstant.torPi_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_card_le_two

/-- info: 'TSPConstant.torPi_card_le_two_eq_binTail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_card_le_two_eq_binTail

/-- info: 'TSPConstant.tailG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tailG

/-- info: 'TSPConstant.tailG_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tailG_pos

/-- info: 'TSPConstant.tailG_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tailG_le

/-- info: 'TSPConstant.continuous_tailG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.continuous_tailG

/-- info: 'TSPConstant.measurable_tailG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_tailG

/-- info: 'TSPConstant.WP_P6.binTail_le_exp' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.binTail_le_exp

/-- info: 'TSPConstant.binTail_ballProb_le_tailG' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.binTail_ballProb_le_tailG

/-- info: 'TSPConstant.WP_P6.card_le_two_of_lt_third' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.card_le_two_of_lt_third

/-- info: 'TSPConstant.WP_P6.lt_third_of_card_le_two' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.lt_third_of_card_le_two

/-- info: 'TSPConstant.WP_P6.torPi_third_gt_le_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.torPi_third_gt_le_of

/-- info: 'TSPConstant.WP_P6.torPi_third_gt_eq_of' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.torPi_third_gt_eq_of

/-- info: 'TSPConstant.WP_P6.freeIdx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.freeIdx

/-- info: 'TSPConstant.WP_P6.freeIdx_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.freeIdx_injective

/-- info: 'TSPConstant.WP_P6.freeIdx_ne_stdTuple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.freeIdx_ne_stdTuple

/-- info: 'TSPConstant.WP_P6.marked_freeIdx' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.marked_freeIdx

/-- info: 'TSPConstant.WP_P6.marked_stdTuple' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.marked_stdTuple

/-- info: 'TSPConstant.WP_P6.measurable_marked' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.measurable_marked

-- Deprecated by FIX2a (review of WP-P6, finding 3): it forwards to WP-P2a's
-- `TSPConstant.measurable_third_Dn`, which holds for every sample size.
/-- info: 'TSPConstant.WP_P6.measurable_third_Dn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.measurable_third_Dn

/-- info: 'TSPConstant.torPi_third_gt_le_binTail' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_third_gt_le_binTail

/-- info: 'TSPConstant.torPi_third_gt_le_tailG' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_third_gt_le_tailG

/-- info: 'TSPConstant.torPi_third_cons_gt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_third_cons_gt

/-- info: 'TSPConstant.torPi_third_marked_zero_gt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_third_marked_zero_gt

/-- info: 'TSPConstant.tendsto_binCdf_ballProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_binCdf_ballProb

/-- info: 'TSPConstant.tendsto_binCdf_one_ballProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_binCdf_one_ballProb

/-- info: 'TSPConstant.tendsto_binTail_ballProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_binTail_ballProb

/-- info: 'TSPConstant.measurable_binTail_ballProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_binTail_ballProb

/-- info: 'TSPConstant.WP_P6.tailG_add_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.tailG_add_le

/-- info: 'TSPConstant.WP_P6.tailG_add_le_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.tailG_add_le_mul

/-- info: 'TSPConstant.WP_P6.lintegral_gauss_Ioi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.lintegral_gauss_Ioi

/-- info: 'TSPConstant.lintegral_posPart_sub_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_posPart_sub_le

/-- info: 'TSPConstant.WP_P6.wPair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.wPair_le

/-- info: 'TSPConstant.WP_P6.Dn_marked_zero_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.Dn_marked_zero_one

/-- info: 'TSPConstant.WP_P6.card_filter_erase_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.card_filter_erase_eq

/-- info: 'TSPConstant.WP_P6.torPi_third_gt_eq_of_fixed' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.torPi_third_gt_eq_of_fixed

/-- info: 'TSPConstant.WP_P6.mem_singleton_iff_marked_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.mem_singleton_iff_marked_one

/-- info: 'TSPConstant.torPi_third_marked_one_gt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.torPi_third_marked_one_gt

/-- info: 'TSPConstant.pairDom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pairDom

/-- info: 'TSPConstant.lintegral_wPair_marked_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_wPair_marked_le

/-- info: 'TSPConstant.eventually_lintegral_wPair_marked_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_lintegral_wPair_marked_le

/-- info: 'TSPConstant.WP_P6.lintegral_exp_neg_mul_euclidNorm_sq_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.lintegral_exp_neg_mul_euclidNorm_sq_ne_top

/-- info: 'TSPConstant.WP_P6.lintegral_fin_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P6.lintegral_fin_one

/-- info: 'TSPConstant.lintegral_pairDom_ne_top' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_pairDom_ne_top

/-- info: 'TSPConstant.lintegral_tailG_affine_ne_top' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_tailG_affine_ne_top

/-- info: 'TSPConstant.lintegral_tailG_affine_fin_one_ne_top' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_tailG_affine_fin_one_ne_top

/-- info: 'TSPConstant.integrableOn_tailG' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.integrableOn_tailG

/-- info: 'TSPConstant.eventually_binTail_ballProb_le_tailG' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.eventually_binTail_ballProb_le_tailG
