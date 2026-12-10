/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.EdgeBound

/-!
# Axiom audit of WP-U1

Every declaration of `TSPConstant/Upper/EdgeBound.lean` and of its helper modules
`Upper/EdgeBound/Mixture`, `Upper/EdgeBound/Classes` and `Upper/EdgeBound/Moments` (74
declarations: the frozen `kappaBar_isEdgeBound` (Lemma 9.6) and `IsEdgeBound.mono`, Lemma 9.3, the
class laws, the mixtures of product measures and the Jensen bound of one cell, and the last eight
entries, the class-law facts of Section 9.3 that FIX2b added to `Moments`) uses only
`propext`, `Classical.choice` and `Quot.sound`. The build fails if one of these lists changes
(BLUEPRINT.md Section 7.1, check A3).
-/

/-- info: 'TSPConstant.WP_U1.cond_eq_sum_smul_cond' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.cond_eq_sum_smul_cond

/-- info: 'TSPConstant.WP_U1.pi_eq_sum_smul_pi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.pi_eq_sum_smul_pi

/-- info: 'TSPConstant.WP_U1.prod_sum_smul_left' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.prod_sum_smul_left

/-- info: 'TSPConstant.WP_U1.prod_sum_smul_right' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.prod_sum_smul_right

/-- info: 'TSPConstant.WP_U1.lintegral_prod_mixture' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.lintegral_prod_mixture

/-- info: 'TSPConstant.WP_U1.lintegral_ofReal_sqrt_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.lintegral_ofReal_sqrt_le

/-- info: 'TSPConstant.WP_U1.integral_fst_of_isProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.integral_fst_of_isProb

/-- info: 'TSPConstant.WP_U1.integral_snd_of_isProb' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.integral_snd_of_isProb

/-- info: 'TSPConstant.WP_U1.lintegral_sqrt_edge_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.lintegral_sqrt_edge_le

/-- info: 'TSPConstant.WP_U1.isProbabilityMeasure_gapLaw' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.isProbabilityMeasure_gapLaw

/-- info: 'TSPConstant.WP_U1.integrable_sq_gapLaw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.integrable_sq_gapLaw

/-- info: 'TSPConstant.WP_U1.memLp_id_gapLaw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.memLp_id_gapLaw

/-- info: 'TSPConstant.WP_U1.memLp_id_cond_gapLaw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.memLp_id_cond_gapLaw

/-- info: 'TSPConstant.WP_U1.variance_cond_gapLaw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.variance_cond_gapLaw

/-- info: 'TSPConstant.WP_U1.gapClassLaw_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapClassLaw_eq_sum

/-- info: 'TSPConstant.WP_U1.hSubSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.hSubSet

/-- info: 'TSPConstant.WP_U1.heightClass_width_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.heightClass_width_pos

/-- info: 'TSPConstant.WP_U1.hSubSet_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.hSubSet_lt

/-- info: 'TSPConstant.WP_U1.iUnion_hSubSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.iUnion_hSubSet

/-- info: 'TSPConstant.WP_U1.hSubSet_disjoint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.hSubSet_disjoint

/-- info: 'TSPConstant.WP_U1.heightClassLaw_eq_cond' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.heightClassLaw_eq_cond

/-- info: 'TSPConstant.WP_U1.heightClassLaw_hSubSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.heightClassLaw_hSubSet

/-- info: 'TSPConstant.WP_U1.heightClassLaw_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.heightClassLaw_eq_sum

/-- info: 'TSPConstant.WP_U1.cond_Ico_moments' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.cond_Ico_moments

/-- info: 'TSPConstant.WP_U1.hSubSet_moments' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.hSubSet_moments

/-- info: 'TSPConstant.WP_U1.hasDerivAt_exp_neg_mul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.hasDerivAt_exp_neg_mul

/-- info: 'TSPConstant.WP_U1.hasDerivAt_mom0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.hasDerivAt_mom0

/-- info: 'TSPConstant.WP_U1.hasDerivAt_mom1' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.hasDerivAt_mom1

/-- info: 'TSPConstant.WP_U1.hasDerivAt_mom2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.hasDerivAt_mom2

/-- info: 'TSPConstant.WP_U1.tendsto_pow_mul_exp_neg_mul' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.tendsto_pow_mul_exp_neg_mul

/-- info: 'TSPConstant.WP_U1.integrableOn_pow_mul_exp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.integrableOn_pow_mul_exp

/-- info: 'TSPConstant.WP_U1.setIntegral_Ico_mom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.setIntegral_Ico_mom

/-- info: 'TSPConstant.WP_U1.setIntegral_Ioi_mom' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.setIntegral_Ioi_mom

/-- info: 'TSPConstant.WP_U1.setIntegral_gapLaw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.setIntegral_gapLaw

/-- info: 'TSPConstant.WP_U1.measureReal_gapLaw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.measureReal_gapLaw

/-- info: 'TSPConstant.WP_U1.integral_cond_gapLaw' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.integral_cond_gapLaw

/-- info: 'TSPConstant.WP_U1.integral_sq_sub_mean' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.integral_sq_sub_mean

/-- info: 'TSPConstant.WP_U1.moments_Ico' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.moments_Ico

/-- info: 'TSPConstant.WP_U1.moments_Ici' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.moments_Ici

/-- info: 'TSPConstant.WP_U1.q_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.q_nonneg

/-- info: 'TSPConstant.WP_U1.gapSet_of_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapSet_of_lt

/-- info: 'TSPConstant.WP_U1.gapSet_of_not_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapSet_of_not_lt

/-- info: 'TSPConstant.WP_U1.q_lt_q_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.q_lt_q_succ

/-- info: 'TSPConstant.WP_U1.measurableSet_gapSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.measurableSet_gapSet

/-- info: 'TSPConstant.WP_U1.pGap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.pGap_eq

/-- info: 'TSPConstant.WP_U1.classMean_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.classMean_eq

/-- info: 'TSPConstant.WP_U1.classVar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.classVar_eq

/-- info: 'TSPConstant.WP_U1.omega_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.omega_eq

/-- info: 'TSPConstant.WP_U1.heightSet_subset' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.heightSet_subset

/-- info: 'TSPConstant.WP_U1.pHeight_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.pHeight_eq

/-- info: 'TSPConstant.WP_U1.sum_succ_sub_castSucc' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.sum_succ_sub_castSucc

/-- info: 'TSPConstant.WP_U1.sum_pHeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.sum_pHeight

/-- info: 'TSPConstant.WP_U1.survSet_eq_Ico' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.survSet_eq_Ico

/-- info: 'TSPConstant.WP_U1.survSet_eq_Ici' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.survSet_eq_Ici

/-- info: 'TSPConstant.WP_U1.gapSet_subset_Ici' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapSet_subset_Ici

/-- info: 'TSPConstant.WP_U1.gapSet_subset_Iio' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapSet_subset_Iio

/-- info: 'TSPConstant.WP_U1.gapSet_disjoint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapSet_disjoint

/-- info: 'TSPConstant.WP_U1.iUnion_gapSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.iUnion_gapSet

/-- info: 'TSPConstant.WP_U1.pGap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.pGap_pos

/-- info: 'TSPConstant.WP_U1.gapLaw_gapSet_ne_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapLaw_gapSet_ne_zero

/-- info: 'TSPConstant.WP_U1.sum_pGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.sum_pGap

/-- info: 'TSPConstant.WP_U1.sum_omega' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.sum_omega

/-- info: 'TSPConstant.WP_U1.moments_surv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.moments_surv

/-- info: 'TSPConstant.WP_U1.moments_surv_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.moments_surv_zero

/-- info: 'TSPConstant.kappaBar_isEdgeBound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kappaBar_isEdgeBound

/-- info: 'TSPConstant.IsEdgeBound.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.IsEdgeBound.mono

/-- info: 'TSPConstant.WP_U1.isProbabilityMeasure_gapClassLaw' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.isProbabilityMeasure_gapClassLaw

/-- info: 'TSPConstant.WP_U1.isProbabilityMeasure_heightClassLaw' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.isProbabilityMeasure_heightClassLaw

/-- info: 'TSPConstant.WP_U1.gapLaw_Ici_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapLaw_Ici_zero

/-- info: 'TSPConstant.WP_U1.gapLaw_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.gapLaw_eq_sum

/-- info: 'TSPConstant.WP_U1.heightSet_disjoint' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.heightSet_disjoint

/-- info: 'TSPConstant.WP_U1.iUnion_heightSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.iUnion_heightSet

/-- info: 'TSPConstant.WP_U1.heightLaw_eq_sum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.heightLaw_eq_sum

/-- info: 'TSPConstant.WP_U1.isProbabilityMeasure_heightLaw' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U1.isProbabilityMeasure_heightLaw
