/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Plane.Polar

/-!
# Axiom audit of WP-P7a

Every theorem and lemma of `TSPConstant/Prob/Plane/Polar.lean` (88 declarations: the frozen
theorem `TSPConstant.lintegral_rotScale`, the public facts for Lemma 6.3 and Proposition 6.5 and
the helpers in `TSPConstant.WP_P7a`) uses only `propext`, `Classical.choice` and `Quot.sound`. The
build fails if one of these lists changes.
-/

/-- info: 'TSPConstant.continuous_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.continuous_rot

/-- info: 'TSPConstant.measurable_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_rot

/-- info: 'TSPConstant.WP_P7a.cos_sq_add_neg_sin_sq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.cos_sq_add_neg_sin_sq

/-- info: 'TSPConstant.WP_P7a.rotL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.rotL_apply

/-- info: 'TSPConstant.WP_P7a.coe_rotL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.coe_rotL

/-- info: 'TSPConstant.WP_P7a.coe_rotE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.coe_rotE

/-- info: 'TSPConstant.WP_P7a.finrank_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.finrank_pt

/-- info: 'TSPConstant.WP_P7a.finrank_pts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.finrank_pts

/-- info: 'TSPConstant.WP_P7a.lintegral_eq_smul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.lintegral_eq_smul

/-- info: 'TSPConstant.WP_P7a.measurable_euclidDist_comp' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.measurable_euclidDist_comp

/-- info: 'TSPConstant.WP_P7a.lintegral_funUnique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.lintegral_funUnique

/-- info: 'TSPConstant.WP_P7a.measurable_vec2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.measurable_vec2

/-- info: 'TSPConstant.WP_P7a.smul_zero_pt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.smul_zero_pt

/-- info: 'TSPConstant.WP_P7a.Ip_integrand_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.Ip_integrand_nonneg

/-- info: 'TSPConstant.WP_P7a.exp_sub_exp_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7a.exp_sub_exp_nonneg

/-- info: 'TSPConstant.measurePreserving_rot' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurePreserving_rot

/-- info: 'TSPConstant.measurePreserving_rot_pi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurePreserving_rot_pi

/-- info: 'TSPConstant.lintegral_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_rotScale

/-- info: 'TSPConstant.sqDist_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sqDist_rot

/-- info: 'TSPConstant.euclidDist_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.euclidDist_rot

/-- info: 'TSPConstant.sqDist_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sqDist_smul

/-- info: 'TSPConstant.euclidDist_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.euclidDist_smul

/-- info: 'TSPConstant.euclidDist_reflect' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.euclidDist_reflect

/-- info: 'TSPConstant.rot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rot_zero

/-- info: 'TSPConstant.rot_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rot_one_zero

/-- info: 'TSPConstant.euclidDist_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.euclidDist_rotScale

/-- info: 'TSPConstant.euclidDist_rotScale_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.euclidDist_rotScale_zero

/-- info: 'TSPConstant.euclidDist_one_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.euclidDist_one_zero

/-- info: 'TSPConstant.lintegral_fin_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_fin_two

/-- info: 'TSPConstant.lintegral_rotScale_two' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_rotScale_two

/-- info: 'TSPConstant.measurableSet_sorted3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_sorted3

/-- info: 'TSPConstant.measurableSet_shapeS' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_shapeS

/-- info: 'TSPConstant.shapeS_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.shapeS_eq

/-- info: 'TSPConstant.rotScale_mem_sorted3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rotScale_mem_sorted3

/-- info: 'TSPConstant.setLIntegral_sorted3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.setLIntegral_sorted3

/-- info: 'TSPConstant.volume_sqDist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_sqDist_eq

/-- info: 'TSPConstant.volume_euclidSphere' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_euclidSphere

/-- info: 'TSPConstant.volume_snd_eq_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_snd_eq_zero

/-- info: 'TSPConstant.shapeS_pos_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.shapeS_pos_subset

/-- info: 'TSPConstant.shapeS_pos_ae_eq_shapeD' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.shapeS_pos_ae_eq_shapeD

/-- info: 'TSPConstant.volume_ties3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_ties3

/-- info: 'TSPConstant.measurePreserving_reflect' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurePreserving_reflect

/-- info: 'TSPConstant.setLIntegral_shapeS_abs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.setLIntegral_shapeS_abs

/-- info: 'TSPConstant.measurable_shape3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_shape3

/-- info: 'TSPConstant.shape3_rotScale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.shape3_rotScale

/-- info: 'TSPConstant.lintegral_sorted3_shape' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_sorted3_shape

/-- info: 'TSPConstant.volume_preimage_rot' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_preimage_rot

/-- info: 'TSPConstant.volume_preimage_smul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_preimage_smul

/-- info: 'TSPConstant.volume_preimage_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_preimage_rotScale

/-- info: 'TSPConstant.area_eq_rotScale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_eq_rotScale

/-- info: 'TSPConstant.preimage_rotScale_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.preimage_rotScale_cdisk

/-- info: 'TSPConstant.preimage_rotScale_annulus' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.preimage_rotScale_annulus

/-- info: 'TSPConstant.area_iUnion_cdisk_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_iUnion_cdisk_rotScale

/-- info: 'TSPConstant.volume_preimage_reflect' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_preimage_reflect

/-- info: 'TSPConstant.preimage_reflect_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.preimage_reflect_cdisk

/-- info: 'TSPConstant.preimage_reflect_annulus' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.preimage_reflect_annulus

/-- info: 'TSPConstant.area_iUnion_cdisk_reflect' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_iUnion_cdisk_reflect

/-- info: 'TSPConstant.rotScale_triV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rotScale_triV

/-- info: 'TSPConstant.triV_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.triV_reflect

/-- info: 'TSPConstant.side_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.side_reflect

/-- info: 'TSPConstant.unionArea_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.unionArea_rotScale

/-- info: 'TSPConstant.unionArea_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.unionArea_reflect

/-- info: 'TSPConstant.area_ring_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_ring_rotScale

/-- info: 'TSPConstant.area_ring_reflect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_ring_reflect

/-- info: 'TSPConstant.volume_cdisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_cdisk

/-- info: 'TSPConstant.area_cdisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_cdisk

/-- info: 'TSPConstant.volume_cdisk_ne_top' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_cdisk_ne_top

/-- info: 'TSPConstant.volume_iUnion_cdisk_ne_top' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_iUnion_cdisk_ne_top

/-- info: 'TSPConstant.area_iUnion_cdisk_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_iUnion_cdisk_pos

/-- info: 'TSPConstant.unionArea_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.unionArea_pos

/-- info: 'TSPConstant.longSide_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.longSide_pos

/-- info: 'TSPConstant.integrable_pow_mul_exp_neg_sq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.integrable_pow_mul_exp_neg_sq

/-- info: 'TSPConstant.integrableOn_Ip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.integrableOn_Ip

/-- info: 'TSPConstant.Ip_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_nonneg

/-- info: 'TSPConstant.lintegral_Ip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_Ip

/-- info: 'TSPConstant.lintegral_Ip_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_Ip_sub

/-- info: 'TSPConstant.lintegral_pow_mul_exp_eq_Ip' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_pow_mul_exp_eq_Ip

/-- info: 'TSPConstant.lintegral_pow_mul_exp_sub_eq_Ip' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_pow_mul_exp_sub_eq_Ip

/-- info: 'TSPConstant.Ip_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_le_of_le

/-- info: 'TSPConstant.Ip_le_of_le_r0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_le_of_le_r0

/-- info: 'TSPConstant.Ip_sub_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_sub_nonneg

/-- info: 'TSPConstant.Ip_add_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_add_two

/-- info: 'TSPConstant.Ip_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_two

/-- info: 'TSPConstant.Ip_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_zero

/-- info: 'TSPConstant.Ip_eq_upperGamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_eq_upperGamma

/-- info: 'TSPConstant.Ip_eq_rpow_mul_Ip_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_eq_rpow_mul_Ip_one

/-- info: 'TSPConstant.Ip_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ip_pos

/-- info: 'TSPConstant.lintegral_Ioi_affine' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_Ioi_affine
