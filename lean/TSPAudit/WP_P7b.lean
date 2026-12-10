/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Plane.Four

/-!
# Axiom audit of WP-P7b

Every theorem and lemma of `TSPConstant/Prob/Plane/Four.lean` (78 declarations: the public facts
for Lemma 8.41 and Proposition 8.30 and the helpers in `TSPConstant.WP_P7b`) uses only `propext`,
`Classical.choice` and `Quot.sound`. The build fails if one of these lists changes. Regenerate with
`python3 -I scratch/WP-P7b/gen_audit.py` from `lean/`.
-/

/-- info: 'TSPConstant.WP_P7b.insertNth_zero_vec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.insertNth_zero_vec

/-- info: 'TSPConstant.WP_P7b.insertNth_last_vec' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.insertNth_last_vec

/-- info: 'TSPConstant.WP_P7b.lintegral_fin_two_prod' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.lintegral_fin_two_prod

/-- info: 'TSPConstant.WP_P7b.lintegral_fin_three_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.lintegral_fin_three_split

/-- info: 'TSPConstant.WP_P7b.rotScale_vec2' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.rotScale_vec2

/-- info: 'TSPConstant.WP_P7b.lintegral_rotScale_three_at' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.lintegral_rotScale_three_at

/-- info: 'TSPConstant.WP_P7b.lintegral_swap3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.lintegral_swap3

/-- info: 'TSPConstant.WP_P7b.measurableSet_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.measurableSet_cdisk

/-- info: 'TSPConstant.WP_P7b.measurableSet_cdisk_pair' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.measurableSet_cdisk_pair

/-- info: 'TSPConstant.WP_P7b.null_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.null_fst

/-- info: 'TSPConstant.WP_P7b.null_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.null_snd

/-- info: 'TSPConstant.WP_P7b.null_of_snd_sections' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.null_of_snd_sections

/-- info: 'TSPConstant.WP_P7b.null_of_fst_sections' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.null_of_fst_sections

/-- info: 'TSPConstant.WP_P7b.volume_equidist' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.volume_equidist

/-- info: 'TSPConstant.WP_P7b.sphere'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.sphere'

/-- info: 'TSPConstant.WP_P7b.sphere_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.sphere_sub

/-- info: 'TSPConstant.WP_P7b.measurableSet_eq_dist' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.measurableSet_eq_dist

/-- info: 'TSPConstant.WP_P7b.IpBin_none'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.IpBin_none'

/-- info: 'TSPConstant.WP_P7b.IpBin_some'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.IpBin_some'

/-- info: 'TSPConstant.WP_P7b.IpBin_nonneg'' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P7b.IpBin_nonneg'

/-- info: 'TSPConstant.rot_zero_angle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rot_zero_angle

/-- info: 'TSPConstant.rot_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rot_smul

/-- info: 'TSPConstant.smul_rot_one_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.smul_rot_one_zero

/-- info: 'TSPConstant.rotScale_config4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rotScale_config4

/-- info: 'TSPConstant.rotScale_config3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rotScale_config3

/-- info: 'TSPConstant.measurable_cons_origin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_cons_origin

/-- info: 'TSPConstant.measurable_config4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_config4

/-- info: 'TSPConstant.measurable_config3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_config3

/-- info: 'TSPConstant.measurable_config4_rot' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_config4_rot

/-- info: 'TSPConstant.measurable_config3_rot' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_config3_rot

/-- info: 'TSPConstant.lintegral_fin_three' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_fin_three

/-- info: 'TSPConstant.lintegral_fin_three_last' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_fin_three_last

/-- info: 'TSPConstant.lintegral_rotScale_three' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_rotScale_three

/-- info: 'TSPConstant.lintegral_rotScale_three_last' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_rotScale_three_last

/-- info: 'TSPConstant.measurableSet_sorted4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_sorted4

/-- info: 'TSPConstant.measurableSet_shapeS4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_shapeS4

/-- info: 'TSPConstant.measurableSet_shapeD4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_shapeD4

/-- info: 'TSPConstant.rotScale_mem_sorted4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rotScale_mem_sorted4

/-- info: 'TSPConstant.shapeS4_subset_shapeD4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.shapeS4_subset_shapeD4

/-- info: 'TSPConstant.volume_fst_euclidSphere' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_fst_euclidSphere

/-- info: 'TSPConstant.volume_snd_euclidSphere' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_snd_euclidSphere

/-- info: 'TSPConstant.volume_euclidDist_pair_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_euclidDist_pair_eq

/-- info: 'TSPConstant.shapeS4_ae_eq_shapeD4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.shapeS4_ae_eq_shapeD4

/-- info: 'TSPConstant.setLIntegral_sorted4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.setLIntegral_sorted4

/-- info: 'TSPConstant.setLIntegral_sorted4_rot' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.setLIntegral_sorted4_rot

/-- info: 'TSPConstant.lintegral_sorted4_shape' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_sorted4_shape

/-- info: 'TSPConstant.le_setLIntegral_sorted4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_setLIntegral_sorted4

/-- info: 'TSPConstant.le_setLIntegral_sorted4_shape' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_setLIntegral_sorted4_shape

/-- info: 'TSPConstant.measurableSet_farLast3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_farLast3

/-- info: 'TSPConstant.measurableSet_ballPair' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_ballPair

/-- info: 'TSPConstant.rotScale_mem_farLast3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.rotScale_mem_farLast3

/-- info: 'TSPConstant.ball_ae_eq_cdisk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ball_ae_eq_cdisk

/-- info: 'TSPConstant.ballPair_ae_eq_cdisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ballPair_ae_eq_cdisk

/-- info: 'TSPConstant.setLIntegral_farLast3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.setLIntegral_farLast3

/-- info: 'TSPConstant.setLIntegral_farLast3_rot' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.setLIntegral_farLast3_rot

/-- info: 'TSPConstant.lintegral_farLast3_shape' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_farLast3_shape

/-- info: 'TSPConstant.le_setLIntegral_farLast3' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_setLIntegral_farLast3

/-- info: 'TSPConstant.le_setLIntegral_farLast3_shape' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_setLIntegral_farLast3_shape

/-- info: 'TSPConstant.le_lintegral_farLast3_level' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_lintegral_farLast3_level

/-- info: 'TSPConstant.setOf_bin_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.setOf_bin_none

/-- info: 'TSPConstant.setOf_bin_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.setOf_bin_some

/-- info: 'TSPConstant.measurableSet_setOf_bin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_setOf_bin

/-- info: 'TSPConstant.lintegral_IpBin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lintegral_IpBin

/-- info: 'TSPConstant.integrableOn_setOf_bin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.integrableOn_setOf_bin

/-- info: 'TSPConstant.integral_IpBin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.integral_IpBin

/-- info: 'TSPConstant.U4_rotScale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.U4_rotScale

/-- info: 'TSPConstant.U4_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.U4_rot

/-- info: 'TSPConstant.U4_smul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.U4_smul

/-- info: 'TSPConstant.U4_config4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.U4_config4

/-- info: 'TSPConstant.measurable_U4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_U4

/-- info: 'TSPConstant.pi_le_U4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pi_le_U4

/-- info: 'TSPConstant.chi4_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.chi4_congr

/-- info: 'TSPConstant.chi4_rot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.chi4_rot

/-- info: 'TSPConstant.distinct6_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.distinct6_congr

/-- info: 'TSPConstant.distinct6_rotScale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.distinct6_rotScale

/-- info: 'TSPConstant.distinct6_config4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.distinct6_config4

/-- info: 'TSPConstant.measurableSet_distinct6' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_distinct6

/-- info: 'TSPConstant.ae_distinct6_shape' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ae_distinct6_shape
