/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Lens

/-!
# Axiom audit of WP-N3a

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N3a, the first part of
WP-N3, proves: the real facts about the lens area in `TSPConstant/Geom/Lens/Area.lean` and the
soundness of the enclosures of `TSPCheck/Geom/Lens.lean` in `TSPConstant/Geom/Lens.lean`. Every
one uses at most the three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and none
uses `sorryAx`. The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N3a.cdisk_eq_empty'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.cdisk_eq_empty

/-- info: 'TSPConstant.WP_N3a.measurableSet_cdisk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.measurableSet_cdisk

/-- info: 'TSPConstant.WP_N3a.volume_cdisk_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.volume_cdisk_ne_top

/-- info: 'TSPConstant.WP_N3a.area_cdisk_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.area_cdisk_eq

/-- info: 'TSPConstant.WP_N3a.area_mono_of_subset_cdisk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.area_mono_of_subset_cdisk

/-- info: 'TSPConstant.WP_N3a.euclidDist_zero_axis'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.euclidDist_zero_axis

/-- info: 'TSPConstant.WP_N3a.euclidDist_axis_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.euclidDist_axis_zero

/-- info: 'TSPConstant.area_cdisk_inter_of_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_cdisk_inter_of_nonneg

/-- info: 'TSPConstant.lens_eq_diskInterArea'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_eq_diskInterArea

/-- info: 'TSPConstant.lens_of_neg_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_of_neg_left

/-- info: 'TSPConstant.lens_of_neg_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_of_neg_right

/-- info: 'TSPConstant.lens_of_nonpos_left'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_of_nonpos_left

/-- info: 'TSPConstant.lens_of_nonpos_right'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_of_nonpos_right

/-- info: 'TSPConstant.area_cdisk_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_cdisk_inter

/-- info: 'TSPConstant.lens_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_abs

/-- info: 'TSPConstant.lens_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_comm

/-- info: 'TSPConstant.lens_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_nonneg

/-- info: 'TSPConstant.lens_le_pi_mul_sq_left'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_le_pi_mul_sq_left

/-- info: 'TSPConstant.lens_le_pi_mul_sq_min'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_le_pi_mul_sq_min

/-- info: 'TSPConstant.lens_of_add_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_of_add_le

/-- info: 'TSPConstant.lens_of_le_abs_sub'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_of_le_abs_sub

/-- info: 'TSPConstant.segArea_eq_arccos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.segArea_eq_arccos

/-- info: 'TSPConstant.WP_N3a.one_sub_sq_cos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.one_sub_sq_cos

/-- info: 'TSPConstant.WP_N3a.sq_mul_cos_mul_sqrt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.sq_mul_cos_mul_sqrt

/-- info: 'TSPConstant.lens_eq_lensArccos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_eq_lensArccos

/-- info: 'TSPConstant.lens_eq_lensClamp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_eq_lensClamp

/-- info: 'TSPConstant.lens_mono_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_mono_left

/-- info: 'TSPConstant.lens_mono_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_mono_right

/-- info: 'TSPConstant.lens_anti_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_anti_abs

/-- info: 'TSPConstant.lens_monotone_left'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_monotone_left

/-- info: 'TSPConstant.lens_monotone_right'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_monotone_right

/-- info: 'TSPConstant.lens_antitoneOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_antitoneOn

/-- info: 'TSPConstant.lens_le_lens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_le_lens

/-- info: 'TSPConstant.area_cdisk_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_cdisk_sdiff

/-- info: 'TSPConstant.lens_sdiff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_sdiff_le

/-- info: 'TSPConstant.area_cdisk_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.area_cdisk_union

/-- info: 'TSPConstant.lens_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.lens_union_le

/-- info: 'TSPConstant.WP_N3a.abs_max_zero_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3a.abs_max_zero_le

/-- info: 'TSPConstant.Lens.piIv_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.piIv_sound

/-- info: 'TSPConstant.Lens.acosIv_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.acosIv_sound

/-- info: 'TSPConstant.Lens.ptIv_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.ptIv_sound

/-- info: 'TSPConstant.Lens.capIv_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.capIv_sound

/-- info: 'TSPConstant.Lens.formIv_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.formIv_sound

/-- info: 'TSPConstant.Lens.lensSide_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.lensSide_sound

/-- info: 'TSPConstant.Lens.lensIv_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.lensIv_sound

/-- info: 'TSPConstant.Lens.lensLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.lensLo_sound

/-- info: 'TSPConstant.Lens.lensHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.lensHi_sound

/-- info: 'TSPConstant.Lens.diffLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.diffLo_sound

/-- info: 'TSPConstant.Lens.diffHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.diffHi_sound

/-- info: 'TSPConstant.Lens.unionLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.unionLo_sound

/-- info: 'TSPConstant.Lens.unionHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Lens.unionHi_sound
