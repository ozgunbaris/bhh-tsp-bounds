/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.OKeefe.Geometry.DiskMeasure
import TSPConstant.OKeefe.Geometry.DiskIntersection
import TSPConstant.OKeefe.Geometry.ThreeDiskArea
import TSPConstant.OKeefe.Cert.ArithReal
import TSPConstant.OKeefe.Geometry.Bridge

/-!
# Axiom audit of WP1a

Every declaration of the four files that WP1a copied from O'Keefe's BHHBounds
(`OKeefe/Geometry/DiskMeasure`, `OKeefe/Geometry/DiskIntersection`,
`OKeefe/Geometry/ThreeDiskArea`, `OKeefe/Cert/ArithReal`; 68 declarations) and the bridge
lemma `TSPConstant.cdisk_eq_disk` of `OKeefe/Geometry/Bridge` use only `propext`,
`Classical.choice` and `Quot.sound`. The build fails if one of these lists changes.

WP1a wrote this audit as `lean_work/wp/WP1a_files/TSPAudit_WP1a.lean`; the integrator placed it
here on 2026-11-29 with the same 69 declarations and expected messages, wrapped at 100 characters
under `#guard_msgs (whitespace := lax)`.
-/

/-- info: 'BHHBounds.Geometry.volume_disk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_disk

/-- info: 'BHHBounds.Geometry.volume_disk_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_disk_one

/-- info: 'BHHBounds.Geometry.volume_openDisk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_openDisk

/-- info: 'BHHBounds.Geometry.volume_line_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_line_zero

/-- info: 'BHHBounds.Geometry.rotLinearEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.rotLinearEquiv

/-- info: 'BHHBounds.Geometry.rotLinearEquiv_sqDist' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.rotLinearEquiv_sqDist

/-- info: 'BHHBounds.Geometry.rotLinearEquiv_det' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.rotLinearEquiv_det

/-- info: 'BHHBounds.Geometry.measurePreserving_rotLinearEquiv' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.measurePreserving_rotLinearEquiv

/-- info: 'BHHBounds.Geometry.reflYLinearEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.reflYLinearEquiv

/-- info: 'BHHBounds.Geometry.measurePreserving_reflY' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.measurePreserving_reflY

/-- info: 'BHHBounds.Geometry.scaleLinearEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.scaleLinearEquiv

/-- info: 'BHHBounds.Geometry.scaleLinearEquiv_det' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.scaleLinearEquiv_det

/-- info: 'BHHBounds.Geometry.volume_preimage_scale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_preimage_scale

/-- info: 'BHHBounds.Geometry.volume_image_scale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_image_scale

/-- info: 'BHHBounds.Geometry.unionDiskArea_scale' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.unionDiskArea_scale

/-- info: 'BHHBounds.Geometry.lintegral_Ioo_neg_pi_pi_eq_Ioo_zero_two_pi' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.lintegral_Ioo_neg_pi_pi_eq_Ioo_zero_two_pi

/-- info: 'BHHBounds.Geometry.lintegral_polar_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.lintegral_polar_eq

/-- info: 'BHHBounds.Geometry.lintegral_radial_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.lintegral_radial_eq

/-- info: 'BHHBounds.Geometry.integral_radial_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.integral_radial_eq

/-- info: 'BHHBounds.Geometry.segArea' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.segArea

/-- info: 'BHHBounds.Geometry.segArea_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.segArea_one

/-- info: 'BHHBounds.Geometry.segArea_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.segArea_nonneg

/-- info: 'BHHBounds.Geometry.segArea_antitoneOn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.segArea_antitoneOn

/-- info: 'BHHBounds.Geometry.sqrt_one_sub_sq_le_tangent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.sqrt_one_sub_sq_le_tangent

/-- info: 'BHHBounds.Geometry.segArea_sub_le_midpoint' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.segArea_sub_le_midpoint

/-- info: 'BHHBounds.Geometry.segArea_sub_le_slope' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.segArea_sub_le_slope

/-- info: 'BHHBounds.Geometry.segArea_neg_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.segArea_neg_one

/-- info: 'BHHBounds.Geometry.segArea_le_pi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.segArea_le_pi

/-- info: 'BHHBounds.Geometry.volume_disk_cap_right' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_disk_cap_right

/-- info: 'BHHBounds.Geometry.diskInterArea' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.diskInterArea

/-- info: 'BHHBounds.Geometry.diskInterArea_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.diskInterArea_nonneg

/-- info: 'BHHBounds.Geometry.volume_disk_inter_axis' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_disk_inter_axis

/-- info: 'BHHBounds.Geometry.volume_disk_inter' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_disk_inter

/-- info: 'BHHBounds.Geometry.diskInterArea_antitone_d' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.diskInterArea_antitone_d

/-- info: 'BHHBounds.Geometry.diskInterArea_le_min_disk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.diskInterArea_le_min_disk

/-- info: 'BHHBounds.Geometry.volume_disk_sdiff_union_ge_circumdisk' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_disk_sdiff_union_ge_circumdisk

/-- info: 'BHHBounds.Geometry.volume_disk_sdiff_union_ge_unionBound' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_disk_sdiff_union_ge_unionBound

/-- info: 'BHHBounds.Geometry.quarterLens' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.quarterLens

/-- info: 'BHHBounds.Geometry.measurableSet_quarterLens' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.measurableSet_quarterLens

/-- info: 'BHHBounds.Geometry.quarterLens_norm_lt_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.quarterLens_norm_lt_one

/-- info: 'BHHBounds.Geometry.quarterLens_euclidNorm_lt_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.quarterLens_euclidNorm_lt_one

/-- info: 'BHHBounds.Geometry.quarterLens_euclidNorm_sub_lt_one' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.quarterLens_euclidNorm_sub_lt_one

/-- info: 'BHHBounds.Geometry.triCfg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.triCfg

/-- info: 'BHHBounds.Geometry.threeDiskArea' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.threeDiskArea

/-- info: 'BHHBounds.Geometry.chordArea' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.chordArea

/-- info: 'BHHBounds.Geometry.chordPoly6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.chordPoly6

/-- info: 'BHHBounds.Geometry.excessX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.excessX

/-- info: 'BHHBounds.Geometry.threeDiskAreaBound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.threeDiskAreaBound

/-- info: 'BHHBounds.Geometry.chordArea_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.chordArea_nonneg

/-- info: 'BHHBounds.Geometry.chordArea_monoOn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.chordArea_monoOn

/-- info: 'BHHBounds.Geometry.chordArea_concaveOn' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.chordArea_concaveOn

/-- info: 'BHHBounds.Geometry.sqrt_one_sub_le_poly6' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.sqrt_one_sub_le_poly6

/-- info: 'BHHBounds.Geometry.chordArea_le_poly6' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.chordArea_le_poly6

/-- info: 'BHHBounds.Geometry.dot2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.dot2

/-- info: 'BHHBounds.Geometry.volume_closedTriangle' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_closedTriangle

/-- info: 'BHHBounds.Geometry.volume_strip_two_disks' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_strip_two_disks

/-- info: 'BHHBounds.Geometry.no_bulge_nonlongest' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.no_bulge_nonlongest

/-- info: 'BHHBounds.Geometry.volume_strip_excess_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.volume_strip_excess_le

/-- info: 'BHHBounds.Geometry.excessX_eq_zero_of_corner' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.excessX_eq_zero_of_corner

/-- info: 'BHHBounds.Geometry.threeDiskArea_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.threeDiskArea_le

/-- info: 'BHHBounds.Geometry.threeDiskArea_scale_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Geometry.threeDiskArea_scale_le

/-- info: 'BHHBounds.Cert.int_ediv_le_real_div' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Cert.int_ediv_le_real_div

/-- info: 'BHHBounds.Cert.real_div_le_int_cdiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Cert.real_div_le_int_cdiv

/-- info: 'BHHBounds.Cert.exp_neg_taylor_lo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Cert.exp_neg_taylor_lo

/-- info: 'BHHBounds.Cert.exp_neg_taylor_hi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Cert.exp_neg_taylor_hi

/-- info: 'BHHBounds.Cert.integral_d_pos_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Cert.integral_d_pos_eq

/-- info: 'BHHBounds.Cert.cos_sin_taylor6' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Cert.cos_sin_taylor6

/-- info: 'BHHBounds.Cert.cos_sin_interval_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BHHBounds.Cert.cos_sin_interval_of_le

/-- info: 'TSPConstant.cdisk_eq_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.cdisk_eq_disk
