/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.TriCell.Basic
import TSPConstant.Geom.Ring.Area
import TSPConstant.Geom.Union3.Area
import TSPConstant.Geom.Union3.Cover
import TSPConstant.Geom.TriCell
import TSPConstant.Geom.Ring
import TSPConstant.Geom.Union3

/-!
# Axiom audit of WP-N3b

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N3b, the second part of
WP-N3, proves: the real facts of the helper modules `TSPConstant/Geom/TriCell/Basic.lean`,
`TSPConstant/Geom/Ring/Area.lean` (Lemma 6.6), `TSPConstant/Geom/Union3/Area.lean` (inclusion
and exclusion, caps, triangle and caps) and `TSPConstant/Geom/Union3/Cover.lean` (case (C) of
Lemma A.2), and the soundness of the code of
`TSPCheck/Geom/{TriCell,Ring,Union3}.lean` in `TSPConstant/Geom/{TriCell,Ring,Union3}.lean`. Every
one uses at most the three standard axioms `propext`, `Classical.choice`, `Quot.sound`
(`WP_N3b.addLo_flag` only `propext`), and none uses `sorryAx`. The library `TSPAudit` is not a
default target.
-/

/-- info: 'TSPConstant.WP_N3b.ptC_re'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.ptC_re

/-- info: 'TSPConstant.WP_N3b.ptC_im'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.ptC_im

/-- info: 'TSPConstant.WP_N3b.ptC_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.ptC_zero

/-- info: 'TSPConstant.WP_N3b.ptC_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.ptC_one

/-- info: 'TSPConstant.WP_N3b.norm_eq_sqrt'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.norm_eq_sqrt

/-- info: 'TSPConstant.WP_N3b.inner_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.inner_eq

/-- info: 'TSPConstant.WP_N3b.norm_ptC_sub'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.norm_ptC_sub

/-- info: 'TSPConstant.WP_N3b.abs_sub_le_max'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.abs_sub_le_max

/-- info: 'TSPConstant.WP_N3b.abs_euclidDist_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.abs_euclidDist_sub_le

/-- info: 'TSPConstant.WP_N3b.triAngle_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.triAngle_zero

/-- info: 'TSPConstant.WP_N3b.triAngle_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.triAngle_one

/-- info: 'TSPConstant.WP_N3b.triAngle_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.triAngle_two

/-- info: 'TSPConstant.WP_N3b.angle_le_arcsin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.angle_le_arcsin

/-- info: 'TSPConstant.WP_N3b.arcOmega_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.arcOmega_mono

/-- info: 'TSPConstant.WP_N3b.arcOmega_le_two_pi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.arcOmega_le_two_pi

/-- info: 'TSPConstant.WP_N3b.min_le_arcOmega'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.min_le_arcOmega

/-- info: 'TSPConstant.WP_N3b.abs_toIocMod_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.abs_toIocMod_le

/-- info: 'TSPConstant.WP_N3b.angle_exp_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.angle_exp_le

/-- info: 'TSPConstant.WP_N3b.angle_ofReal_mul_left'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.angle_ofReal_mul_left

/-- info: 'TSPConstant.WP_N3b.exists_cone_union'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.exists_cone_union

/-- info: 'TSPConstant.WP_N3b.area_sdiff_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_sdiff_eq

/-- info: 'TSPConstant.WP_N3b.annulus_eq_sdiff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.annulus_eq_sdiff

/-- info: 'TSPConstant.WP_N3b.volume_annulus_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.volume_annulus_ne_top

/-- info: 'TSPConstant.WP_N3b.area_annulus'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_annulus

/-- info: 'TSPConstant.WP_N3b.euclidNorm_rot'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.euclidNorm_rot

/-- info: 'TSPConstant.WP_N3b.euclidNorm_polar'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.euclidNorm_polar

/-- info: 'TSPConstant.WP_N3b.lintegral_Ioc_ofReal_id'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.lintegral_Ioc_ofReal_id

/-- info: 'TSPConstant.WP_N3b.area_annulus_inter_cone_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_annulus_inter_cone_le

/-- info: 'TSPConstant.WP_N3b.annulus_inter_cdisk_subset_cone'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.annulus_inter_cdisk_subset_cone

/-- info: 'TSPConstant.WP_N3b.ring_area_ge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.ring_area_ge

/-- info: 'TSPConstant.WP_N3b.area_union3_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_union3_eq

/-- info: 'TSPConstant.WP_N3b.measurableSet_capSet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.measurableSet_capSet

/-- info: 'TSPConstant.WP_N3b.volume_capSet_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.volume_capSet_ne_top

/-- info: 'TSPConstant.WP_N3b.capArea_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.capArea_eq

/-- info: 'TSPConstant.WP_N3b.capArea_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.capArea_nonneg

/-- info: 'TSPConstant.WP_N3b.capArea_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.capArea_mono

/-- info: 'TSPConstant.WP_N3b.area_cap_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_cap_eq

/-- info: 'TSPConstant.WP_N3b.volume_capSet_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.volume_capSet_eq

/-- info: 'TSPConstant.WP_N3b.det_linPair'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.det_linPair

/-- info: 'TSPConstant.WP_N3b.volume_triSet_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.volume_triSet_le

/-- info: 'TSPConstant.WP_N3b.volume_cdisk_sdiff_halfPlane_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.volume_cdisk_sdiff_halfPlane_le

/-- info: 'TSPConstant.WP_N3b.dist_pos_of_cross_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.dist_pos_of_cross_pos

/-- info: 'TSPConstant.WP_N3b.area_inter3_le_triCaps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_inter3_le_triCaps

/-- info: 'TSPConstant.WP_N3b.area_cdisk_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_cdisk_le

/-- info: 'TSPConstant.WP_N3b.area_union3_cdisk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_union3_cdisk

/-- info: 'TSPConstant.WP_N3b.area_inter3_le_lens'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_inter3_le_lens

/-- info: 'TSPConstant.WP_N3b.area_union3_le_sum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_union3_le_sum

/-- info: 'TSPConstant.WP_N3b.abs_toIocMod_le_two_pi_sub'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.abs_toIocMod_le_two_pi_sub

/-- info: 'TSPConstant.WP_N3b.angle_exp_one_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.angle_exp_one_eq

/-- info: 'TSPConstant.WP_N3b.angle_add_angle_add_angle_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.angle_add_angle_add_angle_le

/-- info: 'TSPConstant.WP_N3b.arc_cover'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.arc_cover

/-- info: 'TSPConstant.WP_N3b.inner_self_mul_I'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.inner_self_mul_I

/-- info: 'TSPConstant.WP_N3b.exists_common_dir'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.exists_common_dir

/-- info: 'TSPConstant.WP_N3b.norm_le_norm_add_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.norm_le_norm_add_smul

/-- info: 'TSPConstant.WP_N3b.cdisk_subset_of_circle'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.cdisk_subset_of_circle

/-- info: 'TSPConstant.WP_N3b.mem_cdisk_of_angle_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.mem_cdisk_of_angle_le

/-- info: 'TSPConstant.WP_N3b.cdisk_subset_of_caseC'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.cdisk_subset_of_caseC

/-- info: 'TSPConstant.WP_N3b.area_union2_cdisk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.area_union2_cdisk

/-- info: 'TSPConstant.TriCell.sqInD_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.sqInD_sound

/-- info: 'TSPConstant.TriCell.radius_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.radius_sound

/-- info: 'TSPConstant.TriCell.distIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.distIv_sound

/-- info: 'TSPConstant.TriCell.sideIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.sideIv_sound

/-- info: 'TSPConstant.TriCell.angleHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.angleHi_sound

/-- info: 'TSPConstant.TriCell.marginHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.marginHi_sound

/-- info: 'TSPConstant.TriCell.geoAt_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.geoAt_sound

/-- info: 'TSPConstant.TriCell.cell_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.cell_sound

/-- info: 'TSPConstant.TriCell.side_comm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.side_comm

/-- info: 'TSPConstant.TriCell.side_zero_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.TriCell.side_zero_one

/-- info: 'TSPConstant.Ring.psiHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ring.psiHi_sound

/-- info: 'TSPConstant.Ring.omegaIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ring.omegaIv_sound

/-- info: 'TSPConstant.Ring.arcThetaLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ring.arcThetaLo_sound

/-- info: 'TSPConstant.Ring.ringLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ring.ringLo_sound

/-- info: 'TSPConstant.Ring.stripRingLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ring.stripRingLo_sound

/-- info: 'TSPConstant.Ring.stripRingLo_triV'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Ring.stripRingLo_triV

/-- info: 'TSPConstant.Union3.distIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.distIv_sound

/-- info: 'TSPConstant.Union3.crossIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.crossIv_sound

/-- info: 'TSPConstant.Union3.diskHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.diskHi_sound

/-- info: 'TSPConstant.Union3.capHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.capHi_sound

/-- info: 'TSPConstant.Union3.lineDistIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.lineDistIv_sound

/-- info: 'TSPConstant.Union3.triCapsAt_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.triCapsAt_sound

/-- info: 'TSPConstant.Union3.triCapsHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.triCapsHi_sound

/-- info: 'TSPConstant.Union3.union3HiIE_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.union3HiIE_sound

/-- info: 'TSPConstant.Union3.phiLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.phiLo_sound

/-- info: 'TSPConstant.Union3.angleLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.angleLo_sound

/-- info: 'TSPConstant.WP_N3b.addLo_flag'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N3b.addLo_flag

/-- info: 'TSPConstant.Union3.caseC_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.caseC_sound

/-- info: 'TSPConstant.Union3.caseCHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.caseCHi_sound

/-- info: 'TSPConstant.Union3.union3Hi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.union3Hi_sound

/-- info: 'TSPConstant.Union3.union3Hi_triV'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Union3.union3Hi_triV
