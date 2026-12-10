/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Group4Rule
import TSPConstant.Geom.Group4
import TSPConstant.Cert.WSound

/-!
# Axiom audit of WP-N9

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N9 proves in
`TSPConstant/Geom/Group4Rule.lean`, `TSPConstant/Geom/Group4.lean` and
`TSPConstant/Cert/WSound.lean`. No entry lists `sorryAx`: the facts of `Limit/GroupFacts` that
the proofs use are proved by WP-T8. The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N9.card_erase_erase'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.card_erase_erase

/-- info: 'TSPConstant.WP_N9.rank_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.rank_le

/-- info: 'TSPConstant.WP_N9.nearest3_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.nearest3_eq

/-- info: 'TSPConstant.WP_N9.nearest2_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.nearest2_eq

/-- info: 'TSPConstant.WP_N9.fam_cases'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.fam_cases

/-- info: 'TSPConstant.WP_N9.dist_comm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_comm

/-- info: 'TSPConstant.WP_N9.dist_ne'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_ne

/-- info: 'TSPConstant.WP_N9.erase_nonempty'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.erase_nonempty

/-- info: 'TSPConstant.WP_N9.third_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.third_eq

/-- info: 'TSPConstant.WP_N9.dm_symm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dm_symm

/-- info: 'TSPConstant.WP_N9.wPair_symm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.wPair_symm

/-- info: 'TSPConstant.WP_N9.pidx_spec'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.pidx_spec

/-- info: 'TSPConstant.WP_N9.w_pidx'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.w_pidx

/-- info: 'TSPConstant.WP_N9.path_code' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.path_code

/-- info: 'TSPConstant.WP_N9.pathMin_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.pathMin_eq

/-- info: 'TSPConstant.WP_N9.minExcess_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.minExcess_le

/-- info: 'TSPConstant.WP_N9.famPlus_sub'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.famPlus_sub

/-- info: 'TSPConstant.WP_N9.lo_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_self

/-- info: 'TSPConstant.WP_N9.hi_self_of_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hi_self_of_lo

/-- info: 'TSPConstant.WP_N9.hi_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hi_self

/-- info: 'TSPConstant.WP_N9.lo_posLo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_posLo

/-- info: 'TSPConstant.WP_N9.hi_posHi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hi_posHi

/-- info: 'TSPConstant.WP_N9.lo_minLo2_left'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_minLo2_left

/-- info: 'TSPConstant.WP_N9.lo_minLo2_right'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_minLo2_right

/-- info: 'TSPConstant.WP_N9.hi_maxHi2_left'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hi_maxHi2_left

/-- info: 'TSPConstant.WP_N9.hi_maxHi2_right'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hi_maxHi2_right

/-- info: 'TSPConstant.WP_N9.lo_minLoL'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_minLoL

/-- info: 'TSPConstant.WP_N9.lo_maxLoL'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_maxLoL

/-- info: 'TSPConstant.WP_N9.hi_maxHiF'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hi_maxHiF

/-- info: 'TSPConstant.WP_N9.lo_sumLoL'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_sumLoL

/-- info: 'TSPConstant.WP_N9.lo_sumLoN'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_sumLoN

/-- info: 'TSPConstant.WP_N9.degTerm_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.degTerm_le

/-- info: 'TSPConstant.WP_N9.deg_code'
depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.deg_code

/-- info: 'TSPConstant.WP_N9.degTerm_le_pair'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.degTerm_le_pair

/-- info: 'TSPConstant.WP_N9.sum_tset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.sum_tset

/-- info: 'TSPConstant.WP_N9.famSum_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.famSum_le

/-- info: 'TSPConstant.WP_N9.cost_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cost_one

/-- info: 'TSPConstant.WP_N9.cost_two'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cost_two

/-- info: 'TSPConstant.WP_N9.paths_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.paths_ok

/-- info: 'TSPConstant.WP_N9.paths_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.paths_eq

/-- info: 'TSPConstant.WP_N9.Six.get_ok'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.Six.get_ok

/-- info: 'TSPConstant.WP_N9.cost_hi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cost_hi

/-- info: 'TSPConstant.WP_N9.pathY_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.pathY_lo

/-- info: 'TSPConstant.WP_N9.mem_tSets'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.mem_tSets

/-- info: 'TSPConstant.WP_N9.lo_minLoL_map'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_minLoL_map

/-- info: 'TSPConstant.WP_N9.hi_foldl_minHi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hi_foldl_minHi

/-- info: 'TSPConstant.WP_N9.degPairs_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.degPairs_eq

/-- info: 'TSPConstant.WP_N9.degHi_hi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.degHi_hi

/-- info: 'TSPConstant.WP_N9.core_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.core_lo

/-- info: 'TSPConstant.WP_N9.fineL_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.fineL_sound

/-- info: 'TSPConstant.WP_N9.absMin_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.absMin_sq_le

/-- info: 'TSPConstant.WP_N9.sq_le_absMax_sq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.sq_le_absMax_sq

/-- info: 'TSPConstant.WP_N9.box_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.box_bounds

/-- info: 'TSPConstant.WP_N9.lo_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_one

/-- info: 'TSPConstant.WP_N9.hi_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hi_one

/-- info: 'TSPConstant.WP_N9.aUnit_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.aUnit_sound

/-- info: 'TSPConstant.WP_N9.aVZ_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.aVZ_sound

/-- info: 'TSPConstant.WP_N9.euclidDist_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.euclidDist_smul

/-- info: 'TSPConstant.WP_N9.spts_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.spts_eq

/-- info: 'TSPConstant.WP_N9.dm_spts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dm_spts

/-- info: 'TSPConstant.WP_N9.third_smul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.third_smul

/-- info: 'TSPConstant.WP_N9.W6_spts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.W6_spts

/-- info: 'TSPConstant.WP_N9.dist_self'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_self

/-- info: 'TSPConstant.WP_N9.dist_o_e'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_o_e

/-- info: 'TSPConstant.WP_N9.dm_shp_01'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dm_shp_01

/-- info: 'TSPConstant.WP_N9.shp_max'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.shp_max

/-- info: 'TSPConstant.WP_N9.third_shp_unit'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.third_shp_unit

/-- info: 'TSPConstant.WP_N9.distinct6_spts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.distinct6_spts

/-- info: 'TSPConstant.WP_N9.spts_max'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.spts_max

/-- info: 'TSPConstant.WP_N9.box_dist'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.box_dist

/-- info: 'TSPConstant.WP_N9.sq_coord'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.sq_coord

/-- info: 'TSPConstant.WP_N9.min_cast_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.min_cast_le

/-- info: 'TSPConstant.WP_N9.sq_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.sq_le_one

/-- info: 'TSPConstant.WP_N9.dists_ok'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dists_ok

/-- info: 'TSPConstant.WP_N9.lamLo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lamLo_sound

/-- info: 'TSPConstant.WP_N9.lamHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lamHi_sound

/-- info: 'TSPConstant.WP_N9.excl_false'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.excl_false

/-- info: 'TSPConstant.WP_N9.dm_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dm_nonneg

/-- info: 'TSPConstant.WP_N9.far_v'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.far_v

/-- info: 'TSPConstant.WP_N9.far_z'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.far_z

/-- info: 'TSPConstant.WP_N9.le_third4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.le_third4

/-- info: 'TSPConstant.WP_N9.aBounds_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.aBounds_sound

/-- info: 'TSPConstant.WP_N9.fineRec_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.fineRec_sound

/-- info: 'TSPConstant.WP_N9.sum_setIntegral_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.sum_setIntegral_le

/-- info: 'TSPConstant.WP_N9.bins_integral'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.bins_integral

/-- info: 'TSPConstant.WP_N9.bin_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.bin_lower

/-- info: 'TSPConstant.WP_N9.hsq_subset_sq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hsq_subset_sq

/-- info: 'TSPConstant.WP_N9.hcell_subset_ccell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hcell_subset_ccell

/-- info: 'TSPConstant.WP_N9.measurableSet_hcell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.measurableSet_hcell

/-- info: 'TSPConstant.WP_N9.measurableSet_ccell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.measurableSet_ccell

/-- info: 'TSPConstant.WP_N9.Ico_disjoint_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.Ico_disjoint_of_ne

/-- info: 'TSPConstant.WP_N9.hcell_disjoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hcell_disjoint

/-- info: 'TSPConstant.WP_N9.volume_hcell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.volume_hcell

/-- info: 'TSPConstant.WP_N9.sq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.sq_sub

/-- info: 'TSPConstant.WP_N9.ccell_subset_D4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.ccell_subset_D4

/-- info: 'TSPConstant.WP_N9.measurable_dist_fst'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.measurable_dist_fst

/-- info: 'TSPConstant.WP_N9.measurable_dist_snd'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.measurable_dist_snd

/-- info: 'TSPConstant.WP_N9.measurable_dist_12'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.measurable_dist_12

/-- info: 'TSPConstant.WP_N9.measurableSet_shapeD4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.measurableSet_shapeD4

/-- info: 'TSPConstant.WP_N9.sum2_setIntegral_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.sum2_setIntegral_le

/-- info: 'TSPConstant.WP_N9.natSum_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.natSum_eq

/-- info: 'TSPConstant.WP_N9.list_range_sum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.list_range_sum

/-- info: 'TSPConstant.WP_N9.list_flatMap_sum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.list_flatMap_sum

/-- info: 'TSPConstant.WP_N9.list_filterMap_sum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.list_filterMap_sum

/-- info: 'TSPConstant.WP_N9.list_sum_comm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.list_sum_comm

/-- info: 'TSPConstant.WP_N9.W_def_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.W_def_eq

/-- info: 'TSPConstant.WP_N9.valF_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.valF_nonneg

/-- info: 'TSPConstant.WP_N9.lo_valF'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_valF

/-- info: 'TSPConstant.WP_N9.valF_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.valF_le

/-- info: 'TSPConstant.WP_N9.list_sum_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.list_sum_nonneg

/-- info: 'TSPConstant.WP_N9.cellTarget_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cellTarget_nonneg

/-- info: 'TSPConstant.WP_N9.lo_nat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lo_nat

/-- info: 'TSPConstant.WP_N9.cellSum_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cellSum_lo

/-- info: 'TSPConstant.WP_N9.mkBins_mem'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.mkBins_mem

/-- info: 'TSPConstant.WP_N9.U4_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.U4_pos

/-- info: 'TSPConstant.WP_N9.U4_shp_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.U4_shp_pos

/-- info: 'TSPConstant.WP_N9.gR_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.gR_lower

/-- info: 'TSPConstant.WP_N9.hsq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hsq_sub

/-- info: 'TSPConstant.WP_N9.hsq_disjoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.hsq_disjoint

/-- info: 'TSPConstant.WP_N9.gR_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.gR_nonneg

/-- info: 'TSPConstant.WP_N9.gR_integrable'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.gR_integrable

/-- info: 'TSPConstant.WP_N9.ae_distinct6'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.ae_distinct6

/-- info: 'TSPConstant.WP_N9.fineRec_nu'
depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.fineRec_nu

/-- info: 'TSPConstant.WP_N9.subcell_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.subcell_lower

/-- info: 'TSPConstant.WP_N9.fine_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.fine_lower

/-- info: 'TSPConstant.WP_N9.cell_lower'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cell_lower

/-- info: 'TSPConstant.WP_N9.refl1_mp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.refl1_mp

/-- info: 'TSPConstant.WP_N9.dist_refl1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_refl1

/-- info: 'TSPConstant.WP_N9.preimage_refl1_cdisk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.preimage_refl1_cdisk

/-- info: 'TSPConstant.WP_N9.area_union3_refl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.area_union3_refl

/-- info: 'TSPConstant.WP_N9.area_mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.area_mono

/-- info: 'TSPConstant.WP_N9.vol_union2_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.vol_union2_ne_top

/-- info: 'TSPConstant.WP_N9.vol_union3_ne_top'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.vol_union3_ne_top

/-- info: 'TSPConstant.WP_N9.u3Hi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.u3Hi_sound

/-- info: 'TSPConstant.WP_N9.area_union_add_inter'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.area_union_add_inter

/-- info: 'TSPConstant.WP_N9.area_union_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.area_union_le

/-- info: 'TSPConstant.WP_N9.centre_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.centre_sound

/-- info: 'TSPConstant.WP_N9.dist_centre'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_centre

/-- info: 'TSPConstant.WP_N9.distHi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.distHi

/-- info: 'TSPConstant.WP_N9.distHi0'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.distHi0

/-- info: 'TSPConstant.WP_N9.distHi1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.distHi1

/-- info: 'TSPConstant.WP_N9.lensMax_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.lensMax_lo

/-- info: 'TSPConstant.WP_N9.U4_subset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.U4_subset

/-- info: 'TSPConstant.WP_N9.areaHi_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.areaHi_sound

/-- info: 'TSPConstant.WP_N9.chi4_eq_F'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.chi4_eq_F

/-- info: 'TSPConstant.WP_N9.chi4_isom'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.chi4_isom

/-- info: 'TSPConstant.WP_N9.preimage_cdisk_isom'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.preimage_cdisk_isom

/-- info: 'TSPConstant.WP_N9.U4_isom'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.U4_isom

/-- info: 'TSPConstant.WP_N9.U4_perm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.U4_perm

/-- info: 'TSPConstant.WP_N9.refl1_inv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.refl1_inv

/-- info: 'TSPConstant.WP_N9.refl2_inv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.refl2_inv

/-- info: 'TSPConstant.WP_N9.dist_refl2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_refl2

/-- info: 'TSPConstant.WP_N9.refl2_mp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.refl2_mp

/-- info: 'TSPConstant.WP_N9.dist_refl2r'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_refl2r

/-- info: 'TSPConstant.WP_N9.shp_G1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.shp_G1

/-- info: 'TSPConstant.WP_N9.spts_G1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.spts_G1

/-- info: 'TSPConstant.WP_N9.shp_G2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.shp_G2

/-- info: 'TSPConstant.WP_N9.spts_G2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.spts_G2

/-- info: 'TSPConstant.WP_N9.shp_G3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.shp_G3

/-- info: 'TSPConstant.WP_N9.spts_G3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.spts_G3

/-- info: 'TSPConstant.WP_N9.gR_congr'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.gR_congr

/-- info: 'TSPConstant.WP_N9.gR_G1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.gR_G1

/-- info: 'TSPConstant.WP_N9.gR_G2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.gR_G2

/-- info: 'TSPConstant.WP_N9.gR_G3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.gR_G3

/-- info: 'TSPConstant.WP_N9.measurable_refl1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.measurable_refl1

/-- info: 'TSPConstant.WP_N9.measurable_refl2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.measurable_refl2

/-- info: 'TSPConstant.WP_N9.G1_emb'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.G1_emb

/-- info: 'TSPConstant.WP_N9.G2_emb'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.G2_emb

/-- info: 'TSPConstant.WP_N9.G3_emb'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.G3_emb

/-- info: 'TSPConstant.WP_N9.G1_mp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.G1_mp

/-- info: 'TSPConstant.WP_N9.G2_mp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.G2_mp

/-- info: 'TSPConstant.WP_N9.G3_mp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.G3_mp

/-- info: 'TSPConstant.WP_N9.dist_refl1_o'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_refl1_o

/-- info: 'TSPConstant.WP_N9.dist_refl1_e'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_refl1_e

/-- info: 'TSPConstant.WP_N9.dist_refl2_o'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_refl2_o

/-- info: 'TSPConstant.WP_N9.dist_refl2_e'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.dist_refl2_e

/-- info: 'TSPConstant.WP_N9.D4_G1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.D4_G1

/-- info: 'TSPConstant.WP_N9.D4_G2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.D4_G2

/-- info: 'TSPConstant.WP_N9.D4_G3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.D4_G3

/-- info: 'TSPConstant.WP_N9.int_G'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.int_G

/-- info: 'TSPConstant.WP_N9.sq_flip1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.sq_flip1

/-- info: 'TSPConstant.WP_N9.sq_flip2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.sq_flip2

/-- info: 'TSPConstant.WP_N9.cell_flip1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cell_flip1

/-- info: 'TSPConstant.WP_N9.cell_swap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cell_swap

/-- info: 'TSPConstant.WP_N9.cell_flip2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cell_flip2

/-- info: 'TSPConstant.WP_N9.measurableSet_cellOf'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.measurableSet_cellOf

/-- info: 'TSPConstant.WP_N9.cellInt_img'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cellInt_img

/-- info: 'TSPConstant.WP_N9.img_invol'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.img_invol

/-- info: 'TSPConstant.WP_N9.img_comp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.img_comp

/-- info: 'TSPConstant.WP_N9.keyLe_antisymm'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.keyLe_antisymm

/-- info: 'TSPConstant.WP_N9.mem_orb'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.mem_orb

/-- info: 'TSPConstant.WP_N9.countNew_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.countNew_eq

/-- info: 'TSPConstant.WP_N9.mult_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.mult_eq

/-- info: 'TSPConstant.WP_N9.orb_disjoint'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.orb_disjoint

/-- info: 'TSPConstant.WP_N9.cellOf_ae_hcell'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cellOf_ae_hcell

/-- info: 'TSPConstant.WP_N9.orbit_sum_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.orbit_sum_le

/-- info: 'TSPConstant.WP_N9.condTU_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.condTU_eq

/-- info: 'TSPConstant.WP_N9.vsT_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.vsT_nonneg

/-- info: 'TSPConstant.WP_N9.vsquare_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.vsquare_lo

/-- info: 'TSPConstant.WP_N9.cellTU_inj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.cellTU_inj

/-- info: 'TSPConstant.WP_N9.shards_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N9.shards_le

/-- info: 'TSPConstant.W_def_ge_of_ranges'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.W_def_ge_of_ranges
