/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.MCell
import TSPConstant.Geom.Union4
import TSPConstant.Geom.Union4.Tri
import TSPConstant.Cert.MbarSound
import TSPConstant.Cert.MbarSound.Fast

/-!
# Axiom audit of WP-N8

Acceptance check A3 of BLUEPRINT.md Section 7.1 for the theorems that WP-N8 proves in
`TSPConstant/Geom/MCell.lean` and `TSPConstant/Geom/Union4.lean`: the symmetry lemmas
`MCell.exists_swap` and `MCell.exists_reflect` (Proposition 8.32, paper:2375-2379), their
helpers, and the inclusion and exclusion identities `area_union2`, `area_union3`, `area_union4`;
and for the theorems of its continuation WP-N8b: Proposition 8.32 (`MCells_of_ranges`,
`TSPConstant/Cert/MbarSound.lean`, and its helper modules `TSPConstant/Cert/MbarSound/`, with
the `Float` form `WP_N8b.MCells_of_rangesFast`),
Lemma 8.31 (`mgrad`) and Lemma A.1 (`interIv_sound`, `TSPConstant/Geom/Union4/`). Every one uses
at most the three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and none uses
`sorryAx`. The library `TSPAudit` is not a default target.
-/

/-- info: 'TSPConstant.WP_N8.refl_refl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.refl_refl

/-- info: 'TSPConstant.WP_N8.euclidDist_refl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.euclidDist_refl

/-- info: 'TSPConstant.WP_N8.volume_preimage_refl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.volume_preimage_refl

/-- info: 'TSPConstant.WP_N8.area_preimage_refl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.area_preimage_refl

/-- info: 'TSPConstant.WP_N8.preimage_refl_cdisk'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.preimage_refl_cdisk

/-- info: 'TSPConstant.WP_N8.refl_origin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.refl_origin

/-- info: 'TSPConstant.WP_N8.refl_one'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.refl_one

/-- info: 'TSPConstant.WP_N8.set_permD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.set_permD

/-- info: 'TSPConstant.WP_N8.lim_permD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.lim_permD

/-- info: 'TSPConstant.WP_N8.alpha_permD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.alpha_permD

/-- info: 'TSPConstant.WP_N8.Ueps_permD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.Ueps_permD

/-- info: 'TSPConstant.WP_N8.permI_val'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.permI_val

/-- info: 'TSPConstant.WP_N8.Psi_eq_inner'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.Psi_eq_inner

/-- info: 'TSPConstant.WP_N8.inner_permD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.inner_permD

/-- info: 'TSPConstant.WP_N8.Psi_permD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.Psi_permD

/-- info: 'TSPConstant.WP_N8.set_reflD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.set_reflD

/-- info: 'TSPConstant.WP_N8.alpha_reflD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.alpha_reflD

/-- info: 'TSPConstant.WP_N8.Ueps_reflD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.Ueps_reflD

/-- info: 'TSPConstant.WP_N8.Psi_reflD'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.Psi_reflD

/-- info: 'TSPConstant.WP_N8.fin3_cases'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.fin3_cases

/-- info: 'TSPConstant.WP_N8.card3_swap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.card3_swap

/-- info: 'TSPConstant.WP_N8.admissible_swap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.admissible_swap

/-- info: 'TSPConstant.WP_N8.dist_refl_l0'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.dist_refl_l0

/-- info: 'TSPConstant.WP_N8.dist_refl_r0'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.dist_refl_r0

/-- info: 'TSPConstant.WP_N8.dist_refl_l1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.dist_refl_l1

/-- info: 'TSPConstant.WP_N8.dist_refl_r1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.dist_refl_r1

/-- info: 'TSPConstant.WP_N8.refl_surj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.refl_surj

/-- info: 'TSPConstant.WP_N8.cdisk_subset_refl_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.cdisk_subset_refl_iff

/-- info: 'TSPConstant.WP_N8.refl_cdisk_subset_iff'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.refl_cdisk_subset_iff

/-- info: 'TSPConstant.WP_N8.admissible_reflect'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.admissible_reflect

/-- info: 'TSPConstant.WP_N8.volume_hline'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.volume_hline

/-- info: 'TSPConstant.WP_N8.preimage_refl_sqr_subset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.preimage_refl_sqr_subset

/-- info: 'TSPConstant.WP_N8.area_sqr_inter_le_refl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.area_sqr_inter_le_refl

/-- info: 'TSPConstant.WP_N8.refl_mem_csqr'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.refl_mem_csqr

/-- info: 'TSPConstant.MCell.exists_swap'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.MCell.exists_swap

/-- info: 'TSPConstant.MCell.exists_reflect'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.MCell.exists_reflect

/-- info: 'TSPConstant.WP_N8.area_union2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.area_union2

/-- info: 'TSPConstant.WP_N8.area_union3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.area_union3

/-- info: 'TSPConstant.WP_N8.area_union4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.area_union4

/-- info: 'TSPConstant.WP_N8.area_union4_mem'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.area_union4_mem

/-- info: 'TSPConstant.WP_N8.area_union_of_subset'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.area_union_of_subset

/-- info: 'TSPConstant.WP_N8.volume_triSet_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.volume_triSet_eq

/-- info: 'TSPConstant.WP_N8.area_triSet_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8.area_triSet_eq

/-- info: 'TSPConstant.MCells_of_ranges'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.MCells_of_ranges

/-- info: 'TSPConstant.WP_N8b.mcells_of_ranges'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.mcells_of_ranges

/-- info: 'TSPConstant.WP_N8b.interIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.interIv_sound

/-- info: 'TSPConstant.WP_N8b.volume_eq_sum'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.volume_eq_sum

/-- info: 'TSPConstant.WP_N8b.capOK_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.capOK_sound

/-- info: 'TSPConstant.WP_N8b.certAll_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.certAll_sound

/-- info: 'TSPConstant.WP_N8b.mgrad'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.mgrad

/-- info: 'TSPConstant.WP_N8b.geo_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.geo_sound

/-- info: 'TSPConstant.WP_N8b.radii_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.radii_sound

/-- info: 'TSPConstant.WP_N8b.codeDisks_spec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.codeDisks_spec

/-- info: 'TSPConstant.WP_N8b.nIv_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.nIv_sound

/-- info: 'TSPConstant.WP_N8b.phiRec_lo'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.phiRec_lo

/-- info: 'TSPConstant.WP_N8b.phiRec_hi'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.phiRec_hi

/-- info: 'TSPConstant.WP_N8b.phiR_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.phiR_eq

/-- info: 'TSPConstant.WP_N8b.sumF_inner'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.sumF_inner

/-- info: 'TSPConstant.WP_N8b.cellVal_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.cellVal_sound

/-- info: 'TSPConstant.WP_N8b.cell_of_bin'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.cell_of_bin

/-- info: 'TSPConstant.WP_N8b.binLoop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.binLoop_sound

/-- info: 'TSPConstant.WP_N8b.levelLoop_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.levelLoop_sound

/-- info: 'TSPConstant.WP_N8b.etaD_disj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.etaD_disj

/-- info: 'TSPConstant.WP_N8b.pairVal_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.pairVal_sound

/-- info: 'TSPConstant.WP_N8b.sqr_disj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.sqr_disj

/-- info: 'TSPConstant.WP_N8b.mu_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.mu_le

/-- info: 'TSPConstant.WP_N8b.orbit_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.orbit_pos

/-- info: 'TSPConstant.WP_N8b.squares_pairwise'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.squares_pairwise

/-- info: 'TSPConstant.WP_N8b.tupR_pairwise'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.tupR_pairwise

/-- info: 'TSPConstant.WP_N8b.flat_disj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.flat_disj

/-- info: 'TSPConstant.WP_N8b.lo_rangeVal'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.lo_rangeVal

/-- info: 'TSPConstant.WP_N8b.MCells_of_rangesFast'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_N8b.MCells_of_rangesFast
