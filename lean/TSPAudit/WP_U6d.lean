/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.Forest

/-!
# Axiom audit of WP-U6d

Acceptance check A3 of BLUEPRINT.md Section 7.1 for `TSPConstant/Upper/Spur/Forest/Walk.lean`,
`TSPConstant/Upper/Spur/CouplingSpur.lean` and its helpers `CouplingSpur/{Strip,Walk,Finite}.lean`,
and the four theorems of `TSPConstant/Upper/Spur/Forest.lean`, among them the frozen Theorem 9.11
`expectedTourLength_div_sqrt_le_of_cert`. The theorems that use WP-U6s's interface
`WP_U6s.stripSpur_bound` or `WP_U6s.ae_stripGood`, `WP_U6s.ae_triGood` (statements in
`Upper/Spur/StripSpur.lean`, proved by WP-U6c) show `sorryAx` until WP-U6c replaces those
`sorry`; every other theorem depends at most on `propext`, `Classical.choice` and `Quot.sound`.
-/

/-- info: 'TSPConstant.WP_U6d.tourLength_le_cycleLen'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.tourLength_le_cycleLen'

/-- info: 'TSPConstant.WP_U6d.cycleLen_with_doubled_edges'' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.cycleLen_with_doubled_edges'

/-- info: 'TSPConstant.WP_U6d.iPoint_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.iPoint_fst

/-- info: 'TSPConstant.WP_U6d.iPoint_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.iPoint_snd

/-- info: 'TSPConstant.WP_U6d.iPoint_fst_mono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.iPoint_fst_mono

/-- info: 'TSPConstant.WP_U6d.iPoint_fst_strictMono' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.iPoint_fst_strictMono

/-- info: 'TSPConstant.WP_U6d.iPoint_fst_nonneg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.iPoint_fst_nonneg

/-- info: 'TSPConstant.WP_U6d.iPoint_fst_le_of_win' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.iPoint_fst_le_of_win

/-- info: 'TSPConstant.WP_U6d.lt_iPoint_fst_of_win' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.lt_iPoint_fst_of_win

/-- info: 'TSPConstant.WP_U6d.exists_nArr' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.exists_nArr

/-- info: 'TSPConstant.WP_U6d.nArr_eq_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.nArr_eq_iff

/-- info: 'TSPConstant.WP_U6d.nArr_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.nArr_eq

/-- info: 'TSPConstant.WP_U6d.measurable_nArr' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.measurable_nArr

/-- info: 'TSPConstant.WP_U6d.ae_mem_win' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.ae_mem_win

/-- info: 'TSPConstant.WP_U6d.lintegral_nArr' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.lintegral_nArr

/-- info: 'TSPConstant.WP_U6d.lintegral_nArr_cast' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.lintegral_nArr_cast

/-- info: 'TSPConstant.WP_U6d.lintegral_nArr_sub_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.lintegral_nArr_sub_le

/-- info: 'TSPConstant.WP_U6d.lintegral_nArr_lt_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.lintegral_nArr_lt_le

/-- info: 'TSPConstant.WP_U6d.back_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.back_le

/-- info: 'TSPConstant.WP_U6d.lintegral_abs_sub_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.lintegral_abs_sub_le

/-- info: 'TSPConstant.WP_U6d.lintegral_back_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.lintegral_back_le

/-- info: 'TSPConstant.WP_U6d.measurable_nbhd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.measurable_nbhd

/-- info: 'TSPConstant.WP_U6d.measurePreserving_nbhd' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.measurePreserving_nbhd

/-- info: 'TSPConstant.WP_U6d.ae_tri_win' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.ae_tri_win

/-- info: 'TSPConstant.WP_U6d.sum_len_le_split' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.sum_len_le_split

/-- info: 'TSPConstant.WP_U6d.lintegral_sum_len_le' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.lintegral_sum_len_le

/-- info: 'TSPConstant.WP_U6d.iArrPts_eq_uPt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.iArrPts_eq_uPt

/-- info: 'TSPConstant.WP_U6d.uPt_fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.uPt_fst

/-- info: 'TSPConstant.WP_U6d.euclidDist_aff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.euclidDist_aff

/-- info: 'TSPConstant.WP_U6d.listPathLen_map_aff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.listPathLen_map_aff

/-- info: 'TSPConstant.WP_U6d.aff_nbrPt_up' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.aff_nbrPt_up

/-- info: 'TSPConstant.WP_U6d.aff_nbrPt_down' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.aff_nbrPt_down

/-- info: 'TSPConstant.WP_U6d.uPt_snd_mem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.uPt_snd_mem

/-- info: 'TSPConstant.WP_U6d.uPt_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.uPt_inj

/-- info: 'TSPConstant.WP_U6d.mem_serpentineConcat' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.mem_serpentineConcat

/-- info: 'TSPConstant.WP_U6d.cycleLen_serpentine_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.cycleLen_serpentine_le

/-- info: 'TSPConstant.WP_U6d.tourLength_le_walk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.tourLength_le_walk

/-- info: 'TSPConstant.WP_U6d.listPathLen_range_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.listPathLen_range_le

/-- info: 'TSPConstant.WP_U6d.measurable_comp_nArr' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.measurable_comp_nArr

/-- info: 'TSPConstant.WP_U6d.ofReal_sum_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.ofReal_sum_le

/-- info: 'TSPConstant.WP_U6d.ofReal_div_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.ofReal_div_eq

/-- info: 'TSPConstant.WP_U6d.list_sum_map_div' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.list_sum_map_div

/-- info: 'TSPConstant.WP_U6d.ae_multi_good' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.ae_multi_good

/-- info: 'TSPConstant.WP_U6d.measurable_back' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.measurable_back

/-- info: 'TSPConstant.WP_U6d.nbhd_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.nbhd_fst

/-- info: 'TSPConstant.WP_U6d.measurable_sumLen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.measurable_sumLen

/-- info: 'TSPConstant.WP_U6d.measurable_costBound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.measurable_costBound

/-- info: 'TSPConstant.WP_U6d.ofReal_cost_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.ofReal_cost_le

/-- info: 'TSPConstant.WP_U6d.tourLength_le_cost' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.tourLength_le_cost

/-- info: 'TSPConstant.WP_U6d.lintegral_costBound_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.lintegral_costBound_le

/-- info: 'TSPConstant.WP_U6d.finite_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.finite_bound

/-- info: 'TSPConstant.WP_U6d.tail_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.tail_le

/-- info: 'TSPConstant.WP_U6d.sqrt_dev_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.sqrt_dev_le

/-- info: 'TSPConstant.WP_U6d.sb_div_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.sb_div_le

/-- info: 'TSPConstant.WP_U6d.dbd_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.dbd_le

/-- info: 'TSPConstant.WP_U6d.rhs_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.rhs_eq

/-- info: 'TSPConstant.WP_U6d.step_bound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.step_bound

/-- info: 'TSPConstant.WP_U6d.exists_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.exists_eps

/-- info: 'TSPConstant.WP_U6d.eventually_le_sqrt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.eventually_le_sqrt

/-- info: 'TSPConstant.WP_U6d.exists_strips' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.exists_strips

/-- info: 'TSPConstant.WP_U6d.weight_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.weight_ge

/-- info: 'TSPConstant.WP_U6d.final_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.final_le

/-- info: 'TSPConstant.WP_U6d.expectedTourLength_div_sqrt_le_of_cert'' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_U6d.expectedTourLength_div_sqrt_le_of_cert'

/-- info: 'TSPConstant.expectedTourLength_div_sqrt_le_of_cert' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.expectedTourLength_div_sqrt_le_of_cert

/-- info: 'TSPConstant.upper_of_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.upper_of_table

/-- info: 'TSPConstant.tourLength_le_cycleLen' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tourLength_le_cycleLen

/-- info: 'TSPConstant.cycleLen_with_doubled_edges' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.cycleLen_with_doubled_edges
