/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Gap

/-!
# Axiom audit of WP-T6

Every theorem of `TSPConstant/Terms/Gap.lean` and of its helper modules
`TSPConstant/Terms/Gap/{Combine,Radial,Ring,Mean,Upper}.lean` (92 theorems, among them the frozen
`le_liminf_gapSum`, Lemma 8.21, Proposition 8.24 and (8.15)) uses only `propext`,
`Classical.choice` and `Quot.sound`, or fewer. The build fails if one of these lists changes
(BLUEPRINT.md Section 7.1, check A3).
-/

/-- info: 'TSPConstant.WP_T6.ofReal_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.ofReal_sum_le

/-- info: 'TSPConstant.WP_T6.le_liminf_of_parts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.le_liminf_of_parts

/-- info: 'TSPConstant.WP_T6.sum_box_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.sum_box_le

/-- info: 'TSPConstant.WP_T6.dξ_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.dξ_pos

/-- info: 'TSPConstant.WP_T6.pathwise_point' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.pathwise_point

/-- info: 'TSPConstant.WP_T6.poiTail_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.poiTail_nonneg

/-- info: 'TSPConstant.WP_T6.continuous_poiTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.continuous_poiTail

/-- info: 'TSPConstant.WP_T6.lintegral_Ioo_two_pi_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.lintegral_Ioo_two_pi_mul

/-- info: 'TSPConstant.WP_T6.lintegral_tail_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.lintegral_tail_le

/-- info: 'TSPConstant.WP_T6.torDist_pos' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.torDist_pos

/-- info: 'TSPConstant.WP_T6.volume_singleton_circle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.volume_singleton_circle

/-- info: 'TSPConstant.WP_T6.volume_singleton_tor' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.volume_singleton_tor

/-- info: 'TSPConstant.WP_T6.torPi_exists_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.torPi_exists_eq

/-- info: 'TSPConstant.WP_T6.marked_eq_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.marked_eq_of_ne

/-- info: 'TSPConstant.WP_T6.marked_free' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.marked_free

/-- info: 'TSPConstant.WP_T6.marked_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.marked_one

/-- info: 'TSPConstant.WP_T6.stdTuple_zero_ne_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.stdTuple_zero_ne_one

/-- info: 'TSPConstant.WP_T6.Dn_row_zero_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Dn_row_zero_eq

/-- info: 'TSPConstant.WP_T6.Dn_row_one_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Dn_row_one_le

/-- info: 'TSPConstant.WP_T6.Dn_one_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Dn_one_zero

/-- info: 'TSPConstant.WP_T6.le_mult_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.le_mult_iff

/-- info: 'TSPConstant.WP_T6.le_mult_congr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.le_mult_congr

/-- info: 'TSPConstant.WP_T6.exists_bin' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.exists_bin

/-- info: 'TSPConstant.WP_T6.kth_le_congr_row' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.kth_le_congr_row

/-- info: 'TSPConstant.WP_T6.mem_box_of_congr' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.mem_box_of_congr

/-- info: 'TSPConstant.WP_T6.tau_lt_of' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.tau_lt_of

/-- info: 'TSPConstant.WP_T6.ring_event' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.ring_event

/-- info: 'TSPConstant.WP_T6.measurable_trip' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_trip

/-- info: 'TSPConstant.WP_T6.measurableSet_box' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurableSet_box

/-- info: 'TSPConstant.WP_T6.measurableSet_cell' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurableSet_cell

/-- info: 'TSPConstant.WP_T6.measurableSet_cellGap' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurableSet_cellGap

/-- info: 'TSPConstant.WP_T6.trip_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.trip_Dn_comp_perm

/-- info: 'TSPConstant.WP_T6.Gf_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Gf_perm

/-- info: 'TSPConstant.WP_T6.Gf_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Gf_trans

/-- info: 'TSPConstant.WP_T6.Gf_meas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Gf_meas

/-- info: 'TSPConstant.WP_T6.Ff_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Ff_perm

/-- info: 'TSPConstant.WP_T6.Ff_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Ff_trans

/-- info: 'TSPConstant.WP_T6.Ff_meas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Ff_meas

/-- info: 'TSPConstant.WP_T6.sum_tuple_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.sum_tuple_zero

/-- info: 'TSPConstant.WP_T6.sum_tuple_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.sum_tuple_one

/-- info: 'TSPConstant.WP_T6.indicator_one_eq_ofReal' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.indicator_one_eq_ofReal

/-- info: 'TSPConstant.WP_T6.sum_Gf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.sum_Gf

/-- info: 'TSPConstant.WP_T6.sum_Ff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.sum_Ff

/-- info: 'TSPConstant.WP_T6.measurable_sum_Gf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_sum_Gf

/-- info: 'TSPConstant.WP_T6.measurable_sum_Ff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_sum_Ff

/-- info: 'TSPConstant.WP_T6.ennreal_ineq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.ennreal_ineq

/-- info: 'TSPConstant.WP_T6.perPoint_ineq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.perPoint_ineq

/-- info: 'TSPConstant.WP_T6.lintegral_indicator_comp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.lintegral_indicator_comp

/-- info: 'TSPConstant.WP_T6.le_liminf_Pn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.le_liminf_Pn

/-- info: 'TSPConstant.WP_T6.euclidNorm_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.euclidNorm_smul

/-- info: 'TSPConstant.WP_T6.euclidDist_smul_self' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.euclidDist_smul_self

/-- info: 'TSPConstant.WP_T6.abs_fst_le_euclidNorm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.abs_fst_le_euclidNorm

/-- info: 'TSPConstant.WP_T6.abs_snd_le_euclidNorm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.abs_snd_le_euclidNorm

/-- info: 'TSPConstant.WP_T6.euclidNorm_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.euclidNorm_nonneg

/-- info: 'TSPConstant.WP_T6.measurable_euclidNorm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_euclidNorm

/-- info: 'TSPConstant.WP_T6.measurable_norm0' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_norm0

/-- info: 'TSPConstant.WP_T6.eventually_ball_sub_cubeQ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.eventually_ball_sub_cubeQ

/-- info: 'TSPConstant.WP_T6.measurable_moved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_moved

/-- info: 'TSPConstant.WP_T6.euclidNorm_moved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.euclidNorm_moved

/-- info: 'TSPConstant.WP_T6.euclidDist_moved' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.euclidDist_moved

/-- info: 'TSPConstant.WP_T6.measurableSet_cellTail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurableSet_cellTail

/-- info: 'TSPConstant.WP_T6.Fu_meas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Fu_meas

/-- info: 'TSPConstant.WP_T6.condInt_Fu' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.condInt_Fu

/-- info: 'TSPConstant.WP_T6.lintegral_Ff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.lintegral_Ff

/-- info: 'TSPConstant.WP_T6.measurable_gfun' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_gfun

/-- info: 'TSPConstant.WP_T6.measurableSet_ringSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurableSet_ringSet

/-- info: 'TSPConstant.WP_T6.measurableSet_circSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurableSet_circSet

/-- info: 'TSPConstant.WP_T6.measurableSet_tailSet' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurableSet_tailSet

/-- info: 'TSPConstant.WP_T6.sigma_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.sigma_nonneg

/-- info: 'TSPConstant.WP_T6.cellI_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.cellI_ok

/-- info: 'TSPConstant.WP_T6.tendsto_condInt_Fu' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.tendsto_condInt_Fu

/-- info: 'TSPConstant.WP_T6.csum_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.csum_nonneg

/-- info: 'TSPConstant.WP_T6.measurable_Bm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_Bm

/-- info: 'TSPConstant.WP_T6.condInt_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.condInt_le_one

/-- info: 'TSPConstant.WP_T6.ringVal_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.ringVal_le

/-- info: 'TSPConstant.WP_T6.gfun_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.gfun_pos

/-- info: 'TSPConstant.WP_T6.eventually_Bm_le_Hdom' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.eventually_Bm_le_Hdom

/-- info: 'TSPConstant.WP_T6.lintegral_Hdom_ne_top' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.lintegral_Hdom_ne_top

/-- info: 'TSPConstant.WP_T6.eventually_le_Bm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.eventually_le_Bm

/-- info: 'TSPConstant.WP_T6.tendsto_Bm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.tendsto_Bm

/-- info: 'TSPConstant.WP_T6.measurable_two_pi_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_two_pi_mul

/-- info: 'TSPConstant.WP_T6.measurable_psiR' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.measurable_psiR

/-- info: 'TSPConstant.WP_T6.area_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.area_nonneg

/-- info: 'TSPConstant.WP_T6.Nbar_value_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.Nbar_value_nonneg

/-- info: 'TSPConstant.WP_T6.lintegral_mul_indicator' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.lintegral_mul_indicator

/-- info: 'TSPConstant.WP_T6.lintegral_psi_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.lintegral_psi_le

/-- info: 'TSPConstant.WP_T6.limsup_Qn_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.limsup_Qn_le

/-- info: 'TSPConstant.WP_T6.gapW_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.gapW_nonneg

/-- info: 'TSPConstant.WP_T6.gapW_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.gapW_le

/-- info: 'TSPConstant.WP_T6.gapW_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.gapW_mul

/-- info: 'TSPConstant.WP_T6.value_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T6.value_eq

/-- info: 'TSPConstant.le_liminf_gapSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_gapSum
