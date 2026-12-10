/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.GroupFacts
import TSPConstant.Terms.Group

/-!
# Axiom audit of WP-T8

Every theorem of `TSPConstant/Limit/GroupFacts.lean`, `TSPConstant/Terms/Group.lean` and the
helper module `TSPConstant/Terms/Group/Basic.lean` (40 declarations: the eight frozen
theorems of the package and the facts in `TSPConstant.WP_T8`). 39 of them use exactly
`propext`, `Classical.choice` and `Quot.sound`, the others a subset; none uses `sorryAx`.
The build fails if one of these lists changes.
-/

/-- info: 'TSPConstant.WP_T8.third_le_of_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.third_le_of_le

/-- info: 'TSPConstant.WP_T8.wPair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.wPair_le

/-- info: 'TSPConstant.WP_T8.univ_mem_groups' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.univ_mem_groups

/-- info: 'TSPConstant.WP_T8.chi4_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.chi4_le

/-- info: 'TSPConstant.WP_T8.config4_eq_smul' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.config4_eq_smul

/-- info: 'TSPConstant.WP_T8.dist_shape_le_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.dist_shape_le_one

/-- info: 'TSPConstant.WP_T8.dist_config4_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.dist_config4_le

/-- info: 'TSPConstant.WP_T8.chi4_config4_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.chi4_config4_le

/-- info: 'TSPConstant.WP_T8.measurable_shape4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.measurable_shape4

/-- info: 'TSPConstant.chi4_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.chi4_nonneg

/-- info: 'TSPConstant.W_def_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.W_def_nonneg

/-- info: 'TSPConstant.measurable_chi4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_chi4

/-- info: 'TSPConstant.WP_T8.measurable_W_integrand' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.measurable_W_integrand

/-- info: 'TSPConstant.WP_T8.norm_W_integrand_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.norm_W_integrand_le

/-- info: 'TSPConstant.integrableOn_W_size' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.integrableOn_W_size

/-- info: 'TSPConstant.integrableOn_W_shape' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.integrableOn_W_shape

/-- info: 'TSPConstant.volume_not_distinct6' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.volume_not_distinct6

/-- info: 'TSPConstant.chi4_comp_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.chi4_comp_perm

/-- info: 'TSPConstant.WP_T8.marked_std4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.marked_std4

/-- info: 'TSPConstant.WP_T8.marked_freeIdx4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.marked_freeIdx4

/-- info: 'TSPConstant.WP_T8.val_freeIdx4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.val_freeIdx4

/-- info: 'TSPConstant.WP_T8.exists_freeIdx4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.exists_freeIdx4

/-- info: 'TSPConstant.WP_T8.eventually_lt_sqrt4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.eventually_lt_sqrt4

/-- info: 'TSPConstant.WP_T8.eventually_Dn_std4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.eventually_Dn_std4

/-- info: 'TSPConstant.WP_T8.eventually_lt_Dn_free4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.eventually_lt_Dn_free4

/-- info: 'TSPConstant.WP_T8.eventually_measurableSet_voidT4' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.eventually_measurableSet_voidT4

/-- info: 'TSPConstant.WP_T8.tendsto_voidT4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.tendsto_voidT4

/-- info: 'TSPConstant.WP_T8.groupF_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.groupF_perm

/-- info: 'TSPConstant.WP_T8.groupF_trans' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.groupF_trans

/-- info: 'TSPConstant.WP_T8.measurableSet_groupSet' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.measurableSet_groupSet

/-- info: 'TSPConstant.WP_T8.measurable_groupF' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.measurable_groupF

/-- info: 'TSPConstant.WP_T8.groupTerm_nonneg_of_groupSet' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.groupTerm_nonneg_of_groupSet

/-- info: 'TSPConstant.WP_T8.sum_groupF_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.sum_groupF_le

/-- info: 'TSPConstant.WP_T8.measurable_groupPhi0' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.measurable_groupPhi0

/-- info: 'TSPConstant.WP_T8.groupPhi0_rot' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.groupPhi0_rot

/-- info: 'TSPConstant.WP_T8.longest_of_sorted4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.longest_of_sorted4

/-- info: 'TSPConstant.WP_T8.groupPhi_le_liminf' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.groupPhi_le_liminf

/-- info: 'TSPConstant.WP_T8.lintegral_groupPhi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.lintegral_groupPhi

/-- info: 'TSPConstant.WP_T8.ofReal_W_def_le' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_T8.ofReal_W_def_le

/-- info: 'TSPConstant.le_liminf_groupSum' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_groupSum
