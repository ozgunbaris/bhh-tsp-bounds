/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt

/-!
# Axiom audit of WP-P2b

Acceptance check A3 of BLUEPRINT.md Section 7.1 for `TSPConstant/Prob/SampleExt.lean` and its
helper modules `TSPConstant/Prob/SampleExt/{Kth,Degree,Group,Family}.lean`: `#print axioms` of
the 4 frozen theorems (`pathwise_M2`, `pathwise_M3`, `pathwise_B5`, `levels_le_half_sampleA`) and
of the 148 further declarations of the five files (133 public definitions, instances and
facts for the term packages WP-T4 to WP-T9, and 15 helpers in `TSPConstant.WP_P2b`). Every
one of them depends only on `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx` enters,
so no other package's unproved statement is used.
-/

/-- info: 'TSPConstant.nearest_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.nearest_zero

/-- info: 'TSPConstant.nearest_eq_erase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.nearest_eq_erase

/-- info: 'TSPConstant.card_nearest_eq_min' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.card_nearest_eq_min

/-- info: 'TSPConstant.kth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth

/-- info: 'TSPConstant.kth_three' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_three

/-- info: 'TSPConstant.le_kth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_kth

/-- info: 'TSPConstant.kth_le_of_forall' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_le_of_forall

/-- info: 'TSPConstant.kth_of_not_nonempty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_of_not_nonempty

/-- info: 'TSPConstant.kth_le_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_le_iff

/-- info: 'TSPConstant.kth_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_nonneg

/-- info: 'TSPConstant.kth_eq_of_nearest_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_eq_of_nearest_map

/-- info: 'TSPConstant.kth_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_comp_perm

/-- info: 'TSPConstant.measurable_kth' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_kth

/-- info: 'TSPConstant.gap_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.gap_comp_perm

/-- info: 'TSPConstant.gap_pot_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.gap_pot_comp_perm

/-- info: 'TSPConstant.sampleA_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sampleA_comp_perm

/-- info: 'TSPConstant.sampleA_pot_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sampleA_pot_comp_perm

/-- info: 'TSPConstant.gapSum_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.gapSum_comp_perm

/-- info: 'TSPConstant.sampleA_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sampleA_nonneg

/-- info: 'TSPConstant.gapSum_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.gapSum_nonneg

/-- info: 'TSPConstant.measurable_gap_pot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_gap_pot

/-- info: 'TSPConstant.measurable_sampleA_pot' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_sampleA_pot

/-- info: 'TSPConstant.measurable_gapSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_gapSum

/-- info: 'TSPConstant.WP_P2b.sum_ite_le_mul_sum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.sum_ite_le_mul_sum

/-- info: 'TSPConstant.WP_P2b.offDiag_map_emb' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.offDiag_map_emb

/-- info: 'TSPConstant.WP_P2b.nearest_eq_of_strict_matrix' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.nearest_eq_of_strict_matrix

/-- info: 'TSPConstant.wPair_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.wPair_map

/-- info: 'TSPConstant.degTermOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degTermOn

/-- info: 'TSPConstant.degTerm_eq_degTermOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degTerm_eq_degTermOn

/-- info: 'TSPConstant.degTermOn_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degTermOn_nonneg

/-- info: 'TSPConstant.degTermOn_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degTermOn_map

/-- info: 'TSPConstant.degTermOn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degTermOn_comp_perm

/-- info: 'TSPConstant.degTermOn_wPair_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degTermOn_wPair_comp_perm

/-- info: 'TSPConstant.measurable_degTermOn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_degTermOn

/-- info: 'TSPConstant.nearFull_sampleNear' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.nearFull_sampleNear

/-- info: 'TSPConstant.nearFull_eq_univ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.nearFull_eq_univ

/-- info: 'TSPConstant.degSum_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degSum_nonneg

/-- info: 'TSPConstant.measurable_degTerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_degTerm

/-- info: 'TSPConstant.measurable_degSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_degSum

/-- info: 'TSPConstant.degTerm_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degTerm_map

/-- info: 'TSPConstant.degTerm_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degTerm_comp_perm

/-- info: 'TSPConstant.degSum_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degSum_comp_perm

/-- info: 'TSPConstant.strictE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictE

/-- info: 'TSPConstant.decidableStrictE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.decidableStrictE

/-- info: 'TSPConstant.nearest_three_eq_of_strictE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.nearest_three_eq_of_strictE

/-- info: 'TSPConstant.third_eq_of_strictE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.third_eq_of_strictE

/-- info: 'TSPConstant.degTerm_eq_of_strictE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degTerm_eq_of_strictE

/-- info: 'TSPConstant.strictE_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictE_unique

/-- info: 'TSPConstant.card_strictE_le_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.card_strictE_le_two

/-- info: 'TSPConstant.strictE_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictE_comp_perm

/-- info: 'TSPConstant.measurableSet_strictE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictE

/-- info: 'TSPConstant.sum_strictE_le_degSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_strictE_le_degSum

/-- info: 'TSPConstant.groupTerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupTerm

/-- info: 'TSPConstant.groupSum_eq_sum_groupTerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupSum_eq_sum_groupTerm

/-- info: 'TSPConstant.chi4_eq_groupTerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.chi4_eq_groupTerm

/-- info: 'TSPConstant.groupTerm_nonneg_of_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupTerm_nonneg_of_mem

/-- info: 'TSPConstant.groupSum_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupSum_nonneg

/-- info: 'TSPConstant.WP_P2b.paths4_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.paths4_map

/-- info: 'TSPConstant.WP_P2b.pathMin_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.pathMin_map

/-- info: 'TSPConstant.WP_P2b.minExcess_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.minExcess_map

/-- info: 'TSPConstant.WP_P2b.isClosedIn_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.isClosedIn_map

/-- info: 'TSPConstant.WP_P2b.mem_famPlus_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.mem_famPlus_map

/-- info: 'TSPConstant.groupTerm_map' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupTerm_map

/-- info: 'TSPConstant.groupTerm_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupTerm_comp_perm

/-- info: 'TSPConstant.mem_groups_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.mem_groups_comp_perm

/-- info: 'TSPConstant.groupSum_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupSum_comp_perm

/-- info: 'TSPConstant.WP_P2b.rank_map_of_strictC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.rank_map_of_strictC

/-- info: 'TSPConstant.nearest_map_of_strictC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.nearest_map_of_strictC

/-- info: 'TSPConstant.third_map_of_strictC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.third_map_of_strictC

/-- info: 'TSPConstant.mem_groups_of_strictC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.mem_groups_of_strictC

/-- info: 'TSPConstant.groupTerm_eq_of_strictC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupTerm_eq_of_strictC

/-- info: 'TSPConstant.ties_of_Distinct6' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.ties_of_Distinct6

/-- info: 'TSPConstant.measurable_pathMin_wPair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_pathMin_wPair

/-- info: 'TSPConstant.measurable_sum_famPlus_subset' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_sum_famPlus_subset

/-- info: 'TSPConstant.measurable_groupTerm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_groupTerm

/-- info: 'TSPConstant.measurable_groupSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_groupSum

/-- info: 'TSPConstant.WP_P2b.lt_longest_of_ne' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.lt_longest_of_ne

/-- info: 'TSPConstant.WP_P2b.longest_pair_unique' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.longest_pair_unique

/-- info: 'TSPConstant.WP_P2b.card_longest_le_four' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.card_longest_le_four

/-- info: 'TSPConstant.sum_groupEvent_le_groupSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_groupEvent_le_groupSum

/-- info: 'TSPConstant.strictVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictVertex

/-- info: 'TSPConstant.decidableStrictVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.decidableStrictVertex

/-- info: 'TSPConstant.strictC_iff_forall_strictVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictC_iff_forall_strictVertex

/-- info: 'TSPConstant.openCount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.openCount

/-- info: 'TSPConstant.strictO' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictO

/-- info: 'TSPConstant.strictQ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictQ

/-- info: 'TSPConstant.decidableStrictO' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.decidableStrictO

/-- info: 'TSPConstant.decidableStrictQ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.decidableStrictQ

/-- info: 'TSPConstant.nearest_two_eq_of_strictVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.nearest_two_eq_of_strictVertex

/-- info: 'TSPConstant.isClosedIn_of_strictVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.isClosedIn_of_strictVertex

/-- info: 'TSPConstant.third_eq_of_strictVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.third_eq_of_strictVertex

/-- info: 'TSPConstant.mem_famPlus_of_strictVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.mem_famPlus_of_strictVertex

/-- info: 'TSPConstant.openCount_eq_zero_of_strictVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.openCount_eq_zero_of_strictVertex

/-- info: 'TSPConstant.third_eq_of_strictO' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.third_eq_of_strictO

/-- info: 'TSPConstant.third_le_of_strictQ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.third_le_of_strictQ

/-- info: 'TSPConstant.not_strictO_of_strictC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.not_strictO_of_strictC

/-- info: 'TSPConstant.not_strictQ_of_strictC' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.not_strictQ_of_strictC

/-- info: 'TSPConstant.openCount_eq_zero_of_strictO' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.openCount_eq_zero_of_strictO

/-- info: 'TSPConstant.openCount_eq_zero_of_strictQ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.openCount_eq_zero_of_strictQ

/-- info: 'TSPConstant.not_strictQ_of_strictO' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.not_strictQ_of_strictO

/-- info: 'TSPConstant.sum_strictEvents_le_famSum' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sum_strictEvents_le_famSum

/-- info: 'TSPConstant.strictVertex_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictVertex_comp_perm

/-- info: 'TSPConstant.openCount_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.openCount_comp_perm

/-- info: 'TSPConstant.strictO_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictO_comp_perm

/-- info: 'TSPConstant.strictQ_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictQ_comp_perm

/-- info: 'TSPConstant.measurableSet_strictVertex' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictVertex

/-- info: 'TSPConstant.measurableSet_openCount' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_openCount

/-- info: 'TSPConstant.measurableSet_strictVertex_others' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictVertex_others

/-- info: 'TSPConstant.measurableSet_strictO' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictO

/-- info: 'TSPConstant.measurableSet_strictQ' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictQ

/-- info: 'TSPConstant.pathwise_M2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pathwise_M2

/-- info: 'TSPConstant.pathwise_M3' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pathwise_M3

/-- info: 'TSPConstant.pathwise_B5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.pathwise_B5

/-- info: 'TSPConstant.WP_P2b.sum_range_increments_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.sum_range_increments_le

/-- info: 'TSPConstant.WP_P2b.posPart_level_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.posPart_level_le

/-- info: 'TSPConstant.WP_P2b.exists_sampleA_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P2b.exists_sampleA_eq

/-- info: 'TSPConstant.levels_le_half_sampleA' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.levels_le_half_sampleA

/-- info: 'TSPConstant.kth_Dn_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_Dn_nonneg

/-- info: 'TSPConstant.kth_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_Dn_add_const

/-- info: 'TSPConstant.kth_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_Dn_comp_perm

/-- info: 'TSPConstant.measurable_kth_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_kth_Dn

/-- info: 'TSPConstant.kth_le_kth_add' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.kth_le_kth_add

/-- info: 'TSPConstant.gap_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.gap_Dn_comp_perm

/-- info: 'TSPConstant.sampleA_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sampleA_Dn_comp_perm

/-- info: 'TSPConstant.gapSum_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.gapSum_Dn_comp_perm

/-- info: 'TSPConstant.gap_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.gap_Dn_add_const

/-- info: 'TSPConstant.sampleA_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.sampleA_Dn_add_const

/-- info: 'TSPConstant.gapSum_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.gapSum_Dn_add_const

/-- info: 'TSPConstant.measurable_gap_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_gap_Dn

/-- info: 'TSPConstant.measurable_sampleA_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_sampleA_Dn

/-- info: 'TSPConstant.measurable_gapSum_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_gapSum_Dn

/-- info: 'TSPConstant.degSum_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degSum_Dn_add_const

/-- info: 'TSPConstant.degSum_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.degSum_Dn_comp_perm

/-- info: 'TSPConstant.measurable_degTerm_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_degTerm_Dn

/-- info: 'TSPConstant.measurable_degTermOn_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_degTermOn_Dn

/-- info: 'TSPConstant.measurable_degSum_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_degSum_Dn

/-- info: 'TSPConstant.strictE_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictE_Dn_comp_perm

/-- info: 'TSPConstant.measurableSet_strictE_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictE_Dn

/-- info: 'TSPConstant.groupSum_Dn_nonneg' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupSum_Dn_nonneg

/-- info: 'TSPConstant.groupSum_Dn_add_const' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupSum_Dn_add_const

/-- info: 'TSPConstant.groupSum_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.groupSum_Dn_comp_perm

/-- info: 'TSPConstant.measurable_groupTerm_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_groupTerm_Dn

/-- info: 'TSPConstant.measurable_groupSum_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_groupSum_Dn

/-- info: 'TSPConstant.strictC_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictC_Dn_comp_perm

/-- info: 'TSPConstant.measurable_Dn_restrict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_Dn_restrict

/-- info: 'TSPConstant.measurable_groupTerm_restrict_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurable_groupTerm_restrict_Dn

/-- info: 'TSPConstant.strictVertex_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictVertex_Dn_comp_perm

/-- info: 'TSPConstant.strictO_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictO_Dn_comp_perm

/-- info: 'TSPConstant.strictQ_Dn_comp_perm' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.strictQ_Dn_comp_perm

/-- info: 'TSPConstant.measurableSet_strictVertex_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictVertex_Dn

/-- info: 'TSPConstant.measurableSet_strictO_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictO_Dn

/-- info: 'TSPConstant.measurableSet_strictQ_Dn' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.measurableSet_strictQ_Dn
