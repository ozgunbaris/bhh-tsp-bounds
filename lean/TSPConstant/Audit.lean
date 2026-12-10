/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Sample
import TSPConstant.Support
import TSPConstant.OKeefe.Asymptotics

/-!
# Axiom audit

The main theorems use only the three standard axioms of Lean and Mathlib (propositional
extensionality, the axiom of choice and quotient soundness): no `sorry`, no `native_decide` and no
other axiom. The build fails if one of these lists changes.
-/

/-- info: 'TSPConstant.tourLen_ge_of_disjoint_triples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.tourLen_ge_of_disjoint_triples

/-- info: 'TSPConstant.tourLen_ge_of_linked_triples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.tourLen_ge_of_linked_triples

/-- info: 'TSPConstant.lpCost_ge_of_linked_triples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.lpCost_ge_of_linked_triples

/-- info: 'TSPConstant.lpCost_ge_with_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.lpCost_ge_with_gaps

/-- info: 'TSPConstant.tourLen_ge_with_gaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.tourLen_ge_with_gaps

/-- info: 'TSPConstant.NearData.famPlus_link' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.famPlus_link

/-- info: 'TSPConstant.NearData.closedTriples_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.closedTriples_disjoint

/-- info: 'TSPConstant.NearData.groups_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.groups_disjoint

/-- info: 'TSPConstant.NearData.subset_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.subset_group

/-- info: 'TSPConstant.NearData.exists_assignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.exists_assignment

/-- info: 'TSPConstant.NearData.joint_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.joint_abstract

/-- info: 'TSPConstant.joint_tour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.joint_tour

/-- info: 'TSPConstant.tourLen_ge_B5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.tourLen_ge_B5

/-- info: 'TSPConstant.third_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.third_le_iff

/-- info: 'TSPConstant.tourLen_ge_B5_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.tourLen_ge_B5_sample

/-- info: 'TSPConstant.NearData.goodPair_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.goodPair_inj

/-- info: 'TSPConstant.NearData.exists_goodPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.exists_goodPair

/-- info: 'TSPConstant.NearData.eq_insert_n3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.eq_insert_n3

/-- info: 'TSPConstant.NearData.subset_group_of_isClosedIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.subset_group_of_isClosedIn

/-- info: 'TSPConstant.tourLen_eq_pairSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.tourLen_eq_pairSum

/-- info: 'TSPConstant.joint_tour_pairSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.joint_tour_pairSum

/-- info: 'TSPConstant.tourLen_ge_closedTriples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.tourLen_ge_closedTriples

/-- info: 'TSPConstant.tourLen_ge_B4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.tourLen_ge_B4

/-- info: 'TSPConstant.NearData.card_famPlus_pair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.card_famPlus_pair_le

/-- info: 'TSPConstant.NearData.card_famPlus_subset_group_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.card_famPlus_subset_group_le

/-- info: 'TSPConstant.NearData.sum_minPair_add_sum_degTerm_le_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.sum_minPair_add_sum_degTerm_le_path

/-- info: 'TSPConstant.NearData.sum_minPair_add_sum_degTerm_le_pathMin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.sum_minPair_add_sum_degTerm_le_pathMin

/-- info: 'TSPConstant.four_mul_pathMin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.four_mul_pathMin_le

/-- info: 'TSPConstant.NearData.groupTerm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.groupTerm_nonneg

/-- info: 'TSPConstant.NearData.four_mul_groupTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.four_mul_groupTerm_le

/-- info: 'TSPConstant.NearData.sum_groupTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.sum_groupTerm_le

/-- info: 'TSPConstant.third_le_two_mul_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.third_le_two_mul_third

/-- info: 'TSPConstant.excess_le_three_mul_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.excess_le_three_mul_third

/-- info: 'TSPConstant.degTerm_le_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.degTerm_le_sample

/-- info: 'TSPConstant.sum_degTerm_le_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.sum_degTerm_le_sample

/-- info: 'TSPConstant.exists_pathPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.exists_pathPairs

/-- info: 'TSPConstant.NearData.three_mul_sum_minPair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.three_mul_sum_minPair_le

/-- info: 'TSPConstant.NearData.sum_groupTerm_le_mul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.sum_groupTerm_le_mul_sum

/-- info: 'TSPConstant.NearData.le_two_mul_of_mem_n3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.le_two_mul_of_mem_n3

/-- info: 'TSPConstant.NearData.degTerm_le_of_mem_n3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.degTerm_le_of_mem_n3

/-- info: 'TSPConstant.NearData.sum_degTerm_le_mul_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant.NearData.sum_degTerm_le_mul_sum

/-- info: 'BHHBounds.expectedTourLength_div_sqrt_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BHHBounds.expectedTourLength_div_sqrt_tendsto

/-- info: 'BHHBounds.le_of_eventually_expectedTourLength' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BHHBounds.le_of_eventually_expectedTourLength

/-- info: 'BHHBounds.tourLength_unitSquare_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BHHBounds.tourLength_unitSquare_le
