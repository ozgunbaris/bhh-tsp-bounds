/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Marked

/-!
# Axiom audit of WP-P3

Acceptance check A3 of BLUEPRINT.md Section 7.1 for `TSPConstant/Prob/Marked.lean`: `#print axioms`
of the frozen definitions `marked`, `Tuple`, `stdTuple` (AP:241-251), of the three frozen limit
tools `le_liminf_tuples` (AP:257), `tendsto_tuples_of_dominated` (AP:273) and
`limsup_tuples_le_of_dominated` (FX:183), and of the helpers in the namespace
`TSPConstant.WP_P3`. Every declaration depends at most on `propext`, `Classical.choice` and
`Quot.sound`; no `sorryAx` enters.
-/

/-- info: 'TSPConstant.marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.marked

/-- info: 'TSPConstant.Tuple' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.Tuple

/-- info: 'TSPConstant.stdTuple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.stdTuple

/-- info: 'TSPConstant.le_liminf_tuples' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.le_liminf_tuples

/-- info: 'TSPConstant.tendsto_tuples_of_dominated' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.tendsto_tuples_of_dominated

/-- info: 'TSPConstant.limsup_tuples_le_of_dominated' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.limsup_tuples_le_of_dominated

/-- info: 'TSPConstant.WP_P3.measurable_cons_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.measurable_cons_zero

/-- info: 'TSPConstant.WP_P3.measurable_marked' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.measurable_marked

/-- info: 'TSPConstant.WP_P3.append_eq_piCongrLeft' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.append_eq_piCongrLeft

/-- info: 'TSPConstant.WP_P3.measurePreserving_append' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.measurePreserving_append

/-- info: 'TSPConstant.WP_P3.cubeMeasure' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.cubeMeasure

/-- info: 'TSPConstant.WP_P3.isProbabilityMeasure_cubeMeasure' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.isProbabilityMeasure_cubeMeasure

/-- info: 'TSPConstant.WP_P3.measurePreserving_iotaPi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.measurePreserving_iotaPi

/-- info: 'TSPConstant.WP_P3.pi_smul_const' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.pi_smul_const

/-- info: 'TSPConstant.WP_P3.measurableSet_cubeQ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.measurableSet_cubeQ

/-- info: 'TSPConstant.WP_P3.pi_cubeMeasure' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.pi_cubeMeasure

/-- info: 'TSPConstant.WP_P3.condInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.condInt

/-- info: 'TSPConstant.WP_P3.measurable_condInt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.measurable_condInt

/-- info: 'TSPConstant.WP_P3.cubePi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.cubePi

/-- info: 'TSPConstant.WP_P3.measurableSet_cubePi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.measurableSet_cubePi

/-- info: 'TSPConstant.WP_P3.lintegral_stdTuple' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.lintegral_stdTuple

/-- info: 'TSPConstant.WP_P3.lintegral_sum_tuples' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.lintegral_sum_tuples

/-- info: 'TSPConstant.WP_P3.ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.ratio

/-- info: 'TSPConstant.WP_P3.ratio_le_one' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.ratio_le_one

/-- info: 'TSPConstant.WP_P3.ratio_eq_ofReal' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.ratio_eq_ofReal

/-- info: 'TSPConstant.WP_P3.tendsto_ratio_real' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.tendsto_ratio_real

/-- info: 'TSPConstant.WP_P3.tendsto_ratio' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.tendsto_ratio

/-- info: 'TSPConstant.WP_P3.mean_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.mean_eq

/-- info: 'TSPConstant.WP_P3.eventually_mem_cubeQ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.eventually_mem_cubeQ

/-- info: 'TSPConstant.WP_P3.eventually_mem_cubePi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.eventually_mem_cubePi

/-- info: 'TSPConstant.WP_P3.eventually_indicator_eq' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.eventually_indicator_eq

/-- info: 'TSPConstant.WP_P3.mean_shift' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.mean_shift

/-- info: 'TSPConstant.WP_P3.stdTuple_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.stdTuple_zero

/-- info: 'TSPConstant.WP_P3.stdTuple_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.stdTuple_succ

/-- info: 'TSPConstant.WP_P3.marked_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.marked_zero

/-- info: 'TSPConstant.WP_P3.marked_castAdd_succ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.marked_castAdd_succ

/-- info: 'TSPConstant.WP_P3.marked_natAdd_succ' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.marked_natAdd_succ

/-- info: 'TSPConstant.WP_P3.marked_stdTuple_zero' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.marked_stdTuple_zero

/-- info: 'TSPConstant.WP_P3.marked_stdTuple_succ' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.marked_stdTuple_succ

/-- info: 'TSPConstant.WP_P3.lintegral_fin_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant.WP_P3.lintegral_fin_zero
