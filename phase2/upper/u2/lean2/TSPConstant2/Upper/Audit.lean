/-
Phase-2 library, task L2 (8 December 2026): axiom audit of the soundness theorems of the U2 check.
Each theorem uses only the three standard axioms of Lean and Mathlib (propositional
extensionality, the axiom of choice and quotient soundness): no `sorry`, no `native_decide` and no
other axiom. The elaboration of this file fails if one of these lists changes (`#guard_msgs`, as
in the phase-1 `TSPConstant/Audit.lean`).
-/
import TSPConstant2.Upper.InstU2

/-- info: 'TSPCheck2.Upper.gatherNext_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPCheck2.Upper.gatherNext_spec

/-- info: 'TSPConstant2.checkParU_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.checkParU_spec

/-- info: 'TSPConstant2.certOp_le_of_blockBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.certOp_le_of_blockBound

/-- info: 'TSPConstant2.certOp_le_of_checkParU' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.certOp_le_of_checkParU

/-- info: 'TSPConstant2.certOp_le_of_certifyU2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.certOp_le_of_certifyU2

/-- info: 'TSPConstant2.expectedTourLength_le_of_certifyU2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.expectedTourLength_le_of_certifyU2

/-- info: 'TSPConstant2.upper_of_certifyU2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.upper_of_certifyU2

/-- info: 'TSPConstant2.limit_le_of_certifyU2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.limit_le_of_certifyU2

/-- info: 'TSPConstant2.represents_U2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.represents_U2

/-- info: 'TSPConstant2.expectedTourLength_le_U2_of_certifyU2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.expectedTourLength_le_U2_of_certifyU2

/-- info: 'TSPConstant2.upper_U2_of_certifyU2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.upper_U2_of_certifyU2

/-- info: 'TSPConstant2.limit_le_U2_of_certifyU2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TSPConstant2.limit_le_U2_of_certifyU2
