import TSPMainSmall3.Upper
import TSPConstant3.Upper.Trivial

/-!
# Axiom audit of the lookahead package (task B1, 16 December 2026)

`#guard_msgs in #print axioms` of the soundness theorems and of Theorem Y1 (the three standard
axioms only), of the CI theorems (the standard axioms and the one `native_decide` axiom of the CI
shard; since task B4 they have no hypothesis `hY1`), and of the regression lemma through lean2's CI
shard (its `native_decide` axiom). The elaboration fails if one of these lists changes. The lines
are filled from the output of the first elaboration and must not be edited by hand afterwards; the
line of `RevProblem.theoremY1` was added in task B4 from the `#print axioms` output of 16 December
2026, 11:23 PM CST.
-/

/-- info: 'TSPConstant3.LookData.certOpY_le_of_checkParY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant3.LookData.certOpY_le_of_checkParY

/-- info: 'TSPConstant3.certOpY_le_of_certifyY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant3.certOpY_le_of_certifyY

/-- info: 'TSPConstant3.upper_Y_of_certifyY' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant3.upper_Y_of_certifyY

/-- info: 'TSPConstant3.LookData.isCellEdgeBound_toRev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant3.LookData.isCellEdgeBound_toRev

/-- info: 'TSPConstant3.certOpY_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant3.certOpY_trivial

/-- info: 'TSPConstant3.certOpY_trivial_3x4U2' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall2.Upper.certifyU2_3x4U2._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant3.certOpY_trivial_3x4U2

/-- info: 'TSPConstant3.representsY_Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant3.representsY_Y

/-- info: 'TSPConstant3.representsY_3x4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant3.representsY_3x4

/-- info: 'TSPConstant3.RevProblem.theoremY1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPConstant3.RevProblem.theoremY1

/-- info: 'TSPMain3.certOpY_3x4' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall3.Upper.certifyY_3x4._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain3.certOpY_3x4

/-- info: 'TSPMain3.upper_3x4' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall3.Upper.certifyY_3x4._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain3.upper_3x4

/-- info: 'TSPShardsSmall3.Upper.certifyY_3x4' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall3.Upper.certifyY_3x4._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall3.Upper.certifyY_3x4

/-- info: 'TSPShardsSmall3.Upper.certifyY_3x4_below' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShardsSmall3.Upper.certifyY_3x4_below._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPShardsSmall3.Upper.certifyY_3x4_below
