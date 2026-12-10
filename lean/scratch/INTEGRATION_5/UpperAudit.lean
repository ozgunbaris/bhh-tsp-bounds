import TSPMain.Upper

/-! Integration of batch 5: check of the upper bounds for the cluster job on mlds-deepdish2
(lean_work/wp/INTEGRATION_5.md Section 12). The four statement guards are those of
`TSPMain/Guard.lean` (as copied in `scratch/ORCH/FinalUpperAxioms.lean`); the four axiom guards are
the text that `TSPMain/Audit.lean` must hold after the run, checked on the Mac with stand-in axioms
of the same names (`scratch/INTEGRATION_5/UpperAuditStandIn.lean`). Compile with
`lake env lean scratch/INTEGRATION_5/UpperAudit.lean` after `lake build TSPMain.Upper`. -/

set_option linter.style.setOption false
set_option pp.unicode.fun true
set_option pp.maxSteps 100000000

/-- info: TSPMain.expectedTourLength_le_08437 (ε : ℝ) : ε > 0 → ∀ᶠ (n : ℕ) in Filter.atTop,
BHHBounds.expectedTourLength n / √↑n ≤ 8437 / 10 ^ 4 + ε -/
#guard_msgs (whitespace := lax) in
#check TSPMain.expectedTourLength_le_08437

/-- info: TSPMain.upper_08437 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ 8437 / 10 ^ 4 -/
#guard_msgs (whitespace := lax) in
#check TSPMain.upper_08437

/-- info: TSPMain.expectedTourLength_le_08356 (ε : ℝ) : ε > 0 → ∀ᶠ (n : ℕ) in Filter.atTop,
BHHBounds.expectedTourLength n / √↑n ≤ 8356 / 10 ^ 4 + ε -/
#guard_msgs (whitespace := lax) in
#check TSPMain.expectedTourLength_le_08356

/-- info: TSPMain.bhh_upper_bound (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ 8356 / 10 ^ 4 -/
#guard_msgs (whitespace := lax) in
#check TSPMain.bhh_upper_bound

/-- info: 'TSPMain.expectedTourLength_le_08437' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShards.Upper.certify_08437._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.expectedTourLength_le_08437

/-- info: 'TSPMain.upper_08437' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShards.Upper.certify_08437._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.upper_08437

/-- info: 'TSPMain.expectedTourLength_le_08356' depends on axioms: [propext, Classical.choice,
Quot.sound, TSPShards.Upper.certifySpur_08356._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.expectedTourLength_le_08356

/-- info: 'TSPMain.bhh_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound,
TSPShards.Upper.certifySpur_08356._native.native_decide.ax_1_1] -/
#guard_msgs (whitespace := lax) in
#print axioms TSPMain.bhh_upper_bound

#print axioms TSPConstant.expectedTourLength_div_sqrt_le_of_cert
#print axioms TSPConstant.upper_of_table
