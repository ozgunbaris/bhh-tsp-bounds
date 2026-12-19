/-
Phase-2 library, task L2 (8 December 2026): guard of the U2 instance and of the statements of the
soundness theorems. `#guard_msgs (whitespace := lax)` fixes the printed text of the instance
`instU2`, of the problem `u2Problem` and its parts, and of the statements of the theorems, as the
phase-1 `TSPConstant/Interface/Guard.lean` does; the elaboration of this file fails if one of them
changes. The expected texts were printed by Lean 4.36.0 on 8 December 2026 (`lean --json` on
`tests/L2_GuardRaw.lean`).
-/
import TSPConstant2.Upper.InstU2

/-- info: def TSPCheck2.Upper.instU2 : TSPCheck.Upper.UInst :=
{ aut := TSPCheck.Upper.lateAutTables5, hNum := 5159521548050053, hExp := 51, Ng := 6, Ny := 10, m := 6, T := 16,
  d := 2, E := 1, ke := 2, Ntheta := 256, theta0 := 1 / 10, thetaStep := 1 / 100, scaleExp := 8 } -/
#guard_msgs (whitespace := lax) in
#print TSPCheck2.Upper.instU2

/-- info: def TSPConstant2.hU2 : ℝ :=
5159521548050053 / 2 ^ 51 -/
#guard_msgs (whitespace := lax) in
#print TSPConstant2.hU2

/-- info: def TSPConstant2.u2Grid : TSPConstant.StripGrid :=
TSPConstant.equalStripGrid TSPConstant2.hU2 TSPConstant2.hU2_pos 6 10 TSPConstant2.u2Grid._proof_1
  TSPConstant2.u2Grid._proof_2 -/
#guard_msgs (whitespace := lax) in
#print TSPConstant2.u2Grid

/-- info: def TSPConstant2.u2Sub : TSPConstant.SubGrid TSPConstant2.u2Grid :=
TSPConstant.equalSubGrid TSPConstant2.hU2 TSPConstant2.hU2_pos 6 10 TSPConstant2.u2Grid._proof_1
  TSPConstant2.u2Grid._proof_2 6 16 TSPConstant2.u2Grid._proof_1 -/
#guard_msgs (whitespace := lax) in
#print TSPConstant2.u2Sub

/-- info: def TSPConstant2.u2Params : TSPConstant.SpurParams TSPConstant2.u2Grid 5 :=
{ d := 2, d_pos := TSPConstant2.u2Params._proof_1, d_le := TSPConstant2.u2Params._proof_2, E := 1,
  E_lt := TSPConstant2.u2Params._proof_3, ke := 2, ke_le := TSPConstant2.u2Params._proof_4, Nθ := 256,
  θ := TSPConstant.θFinal, θ_pos := TSPConstant2.u2Params._proof_5, θ_strictMono := TSPConstant2.u2Params._proof_6 } -/
#guard_msgs (whitespace := lax) in
#print TSPConstant2.u2Params

/-- info: def TSPConstant2.u2Problem : TSPConstant.SpurProblem :=
{ G := TSPConstant2.u2Grid, w := 5, w_pos := TSPConstant2.u2Problem._proof_1, A := TSPConstant.lateAut5,
  P := TSPConstant2.u2Params, sound := TSPConstant.lateAut5_sound, cost := TSPConstant.kappaBar TSPConstant2.u2Sub } -/
#guard_msgs (whitespace := lax) in
#print TSPConstant2.u2Problem

/-- info: TSPConstant2.represents_U2 : TSPConstant.Represents TSPCheck2.Upper.instU2 TSPConstant2.u2Problem -/
#guard_msgs (whitespace := lax) in
#check TSPConstant2.represents_U2

/-- info: TSPConstant2.certOp_le_of_certifyU2 (Q : TSPConstant.SpurProblem) (P : TSPCheck.Upper.UInst)
  (hP : TSPConstant.Represents P Q) (lay : TSPCheck2.Upper.Layout) (sweeps tasks gNum : ℕ)
  (h : TSPCheck2.Upper.certifyU2 P lay sweeps tasks gNum = true) :
  ∃ V, ∀ (s : Q.State), Q.certOp V s ≤ V s + ↑gNum / 10 ^ P.scaleExp -/
#guard_msgs (whitespace := lax) in
#check TSPConstant2.certOp_le_of_certifyU2

/-- info: TSPConstant2.expectedTourLength_le_of_certifyU2 (Q : TSPConstant.SpurProblem) (P : TSPCheck.Upper.UInst)
  (hP : TSPConstant.Represents P Q) (lay : TSPCheck2.Upper.Layout) (sweeps tasks gNum : ℕ)
  (h : TSPCheck2.Upper.certifyU2 P lay sweeps tasks gNum = true) (ε : ℝ) :
  ε > 0 → ∀ᶠ (n : ℕ) in Filter.atTop, BHHBounds.expectedTourLength n / √↑n ≤ ↑gNum / 10 ^ P.scaleExp + ε -/
#guard_msgs (whitespace := lax) in
#check TSPConstant2.expectedTourLength_le_of_certifyU2

/-- info: TSPConstant2.upper_of_certifyU2 (Q : TSPConstant.SpurProblem) (P : TSPCheck.Upper.UInst)
  (hP : TSPConstant.Represents P Q) (lay : TSPCheck2.Upper.Layout) (sweeps tasks gNum : ℕ)
  (h : TSPCheck2.Upper.certifyU2 P lay sweeps tasks gNum = true) (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) :
  β ≤ ↑gNum / 10 ^ P.scaleExp -/
#guard_msgs (whitespace := lax) in
#check TSPConstant2.upper_of_certifyU2

/-- info: TSPConstant2.limit_le_of_certifyU2 (Q : TSPConstant.SpurProblem) (P : TSPCheck.Upper.UInst)
  (hP : TSPConstant.Represents P Q) (lay : TSPCheck2.Upper.Layout) (sweeps tasks gNum : ℕ)
  (h : TSPCheck2.Upper.certifyU2 P lay sweeps tasks gNum = true) {L : ℝ}
  (hL : Filter.Tendsto (fun n => BHHBounds.expectedTourLength n / √↑n) Filter.atTop (nhds L)) :
  L ≤ ↑gNum / 10 ^ P.scaleExp -/
#guard_msgs (whitespace := lax) in
#check TSPConstant2.limit_le_of_certifyU2

/-- info: TSPConstant2.expectedTourLength_le_U2_of_certifyU2 (lay : TSPCheck2.Upper.Layout) (sweeps tasks gNum : ℕ)
  (h : TSPCheck2.Upper.certifyU2 TSPCheck2.Upper.instU2 lay sweeps tasks gNum = true) (ε : ℝ) :
  ε > 0 → ∀ᶠ (n : ℕ) in Filter.atTop, BHHBounds.expectedTourLength n / √↑n ≤ ↑gNum / 10 ^ 8 + ε -/
#guard_msgs (whitespace := lax) in
#check TSPConstant2.expectedTourLength_le_U2_of_certifyU2

/-- info: TSPConstant2.upper_U2_of_certifyU2 (lay : TSPCheck2.Upper.Layout) (sweeps tasks gNum : ℕ)
  (h : TSPCheck2.Upper.certifyU2 TSPCheck2.Upper.instU2 lay sweeps tasks gNum = true) (β : ℝ)
  (hβ : BHHBounds.IsBHHConstant β) : β ≤ ↑gNum / 10 ^ 8 -/
#guard_msgs (whitespace := lax) in
#check TSPConstant2.upper_U2_of_certifyU2

/-- info: TSPConstant2.limit_le_U2_of_certifyU2 (lay : TSPCheck2.Upper.Layout) (sweeps tasks gNum : ℕ)
  (h : TSPCheck2.Upper.certifyU2 TSPCheck2.Upper.instU2 lay sweeps tasks gNum = true) {L : ℝ}
  (hL : Filter.Tendsto (fun n => BHHBounds.expectedTourLength n / √↑n) Filter.atTop (nhds L)) : L ≤ ↑gNum / 10 ^ 8 -/
#guard_msgs (whitespace := lax) in
#check TSPConstant2.limit_le_U2_of_certifyU2
