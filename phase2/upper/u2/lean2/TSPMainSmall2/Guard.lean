import TSPMainSmall2.Upper

/-!
# Guard of the theorems of the CI instance

Task L3 (8 December 2026), in the form of the phase-1 `TSPMainSmall/Guard.lean`; written by
`scripts/gen_u2_targets.py` from the template of the U2 guard `TSPMain2/Guard.lean`. Each eventual,
L and limit form of `TSPMainSmall2`, the bridge, the instance and the two shard statements have a
`#guard_msgs`, so that a changed constant or an added hypothesis fails the default build. The
expected texts were printed by Lean 4.36.0 (`tests/L3_GuardRaw.lean`, `logs/L3_GuardRaw.log`).
-/

set_option pp.unicode.fun true
set_option pp.maxSteps 100000000

/-- info: TSPMain2.expectedTourLength_le_3x4U2 (ε : ℝ) :
  ε > 0 → ∀ᶠ (n : ℕ) in Filter.atTop, BHHBounds.expectedTourLength n / √↑n ≤ 85296646 / 10 ^ 8 + ε -/
#guard_msgs (whitespace := lax) in
#check TSPMain2.expectedTourLength_le_3x4U2

/-- info: TSPMain2.upper_3x4U2 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ 85296646 / 10 ^ 8 -/
#guard_msgs (whitespace := lax) in
#check TSPMain2.upper_3x4U2

/-- info: TSPMain2.limit_le_3x4U2 {L : ℝ}
  (hL : Filter.Tendsto (fun n ↦ BHHBounds.expectedTourLength n / √↑n) Filter.atTop (nhds L)) : L ≤ 85296646 / 10 ^ 8 -/
#guard_msgs (whitespace := lax) in
#check TSPMain2.limit_le_3x4U2

/-- info: TSPShardsSmall2.Upper.certifyU2_3x4U2 :
  TSPCheck2.Upper.certifyU2 TSPCheck2.Upper.inst3x4U2 TSPCheck2.Upper.lay3x4U2 30 2 85296646 = true -/
#guard_msgs (whitespace := lax) in
#check TSPShardsSmall2.Upper.certifyU2_3x4U2

/-- info: TSPShardsSmall2.Upper.certifyU2_3x4U2_below :
  TSPCheck2.Upper.certifyU2 TSPCheck2.Upper.inst3x4U2 TSPCheck2.Upper.lay3x4U2 30 2 85296645 = false -/
#guard_msgs (whitespace := lax) in
#check TSPShardsSmall2.Upper.certifyU2_3x4U2_below

/-- info: TSPMain2.represents_3x4U2 : TSPConstant.Represents TSPCheck2.Upper.inst3x4U2
TSPMain2.problem3x4U2 -/
#guard_msgs (whitespace := lax) in
#check TSPMain2.represents_3x4U2

/-- info: def TSPCheck2.Upper.inst3x4U2 : TSPCheck.Upper.UInst :=
have __src := TSPCheck2.Upper.instU2;
{ aut := __src.aut, hNum := __src.hNum, hExp := __src.hExp, Ng := 3, Ny := 4, m := __src.m, T := __src.T, d := __src.d,
  E := __src.E, ke := __src.ke, Ntheta := __src.Ntheta, theta0 := __src.theta0, thetaStep := __src.thetaStep,
  scaleExp := __src.scaleExp } -/
#guard_msgs (whitespace := lax) in
#print TSPCheck2.Upper.inst3x4U2
