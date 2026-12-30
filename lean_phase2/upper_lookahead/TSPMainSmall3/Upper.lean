import TSPConstant3.Upper.InstY
import TSPShardsSmall3.Upper.Small

/-!
# The checked lookahead bound of the CI instance 3 x 4

Task B1 (16 December 2026). From the shard `TSPShardsSmall3.Upper.certifyY_3x4` (schedule S1 with
the finer cost bound on 3 x 4, 30 sweeps, 2 tasks, bound 84802220 / 10^8) and the bridge
`representsY_3x4`: a table with the inequality (Y1) of Theorem Y1 at every decision state
(`certOpY_3x4`), and, with Theorem Y1 for the problem (`RevProblem.theoremY1`, proved in
`TSPConstant3/Upper/Y1/MainY.lean`, task B4), the eventual, L and limit forms of the bound
0.84802220, which is weak but true; no theorem here has a hypothesis besides the BHH constant. The block below is the template of the 6 x 10 main theorem
`TSPMain3/Upper.lean` (`scripts/gen_targets3.py`); edit them together.
-/

open MeasureTheory Set Real Filter

namespace TSPMain3

open TSPConstant TSPCheck.Upper TSPCheck3.Upper TSPConstant3

/-- (Y1) at every state of the CI problem with `g = 0.84802220`. -/
theorem certOpY_3x4 : ∃ V : look3x4.toRev.State → ℝ,
    ∀ s, look3x4.toRev.certOpY V s ≤ V s + (84802220 : ℝ) / 10 ^ 8 := by
  have h := certOpY_le_of_certifyY representsY_3x4 lay3x4Y 30 2 84802220
    TSPShardsSmall3.Upper.certifyY_3x4
  have e : ((84802220 : ℕ) : ℝ) / 10 ^ inst3x4Y.base.scaleExp = (84802220 : ℝ) / 10 ^ 8 := by
    norm_num [inst3x4Y, TSPCheck2.Upper.inst3x4U2, TSPCheck2.Upper.instU2]
  rw [e] at h
  exact h

/-- Eventual form for the CI instance. -/
theorem expectedTourLength_le_3x4 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt n ≤ (84802220 : ℝ) / 10 ^ 8 + ε := by
  obtain ⟨V, hV⟩ := certOpY_3x4
  exact look3x4.toRev.expectedTourLength_div_sqrt_le_of_certY look3x4.toRev.theoremY1
    (LookData.isCellEdgeBound_toRev representsY_3x4 dvd_3x4) V _ hV

/-- L form for the CI instance: `β ≤ 0.84802220`. -/
theorem upper_3x4 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) :
    β ≤ (84802220 : ℝ) / 10 ^ 8 :=
  look3x4.toRev.upper_of_tableY look3x4.toRev.theoremY1
    (LookData.isCellEdgeBound_toRev representsY_3x4 dvd_3x4) _
    certOpY_3x4 β hβ

/-- Limit form for the CI instance. -/
theorem limit_le_3x4 {L : ℝ}
    (hL : Tendsto (fun n : ℕ => BHHBounds.expectedTourLength n / Real.sqrt n) atTop (nhds L)) :
    L ≤ (84802220 : ℝ) / 10 ^ 8 :=
  look3x4.toRev.limit_le_of_tableY look3x4.toRev.theoremY1
    (LookData.isCellEdgeBound_toRev representsY_3x4 dvd_3x4) _
    certOpY_3x4 hL

end TSPMain3
