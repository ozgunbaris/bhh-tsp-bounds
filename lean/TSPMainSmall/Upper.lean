/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.CertSound
import TSPConstant.Upper.CertSound.NoSpur
import TSPShardsSmall
import TSPShardsSmall.Upper.CI08544

/-!
# The checked upper bound of the CI instance

Frozen shapes (BLUEPRINT.md Section 5.8), owned by WP-U5. `expectedTourLength_le_08544` is milestone
M5a on the CI instance (`w = 4`, `4 × 6`, `h² = 5`, no spurs, logged `0.8543848`,
`PROJECT/upper/spur/logs/values.log:16`) in eventual form: `E L_n/√n ≤ 0.8544 + ε` for all large
`n` (REVIEW_1.md finding 2). Its proof combines a shard theorem of `TSPShardsSmall/Upper` with
`TSPConstant.certOp_le_of_certify` and `TSPConstant.expectedTourLength_div_sqrt_le_of_cert` or its
form without spurs. The L form `upper_08544` follows from it for every BHH constant, as
`TSPConstant.upper_of_table` does.
-/

namespace TSPMain

open Filter

/-- CI, milestone M5a, eventual form: `E L_n / √n ≤ 0.8544 + ε` for all large `n`, from the shard
`TSPShardsSmall.Upper.certify_08544` (`native_decide` of `TSPCheck.Upper.certify` for
`TSPCheck.Upper.inst08544`), `TSPConstant.represents_ci` and Theorem 9.1(a) in the form
`TSPConstant.expectedTourLength_le_of_certify_noSpur`. -/
theorem expectedTourLength_le_08544 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt n ≤ (8544 : ℝ) / 10 ^ 4 + ε := by
  have h := TSPConstant.expectedTourLength_le_of_certify_noSpur TSPConstant.ciProblem
    TSPCheck.Upper.inst08544 TSPConstant.represents_ci 30 4 8544000
    TSPShardsSmall.Upper.certify_08544
  have e : ((8544000 : ℕ) : ℝ) / 10 ^ TSPCheck.Upper.inst08544.scaleExp = (8544 : ℝ) / 10 ^ 4 := by
    norm_num [TSPCheck.Upper.inst08544]
  rw [e] at h
  exact h

/-- CI, milestone M5a: `β ≤ 0.8544` with no hypothesis, from the eventual form. -/
theorem upper_08544 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ (8544 : ℝ) / 10 ^ 4 :=
  le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (BHHBounds.expectedTourLength_div_sqrt_tendsto hβ)
      (expectedTourLength_le_08544 ε hε)

end TSPMain
