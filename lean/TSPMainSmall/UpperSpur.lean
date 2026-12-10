/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.TablesSound
import TSPShardsSmall.Upper.Spur08489

/-!
# The checked upper bound of the small spur instance

Owned by WP-U6b (BLUEPRINT.md Section 7.2, row WP-U6; FEASIBILITY.md row M5b): Theorem 9.11 with
the rule with spurs of Definition 9.15 on the window-4 instance `3 × 8` at `h` the double nearest
`√5` (logged `0.8488231504650444`), from the shard `TSPShardsSmall.Upper.certifySpur_08489`, the
bridge `TSPConstant.represents_08489` and `TSPConstant.expectedTourLength_le_of_certifySpur`.
-/

namespace TSPMain

open Filter

/-- Eventual form: `E L_n / √n ≤ 0.8489 + ε` for all large `n` (window 4, `3 × 8`, spurs). -/
theorem expectedTourLength_le_08489 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt n ≤ (8489 : ℝ) / 10 ^ 4 + ε := by
  have h := TSPConstant.expectedTourLength_le_of_certifySpur TSPConstant.spurSmallProblem
    TSPCheck.Upper.inst08489 TSPConstant.represents_08489 30 4 8489000
    TSPShardsSmall.Upper.certifySpur_08489
  have e : ((8489000 : ℕ) : ℝ) / 10 ^ TSPCheck.Upper.inst08489.scaleExp =
      (8489 : ℝ) / 10 ^ 4 := by
    norm_num [TSPCheck.Upper.inst08489]
  rw [e] at h
  exact h

/-- `β ≤ 0.8489` from the small spur instance. -/
theorem upper_08489 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ (8489 : ℝ) / 10 ^ 4 :=
  le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (BHHBounds.expectedTourLength_div_sqrt_tendsto hβ)
      (expectedTourLength_le_08489 ε hε)

end TSPMain
