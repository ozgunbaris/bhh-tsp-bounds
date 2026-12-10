/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.CertSound
import TSPConstant.Upper.CertSound.NoSpur
import TSPConstant.Upper.Final
import TSPShards.Upper.I08437
import TSPConstant.Upper.Spur.TablesSound
import TSPShards.Upper.F08356

/-!
# The checked upper bounds of the large instances

Frozen shapes (BLUEPRINT.md Section 5.8), owned by WP-U5 and WP-U6. Each milestone has an eventual
form `expectedTourLength_le_<c>`, `E L_n/√n ≤ c + ε` for all large `n` (REVIEW_1.md finding 2),
and an L form for every BHH constant, which follows from the eventual form as
`TSPConstant.upper_of_table` does. The proofs of the eventual forms combine the shard theorems of
`TSPShards/Upper`, which this module imports once they exist, with
`TSPConstant.certOp_le_of_certify` and `TSPConstant.expectedTourLength_div_sqrt_le_of_cert`.
-/

namespace TSPMain

open Filter

/-- Milestone M5a-L, eventual form: `E L_n / √n ≤ 0.8437 + ε` for all large `n` (`w = 5`, `5 × 7`,
no spurs, logged `0.843691176966452`), from the shard `TSPShards.Upper.certify_08437`
(`TSPShards/Upper/I08437.lean`, a computation of about 12 CPU-hours and 20.4 GB that the
orchestrator runs), `TSPConstant.represents_08437` and Theorem 9.1(a) in the form
`TSPConstant.expectedTourLength_le_of_certify_noSpur` (WP-U5). -/
theorem expectedTourLength_le_08437 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt n ≤ (8437 : ℝ) / 10 ^ 4 + ε := by
  have h := TSPConstant.expectedTourLength_le_of_certify_noSpur TSPConstant.p08437Problem
    TSPCheck.Upper.inst08437 TSPConstant.represents_08437 32 8 8437000
    TSPShards.Upper.certify_08437
  have e : ((8437000 : ℕ) : ℝ) / 10 ^ TSPCheck.Upper.inst08437.scaleExp = (8437 : ℝ) / 10 ^ 4 := by
    norm_num [TSPCheck.Upper.inst08437]
  rw [e] at h
  exact h

/-- Milestone M5a-L: `β ≤ 0.8437`, from the eventual form. -/
theorem upper_08437 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ (8437 : ℝ) / 10 ^ 4 :=
  le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (BHHBounds.expectedTourLength_div_sqrt_tendsto hβ)
      (expectedTourLength_le_08437 ε hε)

/-- The upper bound of the paper (Theorem 1.2) in eventual form: `E L_n / √n ≤ 0.8356 + ε` for all
large `n`, so `limsup E L_n / √n ≤ 0.8356`. -/
theorem expectedTourLength_le_08356 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt n ≤ (8356 : ℝ) / 10 ^ 4 + ε := by
  -- WP-U6b: the shard `TSPShards.Upper.certifySpur_08356` (TSPShards/Upper/F08356.lean, about
  -- 37 CPU-hours and 81 GB on the cluster), the bridge `TSPConstant.represents_08356` and
  -- Theorem 9.11 in the form `TSPConstant.expectedTourLength_le_of_certifySpur`.
  have h := TSPConstant.expectedTourLength_le_of_certifySpur TSPConstant.finalProblem
    TSPCheck.Upper.inst08356 TSPConstant.represents_08356 30 12 83560000
    TSPShards.Upper.certifySpur_08356
  have e : ((83560000 : ℕ) : ℝ) / 10 ^ TSPCheck.Upper.inst08356.scaleExp =
      (8356 : ℝ) / 10 ^ 4 := by
    norm_num [TSPCheck.Upper.inst08356]
  rw [e] at h
  exact h

/-- The upper bound of the paper (Theorem 1.2): `β ≤ 0.8356` with no hypothesis, from the eventual
form. -/
theorem bhh_upper_bound (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ (8356 : ℝ) / 10 ^ 4 :=
  le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (BHHBounds.expectedTourLength_div_sqrt_tendsto hβ)
      (expectedTourLength_le_08356 ε hε)

end TSPMain
