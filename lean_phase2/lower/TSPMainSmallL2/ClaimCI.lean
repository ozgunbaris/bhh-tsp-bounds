/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Fast
import TSPConstant.Cert.Lower
import TSPShardsL2.ClaimCIS0
import TSPShardsL2.ClaimCIS1

/-!
# CI instance of the claim term

The two shards `TSPShardsL2.ClaimCI.s0`, `s1` (one `native_decide` each) check the claim term
(Mfc.5t) on the first squares 56 and 57 of the grid h = 2^-3 with one box per square, 5 levels of
width 0.04, θ = 0.04 and 400 bins. With the soundness theorem `ClaimCells_of_rangesQuickFloat`
they give a valid family of claim cells (`ClaimCells κ₀ c₀`, Proposition 5.12) whose value is at
least `54920423792036091347 / 10^25` (about 5.49e-6), the sum of the two shard bounds rounded down
to 25 decimals. The value is small because the instance has two first squares and no sub-boxes;
it checks that the checker, its soundness proof and the shard form fit together.
-/

namespace TSPMainSmallL2

open TSPConstant TSPConstantL2

/-- Cuts of the claim shards of the CI instance (first squares 56 and 57). -/
def ciClaimCut (k : ℕ) : ℕ :=
  List.getD [56, 57, 58] k 58

/-- Bounds of the claim shards of the CI instance, as bit patterns of doubles. -/
def ciClaimB (k : ℕ) : Float :=
  Float.ofBits (List.getD [4523844178476607263, 4523344392455633106] k 0)

/-- The cuts of the claim shards are monotone. -/
theorem ciClaimCut_mono : Monotone ciClaimCut :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 2 claim shards of the CI instance pass. -/
theorem ciClaim_h : ∀ k < 2,
    TSPCheckL2.Claim.rangeQuickFloat ⟨3, 0, 1/25, 5, 1/25, 400⟩ (ciClaimCut k)
      (ciClaimCut (k + 1)) (ciClaimB k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShardsL2.ClaimCI.s0
  · exact TSPShardsL2.ClaimCI.s1

/-- The sum of the claim bounds of the CI instance is at least `54920423792036091347 / 10^25`
(exact in natural numbers). -/
theorem ciClaim_sum :
    (54920423792036091347 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 2, WP_N11.fval (ciClaimB k) :=
  WP_N10c.sum_fval_ge _ _ (fun _ => rfl) 2 rfl (by decide +kernel) _ _ (by decide +kernel)

/-- **CI instance of the claim term**: a valid family of claim cells at `κ₀`, `c₀` with value at
least `54920423792036091347 / 10^25`. -/
theorem ciClaim : ∃ C : ClaimCells kappa0 c0, (54920423792036091347 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    ClaimCert.ClaimCells_of_rangesQuickFloat ⟨3, 0, 1/25, 5, 1/25, 400⟩ 2 ciClaimCut ciClaimB
      ciClaimCut_mono ciClaim_h
  exact ⟨C, le_trans ciClaim_sum hC⟩

end TSPMainSmallL2
