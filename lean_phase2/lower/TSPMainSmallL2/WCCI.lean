/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.WCCert.Main
import TSPConstant.Cert.Lower
import TSPShardsL2.WCCIS0
import TSPShardsL2.WCCIS1

/-!
# CI instance of the group term `W_C`

The two shards `TSPShardsL2.WCCI.s0`, `s1` (one `native_decide` each) check `W_C` with the claim
bound (mode `1` of `TSPCheckL2.WC`) on the first squares 24 to 47 of the grid `n = 8`, `q = 1`,
`s = 4` with the size intervals `0.12 · 3^τ` up to 2. With the soundness theorem
`WCCert.WC_def_ge_of_rangesFloat` they give `W_C(κ₀, c₀) ≥ 1786308107202044067 / 10^25` (about
1.786e-7), the sum of the two shard bounds rounded down to 25 decimals. The value is small because the
instance has few first squares, coarse cells and three size intervals; it checks that the checker,
its soundness proof and the shard form fit together.
-/

namespace TSPMainSmallL2

open TSPConstant TSPConstantL2

/-- Cuts of the `W_C` shards of the CI instance (first squares 24, 32, 48). -/
def ciWCCut (k : ℕ) : ℕ :=
  List.getD [24, 32, 48] k 48

/-- Bounds of the `W_C` shards of the CI instance, as bit patterns of doubles. -/
def ciWCB (k : ℕ) : Float :=
  Float.ofBits (List.getD [4503320545501195085, 4499361273183961731] k 0)

/-- The cuts of the `W_C` shards are monotone. -/
theorem ciWCCut_mono : Monotone ciWCCut :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 2 `W_C` shards of the CI instance pass. -/
theorem ciWC_h : ∀ k < 2,
    TSPCheckL2.WC.rangeFloat ⟨8, 1, 4, 3/25, 3, 2⟩ (ciWCCut k) (ciWCCut (k + 1)) (ciWCB k) =
      true := by
  intro k hk
  interval_cases k
  · exact TSPShardsL2.WCCI.s0
  · exact TSPShardsL2.WCCI.s1

/-- The sum of the `W_C` bounds of the CI instance is at least `1786308107202044067 / 10^25`
(exact in natural numbers). -/
theorem ciWC_sum :
    (1786308107202044067 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 2, WP_N11.fval (ciWCB k) :=
  WP_N10c.sum_fval_ge _ _ (fun _ => rfl) 2 rfl (by decide +kernel) _ _ (by decide +kernel)

/-- **CI instance of the group term `W_C`**: `W_C(κ₀, c₀) ≥ 1786308107202044067 / 10^25`. -/
theorem ciWC : (1786308107202044067 : ℝ) / 10 ^ 25 ≤ WC_def kappa0 c0 :=
  ciWC_sum.trans (WCCert.WC_def_ge_of_rangesFloat ⟨8, 1, 4, 3/25, 3, 2⟩ 2 ciWCCut ciWCB
    ciWCCut_mono ciWC_h)

end TSPMainSmallL2
