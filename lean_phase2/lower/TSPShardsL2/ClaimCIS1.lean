/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Claim.Fast

/-!
# Shard 1 of 2 of the CI instance of the claim check

One `native_decide` of the `Float` check of the claim term (Mfc.5t)
`TSPCheckL2.Claim.rangeQuickFloat` on the grid h = 2^-3 with one box per square (`subExp` 0), 5
levels of width 0.04, θ = 0.04 and 400 bins, over the first square 57 (`57 ≤ i < 58`): its part of
the cell sum is at least the double with the bit pattern `4523344392455633106`, about 0.0000026402,
the value that the checker returns. The native evaluation took 51 ms on the Mac; `native_decide`
takes about 9 s when Lean interprets the check (the build scripts of the Mac load no shared
libraries).
-/

/-- Shard 1 of the CI instance of the claim check: first square 57. -/
theorem TSPShardsL2.ClaimCI.s1 :
    TSPCheckL2.Claim.rangeQuickFloat ⟨3, 0, 1/25, 5, 1/25, 400⟩
      57 58 (Float.ofBits 4523344392455633106) = true := by
  native_decide
