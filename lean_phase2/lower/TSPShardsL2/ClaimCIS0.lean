/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Claim.Fast

/-!
# Shard 0 of 2 of the CI instance of the claim check

One `native_decide` of the `Float` check of the claim term (Mfc.5t)
`TSPCheckL2.Claim.rangeQuickFloat` on the grid h = 2^-3 with one box per square (`subExp` 0), 5
levels of width 0.04, θ = 0.04 and 400 bins, over the first square 56 (`56 ≤ i < 57`): its part of
the cell sum is at least the double with the bit pattern `4523844178476607263`, about 0.0000028519,
the value that the checker returns. The native evaluation took 54 ms on the Mac; `native_decide`
takes about 9 s when Lean interprets the check (the build scripts of the Mac load no shared
libraries).
-/

/-- Shard 0 of the CI instance of the claim check: first square 56. -/
theorem TSPShardsL2.ClaimCI.s0 :
    TSPCheckL2.Claim.rangeQuickFloat ⟨3, 0, 1/25, 5, 1/25, 400⟩
      56 57 (Float.ofBits 4523844178476607263) = true := by
  native_decide
