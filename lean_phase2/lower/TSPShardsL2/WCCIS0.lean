/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.WC.Fast

/-!
# Shard 0 of 2 of the CI instance of the check of `W_C`

One `native_decide` of the `Float` check of `W_C` (mode `1`, the claim bound `Ĉ`)
`TSPCheckL2.WC.rangeFloat` on the grid `n = 8`, `q = 1`, `s = 4` with the size intervals
`0.12 · 3^τ` up to 2, over the first squares `24 ≤ t < 32`: their part of the cell sum is at least the
double with the bit pattern `4503320545501195085`, about 1.1551567e-7, the value that the checker
returns (the same bits natively and in the Lean interpreter). The interpreted evaluation took about
9 s on the Mac, almost all of it in the size-integral table `mkRows` (448 rows).
-/

/-- Shard 0 of the CI instance of the check of `W_C`: first squares 24 to 31. -/
theorem TSPShardsL2.WCCI.s0 :
    TSPCheckL2.WC.rangeFloat ⟨8, 1, 4, 3/25, 3, 2⟩ 24 32 (Float.ofBits 4503320545501195085) = true := by
  native_decide
