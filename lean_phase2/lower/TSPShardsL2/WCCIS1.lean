/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.WC.Fast

/-!
# Shard 1 of 2 of the CI instance of the check of `W_C`

One `native_decide` of `TSPCheckL2.WC.rangeFloat` (mode `1`) on the grid of shard 0
(`n = 8`, `q = 1`, `s = 4`, size intervals `0.12 · 3^τ` up to 2) over the first squares
`32 ≤ t < 48`: their part of the cell sum is at least the double with the bit pattern
`4499361273183961731`, about 6.3115139e-8, the value that the checker returns.
-/

/-- Shard 1 of the CI instance of the check of `W_C`: first squares 32 to 47. -/
theorem TSPShardsL2.WCCI.s1 :
    TSPCheckL2.WC.rangeFloat ⟨8, 1, 4, 3/25, 3, 2⟩ 32 48 (Float.ofBits 4499361273183961731) = true := by
  native_decide
