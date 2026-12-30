/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.ClaimCert.Site
import TSPConstantL2.ClaimCert.Geo
import TSPConstantL2.ClaimCert.Box
import TSPConstantL2.ClaimCert.Value
import TSPConstantL2.ClaimCert.Cell
import TSPConstantL2.ClaimCert.Sym
import TSPConstantL2.ClaimCert.Pair
import TSPConstantL2.ClaimCert.Range
import TSPConstantL2.ClaimCert.Memo
import TSPConstantL2.ClaimCert.Fast

/-!
# Soundness of the claim checker (all modules)

`ClaimCells_of_rangesQuickFloat` (`Fast.lean`): checked ranges of
`TSPCheckL2.Claim.rangeQuickFloat` give a `ClaimCells` (Proposition 5.12 of the proof note) whose
value is at least the sum of the bounds. Record: `lean_lower2/RECORD_S4_claimloop.md`.
-/
