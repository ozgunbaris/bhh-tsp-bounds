/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Claim.Memo

/-!
# The check of the claim term on `Float`

The checker of `lean_lower2/PLAN.md` Section 3.4: `rangeQuickFloat g a b v` is `true` only if the
cells of the claim term (mode `1`, Mfc.5t) with the first squares `a ≤ k < b` of the grid `g`
have a sum (5.7) of at least `v`, at `κ₀`, `c₀`, with the monomorphic `Float` operations of the
phase-1 quick check (`WP_N8c.opsQuick`) and the instance `FloatDir.instFast`. Its meaning is fixed
by the soundness theorem of `TSPConstantL2/ClaimCert/` (`ClaimCells_of_rangesQuickFloat`).
`rangeValQuickFloat` returns the bound with its flag for any mode (`0`: the phase-1 rule, equal to
`Mbar.rangeValQuickCut`; `1`: Mfc.5t) and first bin `bMin`; it runs the loops with the memo of
the intersection areas (`TSPCheckL2/Claim/Memo.lean`, indexed by `Float.toBits`), whose values
equal those of the reference loops of `Core.lean` (`rangeValQuickFloatRef`).
-/

namespace TSPCheckL2

namespace Claim

open TSPCheck

/-- The bound and its flag of the first squares `k₀ ≤ k < k₁` (mode `0` or `1`, bins `b ≥ bMin`
valued), on `Float` at `κ₀`, `c₀`, with the memo of the intersection areas. -/
def rangeValQuickFloat (g : MbarGrid) (mode bMin k₀ k₁ : Nat) : Float × Bool :=
  @rangeValM Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast (Mbar.cfgOf g)
    WP_N8c.opsQuick Float.toBits mode bMin k₀ k₁

/-- The same bound with the reference loops of `Core.lean` (no memo; regressions). -/
def rangeValQuickFloatRef (g : MbarGrid) (mode bMin k₀ k₁ : Nat) : Float × Bool :=
  @rangeValC Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast (Mbar.cfgOf g)
    WP_N8c.opsQuick mode bMin k₀ k₁

/-- **The check of the claim term** (Mfc.5t, all bins) on the first squares `a ≤ k < b` of `g`:
`true` only if the bound `rangeValQuickFloat g 1 1 a b` has the flag `true` and is at least
`v`. -/
def rangeQuickFloat (g : MbarGrid) (a b : Nat) (v : Float) : Bool :=
  let r := rangeValQuickFloat g 1 1 a b
  r.2 && @Elem.leC Float FloatDir.instFast v r.1

/-- The value of one pair of squares on `Float` at `κ₀`, `c₀` (regressions), with the memo. -/
def pairValQuickFloat (g : MbarGrid) (mode bMin : Nat) (ixa : Int) (iya : Nat) (ixb iyb : Int) :
    Float × Bool :=
  @pairValM Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast (Mbar.cfgOf g)
    WP_N8c.opsQuick Float.toBits mode bMin ixa iya ixb iyb

/-- The value of one pair of squares with the reference loops (regressions). -/
def pairValQuickFloatRef (g : MbarGrid) (mode bMin : Nat) (ixa : Int) (iya : Nat)
    (ixb iyb : Int) : Float × Bool :=
  @pairValC Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast (Mbar.cfgOf g)
    WP_N8c.opsQuick mode bMin ixa iya ixb iyb

end Claim

end TSPCheckL2
