/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick.Cell
import TSPCheck.Lower.MbarQuick.MonoArea
import TSPCheck.Lower.MbarQuick.MonoGamma
import TSPCheck.Arith.FloatDir.Fast

/-!
# The quick check of `M̄` on `Float`

Owned by WP-N8c: the check `Mbar.rangeQuick` of a `Float` shard of the sum (8.23) of
Proposition 8.32 (`prop:Mcells`, paper:2310-2383), with the signature pattern of WP-N8b's
`Mbar.rangeFast`, at WP-N11b's instance `FloatDir.instFast` and the constants `κ₀`, `c₀`. It adds
the cells of the reference check `Mbar.range` with the same values (helper module
`TSPCheck/Lower/MbarQuick/Cell.lean`), except the cells that it skips; its meaning is fixed by
`TSPConstant.WP_N8c.MCells_of_rangesQuick` (`TSPConstant/Cert/MbarQuickSound.lean`).
-/

namespace TSPCheck

/-- The intersection areas of the quick check: the monomorphic `WP_N8c.interIvF`, equal to
`Union4.interIv` at `FloatDir.instFast` (`TSPConstant.WP_N8c.interIvQ_eq_F`). -/
def WP_N8c.interQuick (ds : List (Union4.Dk Float)) : Ival Float :=
  (WP_N8c.interIvF (ds.map WP_N8c.DkF.ofD)).toI

/-- The operations of the quick check: the monomorphic intersection areas and size integrals. -/
def WP_N8c.opsQuick : WP_N8c.Ops Float := ⟨WP_N8c.interQuick, WP_N8c.gLoQuick, WP_N8c.gHiQuick⟩

namespace Mbar

/-- The bound that `rangeQuickCut g bMin k₀ k₁` compares with `b`, with its flag: a shard with
this bound (or a smaller one) passes when the flag is `true`. The cells of the bins `b < bMin` are
skipped. -/
def rangeValQuickCut (g : MbarGrid) (bMin k₀ k₁ : Nat) : Float × Bool :=
  @WP_N8c.rangeValQ Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast (cfgOf g)
    Float.toBits WP_N8c.opsQuick bMin k₀ k₁

/-- The quick check without the cells of the bins `b < bMin` (the bins above `g.nBins` are never
evaluated): `true` only if `rangeValQuickCut g bMin k₀ k₁` has the flag `true` and is at least
`b`. -/
def rangeQuickCut (g : MbarGrid) (bMin k₀ k₁ : Nat) (b : Float) : Bool :=
  let v := rangeValQuickCut g bMin k₀ k₁
  v.2 && @Elem.leC Float FloatDir.instFast b v.1

/-- The bound that `rangeQuick g k₀ k₁` compares with `b`, with its flag: a shard with this bound
(or a smaller one) passes when the flag is `true`. -/
def rangeValQuick (g : MbarGrid) (k₀ k₁ : Nat) : Float × Bool := rangeValQuickCut g 1 k₀ k₁

/-- **The quick check of Proposition 8.32** on the first squares `k₀ ≤ k < k₁` of `g` on
`Float`: `true` only if the bound `rangeValQuick g k₀ k₁` has the flag `true` and is at least
`b`. -/
def rangeQuick (g : MbarGrid) (k₀ k₁ : Nat) (b : Float) : Bool := rangeQuickCut g 1 k₀ k₁ b

/-- The value of one pair of squares on `Float` at `κ₀`, `c₀` (regressions). -/
def pairValQuick (g : Cfg) (bMin : Nat) (ixa : Int) (iya : Nat) (ixb iyb : Int) : Float × Bool :=
  @WP_N8c.pairValQ Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g Float.toBits
    WP_N8c.opsQuick bMin ixa iya ixb iyb

end Mbar

end TSPCheck
