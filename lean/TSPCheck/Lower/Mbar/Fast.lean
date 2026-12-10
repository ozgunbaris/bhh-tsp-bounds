/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Mbar
import TSPCheck.Arith.FloatDir.Fast

/-!
# The check of `M̄` on `Float`

Helper module of WP-N8 (written by WP-N8b): compiled entries of the sum (8.23) of
Proposition 8.32 (`TSPCheck/Lower/Mbar/Core.lean`) at the `Float` instance `FloatDir.instFast` of
WP-N11b, which equals WP-N11's `instDirArithFloat`, at `κ₀`, `c₀`: the check `rangeFast` of a
`Float` shard, its bound `rangeValFast`, and `pairValFast` for regressions.
-/

namespace TSPCheck

namespace Mbar

/-- `pairVal` on `Float` at `κ₀`, `c₀`. -/
def pairValFast (g : Cfg) (ixa : Int) (iya : Nat) (ixb iyb : Int) : Float × Bool :=
  @pairVal Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g ixa iya ixb iyb

/-- `Mbar.range` on `Float` at `κ₀`, `c₀`: the check that a `Float` shard evaluates. -/
def rangeFast (g : MbarGrid) (k₀ k₁ : Nat) (b : Float) : Bool :=
  @range Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g k₀ k₁ b

/-- The bound that `rangeFast g k₀ k₁` compares with `b`, with its flag. -/
def rangeValFast (g : MbarGrid) (k₀ k₁ : Nat) : Float × Bool :=
  @rangeVal Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast (cfgOf g) k₀ k₁

end Mbar

end TSPCheck
