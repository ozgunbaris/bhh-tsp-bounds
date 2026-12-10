/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.FloatDir
import TSPCheck.Lower.J
import TSPCheck.Lower.T
import TSPCheck.Lower.T2
import TSPCheck.Lower.T3
import TSPCheck.Lower.Gap
import TSPCheck.Lower.Mbar
import TSPCheck.Lower.W

/-!
# Monomorphic `Float` checks of the lower bound

Helper module of package WP-N11 (BLUEPRINT.md Sections 4.2 and 6.2): the checks of the lower
bound in `Float`, beside the frozen `Fix 64` versions, for the shards of WP-N10b: J
(Proposition 5.3), T (Proposition 6.7), T2 (Proposition 8.12), T3 (Proposition 8.18), Gap
(Proposition 8.24), Mbar (Proposition 8.32) and W (Section 8.6). The constants are the doubles
`κ₀ = 607985949695017 / 2^50` and
`c₀ = -5764607523034235 / 2^56` (the doubles nearest 0.54 and -0.08), given by their bit
patterns. `TSPConstant/Num/FloatModel/Lower.lean` proves the check sound.
-/

namespace TSPCheck

/-- `κ₀ = 607985949695017 / 2^50` as a double, exact. -/
def kappa0Float : Float := Float.ofBits 0x3FE147AE147AE148

/-- `c₀ = -5764607523034235 / 2^56` as a double, exact. -/
def c0Float : Float := Float.ofBits 0xBFB47AE147AE147B

namespace J

/-- The monomorphic check that a `Float` shard evaluates: `rows` in `Float` at `κ₀`, `c₀`. -/
def rowsFloat (g : JGrid) (i₀ i₁ : Nat) (b : Float) : Bool :=
  rows kappa0Float c0Float g i₀ i₁ b

/-- The bound that `rowsFloat g i₀ i₁` compares with `b`, with its flag. -/
def rowsValFloat (g : JGrid) (i₀ i₁ : Nat) : Float × Bool :=
  rowsVal kappa0Float c0Float g i₀ i₁

end J

namespace T

/-- The `Float` check of Proposition 6.7: `T.range` at `κ₀`, `c₀`. -/
def rangeFloat (g : TGrid) (l₀ l₁ : Nat) (b : Float) : Bool :=
  range kappa0Float c0Float g l₀ l₁ b

/-- The bound and flag that `rangeFloat g l₀ l₁` compares with `b`. -/
def rangeValFloat (g : TGrid) (l₀ l₁ : Nat) : Float × Bool :=
  rangeVal kappa0Float c0Float g l₀ l₁

end T

namespace T2

/-- The `Float` check of Proposition 8.12: `T2.range` at `κ₀`, `c₀`. -/
def rangeFloat (g : T2Grid) (l₀ l₁ : Nat) (b : Float) : Bool :=
  range kappa0Float c0Float g l₀ l₁ b

/-- The bound and flag that `rangeFloat g l₀ l₁` compares with `b`. -/
def rangeValFloat (g : T2Grid) (l₀ l₁ : Nat) : Float × Bool :=
  rangeVal kappa0Float c0Float g l₀ l₁

end T2

namespace T3

/-- The `Float` check of Proposition 8.18: `T3.range` at `κ₀`, `c₀`. -/
def rangeFloat (g : T3Grid) (l₀ l₁ : Nat) (b : Float) : Bool :=
  range kappa0Float c0Float g l₀ l₁ b

/-- The bound and flag that `rangeFloat g l₀ l₁` compares with `b`. -/
def rangeValFloat (g : T3Grid) (l₀ l₁ : Nat) : Float × Bool :=
  rangeVal kappa0Float c0Float g l₀ l₁

end T3

namespace Gap

/-- The `Float` check of Proposition 8.24 on the levels `j₀ ≤ j < j₁`: `Gap.levels` at `κ₀`,
`c₀`. -/
def levelsFloat (g : GapGrid) (j₀ j₁ : Nat) (b : Float) : Bool :=
  levels kappa0Float c0Float g j₀ j₁ b

/-- The bound and flag that `levelsFloat g j₀ j₁` compares with `b`. -/
def levelsValFloat (g : GapGrid) (j₀ j₁ : Nat) : Float × Bool :=
  levelsVal kappa0Float c0Float g j₀ j₁

/-- The `Float` block check of Proposition 8.24: `Gap.cellLevels` at `κ₀`, `c₀`. -/
def cellLevelsFloat (g : GapGrid) (i₀ i₁ j₀ j₁ : Nat) (b : Float) : Bool :=
  cellLevels kappa0Float c0Float g i₀ i₁ j₀ j₁ b

/-- The bound and flag that `cellLevelsFloat` compares with `b`. -/
def cellLevelsValFloat (g : GapGrid) (i₀ i₁ j₀ j₁ : Nat) : Float × Bool :=
  cellLevelsVal kappa0Float c0Float g i₀ i₁ j₀ j₁

end Gap

namespace Mbar

/-- The `Float` check of Proposition 8.32: `Mbar.range` at `κ₀`, `c₀`. -/
def rangeFloat (g : MbarGrid) (k₀ k₁ : Nat) (b : Float) : Bool :=
  range kappa0Float c0Float g k₀ k₁ b

end Mbar

namespace W

/-- The `Float` check of the W bound (Section 8.6): `W.range` at `κ₀`, `c₀`. -/
def rangeFloat (g : WGrid) (k₀ k₁ : Nat) (b : Float) : Bool :=
  range kappa0Float c0Float g k₀ k₁ b

end W

end TSPCheck
