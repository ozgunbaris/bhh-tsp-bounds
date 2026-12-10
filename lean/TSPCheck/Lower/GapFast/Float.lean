/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.GapFast
import TSPCheck.Arith.FloatDir.Fast

/-!
# The fast check of the gap term in `Float`

Helper module of WP-N7b: the block check `GapFast.blockLevels` of Proposition 8.24 and the sum
(8.15) (paper:2075-2121) in `Float` at the doubles `κ₀`, `c₀`, with the instance
`FloatDir.instFast` of WP-N11b (equal to `instDirArithFloat`, `TSPConstant.WP_N11b.instFast_eq`).
`TSPConstant.GapData_of_fastBlocksFloat` (`TSPConstant/Cert/GapFastSound/Float.lean`) fixes its
meaning. The constants `kappa0F`, `c0F` have the bit patterns of `kappa0Float`, `c0Float` of
WP-N11; they are repeated here so that the module does not import
`TSPCheck/Arith/FloatDir/Lower.lean`, which imports all checkers of the lower bound. The `Fix 64`
forms are in `TSPCheck/Lower/GapFast.lean`.
-/

namespace TSPCheck

namespace GapFast

/-- `κ₀ = 607985949695017 / 2^50` as a double, exact (the bits of `kappa0Float` of WP-N11). -/
def kappa0F : Float := Float.ofBits 0x3FE147AE147AE148

/-- `c₀ = -5764607523034235 / 2^56` as a double, exact (the bits of `c0Float` of WP-N11). -/
def c0F : Float := Float.ofBits 0xBFB47AE147AE147B

/-- The block check in `Float` that a shard evaluates: `blockLevels` at `κ₀`, `c₀` with the
instance `FloatDir.instFast`. -/
def blockLevelsFloat (g : GapGrid) (u₀ u₁ j₀ j₁ : Nat) (b : Float) : Bool :=
  @blockLevels Float FloatDir.instFast kappa0F c0F g u₀ u₁ j₀ j₁ b

/-- The bound and flag that `blockLevelsFloat` compares with `b`. -/
def blockValFloat (g : GapGrid) (u₀ u₁ j₀ j₁ : Nat) : Float × Bool :=
  @blockVal Float FloatDir.instFast kappa0F c0F g u₀ u₁ j₀ j₁

/-- The contributions of the cells `cs` of the slice `k` at the level `j` in `Float` (tests). -/
def sliceContribsFloat (g : GapGrid) (j k : Nat) (cs : List Gap.Cell) :
    List (Gap.Cell × ((Float × Bool) × Bool)) :=
  @sliceContribs Float FloatDir.instFast kappa0F c0F g (Gap.xiNum g j) k cs

end GapFast

end TSPCheck
