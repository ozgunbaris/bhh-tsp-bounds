/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.FloatDir.Fast
import TSPCheck.Lower.TFast.Code

/-!
# A faster `Float` check of `T` (Proposition 6.7)

Package WP-N11b: `T.rangeFast` is the check `T.range` of WP-N5 (Proposition 6.7,
paper:961-1000) in `Float` at `κ₀`, `c₀` (`FloatDir.kappa0Fast`, `FloatDir.c0Fast`), in the
form `WP_N11b.rangeT` of `TSPCheck/Lower/TFast/Code.lean` (the constant of the stop test of the
error-function series is evaluated once), with the instance `FloatDir.instFast`, whose
conversions `ofDyadicDn` and `ofDyadicUp` take a fast path for small numerators. Its values equal
those of `T.range` at `κ₀`, `c₀` with WP-N11's instance `instDirArithFloat` on every input
(`TSPConstant.T_rangeFast_eq`), which is WP-N11's `T.rangeFloat`, and
`TSPConstant.TCells_of_rangesFast` (`TSPConstant/Cert/TFastSound.lean`) is the soundness theorem
for the shards. A shard imports only this module, which imports neither
`TSPCheck/Arith/FloatDir/Lower.lean` nor the other lower checkers.
-/

namespace TSPCheck

namespace T

/-- **The fast `Float` check of Proposition 6.7** on the level cells `l₀ ≤ l < l₁`: `T.range` at
`κ₀`, `c₀`, restructured (`WP_N11b.rangeT`), with the instance `FloatDir.instFast`. -/
def rangeFast (g : TGrid) (l₀ l₁ : Nat) (b : Float) : Bool :=
  @WP_N11b.rangeT Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁ b

/-- The bound and flag that `rangeFast g l₀ l₁` compares with `b`. -/
def rangeValFast (g : TGrid) (l₀ l₁ : Nat) : Float × Bool :=
  @WP_N11b.rangeValT Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁

/-- `T.rangeVal` at `κ₀`, `c₀` with the instance `FloatDir.instFast`, without the restructuring;
for timing comparisons. -/
def rangeValInst (g : TGrid) (l₀ l₁ : Nat) : Float × Bool :=
  @rangeVal Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁

/-- The cell value of `rangeFast` (`WP_N11b.cellPsiT` with `FloatDir.instFast` at `κ₀`, `c₀`) for
bounds `zlo`, `zhi` of the level edges, the strip step `d` and the square `(i, j)` of side `2^-k`.
Precompiled, for timing and regression tests on single cells. -/
def cellPsiFast (zlo zhi d : Float) (i j : Int) (k : Nat) : Float × Bool :=
  @WP_N11b.cellPsiT Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast d (zlo, true)
    (zhi, true) (@TriCell.cell Float FloatDir.instFast i j k)

/-- `cellPsi` with the instance `FloatDir.instFast`, without the restructuring; for timing. -/
def cellPsiInst (zlo zhi d : Float) (i j : Int) (k : Nat) : Float × Bool :=
  @cellPsi Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast d (zlo, true) (zhi, true)
    (@TriCell.cell Float FloatDir.instFast i j k)

/-- `cellPsi` with the instance of WP-N11 (`instDirArithFloat`) at `κ₀`, `c₀`; the reference for
`cellPsiFast` in timing and regression tests. -/
def cellPsiFloat (zlo zhi d : Float) (i j : Int) (k : Nat) : Float × Bool :=
  cellPsi FloatDir.kappa0Fast FloatDir.c0Fast d (zlo, true) (zhi, true) (TriCell.cell i j k)

end T

end TSPCheck
