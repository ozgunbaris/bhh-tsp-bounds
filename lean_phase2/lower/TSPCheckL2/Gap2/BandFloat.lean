/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.Band
import TSPCheck.Arith.FloatDir.Fast
import TSPCheckL2.Gap2.FloatFast

/-!
# The band checker on `Float`

`bandCheckFloat C ts P v` is the band check of `Band.lean` on `Float` with the instance
`FloatFast.instFastN` (equal to `FloatDir.instFast`) at `κ₀`, `c₀` (`kappa0Fast`, `c0Fast`); `piecesSepFloat Ps` checks that the
pieces of one level have separated `r₃` ranges. Their meaning is fixed by
`TSPConstantL2.Gap2.Band.exists_gapData2_of_bandsFloat` (`TSPConstantL2/Gap2Cert/BandFloat.lean`).
-/

namespace TSPCheckL2

namespace Gap2

namespace Band

open TSPCheck

set_option maxHeartbeats 4000000 in
/-- The value of one piece with its flag, on `Float` at `κ₀`, `c₀`. -/
def pieceValFloat (C : Cfg Float) (ts : List Float) (P : Piece Float) : Float × Bool :=
  @pieceVal Float FloatFast.instFastN C FloatDir.kappa0Fast FloatDir.c0Fast ts P

set_option maxHeartbeats 4000000 in
/-- **The band check on `Float`**: `true` only if the piece `P` passes and its value is at least
`v`. -/
def bandCheckFloat (C : Cfg Float) (ts : List Float) (P : Piece Float) (v : Float) : Bool :=
  @bandCheck Float FloatFast.instFastN C FloatDir.kappa0Fast FloatDir.c0Fast ts P v

/-- Separation of the pieces on `Float`. -/
def piecesSepFloat (Ps : List (Piece Float)) : Bool :=
  pairwiseB (@pieceSep Float FloatFast.instFastN) Ps

end Band

end Gap2

end TSPCheckL2
