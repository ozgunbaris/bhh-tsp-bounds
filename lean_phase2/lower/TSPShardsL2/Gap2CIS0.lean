/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.BandFloat

/-!
# Shard 0 of the CI instance of the band checker

One `native_decide` of the `Float` band check `TSPCheckL2.Gap2.Band.bandCheckFloat` on one piece:
level `t = 16/1600` (the double `0.01`), one row `r₃ ∈ [1, 1.01]`, `s ∈ [0.1, 0.11]` with the two
`φ` cells `[0, 0.01]`, `[0.01, 0.02]` (eight sub-cells), a coarse `u` grid (`0, 0.05, ..., 1.2`),
8 `φ` bins, `h₁ = 0.0025`, overlap correction off. The bound `ciV` is the value the checker returns
(the double with the bit pattern `4479877574003640192`, about 3.2273e-9; the weight `t = 0.01` times the
sum of the positive sub-cell values). `native_decide` takes a few seconds when Lean interprets the
check (the whole interpreted evaluation of `pieceValFloat` with the imports loaded took 8 s on the
Mac, 17 Dec 09:21 CST).
-/

namespace TSPShardsL2

namespace Gap2CI

open TSPCheckL2.Gap2.Band

/-- The configuration of the CI instance (overlap off). -/
def ciCfg : Cfg Float where
  grid := [Float.ofBits 0, Float.ofBits 4587366580439587226, Float.ofBits 4591870180066957722, Float.ofBits 4594572339843380019, Float.ofBits 4596373779694328218, Float.ofBits 4598175219545276416, Float.ofBits 4599075939470750515, Float.ofBits 4599976659396224614, Float.ofBits 4600877379321698714, Float.ofBits 4601778099247172813, Float.ofBits 4602678819172646912, Float.ofBits 4603129179135383962, Float.ofBits 4603579539098121011, Float.ofBits 4604029899060858061, Float.ofBits 4604480259023595110, Float.ofBits 4604930618986332160, Float.ofBits 4605380978949069210, Float.ofBits 4605831338911806259, Float.ofBits 4606281698874543309, Float.ofBits 4606732058837280358, Float.ofBits 4607182418800017408, Float.ofBits 4607407598781385933, Float.ofBits 4607632778762754458, Float.ofBits 4607857958744122982, Float.ofBits 4608083138725491507]
  edges := [Float.ofBits 0, Float.ofBits 4600745857669934360, Float.ofBits 4605249457297304856, Float.ofBits 4607984497486668242, Float.ofBits 4609753056924675352, Float.ofBits 4611521616362682462, Float.ofBits 4612488097114038738, Float.ofBits 4613372376833042293, Float.ofBits 4614256656552045850]
  h1 := Float.ofBits 4567911030049346683
  ovl := false
  ugrid := #[]
  nth := 32
  nsub := 8
  nsplit := 4
  msec := 64
  cR := []
  cS := []
  cP := [Float.ofBits 0, Float.ofBits 4614256656552045846]

/-- The level of the CI instance: `t = 0.01`. -/
def ciTs : List Float := [Float.ofBits 4576918229304087675]

/-- The piece of the CI instance: one row of two cells. -/
def ciPiece : Piece Float where
  j := 0
  blo := Float.ofBits 4607182418800017408
  bhi := Float.ofBits 4607227454796291113
  rows := [⟨Float.ofBits 4607182418800017408, Float.ofBits 4607227454796291113, Float.ofBits 4591870180066957722, Float.ofBits 4592590756007337001,
    [Float.ofBits 0, Float.ofBits 4576918229304087675, Float.ofBits 4581421828931458171]⟩]

/-- The bound of the CI piece. -/
def ciV : Float := Float.ofBits 4479877574003640192

/-- Shard 0 of the CI instance of the band checker. -/
theorem s0 : bandCheckFloat ciCfg ciTs ciPiece ciV = true := by
  native_decide

end Gap2CI

end TSPShardsL2
