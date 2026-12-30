/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.FloatDir.Fast

/-!
# `FloatDir.instFast` with native comparisons

`instFastN` is the `DirArith Float` instance `FloatDir.instFast` with the finiteness test and the
comparison written on the processor's comparisons of doubles (`lean_float_decLt`, inlined by the
compiler), in place of the order key on the bit pattern (`lean_float_to_bits`, a runtime call):

* `isFinN x = (-∞ < x) && (x < +∞)`;
* `leN x y`: `true` if `x < y`, `false` if `y < x`, otherwise (equal values, `±0`, `NaN`) the order
  key of `FloatDir.le`;
* `ofDyadicDnM`, `ofDyadicUpM`: `ofDyadicDnF`, `ofDyadicUpF` with the four values of the `π` bounds
  `Elem.piLo`, `Elem.piHi` (`57952155664616982739 / 2^64`, `57952155664616982740 / 2^64`) and of
  `π/2` (the same numerators over `2^65`) taken from constants computed once (`piDn64`, ...).
  These numerators exceed `2^53`, so `ofDyadicDnF` takes the general path with `Nat` shifts and
  literals rebuilt from decimal strings on every call; a log of the band checker on five gate rows
  (17 Dec, `scratchpad/s2sp4/DyLog.lean`) counted 3.3 million such calls, all with these four
  arguments except two.

`TSPConstantL2/Gap2Cert/FloatFastEq.lean` proves `isFinN = FloatDir.isFin`, `leN = FloatDir.le` from
Lean's `Float.Model`, hence `instFastN = FloatDir.instFast` (`instFastN_eq`): every check at
`instFastN` computes the same values as at `instFast`, and every soundness theorem applies
unchanged.
-/

namespace TSPCheckL2

namespace Gap2

namespace FloatFast

open TSPCheck

/-- `+∞`. -/
def posInfN : Float := Float.ofBits 0x7FF0000000000000

/-- `-∞`. -/
def negInfN : Float := Float.ofBits 0xFFF0000000000000

/-- The numerator of `Elem.piLo` (`π⁻ = piNumLo / 2^64`). -/
def piNumLo : Int := 57952155664616982739

/-- The numerator of `Elem.piHi` (`π⁺ = piNumHi / 2^64`). -/
def piNumHi : Int := 57952155664616982740

/-- `ofDyadicDnF piNumLo 64`, computed once. -/
def piDn64 : Float := FloatDir.ofDyadicDnF piNumLo 64

/-- `ofDyadicUpF piNumHi 64`, computed once. -/
def piUp64 : Float := FloatDir.ofDyadicUpF piNumHi 64

/-- `ofDyadicDnF piNumLo 65`, computed once. -/
def piDn65 : Float := FloatDir.ofDyadicDnF piNumLo 65

/-- `ofDyadicUpF piNumHi 65`, computed once. -/
def piUp65 : Float := FloatDir.ofDyadicUpF piNumHi 65

/-- `ofDyadicDnF` with the two `π` arguments read from `piDn64`, `piDn65`. -/
def ofDyadicDnM (m : Int) (k : Nat) : Float :=
  if k == 64 && m == piNumLo then piDn64
  else if k == 65 && m == piNumLo then piDn65
  else FloatDir.ofDyadicDnF m k

/-- `ofDyadicUpF` with the two `π` arguments read from `piUp64`, `piUp65`. -/
def ofDyadicUpM (m : Int) (k : Nat) : Float :=
  if k == 64 && m == piNumHi then piUp64
  else if k == 65 && m == piNumHi then piUp65
  else FloatDir.ofDyadicUpF m k

/-- `FloatDir.isFin` by two native comparisons. -/
@[inline] def isFinN (x : Float) : Bool := decide (negInfN < x) && decide (x < posInfN)

/-- `FloatDir.le` by native comparisons, with the order key for equal values and `NaN`. -/
@[inline] def leN (x y : Float) : Bool :=
  if x < y then true else if y < x then false else FloatDir.le x y

/-- `FloatDir.instFast` with `isFinN`, `leN`, `ofDyadicDnM`, `ofDyadicUpM`; equal to it
(`FloatFastEq.instFastN_eq`). -/
@[inline, instance_reducible] def instFastN : DirArith Float where
  ofDyadicDn := ofDyadicDnM
  ofDyadicUp := ofDyadicUpM
  neg := Float.neg
  addDn := FloatDir.addDn
  addUp := FloatDir.addUp
  mulDn := FloatDir.mulDn
  mulUp := FloatDir.mulUp
  divDn := FloatDir.divDn
  divUp := FloatDir.divUp
  sqrtDn := FloatDir.sqrtDn
  sqrtUp := FloatDir.sqrtUp
  le := leN
  isFin := isFinN

end FloatFast

end Gap2

end TSPCheckL2
