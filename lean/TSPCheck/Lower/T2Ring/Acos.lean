/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem

/-!
# The Horner chain of the arctangent with tabled constants

Helper module of WP-N12a (the ring term of `T₂`) for `TSPCheck/Lower/T2Ring/Fast.lean`: a copy of
WP-N2a's Horner chain `Elem.atanHorner` of the arctangent series (`TSPCheck/Elem/Trig.lean`,
Appendix A of the paper, paragraph "Arctangent and arccosine", paper:4201-4210) in which the
constants `1/(2j+1)`, rounded down and up, are read from the tables `invOddLoTab`, `invOddHiTab`
instead of being divided again at every term (the device of WP-N8c's
`TSPCheck/Lower/MbarQuick/Area.lean`). The values are the same on every input and for every
instance of `DirArith` (`TSPConstant.WP_N12a.hornerQ_eq`). The code is total and imports only core
Lean.
-/

namespace TSPCheck

namespace WP_N12a

open DirArith

variable {α : Type} [DirArith α]

/-! ## The Horner chain with the constants `1/(2j+1)` from tables -/

/-- The lower bounds `Elem.invOddLo j` for `j < 13`. -/
def invOddLoTab : Array (α × Bool) := ((List.range 13).map fun j => Elem.invOddLo j).toArray

/-- The upper bounds `Elem.invOddHi j` for `j < 13`. -/
def invOddHiTab : Array (α × Bool) := ((List.range 13).map fun j => Elem.invOddHi j).toArray

/-- `Elem.invOddLo j`, from the table for `j < 13`. The default of `getD` is a constant, because
Lean evaluates the argument before the call. -/
@[inline] def invOddLoQ (j : Nat) : α × Bool :=
  if j < 13 then invOddLoTab.getD j (Elem.invOddLo 0) else Elem.invOddLo j

/-- `Elem.invOddHi j`, from the table for `j < 13` (constant default, as `invOddLoQ`). -/
@[inline] def invOddHiQ (j : Nat) : α × Bool :=
  if j < 13 then invOddHiTab.getD j (Elem.invOddHi 0) else Elem.invOddHi j

/-- `Elem.atanHorner` with the tables. -/
def atanHornerQ (wl wh : α × Bool) : Nat → Bool → α × Bool → α × Bool
  | 0, _, b => b
  | j + 1, lower, b =>
    atanHornerQ wl wh j (!lower)
      (if lower then Elem.subLo (invOddLoQ j) (Elem.mulHi wh b)
       else Elem.subHi (invOddHiQ j) (Elem.mulLo wl b))

end WP_N12a

end TSPCheck
