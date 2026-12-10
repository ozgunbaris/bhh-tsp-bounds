/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.T2Ring.Acos

/-!
# The tabled Horner chain equals WP-N2a's

Helper module of WP-N12a: the Horner chain of the arctangent series with the constants `1/(2j+1)`
from tables (`TSPCheck.WP_N12a.atanHornerQ`, `TSPCheck/Lower/T2Ring/Acos.lean`) equals WP-N2a's
`Elem.atanHorner` (Appendix A, paragraph "Arctangent and arccosine", paper:4201-4210) for every
instance of `DirArith` (`hornerQ_eq`).
-/

namespace TSPConstant

namespace WP_N12a

open TSPCheck TSPCheck.WP_N12a DirArith

variable {α : Type} [DirArith α]

/-- An entry of an array of the values of `f` on `0, …, n - 1`. -/
theorem getD_map_range' {β : Type} (n : Nat) (f : Nat → β) (j : Nat) (hj : j < n) (d : β) :
    ((List.range n).map f).toArray.getD j d = f j := by
  simp [Array.getD, hj]

theorem invOddLoQ_eq' (j : Nat) : invOddLoQ (α := α) j = Elem.invOddLo j := by
  unfold invOddLoQ invOddLoTab
  split
  · next h => exact getD_map_range' 13 _ j h _
  · rfl

theorem invOddHiQ_eq' (j : Nat) : invOddHiQ (α := α) j = Elem.invOddHi j := by
  unfold invOddHiQ invOddHiTab
  split
  · next h => exact getD_map_range' 13 _ j h _
  · rfl

/-- **The tabled Horner chain equals WP-N2a's `Elem.atanHorner`.** -/
theorem hornerQ_eq (wl wh : α × Bool) :
    ∀ (n : Nat) (lower : Bool) (b : α × Bool),
      atanHornerQ wl wh n lower b = Elem.atanHorner wl wh n lower b
  | 0, _, _ => rfl
  | n + 1, lower, b => by
    simp only [atanHornerQ, Elem.atanHorner, invOddLoQ_eq', invOddHiQ_eq', hornerQ_eq wl wh n]

end WP_N12a

end TSPConstant
