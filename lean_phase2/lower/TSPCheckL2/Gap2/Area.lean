/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Geom.Lens
import TSPCheckL2.Gap2.AtanFast

/-!
# Gap term, far tables: the area `A`, the radius `g` and the test `o ∈ X` at a point

Lean version of `g_pt`, `A_lo_pt`, `A_hi_pt`, `ko_iv` of `gap2/verified_proto/vp_tables.py`;
soundness in `TSPConstantL2/Gap2Cert/AreaSound.lean`. `LevelC` holds enclosures of the level
constants `1/κ`, `1/κ - 1`, `-c - t`, `(-c - t)/κ` (`level_consts`).
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith

variable {α : Type} [DirArith α]

/-- Enclosures of `1/κ`, `1/κ - 1`, `-c - t` and `(-c - t)/κ`. -/
structure LevelC (α : Type) where
  ik : Ival α
  k1 : Ival α
  ct : Ival α
  w0 : Ival α

/-- `g = (r₃ + u - c - t)/κ - r₃` at a point (`g_pt`). -/
def gPt (L : LevelC α) (u r3 : α) : Ival α :=
  ((((Ival.point r3).add (Ival.point u)).add L.ct).mul L.ik).sub (Ival.point r3)

/-- `ρ = r₃ + u` at a point. -/
def rhoPt (u r3 : α) : Ival α := (Ival.point r3).add (Ival.point u)

/-- Lower bound of `A(r₃, u) = |B(x, g) \ B(o, r₃)|`, `|x| = r₃ + u` (`A_lo_pt`). -/
def aLo (L : LevelC α) (u r3 : α) : α × Bool :=
  let g := gPt L u r3
  let ρ := rhoPt u r3
  AF.diffLoF (g.lo, g.ok) (r3, isFin r3) (ρ.lo, ρ.ok)

/-- Upper bound of `A(r₃, u)` (`A_hi_pt`). -/
def aHi (L : LevelC α) (u r3 : α) : α × Bool :=
  let g := gPt L u r3
  let ρ := rhoPt u r3
  let gp := maxChk g.hi zeroUp
  AF.diffHiF (gp.1, g.ok && gp.2) (r3, isFin r3) (ρ.hi, ρ.ok)

/-- `o ∈ X` is certain at `(u, r₃)`: `g - ρ ≥ 0` (`ko_iv`, lower end). -/
def koSure (L : LevelC α) (u r3 : α) : Bool :=
  ((gPt L u r3).sub (rhoPt u r3)).certNonneg

/-- `o ∉ X` is certain at `(u, r₃)`: `g - ρ < 0` (`ko_iv`, upper end below `0`). -/
def koNever (L : LevelC α) (u r3 : α) : Bool :=
  (((gPt L u r3).sub (rhoPt u r3)).neg).certPos

end Gap2

end TSPCheckL2
