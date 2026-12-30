/-
Lookahead package (task B1, 16 December 2026), checker module 2 of 5: the layout of the stored
table. Core Lean only.

A state of the full table is `(f, c, l)`: a frontier state `f < F`, a class configuration `c < NC`
(digits as in lean2) and the lookahead cell `l < nLY` of the next height. The stored table keeps
lean2's lumped and reflected layout of `(f, c)` (`TSPCheck2.Upper.lpos`, unchanged) and puts the
`nLY` lookahead cells next to each other: the state `(f, c, l)` is read at
`nLY · lpos(f, c) + l'`, with `l' = nLY - 1 - l` when lean2's layout reflects `(f, c)` and `l' = l`
otherwise (the reflection of the strip maps the lookahead cell `l` to `nLY - 1 - l`; this is the
layout of `rs_engine.py`). No proof needs a property of the layout: every layout defines some full
table `Vfull(f, c, l) = rd32 Vst (lposY ly dg f l)`, and the check tests the inequality at every
state of that full table.
-/
import TSPCheck2.Upper.Layout

namespace TSPCheck3.Upper

open TSPCheck.Upper TSPCheck2.Upper

/-- The layout of a stored table: lean2's layout of the class configurations and the number of
lookahead cells. -/
structure LayoutY where
  lay : Layout
  nLY : Nat

/-- lean2's reflection test of `lpos`: reflection is on and the height of the oldest relevant
position of `f` lies in the upper half. -/
def flipAt (lay : Layout) (dg : Array Nat) (f : Nat) : Bool :=
  let j := lay.jstar.getD f 1
  lay.refl && decide (lay.Ny ≤ 2 * dg.getD (2 * (j - 1)) 0)

/-- The stored position of the state `(f, c, l)` for the digits `dg` of `c`. -/
def lposY (ly : LayoutY) (dg : Array Nat) (f l : Nat) : Nat :=
  ly.nLY * lpos ly.lay dg f + (if flipAt ly.lay dg f then ly.nLY - 1 - l else l)

/-- The number of entries of the stored table. -/
def LayoutY.size (ly : LayoutY) : Nat := ly.nLY * ly.lay.size

/-- The layout with lumping and reflection of the late-decision automaton of window 5 for an
`Ng × Ny` grid and `nLY` lookahead cells. -/
def mkLayoutY (A : AutTables) (Ng Ny nLY : Nat) : LayoutY := { lay := mkLayout A Ng Ny true true, nLY }

end TSPCheck3.Upper
