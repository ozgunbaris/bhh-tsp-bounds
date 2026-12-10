/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem

/-!
# Cell geometry of triangles

Owned by WP-N3 (BLUEPRINT.md Sections 2.4 and 4.2), written by its second part WP-N3b: the
geometry of the cells of Proposition 6.7 (`prop:Tcells`, paper:961-1000) over every instance of
`TSPCheck.DirArith`, by the method of Appendix A, paragraph "Angle bounds" (paper:4236-4243). The
code is total and imports only core Lean; `TSPConstant/Geom/TriCell.lean` proves it sound for every
model `TSPConstant.DirArithModel`.

A cell square is `[i h, (i+1) h] × [j h, (j+1) h]` with `h = 2^-k` (the squares `𝒵_l` of
Proposition 6.7 with `h_l = 2^-k`, paper:965-966).

| Function | Result |
|---|---|
| `sqInD i j k` | exact integer test that the square lies in `D` |
| `centerC i k` | the coordinate `(2i + 1)/2^(k+1)` of the centre `ẑ` |
| `radius i j k zx zy` | an upper bound `δ` of `|z - ẑ|` over the square (the `h/√2` of (i)) |
| `distIv zx zy px py` | an enclosure of `|ẑ - p|` |
| `sideIv zx zy δ px py` | an enclosure `|ẑ - p| ± δ` of `|z - p|` for `|z - ẑ| ≤ δ` ((i)) |
| `angleHi a1 a2 b1 b2` | an upper bound of the angle between two vectors |
| `marginHi δ d` | an upper bound `1.05 δ/D ≥ arcsin (δ/D)` of the change of a direction ((iii)) |
| `geoAt zx zy δ` | sides `λ₁₃`, `λ₂₃` and angle bounds `ω̄₁, ω̄₂, ω̄₃` for `|z - ẑ| ≤ δ` |
| `cell i j k` | all of the above for the square `(i, j)` of side `2^-k` |

The angle bound `ω̄_i` is the angle of the triangle `(0, 0), (1, 0), ẑ` at the vertex plus the
margins `ε(p) = arcsin (δ/|ẑ - p|)`: `ε((0,0))` at `(0, 0)`, `ε((1,0))` at `(1, 0)`, both at `z`,
with `arcsin x ≤ 1.05 x` for `x ≤ 1/2`, and the bound `π` when `δ/|ẑ - p| ≤ 1/2` is not certified
(paper:4241); every bound is capped at `π`. A file should not open the namespaces `TSPCheck.Elem`
and `TSPCheck.Ival` together (WP-N2a); this module writes `Elem.` and `Ival.` in front of their
names.
-/

namespace TSPCheck

namespace TriCell

open DirArith

/-- **The test that a grid square lies in `D`** (paper:965-966): the closed square
`[i h, (i+1) h] × [j h, (j+1) h]` with `h = 2^-k` lies in `D` when `j ≥ 0`, `(i+1) h ≤ 1/2` and
the corner `(i h, (j+1) h)`, the point of the square farthest from `(1, 0)`, satisfies
`(1 - i h)² + ((j+1) h)² ≤ 1`. Exact in `Int`. -/
def sqInD (i j : Int) (k : Nat) : Bool :=
  decide (0 ≤ j) && decide (2 * (i + 1) ≤ (2 : Int) ^ k) &&
    decide (((2 : Int) ^ k - i) ^ 2 + (j + 1) ^ 2 ≤ (2 : Int) ^ (2 * k))

variable {α : Type} [DirArith α]

/-- The coordinate `(2i + 1)/2^(k+1)` of the centre of the square, rounded down (exact for
`Fix p` with `k < p`). -/
@[inline] def centerC (i : Int) (k : Nat) : α := ofDyadicDn (2 * i + 1) (k + 1)

/-- An enclosure of `max (|i/2^k - c|, |(i+1)/2^k - c|)`, the largest distance of a coordinate of
the square from `c`. -/
def spanIv (i : Int) (k : Nat) (c : α) : Ival α :=
  Ival.max ((Ival.ofDyadic i k).sub (Ival.point c)).abs
    ((Ival.ofDyadic (i + 1) k).sub (Ival.point c)).abs

/-- **The radius `δ` of a square**: an upper bound of `|z - ẑ|` for every point `z` of the square
`[i/2^k, (i+1)/2^k] × [j/2^k, (j+1)/2^k]` and the machine point `ẑ = (zx, zy)`; it is `h/√2`
rounded up when `ẑ` is the centre (Proposition 6.7, `δ = h_l/√2`). -/
def radius (i j : Int) (k : Nat) (zx zy : α) : α × Bool :=
  let d := ((spanIv i k zx).sqr.add (spanIv j k zy).sqr).sqrt
  (d.hi, d.ok)

/-- An enclosure of `|ẑ - p|` for a point `p` with enclosures `px`, `py` of its coordinates. -/
def distIv (zx zy : α) (px py : Ival α) : Ival α :=
  (((Ival.point zx).sub px).sqr.add ((Ival.point zy).sub py).sqr).sqrt

/-- **Side enclosure over a cell** (Proposition 6.7 (i)): `|ẑ - p| ± δ` encloses `|z - p|` for
every `z` with `|z - ẑ| ≤ δ`. -/
def sideIv (zx zy δ : α) (px py : Ival α) : Ival α :=
  (distIv zx zy px py).add (Ival.mkChk (neg δ) δ true)

/-- **Upper bound of the angle** between two vectors with coordinate enclosures `a1, a2` and
`b1, b2`: the arccosine of a lower bound of the cosine `⟨a, b⟩ / (|a| |b|)`, at most `π`. -/
def angleHi (a1 a2 b1 b2 : Ival α) : α × Bool :=
  let c := ((a1.mul b1).add (a2.mul b2)).div
    ((a1.sqr.add a2.sqr).sqrt.mul (b1.sqr.add b2.sqr).sqrt)
  Elem.minHi (Elem.acosHi (c.lo, c.ok)) Elem.piHi

/-- **The margin of a direction** (paper:4238-4241): an upper bound of `arcsin (δ / D)` for an
enclosure `d` of `D = |ẑ - p|`, by `arcsin x ≤ 1.05 x`; the flag is set only when `D > 0` and
`δ / D ≤ 1/2` are certified, so that the bound is a bound of the change of the direction from `p`
for `|z - ẑ| ≤ δ` (otherwise the angle bound becomes `π`). -/
def marginHi (δ : α) (d : Ival α) : α × Bool :=
  let r := (Ival.point δ).div d
  if d.certPos && r.certNonneg && r.certLe (ofDyadicDn 1 1) then Elem.asinHiLin (r.hi, r.ok)
  else (δ, false)

/-- The cell geometry of Proposition 6.7 (i), (iii) at a machine point `ẑ` with radius `δ`:
enclosures of the sides `|z|` (`l02`) and `|z - (1, 0)|` (`l12`) and upper bounds of the three
angles of the triangle `(0, 0), (1, 0), z`, valid for every `z` with `|z - ẑ| ≤ δ` (the angle
bounds when `ok`). -/
structure Geo (α : Type) where
  /-- side `λ₁₃ = |z|` -/
  l02 : Ival α
  /-- side `λ₂₃ = |z - (1, 0)|` -/
  l12 : Ival α
  /-- angle at `(0, 0)` -/
  om0 : α
  /-- angle at `(1, 0)` -/
  om1 : α
  /-- angle at `z` -/
  om2 : α
  /-- validity of the three angle bounds -/
  ok : Bool

/-- **The cell geometry** at `ẑ = (zx, zy)` and radius `δ` (paper:965-967, :4236-4243): the sides
`|ẑ - p| ± δ` and the angle bounds `ω̄_i`, the angle of the triangle `(0,0), (1,0), ẑ` plus the
margins `ε((0,0))` at `(0, 0)`, `ε((1,0))` at `(1, 0)` and both at `z`, at most `π`. -/
def geoAt (zx zy δ : α) : Geo α :=
  let o : Ival α := Ival.zero
  let e : Ival α := Ival.one
  let px := Ival.point zx
  let py := Ival.point zy
  let m0 := marginHi δ (distIv zx zy o o)
  let m1 := marginHi δ (distIv zx zy e o)
  let b0 := angleHi e o px py
  let b1 := angleHi (px.sub e) py e.neg o
  let b2 := angleHi px.neg py.neg (e.sub px) py.neg
  let om0 := Elem.minHi (Elem.addHi b0 m0) Elem.piHi
  let om1 := Elem.minHi (Elem.addHi b1 m1) Elem.piHi
  let om2 := Elem.minHi (Elem.addHi (Elem.addHi b2 m0) m1) Elem.piHi
  { l02 := sideIv zx zy δ o o, l12 := sideIv zx zy δ e o, om0 := om0.1, om1 := om1.1,
    om2 := om2.1, ok := om0.2 && om1.2 && om2.2 }

/-- The data of a grid square: its centre `ẑ`, its radius `δ` and the cell geometry. -/
structure Cell (α : Type) where
  /-- first coordinate of `ẑ` -/
  zx : α
  /-- second coordinate of `ẑ` -/
  zy : α
  /-- radius: every point of the square is within `δ` of `ẑ` -/
  delta : α
  /-- sides and angle bounds for every point within `δ` of `ẑ` -/
  geo : Geo α
  /-- the square lies in `D`, and `δ` and the angle bounds are valid -/
  ok : Bool

/-- **The cell of the grid square `(i, j)` of side `2^-k`** (Proposition 6.7 (i), (iii)): centre,
radius and geometry; `ok` also contains the test `sqInD`. -/
def cell (i j : Int) (k : Nat) : Cell α :=
  let zx : α := centerC i k
  let zy : α := centerC j k
  let r := radius i j k zx zy
  let g := geoAt zx zy r.1
  { zx, zy, delta := r.1, geo := g, ok := sqInD i j k && r.2 && g.ok }

end TriCell

end TSPCheck
