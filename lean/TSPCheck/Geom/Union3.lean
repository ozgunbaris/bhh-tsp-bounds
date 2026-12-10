/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Geom.Lens

/-!
# Union of three disks

Owned by WP-N3 (BLUEPRINT.md Sections 2.4 and 4.2), written by its second part WP-N3b: upper
bounds of the area of a union of three disks `B((0,0), r₁) ∪ B((1,0), r₂) ∪ B((cx,cy), r₃)`, the
unions `U` of Lemma 6.1 and Proposition 6.7 (iv), (vi) (paper:970, :976), over every instance of
`TSPCheck.DirArith`. The code is total and imports only core Lean; `TSPConstant/Geom/Union3.lean`
proves it sound for every model `TSPConstant.DirArithModel`.

The bound replaces the case analysis of Lemma A.2 (`lem:union`, paper:4100-4176) by inclusion and
exclusion: `|B₁ ∪ B₂ ∪ B₃| = Σ π r² - Σ Λ + |B₁ ∩ B₂ ∩ B₃|` with lower bounds of the three lens
areas (WP-N3a's `lensLo`, at upper bounds of the distances, paper:4174) and an upper bound of the
triple intersection, the smaller of one lens upper bound and the triangle-plus-caps bound
(BLUEPRINT.md Section 1.2, item 6): for any positively oriented triangle `A, B, C` and the
half-planes `P_k` of its edges, `|B₁ ∩ B₂ ∩ B₃| ≤ |T| + Σ_k |B_k \ P_k|`, so the computed inner
points need no certificate. The result is also at most the sum of the disk areas.

This bound equals the union up to rounding in the cases (N) (a disk inside another), (L) and (G) of
Lemma A.2. Case (C) (a disk covered by the other two, paper:4107) is certified as in the paper,
from lower bounds of the half-widths of the two arcs and of the angle of the triangle of the
centres, and gives the bound of the union of the other two disks; it is tried only when the
computed inner point of the other two circles lies outside the disk (a necessary condition). On 732
unions of the production T loop (`lean_work/wp/WP-N3b.md`) `union3Hi` lies below the production
bound by at most a relative `3·10⁻¹⁴` in every case, case (C) included.

| Function | Result |
|---|---|
| `distIv`, `crossIv` | enclosures of a distance and of a cross product |
| `diskHi r` | upper bound of `π r²` |
| `capHi r e` | upper bound of the cap `capArea r e = r² arccos (e/r) - e √(r² - e²)` (`r > 0`) |
| `lineDistIv` | enclosure of the signed distance from the line through two machine points |
| `innerPts` | approximate inner points `Q₂₃, Q₁₂, Q₁₃` of the three pairs of circles |
| `triCapsAt`, `triCapsHi` | triangle-plus-caps upper bound of the triple intersection |
| `union3HiIE cx cy r1 r2 r3` | the inclusion-and-exclusion bound and the sum of the disk areas |
| `phiLo`, `angleLo` | lower bounds of the half-width of an arc and of an angle |
| `caseC`, `caseCHi` | the bound of a certified case (C) of Lemma A.2 |
| `union3Hi cx cy r1 r2 r3` | **upper bound of the area of the union** |
-/

namespace TSPCheck

namespace Union3

open DirArith

variable {α : Type} [DirArith α]

/-- An enclosure of the distance between two points with coordinate enclosures. -/
def distIv (px py qx qy : Ival α) : Ival α := ((px.sub qx).sqr.add (py.sub qy).sqr).sqrt

/-- An enclosure of the cross product `a.1 b.2 - a.2 b.1`. -/
def crossIv (a1 a2 b1 b2 : Ival α) : Ival α := (a1.mul b2).sub (a2.mul b1)

/-- Upper bound of `π r²`. -/
def diskHi (r : α) : α × Bool :=
  let d := Lens.piIv.mul (Ival.point r).sqr
  (d.hi, d.ok)

/-- **Upper bound of a cap** `capArea R E` at the point `R = r > 0`, `E = e`, from the closed form
`R² arccos (E/R) - E √(R² - E²)` (`TSPConstant.WP_N3b.capArea_eq`). -/
def capHi (r e : α) : α × Bool :=
  let rp := Ival.point r
  let ep := Ival.point e
  let r2 := rp.sqr
  let v := (r2.mul (Lens.acosIv .hi (ep.div rp))).sub (ep.mul (r2.sub ep.sqr).sqrt)
  (v.hi, v.ok && rp.certPos)

/-- An enclosure of the signed distance of the point `(vx, vy)` from the line through the machine
points `p → q`, positive on the left (`TSPConstant.lineDist`). -/
def lineDistIv (px py qx qy : α) (vx vy : Ival α) : Ival α :=
  let pX := Ival.point px
  let pY := Ival.point py
  let qX := Ival.point qx
  let qY := Ival.point qy
  (crossIv (qX.sub pX) (qY.sub pY) (vx.sub pX) (vy.sub pY)).div (distIv qX qY pX pY)

/-- Approximate inner points of the three pairs of circles of `B((0,0), r1)`, `B((1,0), r2)`,
`B((cx,cy), r3)` with `cy > 0`, in plain rounded arithmetic: `(A, B, C) = (Q₂₃, Q₁₂, Q₁₃)`, with a
flag that all three pairs cross. Any machine points give a valid bound in `triCapsHi`; these make
it equal to the triple intersection in case (G) of Lemma A.2 up to rounding. -/
def innerPts (cx cy r1 r2 r3 : α) : (α × α) × (α × α) × (α × α) × Bool :=
  let one : α := ofDyadicDn 1 0
  let sq := fun x : α => mulDn x x
  -- pair (1, 2): (t, u) with t = (1 + r1² - r2²)/2, u = √(r1² - t²)
  let t12 := mulDn (addDn one (subDn (sq r1) (sq r2))) (ofDyadicDn 1 1)
  let w12 := subDn (sq r1) (sq t12)
  let Q12 := (t12, sqrtDn w12)
  -- pair (1, 3): t c + u (cy, -cx), t = (s + r1² - r3²)/(2s), u = √(r1²/s - t²), s = |c|²
  let s13 := addDn (sq cx) (sq cy)
  let t13 := divDn (addDn s13 (subDn (sq r1) (sq r3))) (addDn s13 s13)
  let w13 := subDn (divDn (sq r1) s13) (sq t13)
  let u13 := sqrtDn w13
  let Q13 := (addDn (mulDn t13 cx) (mulDn u13 cy), subDn (mulDn t13 cy) (mulDn u13 cx))
  -- pair (2, 3): (1, 0) + t d + u (-cy, dx), d = (dx, cy) = c - (1, 0)
  let dx := subDn cx one
  let s23 := addDn (sq dx) (sq cy)
  let t23 := divDn (addDn s23 (subDn (sq r2) (sq r3))) (addDn s23 s23)
  let w23 := subDn (divDn (sq r2) s23) (sq t23)
  let u23 := sqrtDn w23
  let Q23 := (subDn (addDn one (mulDn t23 dx)) (mulDn u23 cy), addDn (mulDn t23 cy) (mulDn u23 dx))
  (Q23, Q12, Q13, isPos w12 && isPos s13 && isPos w13 && isPos s23 && isPos w23)

/-- **Triangle and caps at three machine points** (BLUEPRINT.md Section 1.2, item 6): an upper
bound of the area of the intersection of the disks `B(p_k, R_k)`, `k = 1, 2, 3`, by the triangle
`A, B, C` (positively oriented, certified) and the caps of the three disks beyond the edges `BC`,
`CA`, `AB` in this order. A disk is given by enclosures of its centre and its radius `R_k = val r`
(with `r > 0` certified). -/
def triCapsAt (A B C : α × α) (p1x p1y : Ival α) (r1 : α) (p2x p2y : Ival α) (r2 : α)
    (p3x p3y : Ival α) (r3 : α) : α × Bool :=
  let ax := Ival.point A.1
  let ay := Ival.point A.2
  let D := crossIv ((Ival.point B.1).sub ax) ((Ival.point B.2).sub ay)
    ((Ival.point C.1).sub ax) ((Ival.point C.2).sub ay)
  if D.certPos then
    let e1 := lineDistIv B.1 B.2 C.1 C.2 p1x p1y
    let e2 := lineDistIv C.1 C.2 A.1 A.2 p2x p2y
    let e3 := lineDistIv A.1 A.2 B.1 B.2 p3x p3y
    let tri := (Ival.ofDyadic 1 1).mul D
    let tot := Elem.addHi (Elem.addHi (Elem.addHi (tri.hi, tri.ok) (capHi r1 e1.lo))
      (capHi r2 e2.lo)) (capHi r3 e3.lo)
    (tot.1, tot.2 && e1.ok && e2.ok && e3.ok)
  else (A.1, false)

/-- **Triangle and caps for `B((0,0), r1) ∩ B((1,0), r2) ∩ B((cx,cy), r3)`**: the triangle of the
computed inner points `Q₂₃, Q₁₂, Q₁₃` in the orientation that the rounded cross product certifies
positive; the edge `Q₁₂ Q₁₃` belongs to circle 1, `Q₁₂ Q₂₃` to circle 2 and `Q₁₃ Q₂₃` to circle 3.
-/
def triCapsHi (cx cy r1 r2 r3 : α) : α × Bool :=
  let P := innerPts cx cy r1 r2 r3
  if P.2.2.2 then
    let f := triCapsAt P.1 P.2.1 P.2.2.1 Ival.zero Ival.zero r1 (Ival.point cx) (Ival.point cy) r3
      Ival.one Ival.zero r2
    if f.2 then f
    else triCapsAt P.1 P.2.2.1 P.2.1 Ival.zero Ival.zero r1 Ival.one Ival.zero r2
      (Ival.point cx) (Ival.point cy) r3
  else (cx, false)

/-- **The inclusion-and-exclusion bound of a union of three disks** `B((0,0), r1) ∪ B((1,0), r2) ∪
B((cx,cy), r3)` (Appendix A, paragraph "Use of Lemma A.2 in the code", with the triangle-plus-caps
bound in place of the formula of case (G), BLUEPRINT.md Sections 1.2 item 6 and 2.4): the smaller
of the sum of the disk areas and `Σ π r² - Σ Λ̲ + T̄`, where `Λ̲`
are lower bounds of the three lens areas at upper bounds of the distances (paper:4174) and `T̄`
the smaller of `triCapsHi` and the upper bound of the lens of the pair with the smallest `Λ̲`
(every lens bounds the triple intersection; the smallest one is exact in the cases (N) and (L) of
Lemma A.2, triangle and caps in case (G)). -/
def union3HiIE (cx cy r1 r2 r3 : α) : α × Bool :=
  let o : Ival α := Ival.zero
  let e : Ival α := Ival.one
  let px := Ival.point cx
  let py := Ival.point cy
  let d13 := distIv px py o o
  let d23 := distIv px py e o
  let S := Elem.addHi (Elem.addHi (diskHi r1) (diskHi r2)) (diskHi r3)
  let L12 := Lens.lensLo (Elem.chk r1) (Elem.chk r2) (Elem.cUp 1 0)
  let L13 := Lens.lensLo (Elem.chk r1) (Elem.chk r3) (d13.hi, d13.ok)
  let L23 := Lens.lensLo (Elem.chk r2) (Elem.chk r3) (d23.hi, d23.ok)
  let U :=
    if le L12.1 L13.1 && le L12.1 L23.1 then Lens.lensHi (Elem.chk r1) (Elem.chk r2) (Elem.cDn 1 0)
    else if le L13.1 L23.1 then Lens.lensHi (Elem.chk r1) (Elem.chk r3) (d13.lo, d13.ok)
    else Lens.lensHi (Elem.chk r2) (Elem.chk r3) (d23.lo, d23.ok)
  let T := Elem.minHi U (triCapsHi cx cy r1 r2 r3)
  let B := Elem.addHi (Elem.subHi (Elem.subHi (Elem.subHi S L12) L13) L23) T
  Elem.minHi B S

/-- **Lower bound of the half-width `φ = ringPsi r ℓ b`** of the arc of the circle of `B(v, r)`
inside a disk of radius `b` at a distance `ℓ` enclosed by `l`: the arccosine of the upper bound of
the cosine `(r² + ℓ² - b²)/(2rℓ)`. The flag also certifies `r > 0`, `ℓ > 0` and that the cosine is
at most `1`. -/
def phiLo (r b : α) (l : Ival α) : α × Bool :=
  let rp := Ival.point r
  let c := ((rp.sqr.add l.sqr).sub (Ival.point b).sqr).div ((rp.mul l).add (rp.mul l))
  let a := Elem.acosLo (c.hi, c.ok)
  (a.1, a.2 && c.certLe (ofDyadicDn 1 0) && rp.certPos && l.certPos)

/-- **Lower bound of the angle** between two vectors with coordinate enclosures. -/
def angleLo (a1 a2 b1 b2 : Ival α) : α × Bool :=
  let c := ((a1.mul b1).add (a2.mul b2)).div
    ((a1.sqr.add a2.sqr).sqrt.mul (b1.sqr.add b2.sqr).sqrt)
  Elem.acosLo (c.hi, c.ok)

/-- **Case (C) of Lemma A.2 for the disk `B(v_i, r_i)`** (paper:4107, :4122-4131, :4173): if the
lower bounds of the half-widths of its arcs inside `B(v_j, r_j)`, `B(v_k, r_k)` and of the angle at
`v_i` of the triangle of the centres add up to at least `2π`, then `B_i ⊆ B_j ∪ B_k`, and the result
is the upper bound `unionHi` of `|B_j ∪ B_k|`; otherwise the flag is false. -/
def caseC (vix viy vjx vjy vkx vky : Ival α) (ri rj rk : α) : α × Bool :=
  let pj := phiLo ri rj (distIv vjx vjy vix viy)
  let pk := phiLo ri rk (distIv vkx vky vix viy)
  let w := angleLo (vjx.sub vix) (vjy.sub viy) (vkx.sub vix) (vky.sub viy)
  let s := Elem.addLo (Elem.addLo pj pk) w
  let t := Elem.addHi Elem.piHi Elem.piHi
  let ljk := distIv vjx vjy vkx vky
  if s.2 && t.2 && Elem.leC t.1 s.1 && Elem.nonneg rj && Elem.nonneg rk then
    Lens.unionHi (Elem.chk rj) (Elem.chk rk) (ljk.hi, ljk.ok)
  else (ri, false)

/-- **Case (C) for `B((0,0), r1) ∪ B((1,0), r2) ∪ B((cx,cy), r3)`**: tried for a disk only when the
three pairs of circles cross and the computed inner point of the other two circles lies outside
the open disk (necessary for case (C), and cheap); the first certified case gives the bound. -/
def caseCHi (cx cy r1 r2 r3 : α) : α × Bool :=
  let P := innerPts cx cy r1 r2 r3
  let o : Ival α := Ival.zero
  let e : Ival α := Ival.one
  let px := Ival.point cx
  let py := Ival.point cy
  let one : α := ofDyadicDn 1 0
  let sq := fun x : α => mulDn x x
  if P.2.2.2 then
    let c1 := if le (sq r1) (addDn (sq P.1.1) (sq P.1.2)) then caseC o o e o px py r1 r2 r3
      else (r1, false)
    if c1.2 then c1
    else
      let c2 := if le (sq r2) (addDn (sq (subDn P.2.2.1.1 one)) (sq P.2.2.1.2)) then
          caseC e o o o px py r2 r1 r3
        else (r2, false)
      if c2.2 then c2
      else if le (sq r3) (addDn (sq (subDn P.2.1.1 cx)) (sq (subDn P.2.1.2 cy))) then
        caseC px py o o e o r3 r1 r2
      else (r3, false)
  else (r1, false)

/-- **Upper bound of the area of a union of three disks** `B((0,0), r1) ∪ B((1,0), r2) ∪
B((cx,cy), r3)`: the smaller of the inclusion-and-exclusion bound `union3HiIE` and the bound of a
certified case (C) of Lemma A.2 (`caseCHi`). -/
def union3Hi (cx cy r1 r2 r3 : α) : α × Bool :=
  Elem.minHi (union3HiIE cx cy r1 r2 r3) (caseCHi cx cy r1 r2 r3)

end Union3

end TSPCheck
