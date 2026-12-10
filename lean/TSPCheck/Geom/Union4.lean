/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Geom.Lens

/-!
# Areas of intersections of up to four disks

Owned by WP-N8 (BLUEPRINT.md Section 4.2), written by its continuation WP-N8b: two-sided
enclosures of the area of the intersection of one to four disks, from which the check of `M̄`
(Proposition 8.32, `prop:Mcells`) forms the areas of the unions `u(I)` of Lemma A.1
(`lem:power`, paper:4049-4105) and the Venn atoms of Lemma 8.29 by inclusion and exclusion.

`interIv ds` returns:

* for one disk `π r²`, for two disks WP-N3a's lens enclosure;
* for three or four disks, after removing every disk that contains another disk of the list
  (`inside`, `prune`), the exact formula of `TSPConstant.WP_N8b.volume_eq_sum`: with `p` a point
  of the intersection `K` and `v_0, …, v_{n-1}` the vertices of its boundary in counterclockwise
  order (intersection points of two circles, `vtxIv`, or points that split an arc, `sptIv`),
  `|K| = ∑_k (cross2 (v_k - p) (v_{k+1} - p) / 2 + capArea_k)`, where `capArea_k` is the part of
  the disk of the arc `k` beyond the chord `v_k v_{k+1}` (`capIv`, by `2 arctan` of a ratio of
  the half chord); the order and the point `p` are found without rounding control and then
  certified (`certAll`: `p` and the vertices lie in every disk, the consecutive cross products are
  positive, the sectors are pairwise separated by a line through `p`, and each cap lies in its
  sector and in every disk by the multiplier certificate `kktOK` or the disk certificate
  `diskOK`);
* `[0, 0]` when an emptiness certificate with weights holds (`emptyOK`), and otherwise, when a
  certification fails, the valid enclosure `[0, min of the lens enclosures]` (`fallbackIv`).

A disk is a record `Dk` of three exact values (centre and radius); the soundness theorems in
`TSPConstant/Geom/Union4/Check.lean` take the real disks with centres `(val x, val y)` and radii
`val r ≥ 0`. The code is total and imports only core Lean through WP-N3a's module.
-/

namespace TSPCheck

namespace Union4

open DirArith

variable {α : Type} [DirArith α]

/-- A disk with exact centre `(x, y)` and exact radius `r`. -/
structure Dk (α : Type) where
  x : α
  y : α
  r : α

instance : Inhabited (Dk α) := ⟨⟨zeroDn, zeroDn, zeroDn⟩⟩

/-- The point interval of an exact value. -/
@[inline] def pt (x : α) : Ival α := Ival.point x

/-- The enclosure of `cross2 (ux, uy) (wx, wy) = ux wy - uy wx`. -/
@[inline] def crossIv (ux uy wx wy : Ival α) : Ival α := (ux.mul wy).sub (uy.mul wx)

/-- The enclosure of the power `|z - c|² - r²` of a point `z` with enclosures `zx`, `zy`. -/
def pwIv (d : Dk α) (zx zy : Ival α) : Ival α :=
  ((zx.sub (pt d.x)).sqr.add (zy.sub (pt d.y)).sqr).sub (pt d.r).sqr

/-- The enclosure of the squared distance of two centres. -/
def d2Iv (d e : Dk α) : Ival α := ((pt e.x).sub (pt d.x)).sqr.add ((pt e.y).sub (pt d.y)).sqr

/-- `true` only if `B_d ⊆ B_e`: `r_d ≤ r_e` and `|c_d - c_e|² ≤ (r_e - r_d)²`. -/
def inside (d e : Dk α) : Bool :=
  let q := (pt e.r).sub (pt d.r)
  q.certNonneg && (d2Iv d e).certLeIv q.sqr

/-- The enclosure of `π r²`. -/
def diskIv (d : Dk α) : Ival α := Lens.piIv.mul (pt d.r).sqr

/-- The enclosure of the area of `B_d ∩ B_e` (WP-N3a's lens). -/
def lens2 (d e : Dk α) : Ival α := Lens.lensIv (pt d.r) (pt e.r) (d2Iv d e).sqrt

/-! ## Removing disks that contain another disk -/

/-- One step: the first disk `m` that contains another disk of the list is removed. -/
def pruneStep (ds : List (Dk α)) : Option (List (Dk α)) :=
  match (List.range ds.length).find? (fun m => (List.range ds.length).any fun i =>
      i != m && inside ds[i]! ds[m]!) with
  | some m => some (ds.eraseIdx m)
  | none => none

/-- Repeated `pruneStep`, at most `f` times. -/
def prune : Nat → List (Dk α) → List (Dk α)
  | 0, ds => ds
  | f + 1, ds =>
    match pruneStep ds with
    | some ds' => prune f ds'
    | none => ds

/-! ## Vertices -/

/-- Enclosures of the intersection point on the left of `c_d → c_e` of the two circles
(`a + τ D + λ rot D` with `D = c_e - c_d`); the flags hold only if the circles cross. -/
def vtxIv (d e : Dk α) : Ival α × Ival α :=
  let Dx := (pt e.x).sub (pt d.x)
  let Dy := (pt e.y).sub (pt d.y)
  let d2 := Dx.sqr.add Dy.sqr
  let r2 := (pt d.r).sqr
  let τ := ((d2.add r2).sub (pt e.r).sqr).div (d2.add d2)
  let q := (r2.div d2).sub τ.sqr
  let l := q.sqrt
  let px := ((pt d.x).add (τ.mul Dx)).sub (l.mul Dy)
  let py := ((pt d.y).add (τ.mul Dy)).add (l.mul Dx)
  let ok := q.certNonneg
  (⟨px.lo, px.hi, px.ok && ok⟩, ⟨py.lo, py.hi, py.ok && ok⟩)

/-- Enclosures of the point of the circle of `d` in the direction `(wx, wy)`. -/
def sptIv (d : Dk α) (wx wy : α) : Ival α × Ival α :=
  let f := (pt d.r).div ((pt wx).sqr.add (pt wy).sqr).sqrt
  ((pt d.x).add (f.mul (pt wx)), (pt d.y).add (f.mul (pt wy)))

/-- A vertex of the boundary: the arc before it lies on the circle `i`, the arc after it on the
circle `j`; an intersection point of the two circles (`sp = false`) or a point of the circle
`i = j` in the direction `(wx, wy)` (`sp = true`); `px`, `py` enclose the point. -/
structure Vt (α : Type) where
  i : Nat
  j : Nat
  sp : Bool
  wx : α
  wy : α
  px : Ival α
  py : Ival α

instance : Inhabited (Vt α) := ⟨⟨0, 0, false, zeroDn, zeroDn, Ival.zero, Ival.zero⟩⟩

/-- The intersection points of two circles of the list that lie in all other disks. -/
def keptVerts (ds : List (Dk α)) : List (Vt α) :=
  (List.range ds.length).flatMap fun i => (List.range ds.length).filterMap fun j =>
    if i == j then none
    else
      let v := vtxIv ds[i]! ds[j]!
      if v.1.ok && v.2.ok && (List.range ds.length).all (fun m =>
          m == i || m == j || (pwIv ds[m]! v.1 v.2).certNonpos)
      then some ⟨i, j, false, zeroDn, zeroDn, v.1, v.2⟩
      else none

/-- The point of the circle `v.j` after the vertex `v` of a lens, in the direction of the centre
`v.i`. -/
def splitAfter (ds : List (Dk α)) (v : Vt α) : Vt α :=
  let d := ds[v.j]!
  let e := ds[v.i]!
  let wx := subDn e.x d.x
  let wy := subDn e.y d.y
  let s := sptIv d wx wy
  ⟨v.j, v.j, true, wx, wy, s.1, s.2⟩

/-- The vertices: the kept intersection points, and for a lens the two points that split its
arcs. -/
def structVerts (ds : List (Dk α)) : List (Vt α) :=
  match keptVerts ds with
  | [v0, v1] => [v0, splitAfter ds v0, v1, splitAfter ds v1]
  | vs => vs

/-! ## The interior point and the order -/

/-- Sum of the lower ends of the coordinates of the vertices. -/
def sumLo : List (Vt α) → α × α
  | [] => (zeroDn, zeroDn)
  | v :: vs => let s := sumLo vs; (addDn v.px.lo s.1, addDn v.py.lo s.2)

/-- An approximate centre of the vertices (no rounding control: any point that passes the
checks serves). -/
def centre (vs : List (Vt α)) : α × α :=
  let s := sumLo vs
  let n : α := ofDyadicDn vs.length 0
  (divDn s.1 n, divDn s.2 n)

/-- `true` for directions in the upper half (angle in `[0, π)`), approximately. -/
@[inline] def upperHalf (ux uy : α) : Bool := !(le uy zeroDn) || (le zeroDn uy && !(le ux zeroDn))

/-- The approximate angular order around `p`. -/
def before (p : α × α) (v w : Vt α) : Bool :=
  let ux := subDn v.px.lo p.1
  let uy := subDn v.py.lo p.2
  let wx := subDn w.px.lo p.1
  let wy := subDn w.py.lo p.2
  let hu := upperHalf ux uy
  let hw := upperHalf wx wy
  if hu != hw then hu else !(le (subDn (mulDn ux wy) (mulDn uy wx)) zeroDn)

/-! ## The certificates -/

/-- The cone test of the multiplier certificate (`TSPConstant.WP_N8b.InCone`). -/
def coneOK (u1x u1y u2x u2y gx gy : Ival α) : Bool :=
  let s := crossIv u1x u1y u2x u2y
  let c1 := crossIv u1x u1y gx gy
  let c2 := crossIv gx gy u2x u2y
  (s.certPos && c1.certNonneg && c2.certNonneg) || (s.neg.certPos && c1.certNonpos && c2.certNonpos)

/-- The multiplier certificate for the cap of `d` beyond the chord `v → w` at the point `C`
(enclosures `cx`, `cy`) for the affine function with gradient `(gx, gy)`; `gC = none` when its
value at `C` is `0` by construction. -/
def kktOK (d : Dk α) (vx vy wx wy cx cy gx gy : Ival α) (gC : Option (Ival α)) : Bool :=
  coneOK (cx.sub (pt d.x)) (cy.sub (pt d.y)) (wy.sub vy).neg (wx.sub vx) gx gy &&
    match gC with
    | none => true
    | some g => g.certNonpos

/-- The certificate for an affine function that vanishes at both ends `v`, `w` of the chord: it
is `t` times the chord function with `t = ⟨g, rot (w - v)⟩ / |w - v|² ≥ 0`. -/
def parOK (vx vy wx wy gx gy : Ival α) : Bool :=
  ((gx.mul (wy.sub vy).neg).add (gy.mul (wx.sub vx))).certNonneg

/-- The slab certificate for the cap of `d` beyond the chord `v → w` (centre on the other side):
the cap lies in `{v + σ u + τ rot u : 0 ≤ σ ≤ 1, -H ≤ τ ≤ 0}` with `u = w - v`,
`H = |u|² / (√(4 c² + |u|⁴) + 2 c)` and `c = cross2 u (a - v) ≥ 0`, so an affine function with
gradient `g` and values `gv`, `gw` at `v`, `w` is at most `max gv gw + H · max 0 (-⟨g, rot u⟩)`
on the cap. -/
def slabOK (d : Dk α) (vx vy wx wy gx gy gv gw : Ival α) : Bool :=
  let ux := wx.sub vx
  let uy := wy.sub vy
  let c := crossIv ux uy ((pt d.x).sub vx) ((pt d.y).sub vy)
  let n2 := ux.sqr.add uy.sqr
  let k := (gx.mul uy.neg).add (gy.mul ux)
  let q := (((c.sqr.add c.sqr).add (c.sqr.add c.sqr)).add n2.sqr).sqrt
  let e := ((Ival.zero.max k.neg).mul n2).add ((q.add (c.add c)).mul (gv.max gw))
  c.certNonneg && e.certNonpos

/-- The disk certificate: `G(c) ≤ 0` and `r² |g|² ≤ G(c)²`. -/
def diskOK (d : Dk α) (gx gy gc : Ival α) : Bool :=
  gc.certNonpos && ((pt d.r).sqr.mul (gx.sqr.add gy.sqr)).certLeIv gc.sqr

/-- The certificates of the cap of the arc after `v` (to the next vertex `w`): in the sector of
`p` (directions `dv = v - p`, `dw = w - p`) and in every disk of the list. -/
def capOK (ds : List (Dk α)) (v w : Vt α) (dvx dvy dwx dwy : Ival α) : Bool :=
  let c := v.j
  let d := ds[c]!
  kktOK d v.px v.py w.px w.py v.px v.py dvy dvx.neg none &&
  kktOK d v.px v.py w.px w.py w.px w.py dwy.neg dwx none &&
  (List.range ds.length).all fun m =>
    m == c ||
      let e := ds[m]!
      let gx := ((pt d.x).sub (pt e.x)).add ((pt d.x).sub (pt e.x))
      let gy := ((pt d.y).sub (pt e.y)).add ((pt d.y).sub (pt e.y))
      (m == v.i && m == w.j && parOK v.px v.py w.px w.py gx gy) ||
      kktOK d v.px v.py w.px w.py v.px v.py gx gy
          (if m == v.i then none else some (pwIv e v.px v.py)) ||
        kktOK d v.px v.py w.px w.py w.px w.py gx gy
          (if m == w.j then none else some (pwIv e w.px w.py)) ||
        slabOK d v.px v.py w.px w.py gx gy (pwIv e v.px v.py) (pwIv e w.px w.py) ||
        diskOK d gx gy ((pwIv e (pt d.x) (pt d.y)).add (pt d.r).sqr)

/-- The separation of the sectors `k` and `l` (directions `a0, a1` and `b0, b1`) by a line
through `p` with direction `(wx, wy)`. -/
def sepOK (wx wy a0x a0y a1x a1y b0x b0y b1x b1y : Ival α) : Bool :=
  (crossIv wx wy a0x a0y).neg.certPos && (crossIv wx wy a1x a1y).neg.certPos &&
    (crossIv wx wy b0x b0y).certPos && (crossIv wx wy b1x b1y).certPos

/-- An approximate direction between the later of `a1`, `-b1` and the earlier of `b0`, `-a0`
(lower ends of the enclosures). -/
def sepDir (a0x a0y a1x a1y b0x b0y b1x b1y : α) : α × α :=
  let cr (ux uy wx wy : α) : α := subDn (mulDn ux wy) (mulDn uy wx)
  let lo : α × α := if le (cr a1x a1y (neg b1x) (neg b1y)) zeroDn then (a1x, a1y)
    else (neg b1x, neg b1y)
  let hi : α × α := if le zeroDn (cr b0x b0y (neg a0x) (neg a0y)) then (b0x, b0y)
    else (neg a0x, neg a0y)
  let nabs (u : α × α) : α :=
    addDn (if le zeroDn u.1 then u.1 else neg u.1) (if le zeroDn u.2 then u.2 else neg u.2)
  (addDn (mulDn lo.1 (nabs hi)) (mulDn hi.1 (nabs lo)),
    addDn (mulDn lo.2 (nabs hi)) (mulDn hi.2 (nabs lo)))

/-- All checks of the exact formula for the vertex list `vs` (length `n ≥ 3`) and the point
`p`. -/
def certAll (ds : List (Dk α)) (p : α × α) (vs : List (Vt α)) : Bool :=
  let n := vs.length
  let v := fun k => vs[k % n]!
  let dx := fun k => (v k).px.sub (pt p.1)
  let dy := fun k => (v k).py.sub (pt p.2)
  decide (3 ≤ n) &&
  -- consistency of the circles
  (List.range n).all (fun k => (v k).j == (v (k + 1)).i) &&
  -- the circles named by the vertices are disks of the list
  (List.range n).all (fun k => decide ((v k).i < ds.length) && decide ((v k).j < ds.length)) &&
  -- vertex points: valid enclosures and, for split points, a nonzero direction
  (List.range n).all (fun k => (v k).px.ok && (v k).py.ok) &&
  -- `p` in every disk
  (List.range ds.length).all (fun m => (pwIv ds[m]! (pt p.1) (pt p.2)).certNonpos) &&
  -- the vertices in every disk
  (List.range n).all (fun k => (List.range ds.length).all fun m =>
    m == (v k).i || m == (v k).j || (pwIv ds[m]! (v k).px (v k).py).certNonpos) &&
  -- positive consecutive cross products
  (List.range n).all (fun k => (crossIv (dx k) (dy k) (dx (k + 1)) (dy (k + 1))).certPos) &&
  -- separation of the sectors that are not neighbours
  (List.range n).all (fun k => (List.range n).all fun l =>
    l == k || l == (k + 1) % n || k == (l + 1) % n ||
      let w := sepDir (dx k).lo (dy k).lo (dx (k + 1)).lo (dy (k + 1)).lo (dx l).lo (dy l).lo
        (dx (l + 1)).lo (dy (l + 1)).lo
      sepOK (pt w.1) (pt w.2) (dx k) (dy k) (dx (k + 1)) (dy (k + 1)) (dx l) (dy l)
        (dx (l + 1)) (dy (l + 1))) &&
  -- the caps
  (List.range n).all (fun k => capOK ds (v k) (v (k + 1)) (dx k) (dy k) (dx (k + 1)) (dy (k + 1)))

/-! ## The formula -/

/-- The enclosure of `capArea r e` for the cap of `d` beyond the chord `v → w` whose ends lie on
the circle: `r² · 2 arctan ((L/2)/(r + e)) - e L/2` with `L = |w - v|` and `e` the signed distance
of the centre. -/
def capIv (d : Dk α) (vx vy wx wy : Ival α) : Ival α :=
  let ux := wx.sub vx
  let uy := wy.sub vy
  let L := (ux.sqr.add uy.sqr).sqrt
  let e := (crossIv ux uy ((pt d.x).sub vx) ((pt d.y).sub vy)).div L
  let hl := (Ival.ofDyadic 1 1).mul L
  let q := hl.div ((pt d.r).add e)
  let alo := Elem.atanLo (q.lo, q.ok)
  let ahi := Elem.atanHi (q.hi, q.ok)
  let ang : Ival α := Ival.mkChk alo.1 ahi.1 (alo.2 && ahi.2)
  ((pt d.r).sqr.mul (ang.add ang)).sub (e.mul hl)

/-- The enclosure of `∑_k (cross2 (v_k - p) (v_{k+1} - p) / 2 + capArea_k)`. -/
def formulaIv (ds : List (Dk α)) (p : α × α) (vs : List (Vt α)) : Ival α :=
  let n := vs.length
  let v := fun k => vs[k % n]!
  Ival.sum (fun k =>
    let a := v k
    let b := v (k + 1)
    let dax := a.px.sub (pt p.1)
    let day := a.py.sub (pt p.2)
    let dbx := b.px.sub (pt p.1)
    let dby := b.py.sub (pt p.2)
    ((Ival.ofDyadic 1 1).mul (crossIv dax day dbx dby)).add
      (capIv ds[a.j]! a.px a.py b.px b.py)) 0 n

/-! ## Empty intersections -/

/-- The sums `Λ = ∑ λ`, `s = ∑ λ c` and `t = ∑ λ (|c|² - r²)` of the emptiness certificate. -/
def emptySums : List (α × Dk α) → Ival α × Ival α × Ival α × Ival α
  | [] => (Ival.zero, Ival.zero, Ival.zero, Ival.zero)
  | (l, d) :: ws =>
    let S := emptySums ws
    (S.1.add (pt l), S.2.1.add ((pt l).mul (pt d.x)), S.2.2.1.add ((pt l).mul (pt d.y)),
      S.2.2.2.add ((pt l).mul (((pt d.x).sqr.add (pt d.y).sqr).sub (pt d.r).sqr)))

/-- The emptiness certificate with weights `lam` (one per disk): `λ ≥ 0` and `Λ t - |s|² > 0`. -/
def emptyOK (ds : List (Dk α)) (lam : List α) : Bool :=
  let ws := List.zip lam ds
  decide (lam.length = ds.length) && ws.all (fun q => isNonneg q.1) &&
  let S := emptySums ws
  ((S.1.mul S.2.2.2).sub (S.2.1.sqr.add S.2.2.1.sqr)).certPos

/-- Approximate weights for three disks: the barycentric coordinates of their radical centre. -/
def radWeights (d e f : Dk α) : List α :=
  let pw0 (q : Dk α) : α := subDn (addDn (mulDn q.x q.x) (mulDn q.y q.y)) (mulDn q.r q.r)
  let a11 := subDn e.x d.x
  let a12 := subDn e.y d.y
  let a21 := subDn f.x d.x
  let a22 := subDn f.y d.y
  let b1 := divDn (subDn (pw0 e) (pw0 d)) (ofDyadicDn 2 0)
  let b2 := divDn (subDn (pw0 f) (pw0 d)) (ofDyadicDn 2 0)
  let det := subDn (mulDn a11 a22) (mulDn a12 a21)
  let cx := divDn (subDn (mulDn b1 a22) (mulDn a12 b2)) det
  let cy := divDn (subDn (mulDn a11 b2) (mulDn b1 a21)) det
  -- barycentric coordinates of (cx, cy) in the triangle of the centres
  let ux := subDn cx d.x
  let uy := subDn cy d.y
  let l2 := divDn (subDn (mulDn ux a22) (mulDn uy a21)) det
  let l3 := divDn (subDn (mulDn a11 uy) (mulDn a12 ux)) det
  [subDn (subDn (ofDyadicDn 1 0) l2) l3, l2, l3]

/-- Emptiness of the intersection, certified for some triple of the disks. -/
def emptyAny (ds : List (Dk α)) : Bool :=
  let n := ds.length
  (List.range n).any fun i => (List.range n).any fun j => (List.range n).any fun k =>
    decide (i < j) && decide (j < k) &&
      emptyOK [ds[i]!, ds[j]!, ds[k]!] (radWeights ds[i]! ds[j]! ds[k]!)

/-! ## The intersection -/

/-- The valid enclosure `[0, min_{i<j} lens(i, j)]` used when the exact formula is not
certified. -/
def fallbackIv (ds : List (Dk α)) : Ival α :=
  let n := ds.length
  let lens := (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if decide (i < j) then some (lens2 ds[i]! ds[j]!) else none
  match lens with
  | [] => ⟨zeroDn, zeroDn, false⟩
  | I :: Is => Is.foldl (fun acc J => Ival.mkChk zeroDn (if le acc.hi J.hi then acc.hi else J.hi)
      (acc.ok && J.ok)) (Ival.mkChk zeroDn I.hi I.ok)

/-- The exact formula for at least three disks without containments, or `ok = false`. -/
def generalIv (ds : List (Dk α)) : Ival α :=
  let vs0 := structVerts ds
  if vs0.length == 0 then
    if emptyAny ds then Ival.zero else ⟨zeroDn, zeroDn, false⟩
  else
    let p := centre vs0
    let vs := vs0.mergeSort (before p)
    if certAll ds p vs then formulaIv ds p vs else ⟨zeroDn, zeroDn, false⟩

/-- **The enclosure of the area of the intersection of the disks of `ds`** (one to four disks
with nonnegative radii). -/
def interIv (ds : List (Dk α)) : Ival α :=
  match ds with
  | [] => ⟨zeroDn, zeroDn, false⟩
  | [d] => diskIv d
  | [d, e] => lens2 d e
  | _ =>
    match prune ds.length ds with
    | [] => ⟨zeroDn, zeroDn, false⟩
    | [d] => diskIv d
    | [d, e] => lens2 d e
    | R =>
      let g := generalIv R
      if g.ok then g else fallbackIv ds

end Union4

end TSPCheck
