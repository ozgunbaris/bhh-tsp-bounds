/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Mbar

/-!
# Areas of intersections of disks with constants computed once

Helper module of WP-N8c for `TSPCheck.Mbar.rangeQuick`: copies of WP-N2a's arctangent and
arccosine (`TSPCheck/Elem/Trig.lean`), of WP-N3a's lens area (`TSPCheck/Geom/Lens.lean`) and of the
part of WP-N8b's `Union4.interIv` (`TSPCheck/Geom/Union4.lean`) that calls them, for the areas of
Lemma A.1 (`lem:power`, paper:4049-4105) in the check of Proposition 8.32. The only change is that
the constants `1/(2j+1)` of the Horner chain of the arctangent, rounded down and up, are read from
the tables `invOddLoTab`, `invOddHiTab` instead of being divided again at every term; the values
are the same on every input and for every instance of `DirArith`
(`TSPConstant.WP_N8c.interIvQ_eq`).
-/

namespace TSPCheck

namespace WP_N8c

open DirArith Union4

variable {α : Type} [DirArith α]

/-! ## Arctangent and arccosine -/

/-- The lower bounds `Elem.invOddLo j` for `j < 13`. -/
def invOddLoTab : Array (α × Bool) := ((List.range 13).map fun j => Elem.invOddLo j).toArray

/-- The upper bounds `Elem.invOddHi j` for `j < 13`. -/
def invOddHiTab : Array (α × Bool) := ((List.range 13).map fun j => Elem.invOddHi j).toArray

/-- `Elem.invOddLo j`, from the table for `j < 13`. -/
@[inline] def invOddLoQ (j : Nat) : α × Bool :=
  if j < 13 then invOddLoTab.getD j (Elem.invOddLo j) else Elem.invOddLo j

/-- `Elem.invOddHi j`, from the table for `j < 13`. -/
@[inline] def invOddHiQ (j : Nat) : α × Bool :=
  if j < 13 then invOddHiTab.getD j (Elem.invOddHi j) else Elem.invOddHi j

/-- `Elem.atanHorner` with the tables. -/
def atanHornerQ (wl wh : α × Bool) : Nat → Bool → α × Bool → α × Bool
  | 0, _, b => b
  | j + 1, lower, b =>
    atanHornerQ wl wh j (!lower)
      (if lower then Elem.subLo (invOddLoQ j) (Elem.mulHi wh b)
       else Elem.subHi (invOddHiQ j) (Elem.mulLo wl b))

/-- `Elem.atanSerLo` with the tables. -/
def atanSerLoQ (q : α) : α × Bool :=
  Elem.mulLo (Elem.chk q) (atanHornerQ (Elem.mulLo (Elem.chk q) (Elem.chk q))
    (Elem.mulHi (Elem.chk q) (Elem.chk q)) 12 false Elem.zLo)

/-- `Elem.atanSerHi` with the tables. -/
def atanSerHiQ (q : α) : α × Bool :=
  Elem.mulHi (Elem.chk q) (atanHornerQ (Elem.mulLo (Elem.chk q) (Elem.chk q))
    (Elem.mulHi (Elem.chk q) (Elem.chk q)) 13 false Elem.zLo)

/-- `Elem.atanLo` with the tables. -/
def atanLoQ (z : α × Bool) : α × Bool :=
  if Elem.nonneg z.1 then
    let r := Elem.atanRedLo 64 (Elem.chk z.1) 0
    if Elem.nonneg r.1.1 && Elem.leC r.1.1 (ofDyadicDn 1 1) then
      Elem.withFlag (z.2 && r.1.2) (Elem.dblLo r.2 (atanSerLoQ r.1.1))
    else Elem.zLo
  else Elem.zLo

/-- `Elem.atanHi` with the tables. -/
def atanHiQ (z : α × Bool) : α × Bool :=
  if Elem.nonneg z.1 then
    let r := Elem.atanRedHi 64 (Elem.chk z.1) 0
    if Elem.nonneg r.1.1 && Elem.leC r.1.1 (ofDyadicDn 1 1) then
      Elem.minHi (Elem.withFlag (z.2 && r.1.2) (Elem.dblHi r.2 (atanSerHiQ r.1.1)))
        Elem.piHalfHi
    else Elem.piHalfHi
  else Elem.piHalfHi

/-- `Elem.acosLo` with the tables. -/
def acosLoQ (x : α × Bool) : α × Bool :=
  let p := x.1
  if Elem.leC p (ofDyadicDn (-1) 0) then Elem.withFlag x.2 Elem.piLo
  else if Elem.acosArgOk p then
    let q := Elem.divLo (Elem.subLo (Elem.cDn 1 0) (Elem.chk p)) (Elem.addHi (Elem.cUp 1 0)
      (Elem.chk p))
    let a := atanLoQ (Elem.sqrtLo q)
    Elem.withFlag x.2 (Elem.addLo a a)
  else Elem.zLo

/-- `Elem.acosHi` with the tables. -/
def acosHiQ (x : α × Bool) : α × Bool :=
  let p := x.1
  if Elem.leC (ofDyadicUp 1 0) p then Elem.withFlag x.2 Elem.zHi
  else if Elem.acosArgOk p then
    let q := Elem.divHi (Elem.subHi (Elem.cUp 1 0) (Elem.chk p)) (Elem.addLo (Elem.cDn 1 0)
      (Elem.chk p))
    let a := atanHiQ (Elem.sqrtHi q)
    Elem.minHi (Elem.withFlag x.2 (Elem.addHi a a)) Elem.piHi
  else Elem.piHi

/-! ## The lens area -/

/-- `Lens.acosIv` with the tables. -/
def acosIvQ (k : Lens.Side) (c : Ival α) : Ival α :=
  match k with
  | .lo =>
    let l := acosLoQ (c.hi, c.ok)
    let h : α × Bool := Elem.piHi
    Ival.mkChk l.1 h.1 (l.2 && h.2)
  | .hi =>
    let l : α × Bool := Elem.zLo
    let h := acosHiQ (c.lo, c.ok)
    Ival.mkChk l.1 h.1 (l.2 && h.2)
  | .both =>
    let l := acosLoQ (c.hi, c.ok)
    let h := acosHiQ (c.lo, c.ok)
    Ival.mkChk l.1 h.1 (l.2 && h.2)

/-- `Lens.formIv` with the tables. -/
def formIvQ (k : Lens.Side) (s t r : Ival α) : Ival α :=
  let s2 := s.sqr
  let t2 := t.sqr
  let r2 := r.sqr
  let rs := r.mul s
  let rt := r.mul t
  let c1 := ((r2.add s2).sub t2).div (rs.add rs)
  let c2 := ((r2.add t2).sub s2).div (rt.add rt)
  let f1 := Ival.max Ival.zero ((s.add t).sub r)
  let f2 := Ival.max Ival.zero ((r.add s).sub t)
  let f3 := Ival.max Ival.zero ((r.sub s).add t)
  let f4 := (r.add s).add t
  let q := ((f1.mul f2).mul f3).mul f4
  ((s2.mul (acosIvQ k c1)).add (t2.mul (acosIvQ k c2))).sub ((Ival.ofDyadic 1 1).mul q.sqrt)

/-- `Lens.lensSide` with the tables. -/
def lensSideQ (k : Lens.Side) (s t ρ : Ival α) : Ival α :=
  let r := ρ.abs
  if s.certNonpos || t.certNonpos then Ival.zero
  else if s.certNonneg && t.certNonneg then
    if (s.add t).certLeIv r then Ival.zero
    else if r.certLeIv (s.sub t).abs then Lens.piIv.mul (Ival.min s t).sqr
    else if s.certPos && t.certPos && r.certPos then
      let f := formIvQ k s t r
      if f.ok then f.meet (Lens.capIv s t) else Lens.capIv s t
    else Lens.capIv s t
  else Lens.capIv s t

/-- `Union4.lens2` with the tables. -/
def lens2Q (d e : Dk α) : Ival α := lensSideQ .both (pt d.r) (pt e.r) (d2Iv d e).sqrt

/-! ## The intersection of up to four disks -/

/-- `Union4.capIv` with the tables. -/
def capIvQ (d : Dk α) (vx vy wx wy : Ival α) : Ival α :=
  let ux := wx.sub vx
  let uy := wy.sub vy
  let L := (ux.sqr.add uy.sqr).sqrt
  let e := (crossIv ux uy ((pt d.x).sub vx) ((pt d.y).sub vy)).div L
  let hl := (Ival.ofDyadic 1 1).mul L
  let q := hl.div ((pt d.r).add e)
  let alo := atanLoQ (q.lo, q.ok)
  let ahi := atanHiQ (q.hi, q.ok)
  let ang : Ival α := Ival.mkChk alo.1 ahi.1 (alo.2 && ahi.2)
  ((pt d.r).sqr.mul (ang.add ang)).sub (e.mul hl)

/-- `Union4.formulaIv` with the tables. -/
def formulaIvQ (ds : List (Dk α)) (p : α × α) (vs : List (Vt α)) : Ival α :=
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
      (capIvQ ds[a.j]! a.px a.py b.px b.py)) 0 n

/-- `Union4.fallbackIv` with the tables. -/
def fallbackIvQ (ds : List (Dk α)) : Ival α :=
  let n := ds.length
  let lens := (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if decide (i < j) then some (lens2Q ds[i]! ds[j]!) else none
  match lens with
  | [] => ⟨zeroDn, zeroDn, false⟩
  | I :: Is => Is.foldl (fun acc J => Ival.mkChk zeroDn (if le acc.hi J.hi then acc.hi else J.hi)
      (acc.ok && J.ok)) (Ival.mkChk zeroDn I.hi I.ok)

/-- `Union4.generalIv` with the tables. -/
def generalIvQ (ds : List (Dk α)) : Ival α :=
  let vs0 := structVerts ds
  if vs0.length == 0 then
    if emptyAny ds then Ival.zero else ⟨zeroDn, zeroDn, false⟩
  else
    let p := centre vs0
    let vs := vs0.mergeSort (before p)
    if certAll ds p vs then formulaIvQ ds p vs else ⟨zeroDn, zeroDn, false⟩

/-- **`Union4.interIv` with the tables**: the enclosure of the area of the intersection of the
disks of `ds`. -/
def interIvQ (ds : List (Dk α)) : Ival α :=
  match ds with
  | [] => ⟨zeroDn, zeroDn, false⟩
  | [d] => diskIv d
  | [d, e] => lens2Q d e
  | _ =>
    match prune ds.length ds with
    | [] => ⟨zeroDn, zeroDn, false⟩
    | [d] => diskIv d
    | [d, e] => lens2Q d e
    | R =>
      let g := generalIvQ R
      if g.ok then g else fallbackIvQ ds

end WP_N8c

end TSPCheck
