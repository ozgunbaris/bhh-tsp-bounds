/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick.Mono

/-!
# Monomorphic areas of intersections of disks

Helper module of WP-N8c for `TSPCheck.Mbar.rangeQuick`: the functions of
`TSPCheck/Lower/MbarQuick/Area.lean` (arctangent and arccosine with tables, lens) and of WP-N8b's
`Union4.interIv` (`TSPCheck/Geom/Union4.lean`, Lemma A.1, `lem:power`) on the monomorphic types of
`TSPCheck/Lower/MbarQuick/Mono.lean`, with the same operations in the same order, so that they
return the same doubles and flags as the generic functions at `FloatDir.instFast`
(`TSPConstant.WP_N8c.interIvF_eq`).
-/

namespace TSPCheck

namespace WP_N8c

open FloatDir

/-! ## Constants -/

/-- `Elem.piLo`. -/
def piLoF : FB := (fun p : Float × Bool => (⟨p.1, p.2⟩ : FB)) (@Elem.piLo Float instFast)
/-- `Elem.piHi`. -/
def piHiF : FB := (fun p : Float × Bool => (⟨p.1, p.2⟩ : FB)) (@Elem.piHi Float instFast)
/-- `Elem.piHalfHi`. -/
def piHalfHiF : FB := (fun p : Float × Bool => (⟨p.1, p.2⟩ : FB)) (@Elem.piHalfHi Float instFast)
/-- `Lens.piIv`. -/
def piIvF : IvF := IvF.mkChk piLoF.v piHiF.v (piLoF.ok && piHiF.ok)
/-- `ofDyadicUp 1 3`. -/
def eighthUpF : Float := ofDyadicUpF 1 3
/-- `ofDyadicDn 1 1`. -/
def halfDnF : Float := ofDyadicDnF 1 1
/-- `ofDyadicDn (-1) 0`. -/
def mOneDnF : Float := ofDyadicDnF (-1) 0
/-- `ofDyadicUp (-18446744073709551615) 64` of `Elem.acosArgOk`. -/
def acosMinF : Float := ofDyadicUpF (-18446744073709551615) 64
/-- `Ival.ofDyadic 1 1`. -/
def halfIvF : IvF := IvF.ofDyadic 1 1

/-- The table of `Elem.invOddLo j`, `j < 13`. -/
def invOddLoTabF : Array FB :=
  ((List.range 13).map fun j => (fun p : Float × Bool => (⟨p.1, p.2⟩ : FB))
    (@Elem.invOddLo Float instFast j)).toArray

/-- The table of `Elem.invOddHi j`, `j < 13`. -/
def invOddHiTabF : Array FB :=
  ((List.range 13).map fun j => (fun p : Float × Bool => (⟨p.1, p.2⟩ : FB))
    (@Elem.invOddHi Float instFast j)).toArray

/-- `Elem.invOddLo j` (`invOddLoQ`). -/
@[inline] def invOddLoF (j : Nat) : FB :=
  if j < 13 then invOddLoTabF.getD j ⟨0, false⟩
  else FB.divNatLo (FB.cDn 1 0) (2 * j + 1)

/-- `Elem.invOddHi j` (`invOddHiQ`). -/
@[inline] def invOddHiF (j : Nat) : FB :=
  if j < 13 then invOddHiTabF.getD j ⟨0, false⟩
  else FB.divNatHi (FB.cUp 1 0) (2 * j + 1)

/-! ## Arctangent and arccosine -/

/-- `atanHornerQ`. -/
def atanHornerF (wl wh : FB) : Nat → Bool → FB → FB
  | 0, _, b => b
  | j + 1, lower, b =>
    atanHornerF wl wh j (!lower)
      (if lower then FB.subLo (invOddLoF j) (FB.mulHi wh b)
       else FB.subHi (invOddHiF j) (FB.mulLo wl b))

/-- `atanSerLoQ`. -/
@[inline] def atanSerLoF (q : Float) : FB :=
  FB.mulLo (FB.chk q) (atanHornerF (FB.mulLo (FB.chk q) (FB.chk q))
    (FB.mulHi (FB.chk q) (FB.chk q)) 12 false FB.zLo)

/-- `atanSerHiQ`. -/
@[inline] def atanSerHiF (q : Float) : FB :=
  FB.mulHi (FB.chk q) (atanHornerF (FB.mulLo (FB.chk q) (FB.chk q))
    (FB.mulHi (FB.chk q) (FB.chk q)) 13 false FB.zLo)

/-- `Elem.atanRedLo`. -/
def atanRedLoF : Nat → FB → Nat → FB × Nat
  | 0, z, k => (z, k)
  | f + 1, z, k =>
    if FB.leC eighthUpF z.v then
      let d := FB.addHi (FB.cUp 1 0) (FB.sqrtHi (FB.addHi (FB.cUp 1 0)
        (FB.mulHi (FB.chk z.v) (FB.chk z.v))))
      atanRedLoF f (FB.withFlag z.ok (FB.divLo (FB.chk z.v) d)) (k + 1)
    else (z, k)

/-- `Elem.atanRedHi`. -/
def atanRedHiF : Nat → FB → Nat → FB × Nat
  | 0, z, k => (z, k)
  | f + 1, z, k =>
    if FB.leC eighthUpF z.v then
      let d := FB.addLo (FB.cDn 1 0) (FB.sqrtLo (FB.addLo (FB.cDn 1 0)
        (FB.mulLo (FB.chk z.v) (FB.chk z.v))))
      atanRedHiF f (FB.withFlag z.ok (FB.divHi (FB.chk z.v) d)) (k + 1)
    else (z, k)

/-- `atanLoQ`. -/
def atanLoF (z : FB) : FB :=
  if FB.nonneg z.v then
    let r := atanRedLoF 64 (FB.chk z.v) 0
    if FB.nonneg r.1.v && FB.leC r.1.v halfDnF then
      FB.withFlag (z.ok && r.1.ok) (FB.dblLo r.2 (atanSerLoF r.1.v))
    else FB.zLo
  else FB.zLo

/-- `atanHiQ`. -/
def atanHiF (z : FB) : FB :=
  if FB.nonneg z.v then
    let r := atanRedHiF 64 (FB.chk z.v) 0
    if FB.nonneg r.1.v && FB.leC r.1.v halfDnF then
      FB.minHi (FB.withFlag (z.ok && r.1.ok) (FB.dblHi r.2 (atanSerHiF r.1.v))) piHalfHiF
    else piHalfHiF
  else piHalfHiF

/-- `Elem.acosArgOk`. -/
@[inline] def acosArgOkF (p : Float) : Bool := FB.leC p oneDnF && FB.leC acosMinF p

/-- `acosLoQ`. -/
def acosLoF (x : FB) : FB :=
  let p := x.v
  if FB.leC p mOneDnF then FB.withFlag x.ok piLoF
  else if acosArgOkF p then
    let q := FB.divLo (FB.subLo (FB.cDn 1 0) (FB.chk p)) (FB.addHi (FB.cUp 1 0) (FB.chk p))
    let a := atanLoF (FB.sqrtLo q)
    FB.withFlag x.ok (FB.addLo a a)
  else FB.zLo

/-- `acosHiQ`. -/
def acosHiF (x : FB) : FB :=
  let p := x.v
  if FB.leC oneUpF p then FB.withFlag x.ok FB.zHi
  else if acosArgOkF p then
    let q := FB.divHi (FB.subHi (FB.cUp 1 0) (FB.chk p)) (FB.addLo (FB.cDn 1 0) (FB.chk p))
    let a := atanHiF (FB.sqrtHi q)
    FB.minHi (FB.withFlag x.ok (FB.addHi a a)) piHiF
  else piHiF

/-! ## The lens area -/

/-- `acosIvQ`. -/
def acosIvF (k : Lens.Side) (c : IvF) : IvF :=
  match k with
  | .lo =>
    let l := acosLoF ⟨c.hi, c.ok⟩
    let h := piHiF
    IvF.mkChk l.v h.v (l.ok && h.ok)
  | .hi =>
    let l := FB.zLo
    let h := acosHiF ⟨c.lo, c.ok⟩
    IvF.mkChk l.v h.v (l.ok && h.ok)
  | .both =>
    let l := acosLoF ⟨c.hi, c.ok⟩
    let h := acosHiF ⟨c.lo, c.ok⟩
    IvF.mkChk l.v h.v (l.ok && h.ok)

/-- `Lens.capIv`. -/
def lensCapF (s t : IvF) : IvF :=
  let u := piIvF.mul (IvF.min s t).sqr
  IvF.mkChk zDnF u.hi u.ok

/-- `formIvQ`. -/
def formIvF (k : Lens.Side) (s t r : IvF) : IvF :=
  let s2 := s.sqr
  let t2 := t.sqr
  let r2 := r.sqr
  let rs := r.mul s
  let rt := r.mul t
  let c1 := ((r2.add s2).sub t2).div (rs.add rs)
  let c2 := ((r2.add t2).sub s2).div (rt.add rt)
  let f1 := IvF.max IvF.zero ((s.add t).sub r)
  let f2 := IvF.max IvF.zero ((r.add s).sub t)
  let f3 := IvF.max IvF.zero ((r.sub s).add t)
  let f4 := (r.add s).add t
  let q := ((f1.mul f2).mul f3).mul f4
  ((s2.mul (acosIvF k c1)).add (t2.mul (acosIvF k c2))).sub (halfIvF.mul q.sqrt)

/-- `lensSideQ`. -/
def lensSideF (k : Lens.Side) (s t ρ : IvF) : IvF :=
  let r := ρ.abs
  if s.certNonpos || t.certNonpos then IvF.zero
  else if s.certNonneg && t.certNonneg then
    if (s.add t).certLeIv r then IvF.zero
    else if r.certLeIv (s.sub t).abs then piIvF.mul (IvF.min s t).sqr
    else if s.certPos && t.certPos && r.certPos then
      let f := formIvF k s t r
      if f.ok then f.meet (lensCapF s t) else lensCapF s t
    else lensCapF s t
  else lensCapF s t

/-! ## Disks and vertices -/

/-- `Union4.crossIv`. -/
@[inline] def crossF (ux uy wx wy : IvF) : IvF := (ux.mul wy).sub (uy.mul wx)

/-- `Union4.pwIv`. -/
def pwF (d : DkF) (zx zy : IvF) : IvF :=
  ((zx.sub (IvF.point d.x)).sqr.add (zy.sub (IvF.point d.y)).sqr).sub (IvF.point d.r).sqr

/-- `Union4.d2Iv`. -/
def d2F (d e : DkF) : IvF :=
  ((IvF.point e.x).sub (IvF.point d.x)).sqr.add ((IvF.point e.y).sub (IvF.point d.y)).sqr

/-- `Union4.inside`. -/
def insideF (d e : DkF) : Bool :=
  let q := (IvF.point e.r).sub (IvF.point d.r)
  q.certNonneg && (d2F d e).certLeIv q.sqr

/-- `Union4.diskIv`. -/
def diskF (d : DkF) : IvF := piIvF.mul (IvF.point d.r).sqr

/-- `lens2Q`. -/
def lens2F (d e : DkF) : IvF := lensSideF .both (IvF.point d.r) (IvF.point e.r) (d2F d e).sqrt

/-- `Union4.pruneStep`. -/
def pruneStepF (ds : List DkF) : Option (List DkF) :=
  match (List.range ds.length).find? (fun m => (List.range ds.length).any fun i =>
      i != m && insideF ds[i]! ds[m]!) with
  | some m => some (ds.eraseIdx m)
  | none => none

/-- `Union4.prune`. -/
def pruneF : Nat → List DkF → List DkF
  | 0, ds => ds
  | f + 1, ds =>
    match pruneStepF ds with
    | some ds' => pruneF f ds'
    | none => ds

/-- `Union4.vtxIv`. -/
def vtxF (d e : DkF) : IvF × IvF :=
  let Dx := (IvF.point e.x).sub (IvF.point d.x)
  let Dy := (IvF.point e.y).sub (IvF.point d.y)
  let d2 := Dx.sqr.add Dy.sqr
  let r2 := (IvF.point d.r).sqr
  let τ := ((d2.add r2).sub (IvF.point e.r).sqr).div (d2.add d2)
  let q := (r2.div d2).sub τ.sqr
  let l := q.sqrt
  let px := ((IvF.point d.x).add (τ.mul Dx)).sub (l.mul Dy)
  let py := ((IvF.point d.y).add (τ.mul Dy)).add (l.mul Dx)
  let ok := q.certNonneg
  (⟨px.lo, px.hi, px.ok && ok⟩, ⟨py.lo, py.hi, py.ok && ok⟩)

/-- `Union4.sptIv`. -/
def sptF (d : DkF) (wx wy : Float) : IvF × IvF :=
  let f := (IvF.point d.r).div ((IvF.point wx).sqr.add (IvF.point wy).sqr).sqrt
  ((IvF.point d.x).add (f.mul (IvF.point wx)), (IvF.point d.y).add (f.mul (IvF.point wy)))

/-- `Union4.keptVerts`. -/
def keptVertsF (ds : List DkF) : List VtF :=
  (List.range ds.length).flatMap fun i => (List.range ds.length).filterMap fun j =>
    if i == j then none
    else
      let v := vtxF ds[i]! ds[j]!
      if v.1.ok && v.2.ok && (List.range ds.length).all (fun m =>
          m == i || m == j || (pwF ds[m]! v.1 v.2).certNonpos)
      then some ⟨i, j, false, zDnF, zDnF, v.1, v.2⟩
      else none

/-- `Union4.splitAfter`. -/
def splitAfterF (ds : List DkF) (v : VtF) : VtF :=
  let d := ds[v.j]!
  let e := ds[v.i]!
  let wx := subDnF e.x d.x
  let wy := subDnF e.y d.y
  let s := sptF d wx wy
  ⟨v.j, v.j, true, wx, wy, s.1, s.2⟩

/-- `Union4.structVerts`. -/
def structVertsF (ds : List DkF) : List VtF :=
  match keptVertsF ds with
  | [v0, v1] => [v0, splitAfterF ds v0, v1, splitAfterF ds v1]
  | vs => vs

/-- `Union4.sumLo`. -/
def sumLoF : List VtF → Float × Float
  | [] => (zDnF, zDnF)
  | v :: vs => let s := sumLoF vs; (addDn v.px.lo s.1, addDn v.py.lo s.2)

/-- `Union4.centre`. -/
def centreF (vs : List VtF) : Float × Float :=
  let s := sumLoF vs
  let n : Float := ofDyadicDnF vs.length 0
  (divDn s.1 n, divDn s.2 n)

/-- `Union4.upperHalf`. -/
@[inline] def upperHalfF (ux uy : Float) : Bool :=
  !(le uy zDnF) || (le zDnF uy && !(le ux zDnF))

/-- `Union4.before`. -/
def beforeF (p : Float × Float) (v w : VtF) : Bool :=
  let ux := subDnF v.px.lo p.1
  let uy := subDnF v.py.lo p.2
  let wx := subDnF w.px.lo p.1
  let wy := subDnF w.py.lo p.2
  let hu := upperHalfF ux uy
  let hw := upperHalfF wx wy
  if hu != hw then hu else !(le (subDnF (mulDn ux wy) (mulDn uy wx)) zDnF)

/-! ## The certificates -/

/-- `Union4.coneOK`. -/
def coneOKF (u1x u1y u2x u2y gx gy : IvF) : Bool :=
  let s := crossF u1x u1y u2x u2y
  let c1 := crossF u1x u1y gx gy
  let c2 := crossF gx gy u2x u2y
  (s.certPos && c1.certNonneg && c2.certNonneg) || (s.neg.certPos && c1.certNonpos && c2.certNonpos)

/-- `Union4.kktOK`. -/
def kktOKF (d : DkF) (vx vy wx wy cx cy gx gy : IvF) (gC : Option IvF) : Bool :=
  coneOKF (cx.sub (IvF.point d.x)) (cy.sub (IvF.point d.y)) (wy.sub vy).neg (wx.sub vx) gx gy &&
    match gC with
    | none => true
    | some g => g.certNonpos

/-- `Union4.parOK`. -/
def parOKF (vx vy wx wy gx gy : IvF) : Bool :=
  ((gx.mul (wy.sub vy).neg).add (gy.mul (wx.sub vx))).certNonneg

/-- `Union4.slabOK`. -/
def slabOKF (d : DkF) (vx vy wx wy gx gy gv gw : IvF) : Bool :=
  let ux := wx.sub vx
  let uy := wy.sub vy
  let c := crossF ux uy ((IvF.point d.x).sub vx) ((IvF.point d.y).sub vy)
  let n2 := ux.sqr.add uy.sqr
  let k := (gx.mul uy.neg).add (gy.mul ux)
  let q := (((c.sqr.add c.sqr).add (c.sqr.add c.sqr)).add n2.sqr).sqrt
  let e := ((IvF.zero.max k.neg).mul n2).add ((q.add (c.add c)).mul (gv.max gw))
  c.certNonneg && e.certNonpos

/-- `Union4.diskOK`. -/
def diskOKF (d : DkF) (gx gy gc : IvF) : Bool :=
  gc.certNonpos && ((IvF.point d.r).sqr.mul (gx.sqr.add gy.sqr)).certLeIv gc.sqr

/-- `Union4.capOK`. -/
def capOKF (ds : List DkF) (v w : VtF) (dvx dvy dwx dwy : IvF) : Bool :=
  let c := v.j
  let d := ds[c]!
  kktOKF d v.px v.py w.px w.py v.px v.py dvy dvx.neg none &&
  kktOKF d v.px v.py w.px w.py w.px w.py dwy.neg dwx none &&
  (List.range ds.length).all fun m =>
    m == c ||
      let e := ds[m]!
      let gx := ((IvF.point d.x).sub (IvF.point e.x)).add ((IvF.point d.x).sub (IvF.point e.x))
      let gy := ((IvF.point d.y).sub (IvF.point e.y)).add ((IvF.point d.y).sub (IvF.point e.y))
      (m == v.i && m == w.j && parOKF v.px v.py w.px w.py gx gy) ||
      kktOKF d v.px v.py w.px w.py v.px v.py gx gy
          (if m == v.i then none else some (pwF e v.px v.py)) ||
        kktOKF d v.px v.py w.px w.py w.px w.py gx gy
          (if m == w.j then none else some (pwF e w.px w.py)) ||
        slabOKF d v.px v.py w.px w.py gx gy (pwF e v.px v.py) (pwF e w.px w.py) ||
        diskOKF d gx gy ((pwF e (IvF.point d.x) (IvF.point d.y)).add (IvF.point d.r).sqr)

/-- `Union4.sepOK`. -/
def sepOKF (wx wy a0x a0y a1x a1y b0x b0y b1x b1y : IvF) : Bool :=
  (crossF wx wy a0x a0y).neg.certPos && (crossF wx wy a1x a1y).neg.certPos &&
    (crossF wx wy b0x b0y).certPos && (crossF wx wy b1x b1y).certPos

/-- `Union4.sepDir`. -/
def sepDirF (a0x a0y a1x a1y b0x b0y b1x b1y : Float) : Float × Float :=
  let cr (ux uy wx wy : Float) : Float := subDnF (mulDn ux wy) (mulDn uy wx)
  let lo : Float × Float := if le (cr a1x a1y (-b1x) (-b1y)) zDnF then (a1x, a1y)
    else (-b1x, -b1y)
  let hi : Float × Float := if le zDnF (cr b0x b0y (-a0x) (-a0y)) then (b0x, b0y)
    else (-a0x, -a0y)
  let nabs (u : Float × Float) : Float :=
    addDn (if le zDnF u.1 then u.1 else -u.1) (if le zDnF u.2 then u.2 else -u.2)
  (addDn (mulDn lo.1 (nabs hi)) (mulDn hi.1 (nabs lo)),
    addDn (mulDn lo.2 (nabs hi)) (mulDn hi.2 (nabs lo)))

/-- `Union4.certAll`. -/
def certAllF (ds : List DkF) (p : Float × Float) (vs : List VtF) : Bool :=
  let n := vs.length
  let v := fun k => vs[k % n]!
  let dx := fun k => (v k).px.sub (IvF.point p.1)
  let dy := fun k => (v k).py.sub (IvF.point p.2)
  decide (3 ≤ n) &&
  (List.range n).all (fun k => (v k).j == (v (k + 1)).i) &&
  (List.range n).all (fun k => decide ((v k).i < ds.length) && decide ((v k).j < ds.length)) &&
  (List.range n).all (fun k => (v k).px.ok && (v k).py.ok) &&
  (List.range ds.length).all (fun m => (pwF ds[m]! (IvF.point p.1) (IvF.point p.2)).certNonpos) &&
  (List.range n).all (fun k => (List.range ds.length).all fun m =>
    m == (v k).i || m == (v k).j || (pwF ds[m]! (v k).px (v k).py).certNonpos) &&
  (List.range n).all (fun k => (crossF (dx k) (dy k) (dx (k + 1)) (dy (k + 1))).certPos) &&
  (List.range n).all (fun k => (List.range n).all fun l =>
    l == k || l == (k + 1) % n || k == (l + 1) % n ||
      let w := sepDirF (dx k).lo (dy k).lo (dx (k + 1)).lo (dy (k + 1)).lo (dx l).lo (dy l).lo
        (dx (l + 1)).lo (dy (l + 1)).lo
      sepOKF (IvF.point w.1) (IvF.point w.2) (dx k) (dy k) (dx (k + 1)) (dy (k + 1)) (dx l) (dy l)
        (dx (l + 1)) (dy (l + 1))) &&
  (List.range n).all (fun k => capOKF ds (v k) (v (k + 1)) (dx k) (dy k) (dx (k + 1)) (dy (k + 1)))

/-! ## The formula -/

/-- `capIvQ`. -/
def capIvF (d : DkF) (vx vy wx wy : IvF) : IvF :=
  let ux := wx.sub vx
  let uy := wy.sub vy
  let L := (ux.sqr.add uy.sqr).sqrt
  let e := (crossF ux uy ((IvF.point d.x).sub vx) ((IvF.point d.y).sub vy)).div L
  let hl := halfIvF.mul L
  let q := hl.div ((IvF.point d.r).add e)
  let alo := atanLoF ⟨q.lo, q.ok⟩
  let ahi := atanHiF ⟨q.hi, q.ok⟩
  let ang : IvF := IvF.mkChk alo.v ahi.v (alo.ok && ahi.ok)
  ((IvF.point d.r).sqr.mul (ang.add ang)).sub (e.mul hl)

/-- `formulaIvQ`. -/
def formulaIvF (ds : List DkF) (p : Float × Float) (vs : List VtF) : IvF :=
  let n := vs.length
  let v := fun k => vs[k % n]!
  IvF.sum (fun k =>
    let a := v k
    let b := v (k + 1)
    let dax := a.px.sub (IvF.point p.1)
    let day := a.py.sub (IvF.point p.2)
    let dbx := b.px.sub (IvF.point p.1)
    let dby := b.py.sub (IvF.point p.2)
    (halfIvF.mul (crossF dax day dbx dby)).add (capIvF ds[a.j]! a.px a.py b.px b.py)) 0 n

/-! ## Empty intersections -/

/-- `Union4.emptySums`. -/
def emptySumsF : List (Float × DkF) → IvF × IvF × IvF × IvF
  | [] => (IvF.zero, IvF.zero, IvF.zero, IvF.zero)
  | (l, d) :: ws =>
    let S := emptySumsF ws
    (S.1.add (IvF.point l), S.2.1.add ((IvF.point l).mul (IvF.point d.x)),
      S.2.2.1.add ((IvF.point l).mul (IvF.point d.y)),
      S.2.2.2.add ((IvF.point l).mul (((IvF.point d.x).sqr.add (IvF.point d.y).sqr).sub
        (IvF.point d.r).sqr)))

/-- `Union4.emptyOK`. -/
def emptyOKF (ds : List DkF) (lam : List Float) : Bool :=
  let ws := List.zip lam ds
  decide (lam.length = ds.length) && ws.all (fun q => isNonnegF q.1) &&
  let S := emptySumsF ws
  ((S.1.mul S.2.2.2).sub (S.2.1.sqr.add S.2.2.1.sqr)).certPos

/-- `Union4.radWeights`. -/
def radWeightsF (d e f : DkF) : List Float :=
  let pw0 (q : DkF) : Float := subDnF (addDn (mulDn q.x q.x) (mulDn q.y q.y)) (mulDn q.r q.r)
  let a11 := subDnF e.x d.x
  let a12 := subDnF e.y d.y
  let a21 := subDnF f.x d.x
  let a22 := subDnF f.y d.y
  let b1 := divDn (subDnF (pw0 e) (pw0 d)) (ofDyadicDnF 2 0)
  let b2 := divDn (subDnF (pw0 f) (pw0 d)) (ofDyadicDnF 2 0)
  let det := subDnF (mulDn a11 a22) (mulDn a12 a21)
  let cx := divDn (subDnF (mulDn b1 a22) (mulDn a12 b2)) det
  let cy := divDn (subDnF (mulDn a11 b2) (mulDn b1 a21)) det
  let ux := subDnF cx d.x
  let uy := subDnF cy d.y
  let l2 := divDn (subDnF (mulDn ux a22) (mulDn uy a21)) det
  let l3 := divDn (subDnF (mulDn a11 uy) (mulDn a12 ux)) det
  [subDnF (subDnF (ofDyadicDnF 1 0) l2) l3, l2, l3]

/-- `Union4.emptyAny`. -/
def emptyAnyF (ds : List DkF) : Bool :=
  let n := ds.length
  (List.range n).any fun i => (List.range n).any fun j => (List.range n).any fun k =>
    decide (i < j) && decide (j < k) &&
      emptyOKF [ds[i]!, ds[j]!, ds[k]!] (radWeightsF ds[i]! ds[j]! ds[k]!)

/-! ## The intersection -/

/-- `fallbackIvQ`. -/
def fallbackF (ds : List DkF) : IvF :=
  let n := ds.length
  let lens := (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if decide (i < j) then some (lens2F ds[i]! ds[j]!) else none
  match lens with
  | [] => ⟨zDnF, zDnF, false⟩
  | I :: Is => Is.foldl (fun acc J => IvF.mkChk zDnF (if le acc.hi J.hi then acc.hi else J.hi)
      (acc.ok && J.ok)) (IvF.mkChk zDnF I.hi I.ok)

/-- `generalIvQ`. -/
def generalF (ds : List DkF) : IvF :=
  let vs0 := structVertsF ds
  if vs0.length == 0 then
    if emptyAnyF ds then IvF.zero else ⟨zDnF, zDnF, false⟩
  else
    let p := centreF vs0
    let vs := vs0.mergeSort (beforeF p)
    if certAllF ds p vs then formulaIvF ds p vs else ⟨zDnF, zDnF, false⟩

/-- **`interIvQ` on the monomorphic types**: the enclosure of the area of the intersection of the
disks of `ds`. -/
def interIvF (ds : List DkF) : IvF :=
  match ds with
  | [] => ⟨zDnF, zDnF, false⟩
  | [d] => diskF d
  | [d, e] => lens2F d e
  | _ =>
    match pruneF ds.length ds with
    | [] => ⟨zDnF, zDnF, false⟩
    | [d] => diskF d
    | [d, e] => lens2F d e
    | R =>
      let g := generalF R
      if g.ok then g else fallbackF ds

end WP_N8c

end TSPCheck
