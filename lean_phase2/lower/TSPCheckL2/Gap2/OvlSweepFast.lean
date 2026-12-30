/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.OvlGeom

/-!
# The sweep of the overlap box with scalar loop arguments

`Ovl.Fast.sweepK` computes `Ovl.sweep` with the eleven sums and their flags as arguments of a
tail-recursive loop over the sectors (`sweepLoop`). The functions below take each bound as a value
and a flag (each radial interval as its three fields) and pass their result to a continuation `k`
in every branch, in place of returning a pair or a structure. The compiled code then keeps the
values in machine registers, whereas the direct form allocates a pair and a boxed `Float` for each
intermediate bound. `TSPConstantL2/Gap2Cert/OvlSweepFastEq.lean` proves that each function applies
`k` to the fields of the result of the direct function, and `sweepK = sweep` for every instance and
every input.
-/

namespace TSPCheckL2

namespace Gap2

namespace Ovl

namespace Fast

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Bounds with flags in continuation form -/

/-- `lo0 (v, f)` (the continuation is called once, with the selected value and flag). -/
@[inline] def lo0K {β : Type} (v : α) (f : Bool) (k : α → Bool → β) : β :=
  let c := f && nonneg v
  k (if c then v else ofDyadicDn 0 0) (if c then f else isFin (ofDyadicDn 0 0 : α))

/-- `mulLo (av, af) (bv, bf)`. -/
@[inline] def mulLoK {β : Type} (av : α) (af : Bool) (bv : α) (bf : Bool) (k : α → Bool → β) : β :=
  let c := nonneg av && nonneg bv
  let r := mulDn av bv
  k (if c then r else ofDyadicDn 0 0) (if c then af && bf && isFin r else isFin (ofDyadicDn 0 0 : α))

/-- `sqrtLo (v, f)`. -/
@[inline] def sqrtLoK {β : Type} (v : α) (f : Bool) (k : α → Bool → β) : β :=
  let c := nonneg v
  let r := sqrtDn v
  k (if c then r else ofDyadicDn 0 0) (if c then f && isFin r else isFin (ofDyadicDn 0 0 : α))

/-- `divHi (av, af) (bv, bf)`. -/
@[inline] def divHiK {β : Type} (av : α) (af : Bool) (bv : α) (bf : Bool) (k : α → Bool → β) : β :=
  let c := pos bv
  let r := divUp av bv
  k (if c then r else av) (if c then af && bf && isFin r else false)

/-- `maxUB (av, af) (bv, bf)`. -/
@[inline] def maxUBK {β : Type} (av : α) (af : Bool) (bv : α) (bf : Bool) (k : α → Bool → β) : β :=
  let c := le av bv
  k (if c then bv else av)
    (if c then af && bf && (isFin av && isFin bv) else af && bf && (isFin av && isFin bv && le bv av))

/-- `minLB (av, af) (bv, bf)`. -/
@[inline] def minLBK {β : Type} (av : α) (af : Bool) (bv : α) (bf : Bool) (k : α → Bool → β) : β :=
  let c := le av bv
  k (if c then av else bv)
    (if c then af && bf && (isFin av && isFin bv) else af && bf && (isFin av && isFin bv && le bv av))

/-! ## Ring integrals and `meas` -/

/-- `ringLo a b`. -/
@[inline] def ringLoK {β : Type} (a b : α) (k : α → Bool → β) : β :=
  let d := subDn b a
  lo0K d (isFin d) fun d1 d1f =>
  let s := addDn b a
  lo0K s (isFin s) fun s1 s1f =>
  mulLoK d1 d1f s1 s1f fun p pf =>
  lo0K p pf fun p1 p1f =>
  lo0K p1 p1f fun p2 p2f =>
  mulLoK (ofDyadicDn 1 1) (isFin (ofDyadicDn 1 1 : α)) p2 p2f fun m mf =>
  lo0K m mf fun m1 m1f =>
  lo0K m1 m1f k

/-- `ringL (xv, xf) (yv, yf)`. -/
@[inline] def ringLK {β : Type} (xv : α) (xf : Bool) (yv : α) (yf : Bool) (k : α → Bool → β) :
    β :=
  maxUBK xv xf zeroDn true fun x1 x1f =>
  maxUBK yv yf zeroDn true fun y1 y1f =>
  if x1f && y1f && le x1 y1 then ringLoK x1 y1 k
  else k (ofDyadicDn 0 0) (isFin (ofDyadicDn 0 0 : α))

/-- `ringU (xv, xf) (yv, yf)`. -/
@[inline] def ringUK {β : Type} (xv : α) (xf : Bool) (yv : α) (yf : Bool) (k : α → Bool → β) :
    β :=
  maxUBK xv xf zeroDn true fun x1 x1f =>
  maxUBK yv yf zeroDn true fun y1 y1f =>
  if !(x1f && y1f) then k zeroUp false
  else if le y1 x1 then k (ofDyadicUp 0 0) (isFin (ofDyadicUp 0 0 : α))
  else if le x1 y1 then
    let r := ringHi x1 y1
    k r.1 r.2
  else
    let r := mulHi (cUp 1 1) (mulHi (chk y1) (chk y1))
    k r.1 r.2

/-- `meas lo hi [] false`. -/
@[inline] def measL0K {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (k : α → Bool → β) : β :=
  ringLK lv lf hv hf fun a af => lo0K a af k

/-- `meas lo hi [⟨i1l, i1h, i1o⟩] false`. -/
@[inline] def measL1K {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α)
    (i1o : Bool) (k : α → Bool → β) : β :=
  maxUBK lv lf i1l i1o fun l1 l1f =>
  minLBK hv hf i1h i1o fun h1 h1f =>
  ringLK lv lf hv hf fun a af =>
  ringUK l1 l1f h1 h1f fun b bf =>
  let r := subLo (a, af) (b, bf)
  lo0K r.1 r.2 k

/-- `meas lo hi [⟨i1l, i1h, i1o⟩, ⟨i2l, i2h, i2o⟩] false`. -/
@[inline] def measL2K {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α)
    (i1o : Bool) (i2l i2h : α) (i2o : Bool) (k : α → Bool → β) : β :=
  maxUBK lv lf i1l i1o fun l1 l1f =>
  minLBK hv hf i1h i1o fun h1 h1f =>
  maxUBK lv lf i2l i2o fun l2 l2f =>
  minLBK hv hf i2h i2o fun h2 h2f =>
  ringLK lv lf hv hf fun a af =>
  ringUK l1 l1f h1 h1f fun b bf =>
  ringUK l2 l2f h2 h2f fun c cf =>
  maxUBK l1 l1f i2l i2o fun l3 l3f =>
  minLBK h1 h1f i2h i2o fun h3 h3f =>
  ringLK l3 l3f h3 h3f fun d df =>
  let r := addLo (subLo (subLo (a, af) (b, bf)) (c, cf)) (d, df)
  lo0K r.1 r.2 k

/-- `meas lo hi [] true`. -/
@[inline] def measU0K {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (k : α → Bool → β) : β :=
  ringUK lv lf hv hf k

/-- `meas lo hi [⟨i1l, i1h, i1o⟩] true`. -/
@[inline] def measU1K {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α)
    (i1o : Bool) (k : α → Bool → β) : β :=
  maxUBK lv lf i1l i1o fun l1 l1f =>
  minLBK hv hf i1h i1o fun h1 h1f =>
  ringUK lv lf hv hf fun a af =>
  ringLK l1 l1f h1 h1f fun b bf =>
  let r := subHi (a, af) (b, bf)
  k r.1 r.2

/-- `meas lo hi [⟨i1l, i1h, i1o⟩, ⟨i2l, i2h, i2o⟩] true`. -/
@[inline] def measU2K {β : Type} (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α)
    (i1o : Bool) (i2l i2h : α) (i2o : Bool) (k : α → Bool → β) : β :=
  maxUBK lv lf i1l i1o fun l1 l1f =>
  minLBK hv hf i1h i1o fun h1 h1f =>
  maxUBK lv lf i2l i2o fun l2 l2f =>
  minLBK hv hf i2h i2o fun h2 h2f =>
  ringUK lv lf hv hf fun a af =>
  ringLK l1 l1f h1 h1f fun b bf =>
  ringLK l2 l2f h2 h2f fun c cf =>
  maxUBK l1 l1f i2l i2o fun l3 l3f =>
  minLBK h1 h1f i2h i2o fun h3 h3f =>
  ringUK l3 l3f h3 h3f fun d df =>
  let r := addHi (subHi (subHi (a, af) (b, bf)) (c, cf)) (d, df)
  k r.1 r.2

/-- `meas lo hi [] false` as a pair (a compiled function of its own). -/
def measL0F (lv : α) (lf : Bool) (hv : α) (hf : Bool) : α × Bool :=
  measL0K lv lf hv hf Prod.mk

/-- `meas lo hi [I₁] false` as a pair. -/
def measL1F (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α) (i1o : Bool) : α × Bool :=
  measL1K lv lf hv hf i1l i1h i1o Prod.mk

/-- `meas lo hi [I₁, I₂] false` as a pair. -/
def measL2F (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α) (i1o : Bool) (i2l i2h : α)
    (i2o : Bool) : α × Bool :=
  measL2K lv lf hv hf i1l i1h i1o i2l i2h i2o Prod.mk

/-- `meas lo hi [] true` as a pair. -/
def measU0F (lv : α) (lf : Bool) (hv : α) (hf : Bool) : α × Bool :=
  measU0K lv lf hv hf Prod.mk

/-- `meas lo hi [I₁] true` as a pair. -/
def measU1F (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α) (i1o : Bool) : α × Bool :=
  measU1K lv lf hv hf i1l i1h i1o Prod.mk

/-- `meas lo hi [I₁, I₂] true` as a pair. -/
def measU2F (lv : α) (lf : Bool) (hv : α) (hf : Bool) (i1l i1h : α) (i1o : Bool) (i2l i2h : α)
    (i2o : Bool) : α × Bool :=
  measU2K lv lf hv hf i1l i1h i1o i2l i2h i2o Prod.mk

/-! ## Radial sets -/

/-- `RIv.emp`. -/
@[inline] def empK {β : Type} (k : α → α → Bool → β) : β :=
  k (ofDyadicUp 1 0) (ofDyadicDn 0 0) (isFin (ofDyadicUp 1 0 : α) && isFin (ofDyadicDn 0 0 : α))

/-- `sureIv (bv, bf) (pv, pf)`. -/
@[inline] def sureIvK {β : Type} (bv : α) (bf : Bool) (pv : α) (pf : Bool)
    (k : α → α → Bool → β) : β :=
  if !(bf && pf) then empK k
  else if isNonpos pv then
    let ab := absPt bv
    mulLoK ab (isFin ab) ab (isFin ab) fun m mf =>
    lo0K m mf fun m1 m1f =>
    let d := subLo (m1, m1f) (pv, pf)
    lo0K d.1 d.2 fun q qf =>
    sqrtLoK q qf fun s sf =>
    lo0K s sf fun s1 s1f =>
    let rp := addDn bv s1
    if (bf && s1f && isFin rp) && pos rp then k zeroDn rp true else empK k
  else if pos pv && pos bv then
    mulLoK bv bf bv bf fun m mf =>
    lo0K m mf fun b2 b2f =>
    if !(b2f && le pv b2) then empK k
    else
      let d := subLo (b2, b2f) (pv, pf)
      lo0K d.1 d.2 fun q qf =>
      sqrtLoK q qf fun s sf =>
      lo0K s sf fun s1 s1f =>
      let rp := addDn bv s1
      let rpf := bf && s1f && isFin rp
      if !(rpf && pos rp) then empK k
      else
        divHiK pv pf rp rpf fun rm rmf =>
        if rmf then k rm rp true else empK k
  else empK k

/-- `possIv (bv, bf) (pv, pf)`. -/
@[inline] def possIvK {β : Type} (bv : α) (bf : Bool) (pv : α) (pf : Bool)
    (k : α → α → Bool → β) : β :=
  if !(bf && pf) then k zeroDn zeroUp false
  else if pos pv then
    if isNonpos bv then empK k
    else
      let q := subHi (mulHi (bv, bf) (bv, bf)) (pv, pf)
      let qv := q.1
      let qf := q.2
      if qf && ltC qv zeroDn then empK k
      else
        maxUBK qv qf zeroUp true fun q1 q1f =>
        let rp := addHi (bv, bf) (sqrtHi (q1, q1f))
        let rpv := rp.1
        let rpf := rp.2
        if rpf && pos rpv then
          let rm := divLo (pv, pf) (rpv, rpf)
          lo0K rm.1 rm.2 fun rm1 rm1f => k rm1 rpv rm1f
        else k zeroDn rpv rpf
  else
    let ab := absPt bv
    let q := subHi (mulHi (chk ab) (chk ab)) (pv, pf)
    maxUBK q.1 q.2 zeroUp true fun q1 q1f =>
    let rp := addHi (bv, bf) (sqrtHi (q1, q1f))
    k zeroDn rp.1 rp.2

/-- The lower bound of `min b` of `sectorB BE q (nv, nf)`. -/
@[inline] def sbMinK {β : Type} (BE : Array (Ival α × Ival α)) (q : Nat) (nv : α) (nf : Bool)
    (k : α → Bool → β) : β :=
  if h : q + 1 < BE.size then
    let e0 := BE[q]
    let e1 := BE[q + 1]
    if (e0.2.ok && isNonneg e0.2.lo) || (e1.2.ok && isNonpos e1.2.hi) then
      minLBK e0.1.lo e0.1.ok e1.1.lo e1.1.ok k
    else k (neg nv) nf
  else
    let bad : Ival α × Ival α := (⟨zeroDn, zeroUp, false⟩, ⟨zeroDn, zeroUp, false⟩)
    let e0 := BE.getD q bad
    let e1 := BE.getD (q + 1) bad
    if (e0.2.ok && isNonneg e0.2.lo) || (e1.2.ok && isNonpos e1.2.hi) then
      minLBK e0.1.lo e0.1.ok e1.1.lo e1.1.ok k
    else k (neg nv) nf

/-- The upper bound of `max b` of `sectorB BE q (nv, nf)`. -/
@[inline] def sbMaxK {β : Type} (BE : Array (Ival α × Ival α)) (q : Nat) (nv : α) (nf : Bool)
    (k : α → Bool → β) : β :=
  if h : q + 1 < BE.size then
    let e0 := BE[q]
    let e1 := BE[q + 1]
    if (e0.2.ok && isNonpos e0.2.hi) || (e1.2.ok && isNonneg e1.2.lo) then
      maxUBK e0.1.hi e0.1.ok e1.1.hi e1.1.ok k
    else k nv nf
  else
    let bad : Ival α × Ival α := (⟨zeroDn, zeroUp, false⟩, ⟨zeroDn, zeroUp, false⟩)
    let e0 := BE.getD q bad
    let e1 := BE.getD (q + 1) bad
    if (e0.2.ok && isNonpos e0.2.hi) || (e1.2.ok && isNonneg e1.2.lo) then
      maxUBK e0.1.hi e0.1.ok e1.1.hi e1.1.ok k
    else k nv nf

/-- `spSure rel q`: the sure set of a disc in the sector `q`. -/
@[inline] def spSureK {β : Type} (rel : RelD α) (q : Nat) (k : α → α → Bool → β) : β :=
  match rel with
  | none => empK k
  | some (R, BE) => sbMinK BE q R.nh.1 R.nh.2 fun b bf => sureIvK b bf R.phi.1 R.phi.2 k

/-- `spPoss rel q`: the possible set of a disc in the sector `q`. -/
@[inline] def spPossK {β : Type} (rel : RelD α) (q : Nat) (k : α → α → Bool → β) : β :=
  match rel with
  | none => empK k
  | some (R, BE) => sbMaxK BE q R.nh.1 R.nh.2 fun b bf => possIvK b bf R.plo.1 R.plo.2 k

/-- `spSure rel q` as a radial interval (a compiled function of its own). -/
def spSureF (rel : RelD α) (q : Nat) : RIv α := spSureK rel q RIv.mk

/-- `spPoss rel q` as a radial interval. -/
def spPossF (rel : RelD α) (q : Nat) : RIv α := spPossK rel q RIv.mk

/-! ## Sector ends without the array of `bEnds` -/

/-- `Ival.mul ⟨al, ah, ao⟩ ⟨bl, bh, bo⟩` in continuation form. -/
@[inline] def ivMulK {β : Type} (al ah : α) (ao : Bool) (bl bh : α) (bo : Bool)
    (k : α → α → Bool → β) : β :=
  let ok := ao && bo
  let mk (lo hi : α) (o : Bool) : β := k lo hi (o && isFin lo && isFin hi)
  match Ival.sgn (⟨al, ah, ao⟩ : Ival α), Ival.sgn (⟨bl, bh, bo⟩ : Ival α) with
  | .nonneg, .nonneg => mk (mulDn al bl) (mulUp ah bh) ok
  | .nonneg, .nonpos => mk (mulDn ah bl) (mulUp al bh) ok
  | .nonneg, .mixed => mk (mulDn ah bl) (mulUp ah bh) ok
  | .nonpos, .nonneg => mk (mulDn al bh) (mulUp ah bl) ok
  | .nonpos, .nonpos => mk (mulDn ah bh) (mulUp al bl) ok
  | .nonpos, .mixed => mk (mulDn al bh) (mulUp al bl) ok
  | .mixed, .nonneg => mk (mulDn al bh) (mulUp ah bh) ok
  | .mixed, .nonpos => mk (mulDn ah bl) (mulUp al bl) ok
  | .mixed, .mixed =>
    minLBK (mulDn al bh) true (mulDn ah bl) true fun l lf =>
    maxUBK (mulUp al bl) true (mulUp ah bh) true fun h hf =>
    mk l h (ok && lf && hf)
  | _, _ => k al ah false

/-- The two enclosures of `bEnds R CS` at the entry `cs` of `CS` (`b` and `b'` at one sector end),
as six scalars. -/
@[inline] def bEndK {β : Type} (R : DiscRel α) (cs : Ival α × Ival α)
    (k : α → α → Bool → α → α → Bool → β) : β :=
  ivMulK R.dx.lo R.dx.hi R.dx.ok cs.1.lo cs.1.hi cs.1.ok fun p1l p1h p1o =>
  ivMulK R.dy.lo R.dy.hi R.dy.ok cs.2.lo cs.2.hi cs.2.ok fun p2l p2h p2o =>
  ivMulK R.dy.lo R.dy.hi R.dy.ok cs.1.lo cs.1.hi cs.1.ok fun p3l p3h p3o =>
  ivMulK R.dx.lo R.dx.hi R.dx.ok cs.2.lo cs.2.hi cs.2.ok fun p4l p4h p4o =>
  let bl := addDn p1l p2l
  let bh := addUp p1h p2h
  let dl := subDn p3l p4h
  let dh := subUp p3h p4l
  k bl bh ((p1o && p2o) && isFin bl && isFin bh) dl dh ((p3o && p4o) && isFin dl && isFin dh)

/-- `sbMinK (bEnds R CS) q (nv, nf)` with the two sector ends computed from `CS`. -/
@[inline] def sbMinR {β : Type} (R : DiscRel α) (CS : Array (Ival α × Ival α)) (q : Nat) (nv : α)
    (nf : Bool) (k : α → Bool → β) : β :=
  if h : q + 1 < CS.size then
    bEndK R CS[q] fun b0l _ b0o d0l _ d0o =>
    bEndK R CS[q + 1] fun b1l _ b1o _ d1h d1o =>
    if (d0o && isNonneg d0l) || (d1o && isNonpos d1h) then minLBK b0l b0o b1l b1o k
    else k (neg nv) nf
  else sbMinK (bEnds R CS) q nv nf k

/-- `sbMaxK (bEnds R CS) q (nv, nf)` with the two sector ends computed from `CS`. -/
@[inline] def sbMaxR {β : Type} (R : DiscRel α) (CS : Array (Ival α × Ival α)) (q : Nat) (nv : α)
    (nf : Bool) (k : α → Bool → β) : β :=
  if h : q + 1 < CS.size then
    bEndK R CS[q] fun _ b0h b0o _ d0h d0o =>
    bEndK R CS[q + 1] fun _ b1h b1o d1l _ d1o =>
    if (d0o && isNonpos d0h) || (d1o && isNonneg d1l) then maxUBK b0h b0o b1h b1o k
    else k nv nf
  else sbMaxK (bEnds R CS) q nv nf k

/-- The sure set of a disc in the sector `q`, from `discRel` (`none`: an empty disc) and `CS`;
equal to `spSure (relOf …) q` (`OvlSweepFastEq.spSureR_eq`). -/
def spSureR (d : Option (DiscRel α)) (CS : Array (Ival α × Ival α)) (q : Nat) : RIv α :=
  match d with
  | none => empK RIv.mk
  | some R => sbMinR R CS q R.nh.1 R.nh.2 fun b bf => sureIvK b bf R.phi.1 R.phi.2 RIv.mk

/-- The possible set of a disc in the sector `q`, from `discRel` and `CS`. -/
def spPossR (d : Option (DiscRel α)) (CS : Array (Ival α × Ival α)) (q : Nat) : RIv α :=
  match d with
  | none => empK RIv.mk
  | some R => sbMaxR R CS q R.nh.1 R.nh.2 fun b bf => possIvK b bf R.plo.1 R.plo.2 RIv.mk

/-- `discRel` of a disc (`none` for an empty disc): `relOf` without `bEnds`. -/
def relR (x0 y0 : α) (d : Disc α) : Option (DiscRel α) :=
  if d.empty then none else some (discRel d x0 y0)

/-! ## One sector -/

/-- One lower sum of `sweepSector` (`low v lo hi J` for `lowOK`), with the measure `(m, mf)`. -/
@[inline] def lowAddK {β : Type} (wv : α) (wf : Bool) (vv : α) (vf : Bool) (m : α) (mf : Bool)
    (k : α → Bool → β) : β :=
  mulLoK wv wf m mf fun p pf =>
  lo0K p pf fun p1 p1f =>
  let s := addDn vv p1
  lo0K s (vf && p1f && isFin s) k

/-- The seven lower sums of `sweepSector` (`s₂₃, s₂, s₃, l₀₀, l₁₀, l₀₁, l₁₁`), unchanged unless
`lowOK`; `g` is the value of `g_s` and the radial intervals are given by their fields. -/
@[inline] def lowsK {β : Type} (lowOK : Bool) (wv : α) (wf : Bool) (g : α)
    (b2iL b2iH : α) (b2iO : Bool) (b2oL b2oH : α) (b2oO : Bool) (b3iL b3iH : α) (b3iO : Bool)
    (b3oL b3oH : α) (b3oO : Bool) (ooL ooH : α) (ooO : Bool) (p1iL p1iH : α) (p1iO : Bool)
    (s23 : α) (s23f : Bool) (s2 : α) (s2f : Bool) (s3 : α) (s3f : Bool) (l00 : α) (l00f : Bool)
    (l10 : α) (l10f : Bool) (l01 : α) (l01f : Bool) (l11 : α) (l11f : Bool)
    (k : α → Bool → α → Bool → α → Bool → α → Bool → α → Bool → α → Bool → α → Bool → β) : β :=
  if lowOK then
    maxUBK zeroDn true p1iL p1iO fun lo5 lo5f =>
    minLBK g true p1iH p1iO fun hi5 hi5f =>
    maxUBK b2iL b2iO b3iL b3iO fun l23 l23f =>
    minLBK b2iH b2iO b3iH b3iO fun h23 h23f =>
    -- s₂₃
    maxUBK zeroDn true l23 l23f fun a1 a1f =>
    minLBK g true h23 h23f fun b1 b1f =>
    let m1 := measL1F a1 a1f b1 b1f ooL ooH ooO
    lowAddK wv wf s23 s23f m1.1 m1.2 fun n23 n23f =>
    -- s₂
    maxUBK zeroDn true b2iL b2iO fun a2 a2f =>
    minLBK g true b2iH b2iO fun b2 b2f =>
    let m2 := measL2F a2 a2f b2 b2f b3oL b3oH b3oO ooL ooH ooO
    lowAddK wv wf s2 s2f m2.1 m2.2 fun n2 n2f =>
    -- s₃
    maxUBK zeroDn true b3iL b3iO fun a3 a3f =>
    minLBK g true b3iH b3iO fun b3 b3f =>
    let m3 := measL2F a3 a3f b3 b3f b2oL b2oH b2oO ooL ooH ooO
    lowAddK wv wf s3 s3f m3.1 m3.2 fun n3 n3f =>
    -- l₀₀
    let m4 := measL2F lo5 lo5f hi5 hi5f b2oL b2oH b2oO b3oL b3oH b3oO
    lowAddK wv wf l00 l00f m4.1 m4.2 fun n00 n00f =>
    -- l₁₀
    maxUBK lo5 lo5f b2iL b2iO fun a5 a5f =>
    minLBK hi5 hi5f b2iH b2iO fun b5 b5f =>
    let m5 := measL1F a5 a5f b5 b5f b3oL b3oH b3oO
    lowAddK wv wf l10 l10f m5.1 m5.2 fun n10 n10f =>
    -- l₀₁
    maxUBK lo5 lo5f b3iL b3iO fun a6 a6f =>
    minLBK hi5 hi5f b3iH b3iO fun b6 b6f =>
    let m6 := measL1F a6 a6f b6 b6f b2oL b2oH b2oO
    lowAddK wv wf l01 l01f m6.1 m6.2 fun n01 n01f =>
    -- l₁₁
    maxUBK lo5 lo5f l23 l23f fun a7 a7f =>
    minLBK hi5 hi5f h23 h23f fun b7 b7f =>
    let m7 := measL0F a7 a7f b7 b7f
    lowAddK wv wf l11 l11f m7.1 m7.2 fun n11 n11f =>
    k n23 n23f n2 n2f n3 n3f n00 n00f n10 n10f n01 n01f n11 n11f
  else k s23 s23f s2 s2f s3 s3f l00 l00f l10 l10f l01 l01f l11 l11f

/-- One upper sum of `sweepSector` (`up v lo hi J`), with the measure `(m, mf)`. -/
@[inline] def upAddK {β : Type} (upOK : Bool) (wv : α) (wf : Bool) (vv : α) (vf : Bool) (m : α)
    (mf : Bool) (k : α → Bool → β) : β :=
  let p := mulUp wv m
  let s := addUp vv p
  k s (upOK && (vf && (wf && mf && isFin p) && isFin s))

/-- The four upper sums of `sweepSector` (`u₀₀, u₁₀, u₀₁, u₁₁`); `g` is the value of `g_e`. -/
@[inline] def upsK {β : Type} (upOK : Bool) (wv : α) (wf : Bool) (g : α)
    (b2iL b2iH : α) (b2iO : Bool) (b2oL b2oH : α) (b2oO : Bool) (b3iL b3iH : α) (b3iO : Bool)
    (b3oL b3oH : α) (b3oO : Bool) (p1oL p1oH : α) (p1oO : Bool)
    (u00 : α) (u00f : Bool) (u10 : α) (u10f : Bool) (u01 : α) (u01f : Bool) (u11 : α) (u11f : Bool)
    (k : α → Bool → α → Bool → α → Bool → α → Bool → β) : β :=
  maxUBK zeroDn true p1oL p1oO fun lo6 lo6f =>
  minLBK g true p1oH p1oO fun hi6 hi6f =>
  -- u₀₀
  let m0 := measU2F lo6 lo6f hi6 hi6f b2iL b2iH b2iO b3iL b3iH b3iO
  upAddK upOK wv wf u00 u00f m0.1 m0.2 fun n00 n00f =>
  -- u₁₀
  maxUBK lo6 lo6f b2oL b2oO fun a1 a1f =>
  minLBK hi6 hi6f b2oH b2oO fun b1 b1f =>
  let m1 := measU1F a1 a1f b1 b1f b3iL b3iH b3iO
  upAddK upOK wv wf u10 u10f m1.1 m1.2 fun n10 n10f =>
  -- u₀₁
  maxUBK lo6 lo6f b3oL b3oO fun a2 a2f =>
  minLBK hi6 hi6f b3oH b3oO fun b2 b2f =>
  let m2 := measU1F a2 a2f b2 b2f b2iL b2iH b2iO
  upAddK upOK wv wf u01 u01f m2.1 m2.2 fun n01 n01f =>
  -- u₁₁
  maxUBK b2oL b2oO b3oL b3oO fun l23 l23f =>
  minLBK b2oH b2oO b3oH b3oO fun h23 h23f =>
  maxUBK lo6 lo6f l23 l23f fun a3 a3f =>
  minLBK hi6 hi6f h23 h23f fun b3 b3f =>
  let m3 := measU0F a3 a3f b3 b3f
  upAddK upOK wv wf u11 u11f m3.1 m3.2 fun n11 n11f =>
  k n00 n00f n10 n10f n01 n01f n11 n11f

/-! ## The loop over the sectors -/

/-- The sectors `q, …, q + n - 1` of `sweep`, with the eleven sums and their flags as loop
arguments and the radial sets computed from `discRel` and `CS` without the arrays of `bEnds`
(`OvlSweepFastEq.sweepLoop_eq`: equal to the fold of `sweepStepF`). -/
def sweepLoop (gsPos : Bool) (gs ge : α × Bool) (ang : Array α)
    (d0 d1 d2 d3 d4 d5 d6 : Option (DiscRel α)) (CS : Array (Ival α × Ival α)) :
    Nat → Nat → α → Bool → α → Bool → α → Bool → α → Bool → α → Bool → α → Bool → α → Bool →
      α → Bool → α → Bool → α → Bool → α → Bool → Acc α
  | 0, _, s23, s23f, s2, s2f, s3, s3f, l00, l00f, l10, l10f, l01, l01f, l11, l11f,
      u00, u00f, u10, u10f, u01, u01f, u11, u11f =>
    ⟨(s23, s23f), (s2, s2f), (s3, s3f), (l00, l00f), (l10, l10f), (l01, l01f), (l11, l11f),
      (u00, u00f), (u10, u10f), (u01, u01f), (u11, u11f)⟩
  | n + 1, q, s23, s23f, s2, s2f, s3, s3f, l00, l00f, l10, l10f, l01, l01f, l11, l11f,
      u00, u00f, u10, u10f, u01, u01f, u11, u11f =>
    let a0 := ang.getD q zeroDn
    let a1 := ang.getD (q + 1) zeroDn
    let wd := subDn a1 a0
    lo0K wd (isFin wd) fun wl wlf =>
    let wu := subUp a1 a0
    let B2I := spSureR d0 CS q
    let B2O := spPossR d1 CS q
    let B3I := spSureR d2 CS q
    let B3O := spPossR d3 CS q
    let OO := spPossR d4 CS q
    let P1I := spSureR d5 CS q
    let P1O := spPossR d6 CS q
    lowsK (gsPos && OO.ok && B2O.ok && B3O.ok) wl wlf gs.1 B2I.lo B2I.hi B2I.ok B2O.lo B2O.hi
      B2O.ok B3I.lo B3I.hi B3I.ok B3O.lo B3O.hi B3O.ok OO.lo OO.hi OO.ok P1I.lo P1I.hi P1I.ok
      s23 s23f s2 s2f s3 s3f l00 l00f l10 l10f l01 l01f l11 l11f
      fun n23 n23f n2 n2f n3 n3f n00 n00f n10 n10f n01 n01f n11 n11f =>
    upsK (ge.2 && P1O.ok && B2O.ok && B3O.ok) wu (isFin wu) ge.1 B2I.lo B2I.hi B2I.ok B2O.lo
      B2O.hi B2O.ok B3I.lo B3I.hi B3I.ok B3O.lo B3O.hi B3O.ok P1O.lo P1O.hi P1O.ok
      u00 u00f u10 u10f u01 u01f u11 u11f fun v00 v00f v10 v10f v01 v01f v11 v11f =>
    sweepLoop gsPos gs ge ang d0 d1 d2 d3 d4 d5 d6 CS n (q + 1) n23 n23f n2 n2f n3 n3f n00 n00f
      n10 n10f n01 n01f n11 n11f v00 v00f v10 v10f v01 v01f v11 v11f

/-- **`sweep`** with `sweepLoop`; equal to `sweep` (`OvlSweepFastEq.sweepK_fun`). -/
def sweepK (x0 y0 : α) (gs ge : α × Bool) (D : BoxDiscs α) (ang : Array α)
    (CS : Array (Ival α × Ival α)) : SweepRes α :=
  let d0 := relR x0 y0 D.b2in
  let d1 := relR x0 y0 D.b2out
  let d2 := relR x0 y0 D.b3in
  let d3 := relR x0 y0 D.b3out
  let d4 := relR x0 y0 D.oout
  let d5 := relR x0 y0 D.p1in
  let d6 := relR x0 y0 D.p1out
  let gsPos := gs.2 && pos gs.1
  let z : Acc α := accInit
  let res := sweepLoop gsPos gs ge ang d0 d1 d2 d3 d4 d5 d6 CS (ang.size - 1) 0
    z.s23.1 z.s23.2 z.s2.1 z.s2.2 z.s3.1 z.s3.2 z.l00.1 z.l00.2 z.l10.1 z.l10.2 z.l01.1 z.l01.2
    z.l11.1 z.l11.2 z.u00.1 z.u00.2 z.u10.1 z.u10.2 z.u01.1 z.u01.2 z.u11.1 z.u11.2
  let sl := mulHi (chk (subUp piH piL)) (mulHi gs gs)
  let cut (v : α × Bool) : α × Bool := if gsPos then lo0 (subLo v sl) else v
  { s23 := cut res.s23, s2 := cut res.s2, s3 := cut res.s3
    fl := ⟨cut res.l00, cut res.l10, cut res.l01, cut res.l11⟩
    fu := ⟨res.u00, res.u10, res.u01, res.u11⟩ }

end Fast

end Ovl

end Gap2

end TSPCheckL2
