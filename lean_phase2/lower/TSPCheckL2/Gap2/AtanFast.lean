/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem.Trig
import TSPCheck.Geom.Lens

/-!
# Arctangent, arccosine and lens areas with the series constants computed once

Copies of the phase-1 arctangent and arccosine (`TSPCheck/Elem/Trig.lean`) and lens areas
(`TSPCheck/Geom/Lens.lean`) for the checkers of stage S2. They compute the same values as the
phase-1 functions on every input and for every instance of `DirArith`
(`TSPConstantL2/Gap2Cert/AtanFastEq.lean`: `atanHornerF_eq`, `atanLoF_eq`, …, `diffHiF_eq`), so a
soundness proof about a phase-1 function carries over by rewriting.

The phase-1 Horner chain `Elem.atanHorner` forms the constants `1/(2j + 1)`, rounded down and up,
at every term (`Elem.invOddLo j`, `Elem.invOddHi j`: two conversions `ofDyadicDn`, `ofDyadicUp`
and a directed division). Here they are read from the tables `invLoTab`, `invHiTab` (`j < 13`),
which the Horner loop `hornerT` receives as arguments. When the code is compiled for a fixed
instance (the compiler specializes every function with an instance argument at its call), the
tables are closed terms and are computed once per program run. The loops also carry the value and
the flag of a bound as two arguments (as phase-1 `TSPCheck/Lower/JFast/Code.lean` does), and the
interval operations of the lens formula are inlined, so that the compiler removes the intermediate
pairs and intervals.

The code is total and imports only core Lean and phase-1 `TSPCheck`.
-/

namespace TSPCheckL2

namespace Gap2

namespace AF

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## The constants `1/(2j + 1)` -/

/-- The lower bounds `Elem.invOddLo j` for `j < 13`. -/
def invLoTab : Array (α × Bool) := ((List.range 13).map fun j => invOddLo j).toArray

/-- The upper bounds `Elem.invOddHi j` for `j < 13`. -/
def invHiTab : Array (α × Bool) := ((List.range 13).map fun j => invOddHi j).toArray

/-- Entry `j` of a table of lower bounds, `Elem.invOddLo j` beyond its end. -/
@[inline] def coefLo (tl : Array (α × Bool)) (j : Nat) : α × Bool :=
  if h : j < tl.size then tl[j] else invOddLo j

/-- Entry `j` of a table of upper bounds, `Elem.invOddHi j` beyond its end. -/
@[inline] def coefHi (th : Array (α × Bool)) (j : Nat) : α × Bool :=
  if h : j < th.size then th[j] else invOddHi j

/-! ## Arctangent -/

/-- `Elem.atanHorner` with the constants from the tables `tl`, `th`, the value and the flag of
the running bound as two arguments and the direction as a pattern. -/
def hornerT (tl th : Array (α × Bool)) (wl wh : α × Bool) : Nat → Bool → α → Bool → α × Bool
  | 0, _, v, ok => (v, ok)
  | j + 1, true, v, ok =>
    let r := subLo (coefLo tl j) (mulHi wh (v, ok))
    hornerT tl th wl wh j false r.1 r.2
  | j + 1, false, v, ok =>
    let r := subHi (coefHi th j) (mulLo wl (v, ok))
    hornerT tl th wl wh j true r.1 r.2

/-- **The Horner chain of the arctangent series with the constants computed once**: equal to
`Elem.atanHorner wl wh j lower b` (`TSPConstantL2.Gap2.AF.atanHornerF_eq`). -/
@[inline] def atanHornerF (wl wh : α × Bool) (j : Nat) (lower : Bool) (b : α × Bool) : α × Bool :=
  hornerT invLoTab invHiTab wl wh j lower b.1 b.2

/-- `Elem.atanSerLo` with `atanHornerF`. -/
@[inline] def atanSerLoF (q : α) : α × Bool :=
  mulLo (chk q) (atanHornerF (mulLo (chk q) (chk q)) (mulHi (chk q) (chk q)) 12 false zLo)

/-- `Elem.atanSerHi` with `atanHornerF`. -/
@[inline] def atanSerHiF (q : α) : α × Bool :=
  mulHi (chk q) (atanHornerF (mulLo (chk q) (chk q)) (mulHi (chk q) (chk q)) 13 false zLo)

/-- `Elem.atanRedLo` with the value and the flag as two arguments. -/
def atanRedLoF : Nat → α → Bool → Nat → (α × Bool) × Nat
  | 0, v, ok, k => ((v, ok), k)
  | f + 1, v, ok, k =>
    if leC (ofDyadicUp 1 3) v then
      let d := addHi (cUp 1 0) (sqrtHi (addHi (cUp 1 0) (mulHi (chk v) (chk v))))
      let z := withFlag ok (divLo (chk v) d)
      atanRedLoF f z.1 z.2 (k + 1)
    else ((v, ok), k)

/-- `Elem.atanRedHi` with the value and the flag as two arguments. -/
def atanRedHiF : Nat → α → Bool → Nat → (α × Bool) × Nat
  | 0, v, ok, k => ((v, ok), k)
  | f + 1, v, ok, k =>
    if leC (ofDyadicUp 1 3) v then
      let d := addLo (cDn 1 0) (sqrtLo (addLo (cDn 1 0) (mulLo (chk v) (chk v))))
      let z := withFlag ok (divHi (chk v) d)
      atanRedHiF f z.1 z.2 (k + 1)
    else ((v, ok), k)

/-- `Elem.dblLo` with the value and the flag as two arguments. -/
def dblLoF : Nat → α → Bool → α × Bool
  | 0, v, ok => (v, ok)
  | k + 1, v, ok =>
    let r := addLo (v, ok) (v, ok)
    dblLoF k r.1 r.2

/-- `Elem.dblHi` with the value and the flag as two arguments. -/
def dblHiF : Nat → α → Bool → α × Bool
  | 0, v, ok => (v, ok)
  | k + 1, v, ok =>
    let r := addHi (v, ok) (v, ok)
    dblHiF k r.1 r.2

/-- **Lower bound of `arctan X`** from a lower bound `z` of `X ≥ 0`: equal to `Elem.atanLo z`. -/
@[inline] def atanLoF (z : α × Bool) : α × Bool :=
  if nonneg z.1 then
    let r := atanRedLoF 64 z.1 (isFin z.1) 0
    if nonneg r.1.1 && leC r.1.1 (ofDyadicDn 1 1) then
      let s := atanSerLoF r.1.1
      withFlag (z.2 && r.1.2) (dblLoF r.2 s.1 s.2)
    else zLo
  else zLo

/-- **Upper bound of `arctan X`** from an upper bound `z` of `X`: equal to `Elem.atanHi z`. -/
@[inline] def atanHiF (z : α × Bool) : α × Bool :=
  if nonneg z.1 then
    let r := atanRedHiF 64 z.1 (isFin z.1) 0
    if nonneg r.1.1 && leC r.1.1 (ofDyadicDn 1 1) then
      let s := atanSerHiF r.1.1
      minHi (withFlag (z.2 && r.1.2) (dblHiF r.2 s.1 s.2)) piHalfHi
    else piHalfHi
  else piHalfHi

/-! ## Arccosine -/

/-- **Lower bound of `arccos X`** from an upper bound `x` of `X`: equal to `Elem.acosLo x`. -/
def acosLoF (x : α × Bool) : α × Bool :=
  let p := x.1
  if leC p (ofDyadicDn (-1) 0) then withFlag x.2 piLo
  else if acosArgOk p then
    let q := divLo (subLo (cDn 1 0) (chk p)) (addHi (cUp 1 0) (chk p))
    let a := atanLoF (sqrtLo q)
    withFlag x.2 (addLo a a)
  else zLo

/-- **Upper bound of `arccos X`** from a lower bound `x` of `X`: equal to `Elem.acosHi x`. -/
def acosHiF (x : α × Bool) : α × Bool :=
  let p := x.1
  if leC (ofDyadicUp 1 0) p then withFlag x.2 zHi
  else if acosArgOk p then
    let q := divHi (subHi (cUp 1 0) (chk p)) (addLo (cDn 1 0) (chk p))
    let a := atanHiF (sqrtHi q)
    minHi (withFlag x.2 (addHi a a)) piHi
  else piHi

/-- **`Lens.acosIv` with `acosLoF`, `acosHiF`.** -/
@[inline] def acosIvF (k : Lens.Side) (c : Ival α) : Ival α :=
  match k with
  | .lo =>
    let l := acosLoF (c.hi, c.ok)
    let h : α × Bool := piHi
    Ival.mkChk l.1 h.1 (l.2 && h.2)
  | .hi =>
    let l : α × Bool := zLo
    let h := acosHiF (c.lo, c.ok)
    Ival.mkChk l.1 h.1 (l.2 && h.2)
  | .both =>
    let l := acosLoF (c.hi, c.ok)
    let h := acosHiF (c.lo, c.ok)
    Ival.mkChk l.1 h.1 (l.2 && h.2)

/-! ## Interval operations, inlined -/

/-- `Ival.mul`, inlined. -/
@[inline] def mulI (I J : Ival α) : Ival α :=
  let a := I.lo
  let b := I.hi
  let c := J.lo
  let d := J.hi
  let ok := I.ok && J.ok
  match Ival.sgn I, Ival.sgn J with
  | .nonneg, .nonneg => Ival.mkChk (mulDn a c) (mulUp b d) ok
  | .nonneg, .nonpos => Ival.mkChk (mulDn b c) (mulUp a d) ok
  | .nonneg, .mixed => Ival.mkChk (mulDn b c) (mulUp b d) ok
  | .nonpos, .nonneg => Ival.mkChk (mulDn a d) (mulUp b c) ok
  | .nonpos, .nonpos => Ival.mkChk (mulDn b d) (mulUp a c) ok
  | .nonpos, .mixed => Ival.mkChk (mulDn a d) (mulUp a c) ok
  | .mixed, .nonneg => Ival.mkChk (mulDn a d) (mulUp b d) ok
  | .mixed, .nonpos => Ival.mkChk (mulDn b c) (mulUp a c) ok
  | .mixed, .mixed =>
    let l := minChk (mulDn a d) (mulDn b c)
    let h := maxChk (mulUp a c) (mulUp b d)
    Ival.mkChk l.1 h.1 (ok && l.2 && h.2)
  | _, _ => ⟨a, b, false⟩

/-- `Ival.sqr`, inlined. -/
@[inline] def sqrI (I : Ival α) : Ival α :=
  let a := I.lo
  let b := I.hi
  match Ival.sgn I with
  | .nonneg => Ival.mkChk (mulDn a a) (mulUp b b) I.ok
  | .nonpos => Ival.mkChk (mulDn b b) (mulUp a a) I.ok
  | .mixed =>
    let h := maxChk (mulUp a a) (mulUp b b)
    Ival.mkChk zeroDn h.1 (I.ok && h.2)
  | .unknown => ⟨a, b, false⟩

/-- `Ival.div`, inlined. -/
@[inline] def divI (I J : Ival α) : Ival α :=
  if isPos J.lo then
    let l := Ival.divLo I.lo J.lo J.hi
    let h := Ival.divHi I.hi J.lo J.hi
    Ival.mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)
  else ⟨I.lo, I.hi, false⟩

/-- `Ival.sqrt`, inlined. -/
@[inline] def sqrtI (I : Ival α) : Ival α :=
  let h := Ival.sqrtHi I.hi
  Ival.mkChk (Ival.sqrtLo I.lo) h.1 (I.ok && h.2)

/-- `Ival.abs`, inlined. -/
@[inline] def absI (I : Ival α) : Ival α :=
  match Ival.sgn I with
  | .nonneg => I
  | .nonpos => Ival.neg I
  | .mixed =>
    let h := maxChk (DirArith.neg I.lo) I.hi
    Ival.mkChk zeroDn h.1 (I.ok && h.2)
  | .unknown => ⟨I.lo, I.hi, false⟩

/-! ## Lens areas -/

/-- `Lens.capIv` with the inlined interval operations. -/
@[inline] def capIvF (s t : Ival α) : Ival α :=
  let u := mulI Lens.piIv (sqrI (Ival.min s t))
  Ival.mkChk zeroDn u.hi u.ok

/-- `Lens.formIv` with the inlined interval operations and `acosIvF`. -/
@[inline] def formIvF (k : Lens.Side) (s t r : Ival α) : Ival α :=
  let s2 := sqrI s
  let t2 := sqrI t
  let r2 := sqrI r
  let rs := mulI r s
  let rt := mulI r t
  let c1 := divI ((r2.add s2).sub t2) (rs.add rs)
  let c2 := divI ((r2.add t2).sub s2) (rt.add rt)
  let f1 := Ival.max Ival.zero ((s.add t).sub r)
  let f2 := Ival.max Ival.zero ((r.add s).sub t)
  let f3 := Ival.max Ival.zero ((r.sub s).add t)
  let f4 := (r.add s).add t
  let q := mulI (mulI (mulI f1 f2) f3) f4
  ((mulI s2 (acosIvF k c1)).add (mulI t2 (acosIvF k c2))).sub
    (mulI (Ival.ofDyadic 1 1) (sqrtI q))

/-- **`Lens.lensSide` with `formIvF`**: equal to `Lens.lensSide k s t ρ`. -/
def lensSideF (k : Lens.Side) (s t ρ : Ival α) : Ival α :=
  let r := absI ρ
  if s.certNonpos || t.certNonpos then Ival.zero
  else if s.certNonneg && t.certNonneg then
    if (s.add t).certLeIv r then Ival.zero
    else if r.certLeIv (absI (s.sub t)) then mulI Lens.piIv (sqrI (Ival.min s t))
    else if s.certPos && t.certPos && r.certPos then
      let f := formIvF k s t r
      if f.ok then f.meet (capIvF s t) else capIvF s t
    else capIvF s t
  else capIvF s t

/-- **`Lens.lensLo` with `lensSideF`.** -/
@[inline] def lensLoF (s t ρ : α × Bool) : α × Bool :=
  let I := lensSideF .lo (Lens.ptIv s) (Lens.ptIv t) (Lens.ptIv ρ)
  (I.lo, s.2 && t.2 && ρ.2 && I.ok)

/-- **`Lens.lensHi` with `lensSideF`.** -/
@[inline] def lensHiF (s t ρ : α × Bool) : α × Bool :=
  let I := lensSideF .hi (Lens.ptIv s) (Lens.ptIv t) (Ival.max Ival.zero (Lens.ptIv ρ))
  (I.hi, s.2 && t.2 && ρ.2 && I.ok)

/-- **`Lens.diffLo` with `lensSideF`.** -/
@[inline] def diffLoF (s t ρ : α × Bool) : α × Bool :=
  let sc := Ival.max Ival.zero (Lens.ptIv s)
  let d := (mulI Lens.piIv (sqrI sc)).sub
    (lensSideF .hi sc (Lens.ptIv t) (Ival.max Ival.zero (Lens.ptIv ρ)))
  maxLo (d.lo, s.2 && t.2 && ρ.2 && d.ok) zLo

/-- **`Lens.diffHi` with `lensSideF`.** -/
@[inline] def diffHiF (s t ρ : α × Bool) : α × Bool :=
  let sp := Lens.ptIv s
  let d := (mulI Lens.piIv (sqrI sp)).sub (lensSideF .lo sp (Lens.ptIv t) (Lens.ptIv ρ))
  (d.hi, s.2 && t.2 && ρ.2 && d.ok)

end AF

end Gap2

end TSPCheckL2
