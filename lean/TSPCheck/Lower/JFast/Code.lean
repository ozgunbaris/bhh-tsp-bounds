/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.J

/-!
# Restructured code of the J check (helper of `TSPCheck/Lower/JFast.lean`)

Helper module of package WP-N11b. The functions below compute the same values as the functions of
WP-N2a (`TSPCheck/Elem`), WP-N1 (`TSPCheck/Arith/Interval.lean`), WP-N3a
(`TSPCheck/Geom/Lens.lean`) and WP-N4 (`TSPCheck/Lower/J.lean`) that the J check of
Proposition 5.3 calls for one cell, for every instance of `DirArith`
(`TSPConstant/Cert/JFastSound.lean` proves each equality). They differ only in the form of
the compiled code: the loops (`expHalve`, `expHorner`, `expSqHi`, `atanRedLo`, `atanRedHi`,
`atanHorner`, `dblLo`, `dblHi`) carry the value and its flag as two arguments in place of a pair,
and the small functions and those called at one place are `@[inline]`, so that the compiler removes
the intermediate pairs and intervals, which otherwise are heap objects with boxed `Float` fields.
`acosLoU`, `acosHiU` and `lensSideU` stay separate functions, which keeps the code small.
The divisor `cDn (2^e) 0` of `gHi` is read from a table (`pow2DnTab`), because `2^e` with
`e > 62` is a large natural number.
-/

namespace TSPCheck

namespace WP_N11b

open DirArith Elem

variable {α : Type} [DirArith α]

/-! ## Intervals -/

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

/-! ## Doubling, exponential -/

/-- `dblLo` with the value and the flag as two arguments. -/
def dblLoU : Nat → α → Bool → α × Bool
  | 0, v, ok => (v, ok)
  | k + 1, v, ok =>
    let r := addLo (v, ok) (v, ok)
    dblLoU k r.1 r.2

/-- `dblHi` with the value and the flag as two arguments. -/
def dblHiU : Nat → α → Bool → α × Bool
  | 0, v, ok => (v, ok)
  | k + 1, v, ok =>
    let r := addHi (v, ok) (v, ok)
    dblHiU k r.1 r.2

/-- `expHalve` with the value and the flag as two arguments. -/
def expHalveU : Nat → Nat → α → Bool → (α × Bool) × Nat
  | 0, m, v, ok => ((v, ok), m)
  | f + 1, m, v, ok =>
    if le v (ofDyadicDn 1 3) then ((v, ok), m)
    else
      let r := mulHi (v, ok) (cUp 1 1)
      expHalveU f (m + 1) r.1 r.2

/-- `expHorner` with the value and the flag as two arguments and the direction as a pattern. -/
def expHornerU (yl yh : α × Bool) : Nat → Bool → α → Bool → α × Bool
  | 0, _, v, ok => (v, ok)
  | j + 1, true, v, ok =>
    let r := subLo (cDn 1 0) (mulHi (divNatHi yh (j + 1)) (v, ok))
    expHornerU yl yh j false r.1 r.2
  | j + 1, false, v, ok =>
    let r := subHi (cUp 1 0) (mulLo (divNatLo yl (j + 1)) (v, ok))
    expHornerU yl yh j true r.1 r.2

/-- `expSqHi` with the value and the flag as two arguments. -/
def expSqHiU : Nat → α → Bool → Nat → (α × Bool) × Nat
  | 0, v, ok, k => ((v, ok), k)
  | i + 1, v, ok, k =>
    let s := mulHi (v, ok) (v, ok)
    if le s.1 (ofDyadicDn 1 1) then
      let d := addHi s s
      expSqHiU i d.1 d.2 (2 * k + 1)
    else expSqHiU i s.1 s.2 (2 * k)

/-- `expScHiAt` with the loops above. -/
@[inline] def expScHiAtU (p : α) : (α × Bool) × Nat :=
  let hv := expHalveU 20 0 (chk p).1 (chk p).2
  let yh := hv.1
  let m := hv.2
  if leC yh.1 (ofDyadicDn 1 3) then
    let yl := mulLo (chk p) (cDn 1 m)
    let h := expHornerU yl yh 13 false (cDn (α := α) 1 0).1 (cDn (α := α) 1 0).2
    let h' := addHi h (cUp 1 78)
    let r := expSqHiU m h'.1 h'.2 0
    (withFlag yh.2 r.1, r.2)
  else ((p, false), 0)

/-- `expNegScHi` with `expScHiAtU`. -/
@[inline] def expNegScHiU (x : α × Bool) : (α × Bool) × Nat :=
  let p := x.1
  if nonneg p then
    if leC (ofDyadicUp 700 0) p then (withFlag x.2 (cUp 1 0), 1000)
    else
      let r := expScHiAtU p
      (withFlag x.2 r.1, r.2)
  else (cUp 1 0, 0)

/-! ## Arctangent and arccosine -/

/-- `atanHorner` with the value and the flag as two arguments and the direction as a pattern. -/
def atanHornerU (wl wh : α × Bool) : Nat → Bool → α → Bool → α × Bool
  | 0, _, v, ok => (v, ok)
  | j + 1, true, v, ok =>
    let r := subLo (invOddLo j) (mulHi wh (v, ok))
    atanHornerU wl wh j false r.1 r.2
  | j + 1, false, v, ok =>
    let r := subHi (invOddHi j) (mulLo wl (v, ok))
    atanHornerU wl wh j true r.1 r.2

/-- `atanSerLo` with `atanHornerU`. -/
@[inline] def atanSerLoU (q : α) : α × Bool :=
  mulLo (chk q)
    (atanHornerU (mulLo (chk q) (chk q)) (mulHi (chk q) (chk q)) 12 false (zLo (α := α)).1
      (zLo (α := α)).2)

/-- `atanSerHi` with `atanHornerU`. -/
@[inline] def atanSerHiU (q : α) : α × Bool :=
  mulHi (chk q)
    (atanHornerU (mulLo (chk q) (chk q)) (mulHi (chk q) (chk q)) 13 false (zLo (α := α)).1
      (zLo (α := α)).2)

/-- `atanRedLo` with the value and the flag as two arguments. -/
def atanRedLoU : Nat → α → Bool → Nat → (α × Bool) × Nat
  | 0, v, ok, k => ((v, ok), k)
  | f + 1, v, ok, k =>
    if leC (ofDyadicUp 1 3) v then
      let d := addHi (cUp 1 0) (sqrtHi (addHi (cUp 1 0) (mulHi (chk v) (chk v))))
      let z := withFlag ok (divLo (chk v) d)
      atanRedLoU f z.1 z.2 (k + 1)
    else ((v, ok), k)

/-- `atanRedHi` with the value and the flag as two arguments. -/
def atanRedHiU : Nat → α → Bool → Nat → (α × Bool) × Nat
  | 0, v, ok, k => ((v, ok), k)
  | f + 1, v, ok, k =>
    if leC (ofDyadicUp 1 3) v then
      let d := addLo (cDn 1 0) (sqrtLo (addLo (cDn 1 0) (mulLo (chk v) (chk v))))
      let z := withFlag ok (divHi (chk v) d)
      atanRedHiU f z.1 z.2 (k + 1)
    else ((v, ok), k)

/-- `atanLo` with the restructured loops. -/
@[inline] def atanLoU (z : α × Bool) : α × Bool :=
  if nonneg z.1 then
    let r := atanRedLoU 64 (chk z.1).1 (chk z.1).2 0
    if nonneg r.1.1 && leC r.1.1 (ofDyadicDn 1 1) then
      let s := atanSerLoU r.1.1
      withFlag (z.2 && r.1.2) (dblLoU r.2 s.1 s.2)
    else zLo
  else zLo

/-- `atanHi` with the restructured loops. -/
@[inline] def atanHiU (z : α × Bool) : α × Bool :=
  if nonneg z.1 then
    let r := atanRedHiU 64 (chk z.1).1 (chk z.1).2 0
    if nonneg r.1.1 && leC r.1.1 (ofDyadicDn 1 1) then
      let s := atanSerHiU r.1.1
      minHi (withFlag (z.2 && r.1.2) (dblHiU r.2 s.1 s.2)) piHalfHi
    else piHalfHi
  else piHalfHi

/-- `acosLo` with `atanLoU`. -/
def acosLoU (x : α × Bool) : α × Bool :=
  let p := x.1
  if leC p (ofDyadicDn (-1) 0) then withFlag x.2 piLo
  else if acosArgOk p then
    let q := divLo (subLo (cDn 1 0) (chk p)) (addHi (cUp 1 0) (chk p))
    let a := atanLoU (sqrtLo q)
    withFlag x.2 (addLo a a)
  else zLo

/-- `acosHi` with `atanHiU`. -/
def acosHiU (x : α × Bool) : α × Bool :=
  let p := x.1
  if leC (ofDyadicUp 1 0) p then withFlag x.2 zHi
  else if acosArgOk p then
    let q := divHi (subHi (cUp 1 0) (chk p)) (addLo (cDn 1 0) (chk p))
    let a := atanHiU (sqrtHi q)
    minHi (withFlag x.2 (addHi a a)) piHi
  else piHi

/-! ## Lens areas -/

/-- `Lens.acosIv` with `acosLoU` and `acosHiU`. -/
@[inline] def acosIvU (k : Lens.Side) (c : Ival α) : Ival α :=
  match k with
  | .lo =>
    let l := acosLoU (c.hi, c.ok)
    let h : α × Bool := piHi
    Ival.mkChk l.1 h.1 (l.2 && h.2)
  | .hi =>
    let l : α × Bool := zLo
    let h := acosHiU (c.lo, c.ok)
    Ival.mkChk l.1 h.1 (l.2 && h.2)
  | .both =>
    let l := acosLoU (c.hi, c.ok)
    let h := acosHiU (c.lo, c.ok)
    Ival.mkChk l.1 h.1 (l.2 && h.2)

/-- `Lens.capIv` with the inlined interval operations. -/
@[inline] def capIvU (s t : Ival α) : Ival α :=
  let u := mulI Lens.piIv (sqrI (Ival.min s t))
  Ival.mkChk zeroDn u.hi u.ok

/-- `Lens.formIv` with the inlined interval operations and `acosIvU`. -/
@[inline] def formIvU (k : Lens.Side) (s t r : Ival α) : Ival α :=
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
  ((mulI s2 (acosIvU k c1)).add (mulI t2 (acosIvU k c2))).sub
    (mulI (Ival.ofDyadic 1 1) (sqrtI q))

/-- `Lens.lensSide` with the inlined parts. -/
def lensSideU (k : Lens.Side) (s t ρ : Ival α) : Ival α :=
  let r := absI ρ
  if s.certNonpos || t.certNonpos then Ival.zero
  else if s.certNonneg && t.certNonneg then
    if (s.add t).certLeIv r then Ival.zero
    else if r.certLeIv (absI (s.sub t)) then mulI Lens.piIv (sqrI (Ival.min s t))
    else if s.certPos && t.certPos && r.certPos then
      let f := formIvU k s t r
      if f.ok then f.meet (capIvU s t) else capIvU s t
    else capIvU s t
  else capIvU s t

/-- `Lens.lensLo` with `lensSideU`. -/
@[inline] def lensLoU (s t ρ : α × Bool) : α × Bool :=
  let I := lensSideU .lo (Lens.ptIv s) (Lens.ptIv t) (Lens.ptIv ρ)
  (I.lo, s.2 && t.2 && ρ.2 && I.ok)

/-- `Lens.diffLo` with `lensSideU`. -/
@[inline] def diffLoU (s t ρ : α × Bool) : α × Bool :=
  let sc := Ival.max Ival.zero (Lens.ptIv s)
  let d := (mulI Lens.piIv (sqrI sc)).sub
    (lensSideU .hi sc (Lens.ptIv t) (Ival.max Ival.zero (Lens.ptIv ρ)))
  maxLo (d.lo, s.2 && t.2 && ρ.2 && d.ok) zLo

/-! ## The J cell, row and rows -/

/-- The doubles `ofDyadicDn (2^e) 0` for `e < 1100`, computed once; `gHi` divides by one of them
for every cell, and `2^e` is a large natural number for `e > 62`. Built from `List.range`, which
the kernel reduces by structural recursion; with `Array.ofFn`, defined by well-founded recursion,
the kernel check of `pow2Dn_eq` took 12 s and 5.9 GB. -/
def pow2DnTab : Array α :=
  ((List.range 1100).map fun i => ofDyadicDn ((2 ^ i : Nat) : Int) 0).toArray

/-- `cDn (2^e) 0`, read from `pow2DnTab` for `e < 1100`. -/
@[inline] def pow2Dn (e : Nat) : α × Bool :=
  match (pow2DnTab (α := α))[e]? with
  | some x => chk x
  | none => cDn ((2 ^ e : Nat) : Int) 0

/-- `J.gHi` with `expNegScHiU` and `pow2Dn`. -/
@[inline] def gHiU (z x y : α × Bool) (one1 one2 : Bool) : α × Bool :=
  let ok := z.2 && x.2 && y.2 && nonneg z.1 && nonneg x.1 && nonneg y.1
  let e := expNegScHiU (addLo (addLo x y) z)
  let v := divHi (mulHi e.1 (J.polyHi z x y one1 one2)) (pow2Dn e.2)
  minHi (withFlag ok v) (cUp 1 0)

/-- `J.cellHi` with the inlined lens bounds and `gHiU`. -/
@[inline] def cellHiU (a0 a1 r0 r1 : α × Bool) (K jj : Nat) : α × Bool :=
  let sl := mulLo a0 (divNatLo (cDn (jj : Int) 0) K)
  let sh := mulHi a1 (divNatHi (cUp ((jj + 1 : Nat) : Int) 0) K)
  let tl := mulLo a0 (divNatLo (cDn ((K - jj - 1 : Nat) : Int) 0) K)
  let th := mulHi a1 (divNatHi (cUp ((K - jj : Nat) : Int) 0) K)
  let one1 := sl.2 && r1.2 && leC r1.1 sl.1
  let one2 := tl.2 && r1.2 && leC r1.1 tl.1
  gHiU (lensLoU sl tl r1) (diffLoU sl th r0) (diffLoU tl sh r0) one1 one2

/-- `J.rowHi` with `cellHiU`. -/
def rowHiU (κ c : α) (g : JGrid) (ii : Nat) : α × Bool :=
  let r0 := divNatLo (cDn ((6 * ii : Nat) : Int) 0) g.M
  let r1 := divNatHi (cUp ((6 * (ii + 1) : Nat) : Int) 0) g.M
  let k := chk κ
  let mc := negB (chk c)
  let a0 := divLo (addLo r0 mc) k
  let a1 := divHi (addHi r1 mc) k
  let sq := subHi (mulHi r1 r1) (mulLo r0 r0)
  let cu := subHi (mulHi r1 (mulHi r1 r1)) (mulLo r0 (mulLo r0 r0))
  let tp := mulHi (cUp 2 0) piHi
  let w1 := mulHi (mulHi tp k) sq
  let w2 := mulHi tp (addHi (divNatHi cu 3) (mulHi (mulHi mc sq) (cUp 1 1)))
  let gs := sumUp (fun jj => cellHiU a0 a1 r0 r1 g.K jj) 0 g.K
  addHi (mulHi w1 (thetaHi a0)) (mulHi w2 (mulHi gs (divNatHi (cUp 1 0) g.K)))

/-- `J.rowsVal` with `rowHiU`. -/
def rowsValU (κ c : α) (g : JGrid) (i₀ i₁ : Nat) : α × Bool :=
  sumUp (rowHiU κ c g) i₀ (i₁ - i₀)

/-- `J.rows` with `rowsValU`. -/
def rowsU (κ c : α) (g : JGrid) (i₀ i₁ : Nat) (b : α) : Bool :=
  let v := rowsValU κ c g i₀ i₁
  decide (0 < g.M) && decide (0 < g.K) && v.2 && leC v.1 b

end WP_N11b

end TSPCheck
