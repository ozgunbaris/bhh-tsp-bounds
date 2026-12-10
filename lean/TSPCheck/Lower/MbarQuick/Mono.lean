/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick.Area
import TSPCheck.Arith.FloatDir.Fast

/-!
# Monomorphic `Float` bounds and intervals

Helper module of WP-N8c for `TSPCheck.Mbar.rangeQuick`: the bounds `(v, ok)` of WP-N2a
(`TSPCheck/Elem/Basic.lean`) and the intervals of WP-N1 (`TSPCheck/Arith/Interval.lean`) at the
`Float` instance `FloatDir.instFast` of WP-N11b, as monomorphic structures (`FB`, `IvF`, `DkF`,
`VtF`) whose `Float` fields compiled code stores unboxed, and the operations on them, which compute
the same doubles and flags as the generic operations at `instFast`
(`TSPConstant/Cert/MbarQuickSound/Mono.lean`). A generic `Ival Float` stores each end as a boxed
object, so that every operation allocates three objects; an `IvF` is one object.
-/

namespace TSPCheck

namespace WP_N8c

open FloatDir

/-- A bound `(v, ok)` on `Float`. -/
structure FB where
  v : Float
  ok : Bool

/-- An interval on `Float`. -/
structure IvF where
  lo : Float
  hi : Float
  ok : Bool

/-- A disk on `Float`. -/
structure DkF where
  x : Float
  y : Float
  r : Float

/-- A vertex on `Float` (`Union4.Vt`). -/
structure VtF where
  i : Nat
  j : Nat
  sp : Bool
  wx : Float
  wy : Float
  px : IvF
  py : IvF

/-! ## Constants -/

/-- `ofDyadicDn 0 0`. -/
@[inline] def zDnF : Float := ofDyadicDnF 0 0
/-- `ofDyadicUp 0 0`. -/
@[inline] def zUpF : Float := ofDyadicUpF 0 0
/-- `ofDyadicDn 1 0`. -/
@[inline] def oneDnF : Float := ofDyadicDnF 1 0
/-- `ofDyadicUp 1 0`. -/
@[inline] def oneUpF : Float := ofDyadicUpF 1 0
/-- `ofDyadicUp 1 128`, the threshold of `isPos`. -/
@[inline] def tinyF : Float := ofDyadicUpF 1 128

instance : Inhabited DkF := ⟨⟨zDnF, zDnF, zDnF⟩⟩

/-! ## Directed comparisons -/

/-- `DirArith.subDn`. -/
@[inline] def subDnF (a b : Float) : Float := addDn a (-b)
/-- `DirArith.subUp`. -/
@[inline] def subUpF (a b : Float) : Float := addUp a (-b)
/-- `DirArith.leFin`. -/
@[inline] def leFinF (a b : Float) : Bool := isFin a && isFin b && le a b
/-- `DirArith.isNonneg`. -/
@[inline] def isNonnegF (a : Float) : Bool := leFinF zUpF a
/-- `DirArith.isNonpos`. -/
@[inline] def isNonposF (a : Float) : Bool := leFinF a zDnF
/-- `DirArith.isPos`. -/
@[inline] def isPosF (a : Float) : Bool := leFinF tinyF a

/-- `DirArith.minChk`. -/
@[inline] def minChkF (p q : Float) : Float × Bool :=
  if le p q then (p, isFin p && isFin q) else (q, isFin p && isFin q && le q p)

/-- `DirArith.maxChk`. -/
@[inline] def maxChkF (p q : Float) : Float × Bool :=
  if le p q then (q, isFin p && isFin q) else (p, isFin p && isFin q && le q p)

/-! ## Intervals -/

namespace IvF

/-- `Ival.mkChk`. -/
@[inline] def mkChk (lo hi : Float) (ok : Bool) : IvF := ⟨lo, hi, ok && isFin lo && isFin hi⟩

/-- `Ival.ofDyadic`. -/
@[inline] def ofDyadic (m : Int) (k : Nat) : IvF := mkChk (ofDyadicDnF m k) (ofDyadicUpF m k) true

/-- `Ival.zero`. -/
@[inline] def zero : IvF := ofDyadic 0 0

/-- `Ival.one`. -/
@[inline] def one : IvF := ofDyadic 1 0

/-- `Ival.point`. -/
@[inline] def point (x : Float) : IvF := ⟨x, x, isFin x⟩

/-- `Ival.neg`. -/
@[inline] def neg (I : IvF) : IvF := ⟨-I.hi, -I.lo, I.ok⟩

/-- `Ival.add`. -/
@[inline] def add (I J : IvF) : IvF := mkChk (addDn I.lo J.lo) (addUp I.hi J.hi) (I.ok && J.ok)

/-- `Ival.sub`. -/
@[inline] def sub (I J : IvF) : IvF := mkChk (subDnF I.lo J.hi) (subUpF I.hi J.lo) (I.ok && J.ok)

/-- `Ival.sgn`. -/
@[inline] def sgn (I : IvF) : Ival.Sgn :=
  if isNonnegF I.lo then .nonneg
  else if isNonposF I.hi then .nonpos
  else if isNonposF I.lo && isNonnegF I.hi then .mixed
  else .unknown

/-- `Ival.mul`. -/
def mul (I J : IvF) : IvF :=
  let a := I.lo
  let b := I.hi
  let c := J.lo
  let d := J.hi
  let ok := I.ok && J.ok
  match sgn I, sgn J with
  | .nonneg, .nonneg => mkChk (mulDn a c) (mulUp b d) ok
  | .nonneg, .nonpos => mkChk (mulDn b c) (mulUp a d) ok
  | .nonneg, .mixed => mkChk (mulDn b c) (mulUp b d) ok
  | .nonpos, .nonneg => mkChk (mulDn a d) (mulUp b c) ok
  | .nonpos, .nonpos => mkChk (mulDn b d) (mulUp a c) ok
  | .nonpos, .mixed => mkChk (mulDn a d) (mulUp a c) ok
  | .mixed, .nonneg => mkChk (mulDn a d) (mulUp b d) ok
  | .mixed, .nonpos => mkChk (mulDn b c) (mulUp a c) ok
  | .mixed, .mixed =>
    let l := minChkF (mulDn a d) (mulDn b c)
    let h := maxChkF (mulUp a c) (mulUp b d)
    mkChk l.1 h.1 (ok && l.2 && h.2)
  | _, _ => ⟨a, b, false⟩

/-- `Ival.sqr`. -/
def sqr (I : IvF) : IvF :=
  let a := I.lo
  let b := I.hi
  match sgn I with
  | .nonneg => mkChk (mulDn a a) (mulUp b b) I.ok
  | .nonpos => mkChk (mulDn b b) (mulUp a a) I.ok
  | .mixed =>
    let h := maxChkF (mulUp a a) (mulUp b b)
    mkChk zDnF h.1 (I.ok && h.2)
  | .unknown => ⟨a, b, false⟩

/-- `Ival.divLo`. -/
@[inline] def divLo (a c d : Float) : Float × Bool :=
  if isNonnegF a then (divDn a d, true) else if isNonposF a then (divDn a c, true)
  else (a, false)

/-- `Ival.divHi`. -/
@[inline] def divHi (b c d : Float) : Float × Bool :=
  if isNonnegF b then (divUp b c, true) else if isNonposF b then (divUp b d, true)
  else (b, false)

/-- `Ival.div`. -/
def div (I J : IvF) : IvF :=
  if isPosF J.lo then
    let l := divLo I.lo J.lo J.hi
    let h := divHi I.hi J.lo J.hi
    mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)
  else ⟨I.lo, I.hi, false⟩

/-- `Ival.sqrtLo`. -/
@[inline] def sqrtLo (a : Float) : Float := if isNonnegF a then sqrtDn a else zDnF

/-- `Ival.sqrtHi`. -/
@[inline] def sqrtHi (b : Float) : Float × Bool :=
  if isNonnegF b then (sqrtUp b, true) else if isNonposF b then (zUpF, true) else (b, false)

/-- `Ival.sqrt`. -/
def sqrt (I : IvF) : IvF :=
  let h := sqrtHi I.hi
  mkChk (sqrtLo I.lo) h.1 (I.ok && h.2)

/-- `Ival.abs`. -/
def abs (I : IvF) : IvF :=
  match sgn I with
  | .nonneg => I
  | .nonpos => neg I
  | .mixed =>
    let h := maxChkF (-I.lo) I.hi
    mkChk zDnF h.1 (I.ok && h.2)
  | .unknown => ⟨I.lo, I.hi, false⟩

/-- `Ival.min`. -/
@[inline] def min (I J : IvF) : IvF :=
  let l := minChkF I.lo J.lo
  let h := minChkF I.hi J.hi
  mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)

/-- `Ival.max`. -/
@[inline] def max (I J : IvF) : IvF :=
  let l := maxChkF I.lo J.lo
  let h := maxChkF I.hi J.hi
  mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)

/-- `Ival.meet`. -/
@[inline] def meet (I J : IvF) : IvF :=
  let l := maxChkF I.lo J.lo
  let h := minChkF I.hi J.hi
  mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)

/-- `Ival.sumLoop`. -/
@[specialize] def sumLoop (f : Nat → IvF) : Nat → Nat → IvF → IvF
  | _, 0, acc => acc
  | i, n + 1, acc => sumLoop f (i + 1) n (add acc (f i))

/-- `Ival.sum`. -/
@[inline] def sum (f : Nat → IvF) (lo n : Nat) : IvF := sumLoop f lo n zero

/-- `Ival.certLeIv`. -/
@[inline] def certLeIv (I J : IvF) : Bool := I.ok && J.ok && leFinF I.hi J.lo
/-- `Ival.certNonneg`. -/
@[inline] def certNonneg (I : IvF) : Bool := I.ok && isNonnegF I.lo
/-- `Ival.certNonpos`. -/
@[inline] def certNonpos (I : IvF) : Bool := I.ok && isNonposF I.hi
/-- `Ival.certPos`. -/
@[inline] def certPos (I : IvF) : Bool := I.ok && isPosF I.lo

end IvF

instance : Inhabited VtF := ⟨⟨0, 0, false, zDnF, zDnF, IvF.zero, IvF.zero⟩⟩

/-! ## Bounds -/

namespace FB

/-- `Elem.chk`. -/
@[inline] def chk (x : Float) : FB := ⟨x, isFin x⟩
/-- `Elem.withFlag`. -/
@[inline] def withFlag (b : Bool) (p : FB) : FB := ⟨p.v, b && p.ok⟩
/-- `Elem.cDn`. -/
@[inline] def cDn (m : Int) (k : Nat) : FB := chk (ofDyadicDnF m k)
/-- `Elem.cUp`. -/
@[inline] def cUp (m : Int) (k : Nat) : FB := chk (ofDyadicUpF m k)
/-- `Elem.zLo`. -/
@[inline] def zLo : FB := cDn 0 0
/-- `Elem.zHi`. -/
@[inline] def zHi : FB := cUp 0 0
/-- `Elem.nonneg`. -/
@[inline] def nonneg (a : Float) : Bool := isFin zUpF && isFin a && le zUpF a
/-- `Elem.nonpos`. -/
@[inline] def nonpos (a : Float) : Bool := isFin zDnF && isFin a && le a zDnF
/-- `Elem.pos`. -/
@[inline] def pos (a : Float) : Bool := isFin tinyF && isFin a && le tinyF a
/-- `Elem.leC`. -/
@[inline] def leC (a b : Float) : Bool := isFin a && isFin b && le a b
/-- `Elem.addLo`. -/
@[inline] def addLo (a b : FB) : FB := let r := addDn a.v b.v; ⟨r, a.ok && b.ok && isFin r⟩
/-- `Elem.addHi`. -/
@[inline] def addHi (a b : FB) : FB := let r := addUp a.v b.v; ⟨r, a.ok && b.ok && isFin r⟩
/-- `Elem.negB`. -/
@[inline] def negB (a : FB) : FB := ⟨-a.v, a.ok⟩
/-- `Elem.subLo`. -/
@[inline] def subLo (a b : FB) : FB := addLo a (negB b)
/-- `Elem.subHi`. -/
@[inline] def subHi (a b : FB) : FB := addHi a (negB b)
/-- `Elem.mulLo`. -/
@[inline] def mulLo (a b : FB) : FB :=
  if nonneg a.v && nonneg b.v then let r := mulDn a.v b.v; ⟨r, a.ok && b.ok && isFin r⟩ else zLo
/-- `Elem.mulHi`. -/
@[inline] def mulHi (a b : FB) : FB := let r := mulUp a.v b.v; ⟨r, a.ok && b.ok && isFin r⟩
/-- `Elem.divLo`. -/
@[inline] def divLo (a b : FB) : FB := let r := divDn a.v b.v; ⟨r, a.ok && b.ok && isFin r⟩
/-- `Elem.divHi`. -/
@[inline] def divHi (a b : FB) : FB :=
  if pos b.v then let r := divUp a.v b.v; ⟨r, a.ok && b.ok && isFin r⟩ else ⟨a.v, false⟩
/-- `Elem.divNatLo`. -/
@[inline] def divNatLo (a : FB) (n : Nat) : FB := divLo a (cUp n 0)
/-- `Elem.divNatHi`. -/
@[inline] def divNatHi (a : FB) (n : Nat) : FB := divHi a (cDn n 0)
/-- `Elem.sqrtLo`. -/
@[inline] def sqrtLo (a : FB) : FB :=
  if nonneg a.v then let r := sqrtDn a.v; ⟨r, a.ok && isFin r⟩ else zLo
/-- `Elem.sqrtHi`. -/
@[inline] def sqrtHi (a : FB) : FB := let r := sqrtUp a.v; ⟨r, a.ok && isFin r⟩
/-- `Elem.maxLo`. -/
@[inline] def maxLo (a b : FB) : FB :=
  if a.ok && b.ok then (if le a.v b.v then b else a) else if a.ok then a else b
/-- `Elem.minHi`. -/
@[inline] def minHi (a b : FB) : FB :=
  if a.ok && b.ok then (if le a.v b.v then a else b) else if a.ok then a else b

/-- `Elem.dblLo`. -/
def dblLo : Nat → FB → FB
  | 0, a => a
  | k + 1, a => dblLo k (addLo a a)

/-- `Elem.dblHi`. -/
def dblHi : Nat → FB → FB
  | 0, a => a
  | k + 1, a => dblHi k (addHi a a)

end FB

/-! ## Conversions to the generic types -/

/-- The bound of an `FB`. -/
def FB.toP (a : FB) : Float × Bool := (a.v, a.ok)
/-- The interval of an `IvF`. -/
def IvF.toI (I : IvF) : Ival Float := ⟨I.lo, I.hi, I.ok⟩
/-- The disk of a `DkF`. -/
def DkF.toD (d : DkF) : Union4.Dk Float := ⟨d.x, d.y, d.r⟩
/-- The vertex of a `VtF`. -/
def VtF.toV (v : VtF) : Union4.Vt Float := ⟨v.i, v.j, v.sp, v.wx, v.wy, v.px.toI, v.py.toI⟩
/-- The `DkF` of a disk. -/
def DkF.ofD (d : Union4.Dk Float) : DkF := ⟨d.x, d.y, d.r⟩

end WP_N8c

end TSPCheck
