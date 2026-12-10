/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.DR

/-!
# Checked one-sided bounds

Helper module of WP-N2a (BLUEPRINT.md Sections 2.4 and 4.2) for the enclosures of
`TSPCheck/Elem.lean`. A bound is a pair `(v, ok) : α × Bool` over an instance of `DirArith`: the
value `v` counts only if `ok = true`. The meaning is fixed in
`TSPConstant/Num/ElemSound/Basic.lean`: `TSPConstant.Elem.Lo p x` says that `ok = true` makes `v`
finite with `val v ≤ x`, and `TSPConstant.Elem.Hi p x` that it makes `v` finite with
`x ≤ val v`.

The model `TSPConstant.DirArithModel` rounds every operation in its direction only for finite
operands and results, gives `val x ≤ val y` only from `le x y = true`, and bounds a constant
`ofDyadicDn m k` only from above. The functions below therefore test the finiteness of every value
they produce and every sign that a rounding inequality needs; when a sign test fails they return a
value that is a valid bound without it (for example `0` as a lower bound of a product of two
nonnegative numbers). For `Fix p` every value is finite and the tests succeed, so the flags stay
`true`.

The names say which bound a function returns: `addLo a b` is a lower bound of `x + y` from lower
bounds `a` of `x` and `b` of `y`, `subLo a b` a lower bound of `x - y` from a lower bound of `x` and
an upper bound of `y`, and so on. The code is total and imports only core Lean.
-/

namespace TSPCheck

namespace Elem

open DirArith

variable {α : Type} [DirArith α]

/-! ## Values, constants and tests -/

/-- The value `x` with the flag `isFin x`: a lower and an upper bound of `val x`. -/
@[inline] def chk (x : α) : α × Bool := (x, isFin x)

/-- The bound `p` with the additional condition `b` in its flag. -/
@[inline] def withFlag (b : Bool) (p : α × Bool) : α × Bool := (p.1, b && p.2)

/-- A lower bound of `m / 2^k`. -/
@[inline] def cDn (m : Int) (k : Nat) : α × Bool := chk (ofDyadicDn m k)

/-- An upper bound of `m / 2^k`. -/
@[inline] def cUp (m : Int) (k : Nat) : α × Bool := chk (ofDyadicUp m k)

/-- A lower bound of `0`. -/
@[inline] def zLo : α × Bool := cDn 0 0

/-- An upper bound of `0`. -/
@[inline] def zHi : α × Bool := cUp 0 0

/-- `true` only if `a` is finite and `0 ≤ val a`. -/
@[inline] def nonneg (a : α) : Bool :=
  let z : α := ofDyadicUp 0 0
  isFin z && isFin a && le z a

/-- `true` only if `a` is finite and `val a ≤ 0`. -/
@[inline] def nonpos (a : α) : Bool :=
  let z : α := ofDyadicDn 0 0
  isFin z && isFin a && le a z

/-- `true` only if `a` is finite and `0 < val a`, through `2^-128 ≤ val a`. For `Fix p` with
`p ≤ 128` this holds exactly when `val a > 0`. -/
@[inline] def pos (a : α) : Bool :=
  let t : α := ofDyadicUp 1 128
  isFin t && isFin a && le t a

/-- `true` only if `a` and `b` are finite and `val a ≤ val b`. -/
@[inline] def leC (a b : α) : Bool := isFin a && isFin b && le a b

/-! ## Arithmetic -/

/-- Lower bound of `x + y`. -/
@[inline] def addLo (a b : α × Bool) : α × Bool :=
  let r := addDn a.1 b.1
  (r, a.2 && b.2 && isFin r)

/-- Upper bound of `x + y`. -/
@[inline] def addHi (a b : α × Bool) : α × Bool :=
  let r := addUp a.1 b.1
  (r, a.2 && b.2 && isFin r)

/-- `-x`: an upper bound of `-x` from a lower bound of `x`, and a lower bound from an upper bound
(negation is exact). -/
@[inline] def negB (a : α × Bool) : α × Bool := (neg a.1, a.2)

/-- Lower bound of `x - y` from a lower bound `a` of `x` and an upper bound `b` of `y`. -/
@[inline] def subLo (a b : α × Bool) : α × Bool := addLo a (negB b)

/-- Upper bound of `x - y` from an upper bound `a` of `x` and a lower bound `b` of `y`. -/
@[inline] def subHi (a b : α × Bool) : α × Bool := addHi a (negB b)

/-- Lower bound of `x · y` for `x, y ≥ 0`; `0` (rounded down) when the signs of the lower bounds
are not confirmed. -/
@[inline] def mulLo (a b : α × Bool) : α × Bool :=
  if nonneg a.1 && nonneg b.1 then
    let r := mulDn a.1 b.1
    (r, a.2 && b.2 && isFin r)
  else zLo

/-- Upper bound of `x · y` for `x, y ≥ 0`. -/
@[inline] def mulHi (a b : α × Bool) : α × Bool :=
  let r := mulUp a.1 b.1
  (r, a.2 && b.2 && isFin r)

/-- Lower bound of `x / y` for `x ≥ 0` and `y > 0`, from a lower bound `a` of `x` and an upper
bound `b` of `y`. -/
@[inline] def divLo (a b : α × Bool) : α × Bool :=
  let r := divDn a.1 b.1
  (r, a.2 && b.2 && isFin r)

/-- Upper bound of `x / y` for `x ≥ 0`, from an upper bound `a` of `x` and a lower bound `b` of
`y`; the flag is `false` unless `0 < val b` is confirmed. -/
@[inline] def divHi (a b : α × Bool) : α × Bool :=
  if pos b.1 then
    let r := divUp a.1 b.1
    (r, a.2 && b.2 && isFin r)
  else (a.1, false)

/-- Lower bound of `x / n` for `x ≥ 0` and a natural number `n > 0`. -/
@[inline] def divNatLo (a : α × Bool) (n : Nat) : α × Bool := divLo a (cUp n 0)

/-- Upper bound of `x / n` for `x ≥ 0` and a natural number `n > 0`. -/
@[inline] def divNatHi (a : α × Bool) (n : Nat) : α × Bool := divHi a (cDn n 0)

/-- Lower bound of `√x`; `0` when `val a ≥ 0` is not confirmed. -/
@[inline] def sqrtLo (a : α × Bool) : α × Bool :=
  if nonneg a.1 then
    let r := sqrtDn a.1
    (r, a.2 && isFin r)
  else zLo

/-- Upper bound of `√x` for `x ≥ 0`. -/
@[inline] def sqrtHi (a : α × Bool) : α × Bool :=
  let r := sqrtUp a.1
  (r, a.2 && isFin r)

/-- The larger of two lower bounds of the same number, preferring a bound with flag `true`. -/
@[inline] def maxLo (a b : α × Bool) : α × Bool :=
  if a.2 && b.2 then (if le a.1 b.1 then b else a) else if a.2 then a else b

/-- The smaller of two upper bounds of the same number, preferring a bound with flag `true`. -/
@[inline] def minHi (a b : α × Bool) : α × Bool :=
  if a.2 && b.2 then (if le a.1 b.1 then a else b) else if a.2 then a else b

/-- Lower bound of `2^k x`, by `k` rounded doublings. -/
def dblLo : Nat → α × Bool → α × Bool
  | 0, a => a
  | k + 1, a => dblLo k (addLo a a)

/-- Upper bound of `2^k x`, by `k` rounded doublings. -/
def dblHi : Nat → α × Bool → α × Bool
  | 0, a => a
  | k + 1, a => dblHi k (addHi a a)

end Elem

end TSPCheck
