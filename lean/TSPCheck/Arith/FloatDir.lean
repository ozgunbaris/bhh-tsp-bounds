/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.DR

/-!
# Directed rounding on `Float`

The `Float` instance of `TSPCheck.DirArith` (BLUEPRINT.md Sections 4.2 and 6.2, package WP-N11),
for the directed rounding of Section 7 of the paper, paragraph "Arithmetic" (paper:1016-1027).
Addition and multiplication round to nearest and then move one adjacent double down (`Dn`) or up
(`Up`) by integer steps on the bit pattern. Division and square root test candidates near the
nearest result with the directed multiplication and fall back to an infinity (or to zero for
`sqrtDn`) when no candidate passes, so their soundness needs only the multiplication.
`TSPConstant/Num/FloatModel.lean` proves the rounding lemmas against Lean's `Float.Model`.
-/

namespace TSPCheck

namespace FloatDir

/-- The pattern of a double with the sign bit shifted out. -/
@[inline] def mag2 (x : Float) : UInt64 := x.toBits <<< 1

/-- `true` when `x` is neither an infinity nor `NaN` (its exponent field is not all ones). -/
@[inline] def isFin (x : Float) : Bool := mag2 x < 0xFFE0000000000000

/-- The next double above a finite `x`; `x` itself when `x` is not finite. -/
@[inline] def nextUp (x : Float) : Float :=
  let b := x.toBits
  if b <<< 1 < 0xFFE0000000000000 then
    if b <<< 1 == 0 then Float.ofBits 1
    else if b < 0x8000000000000000 then Float.ofBits (b + 1) else Float.ofBits (b - 1)
  else x

/-- The next double below a finite `x`; `x` itself when `x` is not finite. -/
@[inline] def nextDown (x : Float) : Float :=
  let b := x.toBits
  if b <<< 1 < 0xFFE0000000000000 then
    if b <<< 1 == 0 then Float.ofBits 0x8000000000000001
    else if b < 0x8000000000000000 then Float.ofBits (b - 1) else Float.ofBits (b + 1)
  else x

/-- An unsigned key whose order is the order of the values of non-`NaN` doubles. -/
@[inline] def key (x : Float) : UInt64 :=
  let b := x.toBits
  if b < 0x8000000000000000 then b + 0x8000000000000000 else 0xFFFFFFFFFFFFFFFF - b

/-- Comparison by the order key. -/
@[inline] def le (x y : Float) : Bool := key x ≤ key y

/-- Positive zero. -/
@[inline] def zero : Float := Float.ofBits 0

/-- Positive infinity. -/
@[inline] def posInf : Float := Float.ofBits 0x7FF0000000000000

/-- Negative infinity. -/
@[inline] def negInf : Float := Float.ofBits 0xFFF0000000000000

/-- Sum rounded down. -/
@[inline] def addDn (x y : Float) : Float := nextDown (x + y)
/-- Sum rounded up. -/
@[inline] def addUp (x y : Float) : Float := nextUp (x + y)
/-- Product rounded down. -/
@[inline] def mulDn (x y : Float) : Float := nextDown (x * y)
/-- Product rounded up. -/
@[inline] def mulUp (x y : Float) : Float := nextUp (x * y)

/-- The double `2^-k` for `k ≤ 1022`. -/
@[inline] def pow2neg (k : Nat) : Float := Float.ofBits ((1023 - k).toUInt64 <<< 52)

/-- The double `n / 2^k` built from its bit pattern, exact when `0 < n < 2^53` and
`k ≤ log2 n + 1022` (a normal double). -/
@[inline] def dyExact (n k : Nat) : Float :=
  Float.ofBits ((n.log2 + 1023 - k).toUInt64 <<< 52 + (n <<< (52 - n.log2) - 2 ^ 52).toUInt64)

/-- A double at most `n / 2^k` (exact zero for `n = 0`); negative infinity when `n ≥ 2^64` or
`k > 1022`. -/
def dyDnBase (n k : Nat) : Float :=
  if n = 0 then zero
  else if n < 2 ^ 53 ∧ k ≤ n.log2 + 1022 then dyExact n k
  else if n < 2 ^ 64 ∧ k ≤ 1022 then
    let a := nextDown (UInt64.toFloat n.toUInt64)
    if isFin a then mulDn a (pow2neg k) else negInf
  else negInf

/-- A double at least `n / 2^k` (exact zero for `n = 0`); positive infinity when `n ≥ 2^64` or
`k > 1022`. -/
def dyUpBase (n k : Nat) : Float :=
  if n = 0 then zero
  else if n < 2 ^ 53 ∧ k ≤ n.log2 + 1022 then dyExact n k
  else if n < 2 ^ 64 ∧ k ≤ 1022 then
    let a := nextUp (UInt64.toFloat n.toUInt64)
    if isFin a then mulUp a (pow2neg k) else posInf
  else posInf

/-- The double `2^e` for `e ≤ 1023`. -/
@[inline] def pow2pos (e : Nat) : Float := Float.ofBits ((1023 + e).toUInt64 <<< 52)

/-- A double at most `n / 2^k`: a numerator of more than 63 bits is first shifted right by `s`
bits (rounding down) and `k` lowered by `s`; when `k < s` the result is multiplied by the exact
`2^(s - k)`. -/
def dyDnNat (n k : Nat) : Float :=
  let s := n.log2 - 62
  if s ≤ k then dyDnBase (n >>> s) (k - s)
  else
    let a := dyDnBase (n >>> s) 0
    if isFin a ∧ s - k ≤ 1023 then mulDn a (pow2pos (s - k)) else negInf

/-- A double at least `n / 2^k`, as `dyDnNat` with the shifted numerator rounded up. -/
def dyUpNat (n k : Nat) : Float :=
  let s := n.log2 - 62
  if s ≤ k then dyUpBase (if s = 0 then n else (n >>> s) + 1) (k - s)
  else
    let a := dyUpBase ((n >>> s) + 1) 0
    if isFin a ∧ s - k ≤ 1023 then mulUp a (pow2pos (s - k)) else posInf

/-- A double at most `m / 2^k`. -/
def ofDyadicDn (m : Int) (k : Nat) : Float :=
  if 0 ≤ m then dyDnNat m.toNat k
  else
    let y := dyUpNat (-m).toNat k
    if isFin y then -y else negInf

/-- A double at least `m / 2^k`. -/
def ofDyadicUp (m : Int) (k : Nat) : Float :=
  if 0 ≤ m then dyUpNat m.toNat k
  else
    let y := dyDnNat (-m).toNat k
    if isFin y then -y else posInf

/-- Search for `divUp`: the first candidate `c` (stepping up) with `x ≤ c * y` rounded down. -/
def divUpAux (x y : Float) : Nat → Float → Float
  | 0, _ => posInf
  | n + 1, c =>
    if isFin c && isFin (mulDn c y) && le x (mulDn c y) then c else divUpAux x y n (nextUp c)

/-- Search for `divDn`: the first candidate `c` (stepping down) with `c * y` rounded up `≤ x`. -/
def divDnAux (x y : Float) : Nat → Float → Float
  | 0, _ => negInf
  | n + 1, c =>
    if isFin c && isFin (mulUp c y) && le (mulUp c y) x then c else divDnAux x y n (nextDown c)

/-- Search for `sqrtUp`: the first candidate `c ≥ 0` (stepping up) with `x ≤ c * c` rounded
down. -/
def sqrtUpAux (x : Float) : Nat → Float → Float
  | 0, _ => posInf
  | n + 1, c =>
    if isFin c && le zero c && isFin (mulDn c c) && le x (mulDn c c) then c
    else sqrtUpAux x n (nextUp c)

/-- Search for `sqrtDn`: the first candidate `c` (stepping down) with `c * c` rounded up
`≤ x`; zero when none passes. -/
def sqrtDnAux (x : Float) : Nat → Float → Float
  | 0, _ => zero
  | n + 1, c =>
    if isFin c && isFin (mulUp c c) && le (mulUp c c) x then c else sqrtDnAux x n (nextDown c)

/-- Number of candidates tried by the division and square-root searches. -/
def tries : Nat := 4

/-- Quotient rounded up. -/
@[inline] def divUp (x y : Float) : Float := divUpAux x y tries (x / y)
/-- Quotient rounded down. -/
@[inline] def divDn (x y : Float) : Float := divDnAux x y tries (x / y)
/-- Square root rounded up. -/
@[inline] def sqrtUp (x : Float) : Float := sqrtUpAux x tries (Float.sqrt x)
/-- Square root rounded down. -/
@[inline] def sqrtDn (x : Float) : Float := sqrtDnAux x tries (Float.sqrt x)

end FloatDir

/-- Directed rounding on `Float` (WP-N11). -/
instance instDirArithFloat : DirArith Float where
  ofDyadicDn := FloatDir.ofDyadicDn
  ofDyadicUp := FloatDir.ofDyadicUp
  neg := Float.neg
  addDn := FloatDir.addDn
  addUp := FloatDir.addUp
  mulDn := FloatDir.mulDn
  mulUp := FloatDir.mulUp
  divDn := FloatDir.divDn
  divUp := FloatDir.divUp
  sqrtDn := FloatDir.sqrtDn
  sqrtUp := FloatDir.sqrtUp
  le := FloatDir.le
  isFin := FloatDir.isFin

end TSPCheck
