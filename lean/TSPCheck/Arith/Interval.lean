/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.Fix

/-!
# Intervals over directed rounding

Owned by WP-N1 (BLUEPRINT.md Sections 2.4 and 4.2). The file has two parts, both generic over an
instance of `DirArith`; the soundness theorems are in `TSPConstant/Num/IntervalSound.lean`.

1. Helpers in the namespace `TSPCheck.DirArith`: directed constants (`zeroDn`, `zeroUp`,
   `oneDn`, `oneUp`, `ofIntDn`, `ofIntUp`, `tiny`), rounded subtraction (`subDn`, `subUp`),
   comparisons that also test finiteness (`leFin`, `isNonneg`, `isNonpos`, `isPos`), a checked
   minimum and maximum (`minChk`, `maxChk`) and rounded sums over a range of indices (`sumDn`,
   `sumUp`).
2. Intervals `Ival α` with the operations `neg`, `add`, `sub`, `mul`, `sqr`, `npow`, `div`, `inv`,
   `sqrt`, `abs`, `min`, `max`, `meet`, `hull`, `sum` and the constants `ofDyadic`, `ofInt`,
   `ofNat`, `ofRat`, `point`, and the certified tests `certLe`, `certGe`, `certLeIv`,
   `certNonneg`, `certNonpos`, `certPos`. Their building blocks `mkChk`, the sign class `sgn`,
   `divLo`, `divHi`, `sqrtLo` and `sqrtHi` are public, so that other checkers can reuse them.

Use in a checker: compute an interval `I` of the quantity with these operations and return
`I.certLe b` (or `certGe`, ...); the soundness proof builds `TSPConstant.Encl I x` with the lemmas
`TSPConstant.Encl.add`, `TSPConstant.Encl.mul` and so on, and concludes `x ≤ val b` by
`TSPConstant.Encl.le_of_certLe`. One-sided sums over cells use `DirArith.sumDn` or
`DirArith.sumUp` with `TSPConstant.DirArithModel.sumDn_le` or `TSPConstant.DirArithModel.le_sumUp`;
scalar one-sided bounds use the lemmas `TSPConstant.DirArithModel.mulDn_le_of_le` and the like.

The model `TSPConstant.DirArithModel` gives each rounding inequality only for finite operands
and a finite result, and its comparison `le` is sound in one direction only: `le x y = true`
gives `val x ≤ val y`, while `le x y = false` gives nothing. Every interval therefore carries a
flag `ok`. An operation sets `ok` only if its inputs have `ok`, its new ends are finite and every
case distinction it made was proved by a successful comparison; otherwise it returns `ok = false`.
A checker tests `ok` of its final intervals (or one of the certified tests, which include it), so
every intermediate value that a soundness proof uses is known to be finite. For `Fix p` every
value is finite and `le` is total, so for `p ≤ 128` (which includes `Fix 64`) `ok` is `false`
only when an input already had `ok = false` or a divisor is not positive; for `p > 128` the test
`isPos` also rejects the positive divisors below `2^-128` (the constant `tiny`).

The layer implements the rule of Section 7 of the paper, paragraph "Arithmetic" (paper:1016-1027):
every inexact operation whose result enters an inequality is rounded in the direction that keeps
the inequality valid. For checks in `Fix p` (`TSPConstant/Num/FixSound.lean` proves the model)
proofs replace assumptions (a) and (b) of Section 10 (paper:3951-3953), that the processor rounds
as IEEE 754 requires and that the compiler keeps the order of the operations; a check in `Float`
would instead trust that the processor computes as the `Float` model of WP-N11 (FEASIBILITY.md
Section 2).

The code is total and imports only core Lean, as every module of `TSPCheck`.
-/

namespace TSPCheck

namespace DirArith

variable {α : Type} [DirArith α]

/-! ## Directed constants -/

/-- The number `0` rounded down: `val zeroDn ≤ 0` when it is finite. Exact for `Fix p`. -/
@[inline] def zeroDn : α := ofDyadicDn 0 0

/-- The number `0` rounded up: `0 ≤ val zeroUp` when it is finite. Exact for `Fix p`. -/
@[inline] def zeroUp : α := ofDyadicUp 0 0

/-- The number `1` rounded down. Exact for `Fix p`. -/
@[inline] def oneDn : α := ofDyadicDn 1 0

/-- The number `1` rounded up. Exact for `Fix p`. -/
@[inline] def oneUp : α := ofDyadicUp 1 0

/-- The integer `n` rounded down. Exact for `Fix p`. -/
@[inline] def ofIntDn (n : Int) : α := ofDyadicDn n 0

/-- The integer `n` rounded up. Exact for `Fix p`. -/
@[inline] def ofIntUp (n : Int) : α := ofDyadicUp n 0

/-- The exponent of `tiny`. -/
def tinyExp : Nat := 128

/-- A positive threshold for the test `isPos`: `2^-128` rounded up, so `0 < val tiny` when it is
finite. For `Fix p` with `p ≤ 128` it is `2^-p`, the smallest positive value, so `isPos x` holds
exactly when `x > 0`. -/
@[inline] def tiny : α := ofDyadicUp 1 tinyExp

/-! ## Subtraction and certified comparisons -/

/-- `a - b` rounded down. -/
@[inline] def subDn (a b : α) : α := addDn a (neg b)

/-- `a - b` rounded up. -/
@[inline] def subUp (a b : α) : α := addUp a (neg b)

/-- `true` only if `a` and `b` are finite and `val a ≤ val b`. -/
@[inline] def leFin (a b : α) : Bool := isFin a && isFin b && le a b

/-- `true` only if `a` is finite and `0 ≤ val a`. -/
@[inline] def isNonneg (a : α) : Bool := leFin zeroUp a

/-- `true` only if `a` is finite and `val a ≤ 0`. -/
@[inline] def isNonpos (a : α) : Bool := leFin a zeroDn

/-- `true` only if `a` is finite and `0 < val a` (through `val tiny ≤ val a`). -/
@[inline] def isPos (a : α) : Bool := leFin tiny a

/-- The smaller of `p` and `q` with a flag: the flag is `true` only if both are finite and the
first component is one of them and at most the other. -/
@[inline] def minChk (p q : α) : α × Bool :=
  if le p q then (p, isFin p && isFin q) else (q, isFin p && isFin q && le q p)

/-- The larger of `p` and `q` with a flag: the flag is `true` only if both are finite and the
first component is one of them and at least the other. -/
@[inline] def maxChk (p q : α) : α × Bool :=
  if le p q then (q, isFin p && isFin q) else (p, isFin p && isFin q && le q p)

/-! ## Rounded sums

A summand is a pair `(v, ok)`: the value `v` counts only if `ok = true`. The sums add the summands
of a range of indices one at a time and keep a flag that every summand has `ok = true` and that
every summand and every partial sum is finite. They are tail-recursive loops on a counter. -/

/-- `sumDnLoop f i n acc ok` adds `(f i).1, …, (f (i + n - 1)).1` to `acc` with `addDn`; the flag
is `ok` together with the flags of the summands and the finiteness of the summands and of the
partial sums. -/
@[specialize] def sumDnLoop (f : Nat → α × Bool) : Nat → Nat → α → Bool → α × Bool
  | _, 0, acc, ok => (acc, ok)
  | i, n + 1, acc, ok =>
    let t := f i
    let s := addDn acc t.1
    sumDnLoop f (i + 1) n s (ok && t.2 && isFin t.1 && isFin s)

/-- `sumUpLoop f i n acc ok` is `sumDnLoop` with `addUp`. -/
@[specialize] def sumUpLoop (f : Nat → α × Bool) : Nat → Nat → α → Bool → α × Bool
  | _, 0, acc, ok => (acc, ok)
  | i, n + 1, acc, ok =>
    let t := f i
    let s := addUp acc t.1
    sumUpLoop f (i + 1) n s (ok && t.2 && isFin t.1 && isFin s)

/-- A lower bound of `∑_{k < n} v_{lo + k}` when `(f j).1 ≤ v_j`: the sum rounded down from
`zeroDn`, with its flag (`TSPConstant.DirArithModel.sumDn_le`). -/
@[inline] def sumDn (f : Nat → α × Bool) (lo n : Nat) : α × Bool :=
  sumDnLoop f lo n zeroDn (isFin (zeroDn : α))

/-- An upper bound of `∑_{k < n} v_{lo + k}` when `v_j ≤ (f j).1`: the sum rounded up from
`zeroUp`, with its flag (`TSPConstant.DirArithModel.le_sumUp`). -/
@[inline] def sumUp (f : Nat → α × Bool) (lo n : Nat) : α × Bool :=
  sumUpLoop f lo n zeroUp (isFin (zeroUp : α))

end DirArith

open DirArith

/-! ## Intervals -/

/-- An enclosure `[lo, hi]` of a real number, valid only when `ok = true` (module docstring).
Its meaning is `TSPConstant.Encl`. -/
structure Ival (α : Type) where
  /-- lower end -/
  lo : α
  /-- upper end -/
  hi : α
  /-- validity flag: the ends are finite and every step that produced them was certified -/
  ok : Bool
  deriving Repr

namespace Ival

variable {α : Type} [DirArith α]

/-- The interval with ends `lo` and `hi`, valid if `ok` holds and both ends are finite. -/
@[inline] def mkChk (lo hi : α) (ok : Bool) : Ival α := ⟨lo, hi, ok && isFin lo && isFin hi⟩

/-- The enclosure of `m / 2^k`. Exact for `Fix p` when `k ≤ p`. -/
@[inline] def ofDyadic (m : Int) (k : Nat) : Ival α := mkChk (ofDyadicDn m k) (ofDyadicUp m k) true

/-- The enclosure of the integer `n`. -/
@[inline] def ofInt (n : Int) : Ival α := ofDyadic n 0

/-- The enclosure of the natural number `n`. -/
@[inline] def ofNat (n : Nat) : Ival α := ofDyadic n 0

/-- The enclosure of `0`. -/
@[inline] def zero : Ival α := ofInt 0

/-- The enclosure of `1`. -/
@[inline] def one : Ival α := ofInt 1

/-- The point interval `[x, x]`, valid when `x` is finite. -/
@[inline] def point (x : α) : Ival α := ⟨x, x, isFin x⟩

/-- `-I`. Negation is exact. -/
@[inline] def neg (I : Ival α) : Ival α := ⟨DirArith.neg I.hi, DirArith.neg I.lo, I.ok⟩

/-- `I + J`. -/
@[inline] def add (I J : Ival α) : Ival α :=
  mkChk (addDn I.lo J.lo) (addUp I.hi J.hi) (I.ok && J.ok)

/-- `I - J`. -/
@[inline] def sub (I J : Ival α) : Ival α :=
  mkChk (subDn I.lo J.hi) (subUp I.hi J.lo) (I.ok && J.ok)

/-- The sign class of an interval, decided by comparisons with zero: `nonneg` if `0 ≤ lo`,
`nonpos` if `hi ≤ 0`, `mixed` if `lo ≤ 0 ≤ hi`, and `unknown` if none of these comparisons
succeeded (for `Fix p` only when an end is not finite, which does not occur). -/
inductive Sgn where
  | nonneg
  | nonpos
  | mixed
  | unknown
  deriving Repr, DecidableEq

/-- The sign class of `I` (`Sgn`). -/
@[inline] def sgn (I : Ival α) : Sgn :=
  if isNonneg I.lo then .nonneg
  else if isNonpos I.hi then .nonpos
  else if isNonpos I.lo && isNonneg I.hi then .mixed
  else .unknown

/-- `I · J` by the sign classes of the factors: two corner products in the eight cases in which at
least one factor is nonnegative or nonpositive; when both intervals contain zero, the checked
minimum of two corner products for the lower end and the checked maximum of two corner products
for the upper end (four products); and `ok = false` when the class of a factor is `unknown`. -/
def mul (I J : Ival α) : Ival α :=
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
    let l := minChk (mulDn a d) (mulDn b c)
    let h := maxChk (mulUp a c) (mulUp b d)
    mkChk l.1 h.1 (ok && l.2 && h.2)
  | _, _ => ⟨a, b, false⟩

/-- `I²` (the enclosure of `x ^ 2`), with lower end `zeroDn` when `I` contains zero. -/
def sqr (I : Ival α) : Ival α :=
  let a := I.lo
  let b := I.hi
  match sgn I with
  | .nonneg => mkChk (mulDn a a) (mulUp b b) I.ok
  | .nonpos => mkChk (mulDn b b) (mulUp a a) I.ok
  | .mixed =>
    let h := maxChk (mulUp a a) (mulUp b b)
    mkChk zeroDn h.1 (I.ok && h.2)
  | .unknown => ⟨a, b, false⟩

/-- `I ^ n` by repeated multiplication. -/
def npow (I : Ival α) : Nat → Ival α
  | 0 => one
  | n + 1 => mul (npow I n) I

/-- The lower end of `x / y` for `val a ≤ x` and `0 < val c ≤ y ≤ val d`, with a flag. -/
@[inline] def divLo (a c d : α) : α × Bool :=
  if isNonneg a then (divDn a d, true) else if isNonpos a then (divDn a c, true) else (a, false)

/-- The upper end of `x / y` for `x ≤ val b` and `0 < val c ≤ y ≤ val d`, with a flag. -/
@[inline] def divHi (b c d : α) : α × Bool :=
  if isNonneg b then (divUp b c, true) else if isNonpos b then (divUp b d, true) else (b, false)

/-- `I / J` for a divisor with `0 < val J.lo` (tested by `isPos`); otherwise `ok = false`. -/
def div (I J : Ival α) : Ival α :=
  if isPos J.lo then
    let l := divLo I.lo J.lo J.hi
    let h := divHi I.hi J.lo J.hi
    mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)
  else ⟨I.lo, I.hi, false⟩

/-- `1 / J` for a divisor with `0 < val J.lo`. -/
@[inline] def inv (J : Ival α) : Ival α := div one J

/-- The enclosure of the rational number `q`: `q.num / q.den` by `div`. Exact ends for `Fix p`
are the floor and the ceiling of `q · 2^p`. -/
@[inline] def ofRat (q : Rat) : Ival α := div (ofInt q.num) (ofInt q.den)

/-- The lower end of `Real.sqrt x` for `val a ≤ x`. -/
@[inline] def sqrtLo (a : α) : α := if isNonneg a then sqrtDn a else zeroDn

/-- The upper end of `Real.sqrt x` for `x ≤ val b`, with a flag. -/
@[inline] def sqrtHi (b : α) : α × Bool :=
  if isNonneg b then (sqrtUp b, true) else if isNonpos b then (zeroUp, true) else (b, false)

/-- `√I` (the enclosure of `Real.sqrt x`, which is `0` for `x ≤ 0`). -/
def sqrt (I : Ival α) : Ival α :=
  let h := sqrtHi I.hi
  mkChk (sqrtLo I.lo) h.1 (I.ok && h.2)

/-- `|I|`. -/
def abs (I : Ival α) : Ival α :=
  match sgn I with
  | .nonneg => I
  | .nonpos => neg I
  | .mixed =>
    let h := maxChk (DirArith.neg I.lo) I.hi
    mkChk zeroDn h.1 (I.ok && h.2)
  | .unknown => ⟨I.lo, I.hi, false⟩

/-- The enclosure of `min x y` from enclosures of `x` and `y`. -/
@[inline] def min (I J : Ival α) : Ival α :=
  let l := minChk I.lo J.lo
  let h := minChk I.hi J.hi
  mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)

/-- The enclosure of `max x y` from enclosures of `x` and `y`. -/
@[inline] def max (I J : Ival α) : Ival α :=
  let l := maxChk I.lo J.lo
  let h := maxChk I.hi J.hi
  mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)

/-- The intersection of two enclosures of the same number. -/
@[inline] def meet (I J : Ival α) : Ival α :=
  let l := maxChk I.lo J.lo
  let h := minChk I.hi J.hi
  mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)

/-- The smallest interval that contains `I` and `J`: it encloses every number that `I` or `J`
encloses (valid only when both are valid). -/
@[inline] def hull (I J : Ival α) : Ival α :=
  let l := minChk I.lo J.lo
  let h := maxChk I.hi J.hi
  mkChk l.1 h.1 (I.ok && J.ok && l.2 && h.2)

/-- `sumLoop f i n acc` adds `f i, …, f (i + n - 1)` to `acc` with `add`. -/
@[specialize] def sumLoop (f : Nat → Ival α) : Nat → Nat → Ival α → Ival α
  | _, 0, acc => acc
  | i, n + 1, acc => sumLoop f (i + 1) n (add acc (f i))

/-- The enclosure of `∑_{k < n} x_{lo + k}` from enclosures `f j` of `x_j`. -/
@[inline] def sum (f : Nat → Ival α) (lo n : Nat) : Ival α := sumLoop f lo n zero

/-! ## Certified tests -/

/-- `true` only if `I` is valid and `x ≤ val b` for every `x` that `I` encloses. -/
@[inline] def certLe (I : Ival α) (b : α) : Bool := I.ok && leFin I.hi b

/-- `true` only if `I` is valid and `val b ≤ x` for every `x` that `I` encloses. -/
@[inline] def certGe (I : Ival α) (b : α) : Bool := I.ok && leFin b I.lo

/-- `true` only if `I` and `J` are valid and `x ≤ y` whenever `I` encloses `x` and `J` encloses
`y`. -/
@[inline] def certLeIv (I J : Ival α) : Bool := I.ok && J.ok && leFin I.hi J.lo

/-- `true` only if `I` is valid and every number it encloses is nonnegative. -/
@[inline] def certNonneg (I : Ival α) : Bool := I.ok && isNonneg I.lo

/-- `true` only if `I` is valid and every number it encloses is nonpositive. -/
@[inline] def certNonpos (I : Ival α) : Bool := I.ok && isNonpos I.hi

/-- `true` only if `I` is valid and every number it encloses is positive. -/
@[inline] def certPos (I : Ival α) : Bool := I.ok && isPos I.lo

end Ival

end TSPCheck
