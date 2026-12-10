/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem.Basic

/-!
# The exponential function `e^{-x}`

Helper module of WP-N2a: enclosures of `e^{-x}` for `x ≥ 0` by the method of Appendix A of the
paper, paragraph "Exponential function" (paper:4194-4199). The argument `P` is halved `m` times
until `y = P / 2^m ≤ 1/8`; the partial sum
`∑_{i < 14} (-y)^i / i!` is evaluated by the Horner recursion `H_{j-1} = 1 - (y/j) H_j`,
`H_13 = 1`, with rounding in alternating directions, and it differs from `e^{-y}` by at most
`2^-78` (`Real.exp_bound`); the result is squared `m` times.

The squaring keeps a scale: the scaled bounds `(a, k)` of `expNegScLo` and `expNegScHi` mean
`2^-k val a ≤ e^{-X}` and `e^{-X} ≤ 2^-k val a`, and a value at most `1/2` is doubled after a
squaring, so `a` keeps the relative precision of the arithmetic also when `e^{-X}` is small (the
paper's doubles have it by construction). `expNegLo` and `expNegHi` multiply by `2^-k` at the end.
Arguments at or above a cut return `0` and a tiny upper bound: the cut is `46` with the upper bound
`2^-66` when the instance does not distinguish `2^-66` from `2^-1000` (as `Fix p` for `p ≤ 66`),
and `700` with `2^-1000` otherwise (the paper's cut, with `e^{-700} < 2^-1000`).

Soundness: `TSPConstant.Elem.expNegLo_sound`, `TSPConstant.Elem.expNegHi_sound` and the scaled
forms in `TSPConstant/Num/ElemSound/Exp.lean`.
-/

namespace TSPCheck

namespace Elem

open DirArith

variable {α : Type} [DirArith α]

/-- Halving: from an upper bound `y` of `P / 2^m`, halve until `val y ≤ 1/8` is confirmed or the
fuel is used; returns the last bound and the number of halvings. -/
def expHalve : Nat → Nat → α × Bool → (α × Bool) × Nat
  | 0, m, y => (y, m)
  | f + 1, m, y =>
    if le y.1 (ofDyadicDn 1 3) then (y, m) else expHalve f (m + 1) (mulHi y (cUp 1 1))

/-- The Horner chain of `e^{-y}` from lower and upper bounds `yl`, `yh` of `y`: `expHorner yl yh j
lower b` performs the steps `H_{i-1} = 1 - (y/i) H_i` for `i = j, …, 1`. A step with
`lower = true` takes an upper bound of `H_i` and returns a lower bound of `H_{i-1}`, a step with
`lower = false` the reverse; the direction alternates. -/
def expHorner (yl yh : α × Bool) : Nat → Bool → α × Bool → α × Bool
  | 0, _, b => b
  | j + 1, lower, b =>
    expHorner yl yh j (!lower)
      (if lower then subLo (cDn 1 0) (mulHi (divNatHi yh (j + 1)) b)
       else subHi (cUp 1 0) (mulLo (divNatLo yl (j + 1)) b))

/-- `m` squarings of a lower bound with scale: from `val a ≤ 2^k e^{-z}` to
`val a' ≤ 2^k' e^{-z 2^m}`; a positive result at most `1/2` is doubled. -/
def expSqLo : Nat → α × Bool → Nat → (α × Bool) × Nat
  | 0, a, k => (a, k)
  | i + 1, a, k =>
    let s := mulLo a a
    if pos s.1 && le s.1 (ofDyadicDn 1 1) then expSqLo i (addLo s s) (2 * k + 1)
    else expSqLo i s (2 * k)

/-- `m` squarings of an upper bound with scale: from `2^k e^{-z} ≤ val a` to
`2^k' e^{-z 2^m} ≤ val a'`; a result at most `1/2` is doubled. -/
def expSqHi : Nat → α × Bool → Nat → (α × Bool) × Nat
  | 0, a, k => (a, k)
  | i + 1, a, k =>
    let s := mulHi a a
    if le s.1 (ofDyadicDn 1 1) then expSqHi i (addHi s s) (2 * k + 1)
    else expSqHi i s (2 * k)

/-- Scaled lower bound of `e^{-P}` at the point `P = val p`, for `0 ≤ P`. -/
def expScLoAt (p : α) : (α × Bool) × Nat :=
  let hv := expHalve 20 0 (chk p)
  let yh := hv.1
  let m := hv.2
  if leC yh.1 (ofDyadicDn 1 3) then
    let yl := mulLo (chk p) (cDn 1 m)
    let h := expHorner yl yh 13 true (cUp 1 0)
    let r := expSqLo m (subLo h (cUp 1 78)) 0
    (withFlag yh.2 r.1, r.2)
  else (zLo, 0)

/-- Scaled upper bound of `e^{-P}` at the point `P = val p`, for `0 ≤ P`. -/
def expScHiAt (p : α) : (α × Bool) × Nat :=
  let hv := expHalve 20 0 (chk p)
  let yh := hv.1
  let m := hv.2
  if leC yh.1 (ofDyadicDn 1 3) then
    let yl := mulLo (chk p) (cDn 1 m)
    let h := expHorner yl yh 13 false (cDn 1 0)
    let r := expSqHi m (addHi h (cUp 1 78)) 0
    (withFlag yh.2 r.1, r.2)
  else ((p, false), 0)

/-- **Scaled lower bound of `e^{-X}`** from an upper bound `x` of `X`: `(a, k)` with
`2^-k val a ≤ e^{-X}` when the flag of `a` is set. -/
def expNegScLo (x : α × Bool) : (α × Bool) × Nat :=
  let p := x.1
  if nonneg p then
    if leC (ofDyadicUp 700 0) p then (zLo, 0)
    else
      let r := expScLoAt p
      (withFlag x.2 r.1, r.2)
  else if nonpos p then (withFlag x.2 (cDn 1 0), 0)
  else (zLo, 0)

/-- **Scaled upper bound of `e^{-X}`** from a lower bound `x` of `X ≥ 0`: `(a, k)` with
`e^{-X} ≤ 2^-k val a` when the flag of `a` is set. -/
def expNegScHi (x : α × Bool) : (α × Bool) × Nat :=
  let p := x.1
  if nonneg p then
    if leC (ofDyadicUp 700 0) p then (withFlag x.2 (cUp 1 0), 1000)
    else
      let r := expScHiAt p
      (withFlag x.2 r.1, r.2)
  else (cUp 1 0, 0)

/-- `true` when the instance does not distinguish `2^-66` from `2^-1000`, as `Fix p` for
`p ≤ 66`; then `e^{-x}` is cut at `46` instead of `700`. -/
def expCoarse : Bool := le (ofDyadicUp (α := α) 1 66) (ofDyadicUp 1 1000)

/-- The cut of `e^{-x}`: `46` or `700`. -/
@[inline] def expCut (coarse : Bool) : Nat := if coarse then 46 else 700

/-- The exponent of the upper bound beyond the cut: `66` or `1000`. -/
@[inline] def expTiny (coarse : Bool) : Nat := if coarse then 66 else 1000

/-- **Lower bound of `e^{-X}`** from an upper bound `x` of `X`. -/
def expNegLo (x : α × Bool) : α × Bool :=
  if leC (ofDyadicUp (expCut (expCoarse (α := α))) 0) x.1 then zLo
  else
    let r := expNegScLo x
    mulLo r.1 (cDn 1 r.2)

/-- **Upper bound of `e^{-X}`** from a lower bound `x` of `X ≥ 0`. -/
def expNegHi (x : α × Bool) : α × Bool :=
  let c := expCoarse (α := α)
  if leC (ofDyadicUp (expCut c) 0) x.1 then withFlag x.2 (cUp 1 (expTiny c))
  else
    let r := expNegScHi x
    mulHi r.1 (cUp 1 r.2)

end Elem

end TSPCheck
