/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem.Basic

/-!
# π, arctangent, arccosine and arcsine

Helper module of WP-N2a: enclosures by the method of Appendix A of the paper, paragraphs
"Arctangent and arccosine" (paper:4201-4210) and "Angle bounds" (paper:4236-4243).

* π: the bounds `3.14159265358979323846 < π < 3.14159265358979323847` of Mathlib
  (`Real.pi_gt_d20`, `Real.pi_lt_d20`) at 64 binary digits.
* `arctan z`, `z ≥ 0`: the argument is reduced by `arctan z = 2 arctan (z / (1 + √(1 + z²)))`
  until it is below `1/8`; then the alternating series `∑ (-1)^n z^{2n+1}/(2n+1)` with 12 terms is a
  lower bound and with 13 terms an upper bound (the paper sums 24 terms and adds a tail bound; for
  `z ≤ 1/8` the omitted terms are below `2^-75`). The partial sums are evaluated by a Horner
  recursion in `z²` with rounding in alternating directions.
* `arccos x = 2 arctan √((1 - x)/(1 + x))` for `-1 < x ≤ 1`, `arccos x = 0` for `x ≥ 1` and `π`
  for `x ≤ -1`.
* `arcsin x = π/2 - arccos x`, and the linear bound `arcsin x ≤ 1.05 x` for `0 ≤ x ≤ 1/2` that
  the paper's T program uses for the angle margins (paper:4241). Above `1/2` the function
  `asinHiLin` returns `π/2`, which bounds only `Real.arcsin`; the margins of Proposition 6.7 use
  `π` there (paper:4241).

Soundness: `TSPConstant/Num/ElemSound/Trig.lean`.
-/

namespace TSPCheck

namespace Elem

open DirArith

variable {α : Type} [DirArith α]

/-! ## π -/

/-- Lower bound of `π`: `57952155664616982739 / 2^64`. -/
@[inline] def piLo : α × Bool := cDn 57952155664616982739 64

/-- Upper bound of `π`: `57952155664616982740 / 2^64`. -/
@[inline] def piHi : α × Bool := cUp 57952155664616982740 64

/-- Lower bound of `π/2`. -/
@[inline] def piHalfLo : α × Bool := cDn 57952155664616982739 65

/-- Upper bound of `π/2`. -/
@[inline] def piHalfHi : α × Bool := cUp 57952155664616982740 65

/-! ## Arctangent -/

/-- Lower bound of `1 / (2j + 1)`. -/
@[inline] def invOddLo (j : Nat) : α × Bool := divNatLo (cDn 1 0) (2 * j + 1)

/-- Upper bound of `1 / (2j + 1)`. -/
@[inline] def invOddHi (j : Nat) : α × Bool := divNatHi (cUp 1 0) (2 * j + 1)

/-- The Horner chain of `∑_{i < j} (-w)^i / (2i + 1)` from bounds `wl`, `wh` of `w`:
`atanHorner wl wh j lower b` performs `H_i = 1/(2i+1) - w H_{i+1}` for `i = j - 1, …, 0`. A step
with `lower = true` takes an upper bound of `H_{i+1}` and returns a lower bound of `H_i`, a step
with `lower = false` the reverse. -/
def atanHorner (wl wh : α × Bool) : Nat → Bool → α × Bool → α × Bool
  | 0, _, b => b
  | j + 1, lower, b =>
    atanHorner wl wh j (!lower)
      (if lower then subLo (invOddLo j) (mulHi wh b) else subHi (invOddHi j) (mulLo wl b))

/-- Lower bound of `arctan Q` at the point `Q = val q`, for `0 ≤ Q ≤ 1/2`: the alternating
partial sum with 12 terms. -/
def atanSerLo (q : α) : α × Bool :=
  mulLo (chk q) (atanHorner (mulLo (chk q) (chk q)) (mulHi (chk q) (chk q)) 12 false zLo)

/-- Upper bound of `arctan Q` at the point `Q = val q`, for `0 ≤ Q ≤ 1/2`: the alternating
partial sum with 13 terms. -/
def atanSerHi (q : α) : α × Bool :=
  mulHi (chk q) (atanHorner (mulLo (chk q) (chk q)) (mulHi (chk q) (chk q)) 13 false zLo)

/-- Reduction for a lower bound: while `val z ≥ 1/8` is confirmed, `z` becomes a lower bound of
`z / (1 + √(1 + z²))` and the count `k` grows by one; `2^k arctan (val z)` stays at most the
arctangent of the starting point. -/
def atanRedLo : Nat → α × Bool → Nat → (α × Bool) × Nat
  | 0, z, k => (z, k)
  | f + 1, z, k =>
    if leC (ofDyadicUp 1 3) z.1 then
      let d := addHi (cUp 1 0) (sqrtHi (addHi (cUp 1 0) (mulHi (chk z.1) (chk z.1))))
      atanRedLo f (withFlag z.2 (divLo (chk z.1) d)) (k + 1)
    else (z, k)

/-- Reduction for an upper bound: as `atanRedLo` with an upper bound of the reduced argument;
`2^k arctan (val z)` stays at least the arctangent of the starting point. -/
def atanRedHi : Nat → α × Bool → Nat → (α × Bool) × Nat
  | 0, z, k => (z, k)
  | f + 1, z, k =>
    if leC (ofDyadicUp 1 3) z.1 then
      let d := addLo (cDn 1 0) (sqrtLo (addLo (cDn 1 0) (mulLo (chk z.1) (chk z.1))))
      atanRedHi f (withFlag z.2 (divHi (chk z.1) d)) (k + 1)
    else (z, k)

/-- **Lower bound of `arctan X`** from a lower bound `z` of `X ≥ 0`. -/
def atanLo (z : α × Bool) : α × Bool :=
  if nonneg z.1 then
    let r := atanRedLo 64 (chk z.1) 0
    if nonneg r.1.1 && leC r.1.1 (ofDyadicDn 1 1) then
      withFlag (z.2 && r.1.2) (dblLo r.2 (atanSerLo r.1.1))
    else zLo
  else zLo

/-- **Upper bound of `arctan X`** from an upper bound `z` of `X`. -/
def atanHi (z : α × Bool) : α × Bool :=
  if nonneg z.1 then
    let r := atanRedHi 64 (chk z.1) 0
    if nonneg r.1.1 && leC r.1.1 (ofDyadicDn 1 1) then
      minHi (withFlag (z.2 && r.1.2) (dblHi r.2 (atanSerHi r.1.1))) piHalfHi
    else piHalfHi
  else piHalfHi

/-! ## Arccosine and arcsine -/

/-- The test `-1 < P ≤ 1` for `P = val p`, through `-1 + 2^-64 ≤ P` (for `Fix p` with `p ≤ 64`
and for doubles there is no value strictly between `-1` and `-1 + 2^-64`). -/
@[inline] def acosArgOk (p : α) : Bool :=
  leC p (ofDyadicDn 1 0) && leC (ofDyadicUp (-18446744073709551615) 64) p

/-- **Lower bound of `arccos X`** from an upper bound `x` of `X`. -/
def acosLo (x : α × Bool) : α × Bool :=
  let p := x.1
  if leC p (ofDyadicDn (-1) 0) then withFlag x.2 piLo
  else if acosArgOk p then
    let q := divLo (subLo (cDn 1 0) (chk p)) (addHi (cUp 1 0) (chk p))
    let a := atanLo (sqrtLo q)
    withFlag x.2 (addLo a a)
  else zLo

/-- **Upper bound of `arccos X`** from a lower bound `x` of `X`. -/
def acosHi (x : α × Bool) : α × Bool :=
  let p := x.1
  if leC (ofDyadicUp 1 0) p then withFlag x.2 zHi
  else if acosArgOk p then
    let q := divHi (subHi (cUp 1 0) (chk p)) (addLo (cDn 1 0) (chk p))
    let a := atanHi (sqrtHi q)
    minHi (withFlag x.2 (addHi a a)) piHi
  else piHi

/-- **Lower bound of `arcsin X`** from a lower bound `x` of `X`: `π/2 - arccos X`. -/
def asinLo (x : α × Bool) : α × Bool := subLo piHalfLo (acosHi x)

/-- **Upper bound of `arcsin X`** from an upper bound `x` of `X`: `π/2 - arccos X`. -/
def asinHi (x : α × Bool) : α × Bool := subHi piHalfHi (acosLo x)

/-- **Upper bound `1.05 X` of `arcsin X`** from an upper bound `x` of `X ≥ 0`, when `val x ≤ 1/2`
is confirmed (paper:4241); otherwise `π/2`. The factor is `⌈1.05 · 2^64⌉ / 2^64`. For ratios
above `1/2` the value `π/2` bounds only `Real.arcsin X` (which is `π/2` for `X ≥ 1`); the angle
margins of Proposition 6.7 use `π` there, as paper:4241 does, because for `δ > |ẑ - p|` the
direction from `p` can change by `π`. -/
def asinHiLin (x : α × Bool) : α × Bool :=
  if nonneg x.1 && leC x.1 (ofDyadicDn 1 1) then mulHi x (cUp 19369081277395029197 64)
  else piHalfHi

end Elem

end TSPCheck
