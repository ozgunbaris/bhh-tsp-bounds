/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.Interval
import TSPCheck.Elem.Trig
import TSPCheck.Geom.Lens
import TSPCheckL2.Gap2.AtanFast

/-!
# Lens jets, part 1: half-angles of circle arcs over boxes

Lean version of the half-angle routines of `gap2/verified_proto/vp_geom_lens.py` (task A2a), over
any `DirArith` instance. The half-angle `H(ρ, r, R)` of the arc `{x : |x| = ρ, |x - p| ≤ R}`,
`|p| = r`, is `π` for the whole circle (`ρ + r ≤ R`), `0` for an empty arc (`R < |ρ - r|`) and
`arccos((ρ² + r² - R²)/(2ρr))` otherwise (the clamped half-angle that `lens_grad_iv` uses).
Its tangent of the half `z = tan(H/2)` satisfies
`z² = (R + r - ρ)(R + ρ - r)/((ρ + r - R)(ρ + r + R))`.

* `zcLo`, `zcHi`: bounds of `z` at a point (`_zc_lo`, `_zc_hi`); `zcritHi`: the edge maximum
  `R/(v + √(v² - R²))` (`_zcrit_hi`); `edgeMono`: the certified sign of the edge derivative
  (`_edge_monotone`).
* `zLoBox`, `zHiBox`: the corner and edge candidates of `half_angle_iv` (Proposition H of
  `README_A2a.md`); `angLoZ`, `angHiZ`: `2 atan z` with the cap `ZCAP`.
* `halfAngC`: `_clamp_angle(half_angle_iv(...))`, an enclosure of `H` over a box.
* `zRangeP`: `_z_range_proper`; `angFromZ`, `cosFromZ`, `sinFromZ`, `cscFromZ`, `cotFromZ`: the
  ranges of `2 atan z`, `cos`, `sin`, `1/sin`, `cot` of `2 atan z` over a range of `z`.

A bound of `z` is `Option (α × Bool)`: `none` is `+∞`, `some (v, ok)` a value that counts only if
`ok`. Differences from the Python code, each sound: every corner is used for the upper end (the
Python code skips corners with a zero coordinate, which are empty or whole and then change
nothing), `zcritHi` returns `+∞` unless `0 ≤ R ≤ v` is certified, strict comparisons are
certified through `2^-128` (`ltC`), and the cap `ZCAP = 10^150` is `2^498`. Soundness in
`TSPConstantL2/Gap2Cert/LensAngSound.lean`.
-/

namespace TSPCheckL2

namespace Gap2

namespace LensJ

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Tests and constants -/

/-- `x ≤ 0` certified. -/
@[inline] def isZ (x : α) : Bool := leFin x zeroDn

/-- `x < y` certified: `y - x` rounded down is at least `2^-128`. -/
@[inline] def ltC (x y : α) : Bool := isFin x && isFin y && isPos (subDn y x)

/-- The check that `zeroDn` and `zeroUp` are both the number `0`. -/
@[inline] def zeroOK : Bool := leFin (zeroUp : α) zeroDn

/-- `x < 0` certified. -/
@[inline] def isNegC (x : α) : Bool := isFin x && isPos (neg x)

/-- `x`, or `0` unless `x ≥ 0` is certified (for lower ends of nonnegative quantities). -/
@[inline] def clampLo (x : α) : α := if isNonneg x then x else zeroDn

/-- `x` raised to `0` when `x ≤ 0` is certified (for upper ends of nonnegative quantities). -/
@[inline] def clampHi (x : α) : α := if isZ x then zeroUp else x

/-- The cap `2^498` of `z` (the Python code uses `10^150`). -/
@[inline] def zcap : α := ofDyadicDn (2 ^ 498 : Nat) 0

/-- A bound of `z = tan(H/2) ∈ [0, ∞]`: `none` is `+∞`. -/
abbrev ZB (α : Type) := Option (α × Bool)

/-- The minimum of two lower bounds of `z` (of different points). -/
def zminB : ZB α → ZB α → ZB α
  | none, z => z
  | some a, none => some a
  | some a, some b => some <|
    if a.2 && b.2 && isFin a.1 && isFin b.1 then
      (if le a.1 b.1 then a else if le b.1 a.1 then b else (a.1, false))
    else (a.1, false)

/-- The maximum of two upper bounds of `z` (of different points). -/
def zmaxB : ZB α → ZB α → ZB α
  | none, _ => none
  | some _, none => none
  | some a, some b => some <|
    if a.2 && b.2 && isFin a.1 && isFin b.1 then
      (if le a.1 b.1 then b else if le b.1 a.1 then a else (a.1, false))
    else (a.1, false)

/-! ## `z` at a point -/

/-- `_zc_lo(ρ, r, R)`: a lower bound of `z` at the point; `none` when the circle is whole. -/
def zcLo (ρ r R : α) : ZB α :=
  let s := addHi (chk ρ) (chk r)
  let f3 := subHi s (chk R)
  if f3.2 && nonpos f3.1 then none
  else
    let f4 := addHi s (chk R)
    let f1 := subLo (addLo (chk R) (chk r)) (chk ρ)
    let f2 := subLo (addLo (chk R) (chk ρ)) (chk r)
    if f1.2 && f2.2 && pos f1.1 && pos f2.1 then
      some (maxLo (sqrtLo (divLo (mulLo f1 f2) (mulHi f3 f4))) zLo)
    else some zLo

/-- `_zc_hi(ρ, r, R)`: an upper bound of `z` at the point (`0` when the arc is surely empty, `none`
when it may be whole). The emptiness test is strict (`R + r < ρ` or `R + ρ < r`), so that it never
holds at a whole circle with a zero radius. -/
def zcHi (ρ r R : α) : ZB α :=
  let f1 := subHi (addHi (chk R) (chk r)) (chk ρ)
  let f2 := subHi (addHi (chk R) (chk ρ)) (chk r)
  if (f1.2 && isNegC f1.1) || (f2.2 && isNegC f2.1) then some zHi
  else
    let sl := addLo (chk ρ) (chk r)
    let f3 := subLo sl (chk R)
    if f3.2 && pos f3.1 then
      let den := mulLo f3 (addLo sl (chk R))
      if den.2 && pos den.1 then
        let v := sqrtHi (divHi (mulHi f1 f2) den)
        some (if nonneg v.1 then v else (v.1, false))
      else none
    else none

/-- `_zcrit_hi(v, R)`: an upper bound of `R/(v + √(v² - R²))`, the largest `z` on the line where
one radius is `v` and the other is free; `none` unless `0 ≤ R ≤ v` is certified. -/
def zcritHi (v R : α) : ZB α :=
  if leC R v && nonneg R then
    let a := maxLo (subLo (chk v) (chk R)) zLo
    let p := maxLo (mulLo a (addLo (chk v) (chk R))) zLo
    let sq := maxLo (sqrtLo p) zLo
    let den := addLo (chk v) sq
    if den.2 && pos den.1 then some (divHi (chk R) den) else none
  else none

/-- `_edge_monotone(v, wl, wh, R)`: `true` only if `g(w) = w² + (R - v)(R + v)` has a certified
sign on `[wl, wh]`. -/
def edgeMono (v wl wh R : α) : Bool :=
  let p := ((Ival.point R).sub (Ival.point v)).mul ((Ival.point R).add (Ival.point v))
  let gl := addLo (mulLo (chk wl) (chk wl)) (p.lo, p.ok)
  let gh := addHi (mulHi (chk wh) (chk wh)) (p.hi, p.ok)
  (gl.2 && nonneg gl.1) || (gh.2 && nonpos gh.1)

/-! ## Candidates over a box -/

/-- The minimum of `zcLo` over the corners at `R`, skipping corners with a certified zero
coordinate (lower end of `half_angle_iv`, `_z_range_proper`). -/
def zLoBox (ρl ρh rl rh R : α) : ZB α :=
  let z1 : ZB α := if isZ ρl || isZ rl then none else zcLo ρl rl R
  let z2 : ZB α := if isZ ρl then none else zcLo ρl rh R
  let z3 : ZB α := if isZ rl then none else zcLo ρh rl R
  zminB (zminB (zminB z1 z2) z3) (zcLo ρh rh R)

/-- `z` with the edge maximum of the edge where one radius is `v` and the other runs over
`[wl, wh]`, unless the sign of the edge derivative is certified or `v` is certified zero. -/
@[inline] def addCrit (z : ZB α) (v wl wh R : α) : ZB α :=
  match z with
  | none => none
  | some _ => if isZ v || edgeMono v wl wh R then z else zmaxB z (zcritHi v R)

/-- The maximum of `zcHi` over the four corners at `R` and of the edge maxima of the edges whose
monotonicity is not certified (upper end of `half_angle_iv`, `_z_range_proper`). -/
def zHiBox (ρl ρh rl rh R : α) : ZB α :=
  let z := zmaxB (zmaxB (zmaxB (zcHi ρl rl R) (zcHi ρl rh R)) (zcHi ρh rl R)) (zcHi ρh rh R)
  let z := addCrit z ρl rl rh R
  let z := addCrit z ρh rl rh R
  let z := addCrit z rl ρl ρh R
  addCrit z rh ρl ρh R

/-! ## Angles from `z` -/

/-- A lower bound of `2 atan z` from a lower bound of `z` (`none`: `π`), at most `π` and at least
`0`. -/
def angLoZ : ZB α → α × Bool
  | none => piLo
  | some p =>
    let zl : α × Bool := if leC zcap p.1 then (zcap, p.2) else p
    let t := AF.atanLoF zl
    let a := addLo t t
    let pl : α × Bool := piLo
    let a := if leC pl.1 a.1 then (pl.1, a.2 && pl.2) else a
    maxLo a zLo

/-- An upper bound of `2 atan z` from an upper bound of `z` (`none`, a flag `false` or a value above
the cap: `π`). -/
def angHiZ : ZB α → α × Bool
  | none => piHi
  | some p =>
    if !p.2 || leC zcap p.1 then piHi
    else
      let t := AF.atanHiF p
      minHi (addHi t t) piHi

/-- The interval `[lo, hi]` from two bounds, with `0` and `π` in place of a bound whose flag is
`false`. -/
@[inline] def angIv (lo hi : α × Bool) : Ival α :=
  let l := if lo.2 then lo.1 else (zLo : α × Bool).1
  let h := if hi.2 then hi.1 else (piHi : α × Bool).1
  Ival.mkChk l h ((lo.2 || (zLo : α × Bool).2) && (hi.2 || (piHi : α × Bool).2))

/-- **`_clamp_angle(half_angle_iv(ρl, ρh, rl, rh, Rl, Rh))`**: an enclosure of the clamped
half-angle over the box `ρ ∈ [ρl, ρh]`, `r ∈ [rl, rh]`, `R ∈ [Rl, Rh]` (`ρ, r ≥ 0`). -/
def halfAngC (ρl0 ρh rl0 rh Rl Rh : α) : Ival α :=
  let ρl := clampLo ρl0
  let rl := clampLo rl0
  if !(zeroOK (α := α)) then angIv ((zLo : α × Bool).1, false) ((piHi : α × Bool).1, false)
  else if ltC Rh zeroDn then Ival.zero
  else if ltC Rh (subDn ρl rh) || ltC Rh (subDn rl ρh) then Ival.zero
  else if leC (addUp ρh rh) Rl then Lens.piIv
  else
    let nonempty := nonneg Rl && leC (subUp ρh rl) Rl && leC (subUp rh ρl) Rl
    let lo : α × Bool :=
      if !nonempty then zLo
      else if isZ ρh || isZ rh then piLo
      else angLoZ (zLoBox ρl ρh rl rh Rl)
    let hi : α × Bool :=
      if leC (addDn ρl rl) Rh then piHi else angHiZ (zHiBox ρl ρh rl rh Rh)
    angIv lo hi

/-- **`_z_range_proper`**: a lower bound and an upper bound (`none`: `+∞`) of `z = tan(H/2)` over
the box, for boxes on which every arc is proper. -/
def zRangeP (ρl ρh rl rh Rl Rh : α) : (α × Bool) × ZB α :=
  let nonempty := nonneg Rl && leC (subUp ρh rl) Rl && leC (subUp rh ρl) Rl
  let zl : α × Bool :=
    if nonempty then
      match zLoBox ρl ρh rl rh Rl with
      | none => zLo
      | some p => p
    else zLo
  let zh : ZB α :=
    if leC (addDn ρl rl) Rh then none
    else
      match zHiBox ρl ρh rl rh Rh with
      | none => none
      | some p => if leC zcap p.1 then none else some p
  (zl, zh)

/-- `_angle_from_z`: the range of `2 atan z` over `[zl, zh]`. -/
def angFromZ (zl : α × Bool) (zh : ZB α) : Ival α :=
  let lo := angLoZ (some zl)
  let hi := angHiZ zh
  Ival.mkChk lo.1 hi.1 (lo.2 && hi.2)

/-- `_cos_from_z`: the range of `cos(2 atan z) = 2/(1 + z²) - 1` over `[zl, zh]`, within
`[-1, 1]`. -/
def cosFromZ (zl : α × Bool) (zh : ZB α) : Ival α :=
  let lo : α × Bool :=
    match zh with
    | none => cDn (-1) 0
    | some p => maxLo (subLo (divLo (cDn 2 0) (addHi (cUp 1 0) (mulHi p p))) (cUp 1 0)) (cDn (-1) 0)
  let hi := minHi (subHi (divHi (cUp 2 0) (addLo (cDn 1 0) (mulLo zl zl))) (cDn 1 0)) (cUp 1 0)
  Ival.mkChk lo.1 hi.1 (lo.2 && hi.2)

/-- The smaller of two lower bounds of different numbers (certified comparison). -/
@[inline] def minLoC (a b : α × Bool) : α × Bool :=
  if a.2 && b.2 then (if le a.1 b.1 then a else if le b.1 a.1 then b else (a.1, false))
  else (a.1, false)

/-- The larger of two upper bounds of different numbers (certified comparison). -/
@[inline] def maxHiC (a b : α × Bool) : α × Bool :=
  if a.2 && b.2 then (if le a.1 b.1 then b else if le b.1 a.1 then a else (a.1, false))
  else (a.1, false)

/-- Lower bound of `2z/(1 + z²)` at the point `z`. -/
@[inline] def sinPtLo (z : α × Bool) : α × Bool :=
  divLo (addLo z z) (addHi (cUp 1 0) (mulHi z z))

/-- Upper bound of `2z/(1 + z²)` at the point `z`. -/
@[inline] def sinPtHi (z : α × Bool) : α × Bool :=
  divHi (addHi z z) (addLo (cDn 1 0) (mulLo z z))

/-- `_sin_from_z`: the range of `sin(2 atan z) = 2z/(1 + z²)` over `[zl, zh]` (increasing up to
`z = 1`, decreasing after), within `[0, 1]`. -/
def sinFromZ (zl : α × Bool) (zh : ZB α) : Ival α :=
  let sLoHi : α × Bool := match zh with
    | none => zLo
    | some p => sinPtLo p
  let sLoLo := sinPtLo zl
  let r : (α × Bool) × (α × Bool) :=
    match zh with
    | some p =>
      if p.2 && leC p.1 (ofDyadicDn 1 0) then (sLoLo, sinPtHi p)
      else if zl.2 && leC (ofDyadicUp 1 0) zl.1 then (sLoHi, sinPtHi zl)
      else (minLoC sLoLo sLoHi, cUp 1 0)
    | none =>
      if zl.2 && leC (ofDyadicUp 1 0) zl.1 then (sLoHi, sinPtHi zl)
      else (minLoC sLoLo sLoHi, cUp 1 0)
  let lo := maxLo r.1 zLo
  let hi := minHi r.2 (cUp 1 0)
  Ival.mkChk lo.1 hi.1 (lo.2 && hi.2)

/-- `_csc_from_z`: the range of `1/sin(2 atan z) = (z + 1/z)/2` over `[zl, zh]`, `0 < zl`,
`zh < ∞` (decreasing up to `z = 1`, increasing after, minimum `1`). The lower end uses certified
tests `1 ≤ zl` and `zh ≤ 1` (the Python test `zl ≤ 1 ≤ zh` with the minimum of the end values
otherwise gives the same number in exact comparisons). -/
def cscFromZ (zl zh : α × Bool) : Ival α :=
  let f1 := addHi zl (divHi (cUp 1 0) zl)
  let f2 := addHi zh (divHi (cUp 1 0) zh)
  let h2 := maxHiC f1 f2
  let lo2 : α × Bool :=
    if zl.2 && leC (ofDyadicUp 1 0) zl.1 then maxLo (addLo zl (divLo (cDn 1 0) zl)) (cDn 2 0)
    else if zh.2 && leC zh.1 (ofDyadicDn 1 0) then
      maxLo (addLo zh (divLo (cDn 1 0) zh)) (cDn 2 0)
    else cDn 2 0
  (Ival.ofDyadic 1 1).mul (Ival.mkChk lo2.1 h2.1 (lo2.2 && h2.2))

/-- `_cot_from_z`: the range of `cot(2 atan z) = (1/z - z)/2` over `[zl, zh]`, `0 < zl`,
`zh < ∞` (decreasing). -/
def cotFromZ (zl zh : α × Bool) : Ival α :=
  let lo := subLo (divLo (cDn 1 0) zh) zh
  let hi := subHi (divHi (cUp 1 0) zl) zl
  (Ival.ofDyadic 1 1).mul (Ival.mkChk lo.1 hi.1 (lo.2 && hi.2))

end LensJ

end Gap2

end TSPCheckL2
