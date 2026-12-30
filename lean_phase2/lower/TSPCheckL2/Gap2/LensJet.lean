/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.LensAng

/-!
# Lens jets, part 2: lens area, gradient and Hessian over boxes

Lean version of `lens_iv`, `lens_region_iv`, `half_chord_iv`, `lens_grad_iv` and `lens_hess_iv` of
`gap2/verified_proto/vp_geom_lens.py`, over any `DirArith` instance. The lens area
`A(d, a, b) = |B(0, a) ∩ B(z, b)|`, `|z| = d`, is `TSPConstant.lens a b d`. The arguments are the
ends of a box `d ∈ [dl, dh]` (`d ≥ 0`), `a ∈ [al, ah]`, `b ∈ [bl, bh]`.

* `lensValIv`: `[lens_bounds(al, bl, dh).lo, lens_bounds(ah, bh, dl).hi]` (phase-1 `lensLo`,
  `lensHi`), raised to `0`.
* `lensReg`: the region code `0` (area `0`), `1` (proper lens), `2` (`a`-disc inside the
  `b`-disc), `3` (`b`-disc inside the `a`-disc), `4` (not certified, Python `-1`).
* `halfChordIv`: the half chord `h` (`0` without a proper lens), with the corner rule from the
  signs of `S1 = d² + a² - b²`, `S2 = d² + b² - a²`.
* `lensGradIv`: `(∂_d A, ∂_a A, ∂_b A) = (-2h, 2aα, 2bβ)`, with the corner rule of `2aα` and
  `2bβ` from the signs of the Hessian entries.
* `lensHessIv`: the six second derivatives from the triangle angles `α, β, γ`
  (`hessFromAngles`), with the refinements of `A_aa`, `A_bb` (`aaaRefine`) and `A_dd`
  (`addRefine`) by their partial derivatives (corner rule or centred mean-value form).

Soundness in `TSPConstantL2/Gap2Cert/LensJetSound.lean`.
-/

namespace TSPCheckL2

namespace Gap2

namespace LensJ

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Helpers -/

/-- The certified sign of an interval: `1` if `≥ 0`, `-1` if `≤ 0`, `0` otherwise. -/
@[inline] def sgnI (I : Ival α) : Int :=
  if I.certNonneg then 1 else if I.certNonpos then -1 else 0

/-- The interval `[lo, hi]` of two one-sided bounds. -/
@[inline] def ivOf (lo hi : α × Bool) : Ival α := Ival.mkChk lo.1 hi.1 (lo.2 && hi.2)

/-- `2π` as an interval. -/
@[inline] def twoPi : Ival α := (Ival.ofInt 2).mul Lens.piIv

/-- `x² - y²` at the point `(x, y)` as `(x - y)(x + y)` (`_sq_diff_lo`, `_sq_diff_hi`). -/
@[inline] def sqDiff (x y : α) : Ival α :=
  ((Ival.point x).sub (Ival.point y)).mul ((Ival.point x).add (Ival.point y))

/-- `2x` at the point `x`, as an interval. -/
@[inline] def dblIv (x : α) : Ival α := (Ival.point x).add (Ival.point x)

/-- The centre of `[lo, hi]` (rounded down, raised to `lo`) with the check `lo ≤ m ≤ hi`. -/
@[inline] def midC (lo hi : α) : α × Bool :=
  let m0 := mulDn (ofDyadicDn 1 1) (addDn lo hi)
  let m := if le m0 lo then lo else m0
  (m, leFin lo m && leFin m hi)

/-! ## Area and region -/

/-- **`lens_iv`** with the lower end raised to `0`. -/
def lensValIv (dl0 dh0 al ah bl bh : α) : Ival α :=
  let dl := clampLo dl0
  let dh := clampHi dh0
  let lo := maxLo (AF.lensLoF (chk al) (chk bl) (chk dh)) zLo
  let hi := AF.lensHiF (chk ah) (chk bh) (chk dl)
  ivOf lo hi

/-- **`lens_region_iv`** (codes `0, 1, 2, 3`, and `4` for Python's `-1`). Code `1` also checks
`dl ≥ 0` (always true for the clamped `dl`). -/
def lensReg (dl dh al ah bl bh : α) : Nat :=
  if isZ ah || isZ bh then 0
  else if leC (addUp ah bh) dl then 0
  else if !(isPos al && isPos bl) then 4
  else if ltC dh (addDn al bl) && ltC (subUp ah bl) dl && ltC (subUp bh al) dl && isNonneg dl then
    1
  else if leC dh (subDn bl ah) then 2
  else if leC dh (subDn al bh) then 3
  else 4

/-! ## Half chord -/

/-- `_h_pt_lo(d, a, b)`: a lower bound of the half chord at a point. -/
def hPtLo (d a b : α) : α × Bool :=
  let f1 := subLo (addLo (chk a) (chk b)) (chk d)
  let f2 := subLo (addLo (chk d) (chk a)) (chk b)
  let f3 := subLo (addLo (chk d) (chk b)) (chk a)
  if f1.2 && f2.2 && f3.2 && pos f1.1 && pos f2.1 && pos f3.1 then
    let f4 := addLo (addLo (chk a) (chk b)) (chk d)
    let K := mulLo (mulLo (mulLo f1 f2) f3) f4
    if K.2 && pos K.1 then maxLo (divLo (sqrtLo K) (addHi (chk d) (chk d))) zLo else zLo
  else zLo

/-- `_h_pt_hi(d, a, b)`: an upper bound of the half chord at a point of a proper lens. -/
def hPtHi (d a b : α) : α × Bool :=
  let f1 := subHi (addHi (chk a) (chk b)) (chk d)
  let f2 := subHi (addHi (chk d) (chk a)) (chk b)
  let f3 := subHi (addHi (chk d) (chk b)) (chk a)
  if (f1.2 && nonpos f1.1) || (f2.2 && nonpos f2.1) || (f3.2 && nonpos f3.1) then zHi
  else
    let f4 := addHi (addHi (chk a) (chk b)) (chk d)
    let K := mulHi (mulHi (mulHi f1 f2) f3) f4
    let h := divHi (sqrtHi K) (addLo (chk d) (chk d))
    minHi h (chk (if le a b then a else b))

/-- `_S_signs`: certified signs of `S1 = d² + a² - b²` and `S2 = d² + b² - a²` over a box with
`d, a, b > 0` (the third sign of the Python code is not used). -/
def sSigns (dl dh al ah bl bh : α) : Int × Int :=
  let q1 := sqDiff al bh
  let q2 := sqDiff ah bl
  let s1 := ivOf (addLo (mulLo (chk dl) (chk dl)) (q1.lo, q1.ok))
    (addHi (mulHi (chk dh) (chk dh)) (q2.hi, q2.ok))
  let r1 := sqDiff bl ah
  let r2 := sqDiff bh al
  let s2 := ivOf (addLo (mulLo (chk dl) (chk dl)) (r1.lo, r1.ok))
    (addHi (mulHi (chk dh) (chk dh)) (r2.hi, r2.ok))
  (sgnI s1, sgnI s2)

/-- `p_a = (d² + a² - b²)/(2d)` at the point `(d, a, b)`, as an interval. -/
def paPt (d a b : α) : Ival α :=
  let n := sqDiff a b
  (ivOf (addLo (mulLo (chk d) (chk d)) (n.lo, n.ok)) (addHi (mulHi (chk d) (chk d)) (n.hi, n.ok))).div
    (dblIv d)

/-- `_pa_box`: an enclosure of `p_a` over a box with `d, a, b > 0`, from the corners when the
sign `s2` of `p_b` is certified. -/
def paBox (dl dh al ah bl bh : α) (s2 : Int) : Ival α :=
  if s2 ≠ 0 then
    let dm := if s2 > 0 then dl else dh
    let dM := if s2 > 0 then dh else dl
    Ival.mkChk (paPt dm al bh).lo (paPt dM ah bl).hi ((paPt dm al bh).ok && (paPt dM ah bl).ok)
  else
    let n := Ival.mkChk (sqDiff al bh).lo (sqDiff ah bl).hi ((sqDiff al bh).ok && (sqDiff ah bl).ok)
    let q := n.div (Ival.mkChk (dblIv dl).lo (dblIv dh).hi ((dblIv dl).ok && (dblIv dh).ok))
    ((Ival.ofDyadic 1 1).mul (Ival.mkChk dl dh true)).add q

/-- The bounds `cur` of the half chord `h` narrowed through `h² = x² - p²` with `x ∈ [xl, xh]` and
`p ∈ P` (the step `from_p` of `_h_box_lens`). -/
def hFromP (xl xh : α) (p : Ival α) (cur : (α × Bool) × (α × Bool)) : (α × Bool) × (α × Bool) :=
  let p2 := p.sqr
  let t1 := subLo (mulLo (chk xl) (chk xl)) (p2.hi, p2.ok)
  let lo := if t1.2 && pos t1.1 then maxLo cur.1 (sqrtLo t1) else cur.1
  let t2 := subHi (mulHi (chk xh) (chk xh)) (p2.lo, p2.ok)
  let t2 : α × Bool := if le t2.1 zeroUp then (zeroUp, t2.2 && isFin (zeroUp : α)) else t2
  (lo, minHi cur.2 (sqrtHi t2))

/-- The corner rule of `_h_box_lens` (signs `s1`, `s2` of `S1`, `S2` both certified). -/
def hCorner (dl dh al ah bl bh : α) (s1 s2 : Int) : Ival α :=
  let am := if s2 > 0 then al else ah
  let aM := if s2 > 0 then ah else al
  let bm := if s1 > 0 then bl else bh
  let bM := if s1 > 0 then bh else bl
  let dm := if s1 * s2 > 0 then dh else dl
  let dM := if s1 * s2 > 0 then dl else dh
  ivOf (hPtLo dm am bm) (hPtHi dM aM bM)

/-- The lower bound `√K/(2d)` of the half chord over a box of region 1 from bounds of the four
factors of `K = P`. -/
def hLoK (dl dh al ah bl bh : α) : α × Bool :=
  let f1l := subLo (addLo (chk al) (chk bl)) (chk dh)
  let f2l := subLo (addLo (chk dl) (chk al)) (chk bh)
  let f3l := subLo (addLo (chk dl) (chk bl)) (chk ah)
  let f4l := addLo (addLo (chk al) (chk bl)) (chk dl)
  if f1l.2 && f2l.2 && f3l.2 && pos f1l.1 && pos f2l.1 && pos f3l.1 then
    let K := mulLo (mulLo (mulLo f1l f2l) f3l) f4l
    if K.2 && pos K.1 then divLo (sqrtLo K) (addHi (chk dh) (chk dh)) else zLo
  else zLo

/-- The upper bound `min(√K/(2d), a, b)` of the half chord over a box of region 1. -/
def hHiK (dl dh al ah bl bh : α) : α × Bool :=
  let f1h := subHi (addHi (chk ah) (chk bh)) (chk dl)
  let f2h := subHi (addHi (chk dh) (chk ah)) (chk bl)
  let f3h := subHi (addHi (chk dh) (chk bh)) (chk al)
  let f4h := addHi (addHi (chk ah) (chk bh)) (chk dh)
  let K := mulHi (mulHi (mulHi f1h f2h) f3h) f4h
  minHi (minHi (divHi (sqrtHi K) (addLo (chk dl) (chk dl))) (chk ah)) (chk bh)

/-- `_h_box_lens`: an enclosure of the half chord over a box of region 1. -/
def hBoxLens (dl dh al ah bl bh : α) (s1 s2 : Int) : Ival α :=
  if s1 ≠ 0 && s2 ≠ 0 then hCorner dl dh al ah bl bh s1 s2
  else
    -- h² = a² - p_a² = b² - p_b²
    let pa := paBox dl dh al ah bl bh s2
    let pb := paBox dl dh bl bh al ah s1
    let c := hFromP bl bh pb (hFromP al ah pa (hLoK dl dh al ah bl bh, hHiK dl dh al ah bl bh))
    ivOf (maxLo c.1 zLo) c.2

/-- The half chord over a box of the undecided region `4` (`dl > 0`): `0` when a factor of `P` is
certified `≤ 0`, else `[0, min(√K/(2dl), ah, bh)]`. -/
def hMixed (dl dh al ah bl bh : α) : Ival α :=
  let ah' := clampHi ah
  let bh' := clampHi bh
  let hh0 : α × Bool := if le ah' bh' then chk ah' else chk bh'
  let f1h := subHi (addHi (chk ah') (chk bh')) (chk dl)
  let f2h := subHi (addHi (chk dh) (chk ah')) (chk bl)
  let f3h := subHi (addHi (chk dh) (chk bh')) (chk al)
  let f4h := addHi (addHi (chk ah') (chk bh')) (chk dh)
  if (f1h.2 && nonpos f1h.1) || (f2h.2 && nonpos f2h.1) || (f3h.2 && nonpos f3h.1) then
    Ival.zero
  else if nonneg f1h.1 && nonneg f2h.1 && nonneg f3h.1 && nonneg f4h.1 then
    let K := mulHi (mulHi (mulHi f1h f2h) f3h) f4h
    ivOf zLo (minHi (divHi (sqrtHi K) (addLo (chk dl) (chk dl))) hh0)
  else ivOf zLo hh0

/-- **`half_chord_iv`** (the box ends of `d` already clamped). -/
def halfChordIv (dl dh al ah bl bh : α) : Ival α :=
  let reg := lensReg dl dh al ah bl bh
  if reg == 0 || reg == 2 || reg == 3 then Ival.zero
  else if reg == 1 then
    let s := sSigns dl dh al ah bl bh
    hBoxLens dl dh al ah bl bh s.1 s.2
  else if isPos dl then hMixed dl dh al ah bl bh
  else
    let ah' := clampHi ah
    let bh' := clampHi bh
    ivOf zLo (if le ah' bh' then chk ah' else chk bh')

/-! ## Angles of the triangle and the Hessian from them -/

/-- The `z`-ranges of the angles `α` (at `0`), `β` (at `z`) and `γ` (at an intersection point)
of the triangle with sides `a, b, d` (`_lens_angles`). -/
structure ZAng (α : Type) where
  zal : α × Bool
  zah : ZB α
  zbl : α × Bool
  zbh : ZB α
  zgl : α × Bool
  zgh : ZB α

/-- `_lens_angles`. -/
def lensAngles (dl dh al ah bl bh : α) : ZAng α :=
  let za := zRangeP al ah dl dh bl bh
  let zb := zRangeP bl bh dl dh al ah
  let zg := zRangeP al ah bl bh dl dh
  ⟨za.1, za.2, zb.1, zb.2, zg.1, zg.2⟩

/-- The six second derivatives `A_dd, A_da, A_db, A_aa, A_ab, A_bb`. -/
structure LHess (α : Type) where
  dd : Ival α
  da : Ival α
  db : Ival α
  aa : Ival α
  ab : Ival α
  bb : Ival α

/-- `z` bounded away from `0` and `∞`: the finite upper end of a range. -/
@[inline] def zFin (zl : α × Bool) (zh : ZB α) : Option (α × Bool) :=
  match zh with
  | none => none
  | some p => if zl.2 && pos zl.1 && p.2 && isFin p.1 then some p else none

/-- `_hess_from_angles`: the six entries from the angle ranges, or `none` when `γ` is not
bounded away from `0` and `π`. -/
def hessFromAngles (Z : ZAng α) : Option (LHess α) :=
  match zFin Z.zgl Z.zgh with
  | none => none
  | some zgh =>
    let al := angFromZ Z.zal Z.zah
    let be := angFromZ Z.zbl Z.zbh
    let ca := cosFromZ Z.zal Z.zah
    let cb := cosFromZ Z.zbl Z.zbh
    let is := cscFromZ Z.zgl zgh
    let ct := cotFromZ Z.zgl zgh
    let two : Ival α := Ival.ofInt 2
    some ⟨two.mul ((ca.mul cb).mul is), (Ival.ofInt (-2)).mul (cb.mul is),
      (Ival.ofInt (-2)).mul (ca.mul is), (two.mul al).sub (two.mul ct), two.mul is,
      (two.mul be).sub (two.mul ct)⟩

/-! ## Gradient -/

/-- `_deriv_corner(d, a, b, lower)`: a bound of `2aα` at the point `(d, a, b)` of a proper lens. -/
def derivCorner (d a b : α) (lower : Bool) : α × Bool :=
  if lower then
    let t := mulLo (chk a) (angLoZ (zcLo a d b))
    addLo t t
  else
    let t := mulHi (chk a) (angHiZ (zcHi a d b))
    addHi t t

/-- The corner rule of `lens_grad_iv` for `2aα` (call with `a`, `b` exchanged for `2bβ`):
`sda`, `saa` are the certified signs of `A_da`, `A_aa`. -/
def gradCorner (dl dh al ah bl bh : α) (sda saa : Int) (cur : Ival α) : Ival α :=
  if sda ≠ 0 && saa ≠ 0 then
    let am := if saa > 0 then al else ah
    let aM := if saa > 0 then ah else al
    let dm := if sda < 0 then dh else dl
    let dM := if sda < 0 then dl else dh
    ivOf (maxLo (cur.lo, cur.ok) (derivCorner dm am bl true))
      (minHi (cur.hi, cur.ok) (derivCorner dM aM bh false))
  else cur

/-- `lens_grad_iv` without the corner rule: `(-2h, 2aα, 2bβ)` from the half chord and the
half-angles, and the constants of regions `0, 2, 3`. -/
def lensGradBase (dl0 dh0 al ah bl bh : α) : Ival α × Ival α × Ival α :=
  let dl := clampLo dl0
  let dh := clampHi dh0
  let reg := lensReg dl dh al ah bl bh
  if reg == 0 then (Ival.zero, Ival.zero, Ival.zero)
  else if reg == 2 then (Ival.zero, twoPi.mul (Ival.mkChk al ah true), Ival.zero)
  else if reg == 3 then (Ival.zero, Ival.zero, twoPi.mul (Ival.mkChk bl bh true))
  else
    let apl := clampLo al
    let aph := clampHi ah
    let bpl := clampLo bl
    let bph := clampHi bh
    let ta := halfAngC apl aph dl dh bl bh
    let tb := halfAngC bpl bph dl dh al ah
    let aaLo := maxLo (let t := mulLo (chk apl) (ta.lo, ta.ok); addLo t t) zLo
    let aaHi := let t := mulHi (chk aph) (ta.hi, ta.ok); addHi t t
    let abLo := maxLo (let t := mulLo (chk bpl) (tb.lo, tb.ok); addLo t t) zLo
    let abHi := let t := mulHi (chk bph) (tb.hi, tb.ok); addHi t t
    let h := halfChordIv dl dh al ah bl bh
    ((h.add h).neg, ivOf aaLo aaHi, ivOf abLo abHi)

/-- **`lens_grad_iv`**: enclosures of `(∂_d A, ∂_a A, ∂_b A)` over the box (`lensGradBase` with the
corner rule of `2aα` and `2bβ` in region `1`). -/
def lensGradIv (dl0 dh0 al ah bl bh : α) : Ival α × Ival α × Ival α :=
  let g := lensGradBase dl0 dh0 al ah bl bh
  let dl := clampLo dl0
  let dh := clampHi dh0
  if lensReg dl dh al ah bl bh == 1 then
    match hessFromAngles (lensAngles dl dh al ah bl bh) with
    | none => g
    | some H =>
      (g.1, gradCorner dl dh al ah bl bh (sgnI H.da) (sgnI H.aa) g.2.1,
        gradCorner dl dh bl bh al ah (sgnI H.db) (sgnI H.bb) g.2.2)
  else g

/-! ## Refinement of `A_aa` -/

/-- A pair of bounds `(lower, upper)`; a flag `false` means unbounded. -/
abbrev LoHi (α : Type) := (α × Bool) × (α × Bool)

/-- `(1/sin γ)³` range from the range of `1/sin γ`. -/
@[inline] def cube (I : Ival α) : Ival α := (I.mul I).mul I

/-- The three partial derivatives `(T_a, T_b, T_d)` of `A_aa` over the box (`_Aaa_leaf`):
`T_a = -2 cot γ/a - 2 cos α q`, `T_b = 2/(a sin γ) - 2 cos β q`, `T_d = -2 cot β/d + 2q`,
`q = d/(a b sin³ γ)`. -/
def aaaDer (dl dh al ah bl bh : α) (Z : ZAng α) (zbh zgh : α × Bool) : Ival α × Ival α × Ival α :=
  let ca := cosFromZ Z.zal Z.zah
  let cb := cosFromZ Z.zbl Z.zbh
  let is := cscFromZ Z.zgl zgh
  let ct := cotFromZ Z.zgl zgh
  let cb2 := cotFromZ Z.zbl zbh
  let A := Ival.mkChk al ah true
  let B := Ival.mkChk bl bh true
  let D := Ival.mkChk dl dh true
  let q := (D.mul (cube is)).div (A.mul B)
  let two : Ival α := Ival.ofInt 2
  let Ta := (Ival.ofInt (-2)).mul ((ct.div A).add (ca.mul q))
  let Tb := two.mul ((is.div A).sub (cb.mul q))
  let Td := two.mul (q.sub (cb2.div D))
  (Ta, Tb, Td)

/-- A lower bound of `A_aa = 2α - 2 cot γ` at the point `(d, a, b)`. -/
def aaaPtLo (d a b : α) : α × Bool :=
  match zcLo a d b, zcLo a b d with
  | some z, some g =>
    if g.2 && pos g.1 then
      let ct := subHi (divHi (cUp 1 0) g) g
      let al := angLoZ (some z)
      subLo (addLo al al) ct
    else (zeroDn, false)
  | _, _ => (zeroDn, false)

/-- An upper bound of `A_aa` at the point `(d, a, b)`. -/
def aaaPtHi (d a b : α) : α × Bool :=
  match zcHi a d b, zcHi a b d with
  | some z, some g =>
    if leC zcap z.1 || leC zcap g.1 || !(g.2 && pos g.1) then (zeroUp, false)
    else
      let ct := subLo (divLo (cDn 1 0) g) g
      let al := angHiZ (some z)
      subHi (addHi al al) ct
  | _, _ => (zeroUp, false)

/-- The product of an interval and a width interval `[lo - c, hi - c]`. -/
@[inline] def mvTerm (T : Ival α) (lo hi c : α) : Ival α :=
  T.mul (Ival.mkChk (subDn lo c) (subUp hi c) true)

/-- **`_Aaa_leaf`**: the bounds `cur` of `A_aa` over a box of region 1, narrowed by the corner
rule when the three partial derivatives have certified signs, else by the centred mean-value
form; the flag says whether the corner rule was used. -/
def aaaLeaf (dl dh al ah bl bh : α) (Z : ZAng α) (cur : LoHi α) : LoHi α × Bool :=
  match zFin Z.zbl Z.zbh, zFin Z.zgl Z.zgh with
  | some zbh, some zgh =>
    let T := aaaDer dl dh al ah bl bh Z zbh zgh
    let sa := sgnI T.1
    let sb := sgnI T.2.1
    let sd := sgnI T.2.2
    if sa == 0 || sb == 0 || sd == 0 then
      let ac := midC al ah
      let bc := midC bl bh
      let dc := midC dl dh
      if ac.2 && bc.2 && dc.2 then
        let c0 := aaaPtLo dc.1 ac.1 bc.1
        let c1 := aaaPtHi dc.1 ac.1 bc.1
        if c0.2 && c1.2 then
          let m := ((mvTerm T.1 al ah ac.1).add (mvTerm T.2.1 bl bh bc.1)).add
            (mvTerm T.2.2 dl dh dc.1)
          let lo := addLo c0 (m.lo, m.ok)
          let hi := addHi c1 (m.hi, m.ok)
          ((maxLo lo cur.1, minHi hi cur.2), false)
        else (cur, false)
      else (cur, false)
    else
      let am := if sa > 0 then al else ah
      let aM := if sa > 0 then ah else al
      let bm := if sb > 0 then bl else bh
      let bM := if sb > 0 then bh else bl
      let dm := if sd > 0 then dl else dh
      let dM := if sd > 0 then dh else dl
      ((maxLo (aaaPtLo dm am bm) cur.1, minHi (aaaPtHi dM aM bM) cur.2), true)
  | _, _ => (cur, false)

/-- The `k`-th of the eight half-boxes (bit 0: `d`, bit 1: `a`, bit 2: `b`). -/
@[inline] def half (lo m hi : α) (up : Bool) : α × α := if up then (m, hi) else (lo, m)

/-- The leaf of `_Aaa_refine` on the `k`-th half-box (each with its own angle ranges). -/
def aaaSub (dl dh al ah bl bh dm am bm : α) (k : Nat) : LoHi α :=
  let sd := half dl dm dh (k % 2 == 1)
  let sa := half al am ah ((k / 2) % 2 == 1)
  let sb := half bl bm bh ((k / 4) % 2 == 1)
  (aaaLeaf sd.1 sd.2 sa.1 sa.2 sb.1 sb.2 (lensAngles sd.1 sd.2 sa.1 sa.2 sb.1 sb.2)
    ((zeroDn, false), (zeroUp, false))).1

/-- The start of the hull of the half-box leaves: `s0` when both of its bounds are finite. -/
def hullInit (s0 : LoHi α) : Option (LoHi α) :=
  if s0.1.2 && s0.2.2 && isFin s0.1.1 && isFin s0.2.1 then some s0 else none

/-- One step of the hull of the half-box leaves (`none` once a bound is missing). -/
def hullStep (s : LoHi α) (o : Option (LoHi α)) : Option (LoHi α) :=
  match o with
  | none => none
  | some acc =>
    if s.1.2 && s.2.2 && acc.1.2 && acc.2.2 && isFin s.1.1 && isFin s.2.1 then
      let l := minChk acc.1.1 s.1.1
      let h := maxChk acc.2.1 s.2.1
      if l.2 && h.2 then some ((l.1, true), (h.1, true)) else none
    else none

/-- **`_Aaa_refine`**: the leaf on the box; without the corner rule also the hull of the leaves
of the eight half-boxes (each with its own angle ranges), intersected with the result. -/
def aaaRefine (dl dh al ah bl bh : α) (Z : ZAng α) (cur : LoHi α) : LoHi α :=
  let r := aaaLeaf dl dh al ah bl bh Z cur
  if r.2 then r.1
  else
    let dm := midC dl dh
    let am := midC al ah
    let bm := midC bl bh
    if dm.2 && am.2 && bm.2 then
      let sub := aaaSub dl dh al ah bl bh dm.1 am.1 bm.1
      match hullStep (sub 7) (hullStep (sub 6) (hullStep (sub 5) (hullStep (sub 4)
          (hullStep (sub 3) (hullStep (sub 2) (hullStep (sub 1) (hullInit (sub 0)))))))) with
      | none => r.1
      | some u => (maxLo r.1.1 u.1, minHi r.1.2 u.2)
    else r.1

/-! ## Refinement of `A_dd` -/

/-- `_Add_point`: `A_dd = 2 cos α cos β/sin γ` at the point `(d, a, b)`, or `none`. -/
def addPoint (d a b : α) : Option (Ival α) :=
  match zcLo a d b, zcLo b d a, zcLo a b d, zcHi a b d with
  | some zal, some zbl, some zgl, some zgh =>
    if zgl.2 && pos zgl.1 && zgh.2 && !(leC zcap zgh.1) then
      let zah : ZB α := match zcHi a d b with
        | none => none
        | some p => if leC zcap p.1 then none else some p
      let zbh : ZB α := match zcHi b d a with
        | none => none
        | some p => if leC zcap p.1 then none else some p
      let ca := cosFromZ zal zah
      let cb := cosFromZ zbl zbh
      some ((Ival.ofInt 2).mul ((ca.mul cb).mul (cscFromZ zgl zgh)))
    else none
  | _, _, _, _ => none

/-- The three partial derivatives `(T_d, T_a, T_b)` of `A_dd` over the box (`_Add_refine`), with
`s = 1/sin γ`, `c = cot γ`, `w = d c s/(ab)`. -/
def addDer (dl dh al ah bl bh : α) (Z : ZAng α) (zah zbh zgh : α × Bool) :
    Ival α × Ival α × Ival α :=
  let sa := sinFromZ Z.zal Z.zah
  let ca := cosFromZ Z.zal Z.zah
  let ka := cotFromZ Z.zal zah
  let sb := sinFromZ Z.zbl Z.zbh
  let cb := cosFromZ Z.zbl Z.zbh
  let kb := cotFromZ Z.zbl zbh
  let s := cscFromZ Z.zgl zgh
  let c := cotFromZ Z.zgl zgh
  let A := Ival.mkChk al ah true
  let B := Ival.mkChk bl bh true
  let D := Ival.mkChk dl dh true
  let w := ((c.mul s).mul D).div (A.mul B)
  let sacb := sa.mul cb
  let casb := ca.mul sb
  let cacb := ca.mul cb
  let two : Ival α := Ival.ofInt 2
  let Td := two.mul (s.mul ((((sacb.mul kb).add (casb.mul ka)).div D).sub (cacb.mul w)))
  let Ta := two.mul (s.mul ((((sacb.mul c).div A).sub ((casb.mul s).div B)).add
    ((ca.sqr.mul cb).mul w)))
  let Tb := two.mul (s.mul ((((casb.mul c).div B).sub ((sacb.mul s).div A)).add
    ((ca.mul cb.sqr).mul w)))
  (Td, Ta, Tb)

/-- **`_Add_refine`**: the bounds `cur` of `A_dd` narrowed by the corner rule or the centred
mean-value form. -/
def addRefine (dl dh al ah bl bh : α) (Z : ZAng α) (cur : LoHi α) : LoHi α :=
  match zFin Z.zal Z.zah, zFin Z.zbl Z.zbh, zFin Z.zgl Z.zgh with
  | some zah, some zbh, some zgh =>
    let T := addDer dl dh al ah bl bh Z zah zbh zgh
    let sd := sgnI T.1
    let sa := sgnI T.2.1
    let sb := sgnI T.2.2
    if sd != 0 && sa != 0 && sb != 0 then
      let dm := if sd > 0 then dl else dh
      let dM := if sd > 0 then dh else dl
      let am := if sa > 0 then al else ah
      let aM := if sa > 0 then ah else al
      let bm := if sb > 0 then bl else bh
      let bM := if sb > 0 then bh else bl
      let lo := match addPoint dm am bm with
        | none => cur.1
        | some I => maxLo cur.1 (I.lo, I.ok)
      let hi := match addPoint dM aM bM with
        | none => cur.2
        | some I => minHi cur.2 (I.hi, I.ok)
      (lo, hi)
    else
      let ac := midC al ah
      let bc := midC bl bh
      let dc := midC dl dh
      if ac.2 && bc.2 && dc.2 then
        match addPoint dc.1 ac.1 bc.1 with
        | none => cur
        | some c0 =>
          let m := ((mvTerm T.1 dl dh dc.1).add (mvTerm T.2.1 al ah ac.1)).add
            (mvTerm T.2.2 bl bh bc.1)
          let v := c0.add m
          (maxLo cur.1 (v.lo, v.ok), minHi cur.2 (v.hi, v.ok))
      else cur
  | _, _, _ => cur

/-! ## Hessian -/

/-- `lens_hess_iv` without the refinements: `(nonsmooth, H)` with `H` from `hessFromAngles`. -/
def lensHessBase (dl0 dh0 al ah bl bh : α) : Bool × LHess α :=
  let dl := clampLo dl0
  let dh := clampHi dh0
  let z := Ival.zero
  let reg := lensReg dl dh al ah bl bh
  if reg == 0 then (false, ⟨z, z, z, z, z, z⟩)
  else if reg == 2 then (false, ⟨z, z, z, twoPi, z, z⟩)
  else if reg == 3 then (false, ⟨z, z, z, z, z, twoPi⟩)
  else if reg == 4 then (true, ⟨z, z, z, z, z, z⟩)
  else
    match hessFromAngles (lensAngles dl dh al ah bl bh) with
    | none => (true, ⟨z, z, z, z, z, z⟩)
    | some H => (false, H)

/-- **`lens_hess_iv`**: `(nonsmooth, H)`. When `nonsmooth = false`, `H` encloses the six second
derivatives over the box (the box ends of `d` are clamped here): `lensHessBase` with `A_aa`, `A_bb`
narrowed by `aaaRefine` and `A_dd` by `addRefine` in region `1`. -/
def lensHessIv (dl0 dh0 al ah bl bh : α) : Bool × LHess α :=
  let r := lensHessBase dl0 dh0 al ah bl bh
  let dl := clampLo dl0
  let dh := clampHi dh0
  if lensReg dl dh al ah bl bh == 1 && !r.1 then
    let Z := lensAngles dl dh al ah bl bh
    let H := r.2
    let Zb : ZAng α := ⟨Z.zbl, Z.zbh, Z.zal, Z.zah, Z.zgl, Z.zgh⟩
    let aa := aaaRefine dl dh al ah bl bh Z ((H.aa.lo, H.aa.ok), (H.aa.hi, H.aa.ok))
    let bb := aaaRefine dl dh bl bh al ah Zb ((H.bb.lo, H.bb.ok), (H.bb.hi, H.bb.ok))
    let dd := addRefine dl dh al ah bl bh Z ((H.dd.lo, H.dd.ok), (H.dd.hi, H.dd.ok))
    (false, ⟨ivOf dd.1 dd.2, H.da, H.db, ivOf aa.1 aa.2, H.ab, ivOf bb.1 bb.2⟩)
  else r

end LensJ

end Gap2

end TSPCheckL2
