/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.OvlPois
import TSPCheckL2.Gap2.Area
import TSPCheck.Elem.Trig

/-!
# Overlap tables, geometric part: discs, sector sweeps, distance ranges

Lean version of the geometric functions of `gap2/overlap/code/ovl_verified.py` over any
`DirArith` instance: `cos_pt`, `sin_pt` (`cosPt`, `sinPt`, Taylor series with the Lagrange
remainder), `iv_cos`, `cos_range_v`, `_edge_min`, `dist_range_v` (`distRange`), `w_iv`,
`wtent_min`, `wtent_max`, `centre_pt`, `box_discs`, `x_discs`, `disc_rel`, `b_ends`, `sector_b`,
`sure_iv`, `poss_iv`, `meas` and `sweep_v`.

Conventions: a scalar bound is `(v, ok) : α × Bool` as in `TSPCheck.Elem`; a signed quantity is an
`Ival`; a radial interval `[lo, hi]` of a ray set is a pair of numbers with `lo > hi` meaning the
empty set, plus a flag. An inner (sure) set falls back to the empty set when a sign is not
certified, an outer (possible) set to an invalid flag. Departures from the Python code, each of the
size of one rounding: the stop rule `t ≤ 10^{-18}` of the series is `t ≤ 2^{-60}`; the sector and
piece angles are computed with rounding down instead of to nearest; `floor(x/(2π) + 1/2)` is found
by comparisons with `±π`, `±3π`; the midpoint of an interval (`0.5 (lo + hi)`) is rounded down.
-/

namespace TSPCheckL2

namespace Gap2

namespace Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Small helpers -/

/-- The interval of a lower and an upper bound. -/
@[inline] def ivOf (l h : α × Bool) : Ival α := Ival.mkChk l.1 h.1 (l.2 && h.2)

/-- The smaller of two lower bounds (of possibly different numbers): a lower bound of both. -/
@[inline] def minLB (a b : α × Bool) : α × Bool :=
  let m := minChk a.1 b.1
  (m.1, a.2 && b.2 && m.2)

/-- The larger of two upper bounds: an upper bound of both. -/
@[inline] def maxUB (a b : α × Bool) : α × Bool :=
  let m := maxChk a.1 b.1
  (m.1, a.2 && b.2 && m.2)

/-- `a < b` certified (difference rounded down at least `2^-128`). -/
@[inline] def ltC (a b : α) : Bool := isFin a && isFin b && isPos (subDn b a)

/-- `a < b` for finite `a`, `b` (exact comparison). -/
@[inline] def ltE (a b : α) : Bool := isFin a && isFin b && !le b a

/-- The midpoint `(lo + hi)/2` rounded down (any point is allowed). -/
@[inline] def midDn (a b : α) : α := mulDn (addDn a b) (ofDyadicDn 1 1)

/-- `π` rounded down and up. -/
@[inline] def piL : α := (piLo (α := α)).1
@[inline] def piH : α := (piHi (α := α)).1

/-! ## Sine and cosine at a point -/

/-- The series loop of `cos_pt` (`odd = false`, term `x^{2k}/(2k)!`) and `sin_pt` (`odd = true`,
term `x^{2k+1}/(2k+1)!`) for `x ≥ 0`: after bounding the term `k + 1` the loop stops if `k + 1 ≥ 4`
and its upper bound is below `eps` (or at `k + 1 = 40`), and adds it with the sign `(-1)^{k+1}`
otherwise. At the stop the enclosure is widened by twice the next term (the remainder bound of
`Complex.exp_bound'`, valid for `|x| ≤ 4`). -/
def trigSer (x2lo x2hi : α × Bool) (odd : Bool) (eps : α) :
    Nat → Nat → (α × Bool) → (α × Bool) → (α × Bool) → (α × Bool) → Ival α
  | 0, _, _, _, _, _ => ⟨zeroDn, zeroUp, false⟩  -- not reached (the loop stops at `k = 40`)
  | fuel + 1, k, slo, shi, tlo, thi =>
    let d := if odd then (2 * k + 2) * (2 * k + 3) else (2 * k + 1) * (2 * k + 2)
    let tlo' := lo0 (divNatLo (mulL tlo x2lo) d)
    let thi' := divNatHi (mulHi thi x2hi) d
    if (4 ≤ k + 1 && thi'.2 && leC thi'.1 eps) || k + 1 ≥ 40 then
      let e := mulHi (cUp 2 0) thi'
      ivOf (subLo slo e) (addHi shi e)
    else if (k + 1) % 2 = 1 then
      trigSer x2lo x2hi odd eps fuel (k + 1) (subLo slo thi') (subHi shi tlo') tlo' thi'
    else trigSer x2lo x2hi odd eps fuel (k + 1) (addLo slo tlo') (addHi shi thi') tlo' thi'

/-- Intersection with `[-1, 1]`. -/
@[inline] def clip1 (I : Ival α) : Ival α :=
  let lo := maxLo (I.lo, I.ok) (cDn (-1) 0)
  let hi := minHi (I.hi, I.ok) (cUp 1 0)
  Ival.mkChk lo.1 hi.1 (I.ok && lo.2 && hi.2)

/-- `|x|` of a point. -/
@[inline] def absPt (x : α) : α := if le zeroDn x then x else neg x

/-- `|x| ≤ 4` is certified. -/
@[inline] def le4 (x : α) : Bool := leC (ofDyadicUp (-4) 0) x && leC x (ofDyadicDn 4 0)

/-- The enclosure `[-1, 1]`. -/
@[inline] def ivPM1 : Ival α := ivOf (cDn (-1) 0) (cUp 1 0)

/-- **`cos_pt`**: an enclosure of `cos x` at a point `|x| ≤ 4` (`[-1, 1]` otherwise). -/
def cosPt (x : α) : Ival α :=
  if leC x zeroDn && leC zeroUp x then Ival.one
  else if !le4 x then ivPM1
  else
    let ax := absPt x
    let x2lo := lo0 (mulLo (chk ax) (chk ax))
    let x2hi := mulHi (chk ax) (chk ax)
    clip1 (trigSer x2lo x2hi false (ofDyadicDn 1 60) 40 0 (cDn 1 0) (cUp 1 0) (cDn 1 0) (cUp 1 0))

/-- The sine series at a point `0 ≤ a ≤ 4`. -/
def sinSer (ax : α) : Ival α :=
  let x2lo := lo0 (mulLo (chk ax) (chk ax))
  let x2hi := mulHi (chk ax) (chk ax)
  clip1 (trigSer x2lo x2hi true (mulDn ax (ofDyadicDn 1 60)) 40 0 (chk ax) (chk ax) (chk ax) (chk ax))

/-- **`sin_pt`**: an enclosure of `sin x` at a point `|x| ≤ 4` (`[-1, 1]` otherwise); the sign
of `x` is certified. -/
def sinPt (x : α) : Ival α :=
  if leC x zeroDn && leC zeroUp x then Ival.zero
  else if !le4 x then ivPM1
  else if isNonneg x then sinSer x
  else if isNonpos x then (sinSer (neg x)).neg
  else ivPM1

/-- **`iv_cos`**: an enclosure of `cos` over `[a, b] ⊆ [-4, 4]`, `[-1, 1]` otherwise. The end
values are used where `0` (for the maximum) and `±π` (for the minimum) are certified outside
`[a, b]`. -/
def cosIv (a b : α) : Ival α :=
  if !(le4 a && le4 b) then ivPM1
  else
    let c1 := cosPt a
    let c2 := cosPt b
    let lo0' := minLB (c1.lo, c1.ok) (c2.lo, c2.ok)
    let hi0' := maxUB (c1.hi, c1.ok) (c2.hi, c2.ok)
    let hi := if ltC b zeroDn || ltC zeroUp a then hi0' else cUp 1 0
    let lo := if (ltC b (neg piH) || ltC (neg piL) a) && (ltC b piL || ltC piH a) then lo0'
      else cDn (-1) 0
    ivOf lo hi

/-- `2π` rounded down and up. -/
@[inline] def twoPiL : α := addDn piL piL
@[inline] def twoPiH : α := addUp piH piH

/-- `k (2π)` as an interval. -/
@[inline] def kTwoPi (k : Int) : Ival α := (Ival.ofInt k).mul (Ival.mkChk twoPiL twoPiH true)

/-- `(2k + 1) π` as an interval. -/
@[inline] def oddPi (k : Int) : Ival α := (Ival.ofInt (2 * k + 1)).mul (Ival.mkChk piL piH true)

/-- The integer `k ∈ {-2, …, 2}` nearest to `x/(2π)` (by comparisons with `±π`, `±3π`). -/
def nearK (x : α) : Int :=
  let p1 := piL
  let p3 := mulDn (ofDyadicDn 3 0) piL
  if le p3 x then 2 else if le p1 x then 1
  else if le x (neg p3) then -2 else if le x (neg p1) then -1 else 0

/-- **`cos_range_v`**: an enclosure of `cos` over `[a, b]` (`|a|, |b| ≤ 12`). -/
def cosRange (a b : α) : Ival α :=
  if leC twoPiL (subUp b a) ||
      !(leC (ofDyadicUp (-12) 0) a && leC b (ofDyadicDn 12 0)) then ivPM1
  else
    let endC (x : α) : Ival α :=
      let k := nearK x
      if k = 0 then cosPt x
      else
        let r := (Ival.point x).sub (kTwoPi k)
        cosIv r.lo r.hi |>.meet (ivOf (cDn (-1) 0) (cUp 1 0)) |> fun I => ⟨I.lo, I.hi, I.ok && r.ok⟩
    let c1 := endC a
    let c2 := endC b
    let lo := minLB (c1.lo, c1.ok) (c2.lo, c2.ok)
    let hi := maxUB (c1.hi, c1.ok) (c2.hi, c2.ok)
    let ks : List Int := [-2, -1, 0, 1, 2]
    -- `2kπ` (`(2k + 1)π`) is certified outside `[a, b]` for every `k` with `|2kπ| ≤ 12`
    let hiOne := !(ks.all fun k => let m := kTwoPi (α := α) k; m.ok && (ltC b m.lo || ltC m.hi a))
    let loOne := !(ks.all fun k => let m := oddPi (α := α) k; m.ok && (ltC b m.lo || ltC m.hi a))
    let hi' := if hiOne then cUp 1 0 else hi
    let lo' := if loOne then cDn (-1) 0 else lo
    clip1 (ivOf lo' hi')

/-! ## Distance ranges (`dist_range_v`) -/

/-- **`_edge_min`**: lower bound of `min_{b ∈ [blo, bhi]} (b - a ch)² + a² (1 - ch²)`. -/
def edgeMin (a blo bhi ch : α) (omc2 : α × Bool) : α × Bool :=
  let m := (Ival.point a).mul (Ival.point ch)
  let d : α × Bool :=
    if m.ok && ltC m.hi blo then lo0 (subLo (chk blo) (m.hi, m.ok))
    else if m.ok && ltC bhi m.lo then lo0 (subLo (m.lo, m.ok) (chk bhi))
    else zLo
  addL (mulL d d) (mulL (lo0 (mulLo (chk (absPt a)) (chk (absPt a)))) omc2)

/-- A lower bound of `1 - ch²` for the upper cosine bound `ch = C.hi`. -/
def omc2Of (C : Ival α) : α × Bool :=
  if C.ok then lo0 (subLo (cDn 1 0) (mulHi (chk (absPt C.hi)) (chk (absPt C.hi)))) else zLo

/-- The minimum of the four edge minima. -/
def edgeMin4 (rlo1 rhi1 rlo2 rhi2 : α) (C : Ival α) : α × Bool :=
  minLB (minLB (edgeMin rlo1 rlo2 rhi2 C.hi (omc2Of C)) (edgeMin rlo2 rlo1 rhi1 C.hi (omc2Of C)))
    (minLB (edgeMin rhi1 rlo2 rhi2 C.hi (omc2Of C)) (edgeMin rhi2 rlo1 rhi1 C.hi (omc2Of C)))

/-- An upper bound of `a² + b² - 2ab cl` for the lower cosine bound `cl = C.lo`. -/
def cornerHi (C : Ival α) (a b : α) : α × Bool :=
  let ab := (Ival.ofInt 2).mul ((Ival.point a).mul (Ival.point b))
  let t := ab.mul (Ival.point C.lo)
  subHi (addHi (mulHi (chk a) (chk a)) (mulHi (chk b) (chk b))) (t.lo, t.ok && C.ok)

/-- The maximum of the four corner values. -/
def cornerMax (rlo1 rhi1 rlo2 rhi2 : α) (C : Ival α) : α × Bool :=
  maxUB (maxUB (cornerHi C rlo1 rlo2) (cornerHi C rlo1 rhi2))
    (maxUB (cornerHi C rhi1 rlo2) (cornerHi C rhi1 rhi2))

/-- `-1 ≤ C.hi ≤ 1` is certified. -/
@[inline] def chOK (C : Ival α) : Bool :=
  C.ok && leC (ofDyadicUp (-1) 0) C.hi && leC C.hi (ofDyadicDn 1 0)

/-- **`dist_range_v`**: `(dmin, dmax)` of `|P - Q|` for `|P| ∈ [rlo1, rhi1]`, `|Q| ∈ [rlo2, rhi2]`
and an angle difference in `[dlo, dhi]`. -/
def distRange (rlo1 rhi1 rlo2 rhi2 dlo dhi : α) : (α × Bool) × (α × Bool) :=
  let C := cosRange dlo dhi
  let mn := edgeMin4 rlo1 rhi1 rlo2 rhi2 C
  let finOK := isFin rlo1 && isFin rhi1 && isFin rlo2 && isFin rhi2
  let mn' := if mn.2 && chOK C && finOK then lo0 mn else zLo
  (sqrtLo mn', sqrtHi (cornerMax rlo1 rhi1 rlo2 rhi2 C))

/-! ## Discs of a box and a piece (Lemma O4) -/

/-- `W_{r₃}(q) = (q - c - t)/κ - r₃` over an interval `Q` of `q` at the point `r₃`. -/
@[inline] def wIv (L : LevelC α) (r3 : α) (Q : Ival α) : Ival α :=
  ((Q.add L.ct).mul L.ik).sub (Ival.point r3)

/-- **`wtent_min`**: lower bound of `min_{r₃ ∈ [lo, hi]} W_{r₃}(r₃ + off) - |r₃ - r₃ᶜ|`. -/
def wtentMin (L : LevelC α) (r3lo r3hi r3c off : α) : α × Bool :=
  let w0 := wIv L r3lo ((Ival.point r3lo).add (Ival.point off))
  let v1 := subLo (w0.lo, w0.ok) (chk (subUp r3c r3lo))
  let w1 := wIv L r3hi ((Ival.point r3hi).add (Ival.point off))
  let v2 := subLo (w1.lo, w1.ok) (chk (subUp r3hi r3c))
  minLB v1 v2

/-- **`wtent_max`**: upper bound of `max_{r₃} W_{r₃}(r₃ + off) + |r₃ - r₃ᶜ|`. -/
def wtentMax (L : LevelC α) (r3lo r3hi r3c off : α) : α × Bool :=
  let w0 := wIv L r3lo ((Ival.point r3lo).add (Ival.point off))
  let v1 := addHi (w0.hi, w0.ok) (chk (subUp r3c r3lo))
  let w1 := wIv L r3hi ((Ival.point r3hi).add (Ival.point off))
  let v2 := addHi (w1.hi, w1.ok) (chk (subUp r3hi r3c))
  maxUB v1 v2

/-- A disc with a double centre: an inner disc has a radius lower bound (empty if not
certified positive), an outer one an upper bound. -/
structure Disc (α : Type) where
  cx : α
  cy : α
  R : α × Bool
  empty : Bool

/-- **`centre_pt`**: a point `(x₀, y₀)` and an upper bound of `|q e(ang) - (x₀, y₀)|` for
`q ∈ [qlo, qhi]`. -/
def centrePt (qlo qhi ang : α) : α × α × (α × Bool) :=
  let Q := Ival.mkChk qlo qhi true
  let X := Q.mul (cosPt ang)
  let Y := Q.mul (sinPt ang)
  let x0 := midDn X.lo X.hi
  let y0 := midDn Y.lo Y.hi
  let ex := maxUB (chk (subUp X.hi x0)) (chk (subUp x0 X.lo))
  let ey := maxUB (chk (subUp Y.hi y0)) (chk (subUp y0 Y.lo))
  let e2 := addHi (mulHi ex ex) (mulHi ey ey)
  (x0, y0, withFlag (X.ok && Y.ok && isFin x0 && isFin y0) (sqrtHi e2))

/-- An inner disc from a radius lower bound (empty unless certified positive). -/
@[inline] def innerDisc (cx cy : α) (R : α × Bool) : Disc α :=
  ⟨cx, cy, R, !(R.2 && pos R.1)⟩

/-- The seven discs of a box (`box_discs`): `B₂^in, B₂^out, B₃^in, B₃^out, O^out, P₁^in, P₁^out`. -/
structure BoxDiscs (α : Type) where
  b2in : Disc α
  b2out : Disc α
  b3in : Disc α
  b3out : Disc α
  oout : Disc α
  p1in : Disc α
  p1out : Disc α
  ok : Bool

/-- **`box_discs`** for the box `[r₃^lo, r₃^hi] × [s^lo, s^hi] × [φ^lo, φ^hi]`. -/
def boxDiscs (L : LevelC α) (r3lo r3hi slo shi phlo phhi : α) : BoxDiscs α :=
  let r2lo := subDn r3lo shi
  let r2hi := subUp r3hi slo
  let r3c := midDn r3lo r3hi
  let phc := midDn phlo phhi
  let hph := maxUB (chk (subUp phc phlo)) (chk (subUp phhi phc))
  let z : α := zeroDn
  -- `B₂^in`: centre `(r₃ᶜ - s^hi) e(φᶜ)`, radius `W(r₃ - s^hi)`
  let qi := (Ival.point r3c).sub (Ival.point shi)
  let b2in : Disc α :=
    if qi.ok && pos qi.lo then
      let c := centrePt qi.lo qi.hi phc
      let R := subLo (subLo (wtentMin L r3lo r3hi r3c (neg shi)) (mulHi (chk qi.hi) hph)) c.2.2
      innerDisc c.1 c.2.1 R
    else ⟨z, z, zLo, true⟩
  -- `B₂^out`: centre `(r₃ᶜ - s^lo) e(φᶜ)`, radius `W(r₃ - s^lo)` plus the arc
  let qo := (Ival.point r3c).sub (Ival.point slo)
  let co := centrePt qo.lo qo.hi phc
  let b2out : Disc α :=
    ⟨co.1, co.2.1, withFlag qo.ok (addHi (addHi (wtentMax L r3lo r3hi r3c (neg slo))
      (mulHi (chk qo.hi) hph)) co.2.2), false⟩
  let b3in := innerDisc r3c z (wtentMin L r3lo r3hi r3c z)
  let b3out : Disc α := ⟨r3c, z, wtentMax L r3lo r3hi r3c z, false⟩
  { b2in := b2in, b2out := b2out, b3in := b3in, b3out := b3out
    oout := ⟨z, z, chk r3hi, false⟩
    p1in := innerDisc z z (chk r2lo)
    p1out := ⟨z, z, chk r2hi, false⟩
    ok := pos r2lo && isFin r2hi && qo.ok && isNonneg qo.lo && leC r3lo r3c && leC r3c r3hi &&
      leC phlo phc && leC phc phhi }

/-- **`x_discs`**: centre `(x₀, y₀)` of the sweep and the radii `g_s` (inner, of `X_s`) and `g_e`
(outer, of `X_e`) for `u ∈ [u_a, u_b]`, `θ ∈ [θ_a, θ_b]`. -/
def xDiscs (L : LevelC α) (r3lo r3hi ua ub tha thb : α) : α × α × (α × Bool) × (α × Bool) :=
  let r3c := midDn r3lo r3hi
  let thc := midDn tha thb
  let hth := maxUB (chk (subUp thc tha)) (chk (subUp thb thc))
  let q := (Ival.point r3c).add (Ival.point ua)
  let c := centrePt q.lo q.hi thc
  let arc := mulHi (q.hi, q.ok) hth
  let inside := leC r3lo r3c && leC r3c r3hi && leC tha thc && leC thc thb && isNonneg q.lo
  let gs := withFlag inside (subLo (subLo (wtentMin L r3lo r3hi r3c ua) arc) c.2.2)
  let ge := withFlag inside
    (addHi (addHi (addHi (wtentMax L r3lo r3hi r3c ub) (chk (subUp ub ua))) arc) c.2.2)
  (c.1, c.2.1, gs, ge)

/-! ## Ray intervals and sector sweeps (Lemma O5) -/

/-- **`disc_rel`**: enclosures of `c - x₀` and of `p = |c - x₀|² - R²` (lower bound for an outer
disc's possible set, upper bound for an inner disc's sure set), and an upper bound of `|c - x₀|`. -/
structure DiscRel (α : Type) where
  dx : Ival α
  dy : Ival α
  plo : α × Bool
  phi : α × Bool
  nh : α × Bool

/-- `disc_rel`. -/
def discRel (D : Disc α) (x0 y0 : α) : DiscRel α :=
  let dx := (Ival.point D.cx).sub (Ival.point x0)
  let dy := (Ival.point D.cy).sub (Ival.point y0)
  let n2 := (dx.sqr).add (dy.sqr)
  let R2lo := lo0 (mulLo D.R D.R)
  let R2hi := mulHi D.R D.R
  { dx := dx, dy := dy
    plo := subLo (n2.lo, n2.ok) R2hi
    phi := subHi (n2.hi, n2.ok) R2lo
    nh := sqrtHi (n2.hi, n2.ok) }

/-- **`b_ends`**: enclosures of `b(ψ) = dx cos ψ + dy sin ψ` and `b'(ψ) = -dx sin ψ + dy cos ψ` at
the sector ends, from the enclosures `CS` of `cos ψ_k`, `sin ψ_k`. -/
def bEnds (R : DiscRel α) (CS : Array (Ival α × Ival α)) : Array (Ival α × Ival α) :=
  CS.map fun cs => ((R.dx.mul cs.1).add (R.dy.mul cs.2), (R.dy.mul cs.1).sub (R.dx.mul cs.2))

/-- **`sector_b`**: lower bound of `min b` and upper bound of `max b` over the sector
`[ψ_k, ψ_{k+1}]` (narrower than `π`, so `b` has at most one critical point there). -/
def sectorB (BE : Array (Ival α × Ival α)) (k : Nat) (nh : α × Bool) : (α × Bool) × (α × Bool) :=
  let bad : Ival α × Ival α := (⟨zeroDn, zeroUp, false⟩, ⟨zeroDn, zeroUp, false⟩)
  let e0 := BE.getD k bad
  let e1 := BE.getD (k + 1) bad
  let bmin : α × Bool :=
    if (e0.2.ok && isNonneg e0.2.lo) || (e1.2.ok && isNonpos e1.2.hi) then
      minLB (e0.1.lo, e0.1.ok) (e1.1.lo, e1.1.ok)
    else negB nh
  let bmax : α × Bool :=
    if (e0.2.ok && isNonpos e0.2.hi) || (e1.2.ok && isNonneg e1.2.lo) then
      maxUB (e0.1.hi, e0.1.ok) (e1.1.hi, e1.1.ok)
    else nh
  (bmin, bmax)

/-- A radial interval `[lo, hi]` (empty if `hi < lo`) with a flag. -/
structure RIv (α : Type) where
  lo : α
  hi : α
  ok : Bool

/-- The empty radial interval. -/
@[inline] def RIv.emp : RIv α :=
  ⟨ofDyadicUp 1 0, ofDyadicDn 0 0, isFin (ofDyadicUp 1 0 : α) && isFin (ofDyadicDn 0 0 : α)⟩

/-- **`sure_iv`**: inner enclosure of `{r ≥ 0 : r² - 2 b r + p ≤ 0}` at a lower bound `b` and an
upper bound `p` (the empty set when a sign is not certified). -/
def sureIv (b p : α × Bool) : RIv α :=
  if !(b.2 && p.2) then RIv.emp
  else if isNonpos p.1 then
    let q := lo0 (subLo (lo0 (mulLo (chk (absPt b.1)) (chk (absPt b.1)))) p)
    let rp := addLo b (lo0 (sqrtLo q))
    if rp.2 && pos rp.1 then ⟨zeroDn, rp.1, true⟩ else RIv.emp
  else if pos p.1 && pos b.1 then
    let b2 := lo0 (mulLo b b)
    if !(b2.2 && le p.1 b2.1) then RIv.emp
    else
      let q := lo0 (subLo b2 p)
      let rp := addLo b (lo0 (sqrtLo q))
      if !(rp.2 && pos rp.1) then RIv.emp
      else
        let rm := divHi p rp
        if rm.2 then ⟨rm.1, rp.1, true⟩ else RIv.emp
  else RIv.emp

/-- **`poss_iv`**: outer enclosure of `{r ≥ 0 : r² - 2 b r + p ≤ 0}` at an upper bound `b` and a
lower bound `p` (flag `false` when a bound is not valid). For `p ≤ 0` (and `p < 2^-128`) the set lies
in `[0, b + √(b² - p)]`. -/
def possIv (b p : α × Bool) : RIv α :=
  if !(b.2 && p.2) then ⟨zeroDn, zeroUp, false⟩
  else if pos p.1 then
    if isNonpos b.1 then RIv.emp
    else
      let q := subHi (mulHi b b) p
      if q.2 && ltC q.1 zeroDn then RIv.emp
      else
        let rp := addHi b (sqrtHi (maxUB q (zeroUp, true)))
        if rp.2 && pos rp.1 then
          let rm := lo0 (divLo p rp)
          ⟨rm.1, rp.1, rm.2⟩
        else ⟨zeroDn, rp.1, rp.2⟩
  else
    let q := subHi (mulHi (chk (absPt b.1)) (chk (absPt b.1))) p
    let rp := addHi b (sqrtHi (maxUB q (zeroUp, true)))
    ⟨zeroDn, rp.1, rp.2⟩

/-- `∫ r dr` over `[a, b]` (`b ≥ a ≥ 0`) rounded down or up: `(b - a)(b + a)/2`. -/
@[inline] def ringLo (a b : α) : α × Bool :=
  lo0 (mulL (cDn 1 1) (lo0 (mulL (lo0 (chk (subDn b a))) (lo0 (chk (addDn b a))))))

@[inline] def ringHi (a b : α) : α × Bool :=
  mulHi (cUp 1 1) (mulHi (chk (subUp b a)) (chk (addUp b a)))

/-- `max(x, 0)` (exact with its flag). -/
@[inline] def clamp0 (x : α × Bool) : α × Bool := maxUB x (zeroDn, true)

/-- Lower bound of `I[x, y] = ∫_{[x, y] ∩ (0, ∞)} r dr`. -/
def ringL (x y : α × Bool) : α × Bool :=
  let x' := clamp0 x
  let y' := clamp0 y
  if x'.2 && y'.2 && le x'.1 y'.1 then ringLo x'.1 y'.1 else zLo

/-- Upper bound of `I[x, y]` (`0` if `y ≤ x` is certified, `y⁺²/2` if the order is not decided). -/
def ringU (x y : α × Bool) : α × Bool :=
  let x' := clamp0 x
  let y' := clamp0 y
  if !(x'.2 && y'.2) then (zeroUp, false)
  else if le y'.1 x'.1 then zHi
  else if le x'.1 y'.1 then ringHi x'.1 y'.1
  else mulHi (cUp 1 1) (mulHi (chk y'.1) (chk y'.1))

/-- **`meas`**: `I` of `[lo, hi]` minus the union of the radial intervals `J` (at most two), by
inclusion and exclusion: `I(A) - I(A ∩ J₁) - I(A ∩ J₂) + I(A ∩ J₁ ∩ J₂)`, rounded down
(`upper = false`, `J` outer sets) or up (`upper = true`, `J` inner sets). -/
def meas (lo hi : α × Bool) (J : List (RIv α)) (upper : Bool) : α × Bool :=
  let RA (x y : α × Bool) : α × Bool := if upper then ringU x y else ringL x y
  let RB (x y : α × Bool) : α × Bool := if upper then ringL x y else ringU x y
  let sub (a b : α × Bool) : α × Bool := if upper then subHi a b else subLo a b
  let add (a b : α × Bool) : α × Bool := if upper then addHi a b else addLo a b
  let fin (a : α × Bool) : α × Bool := if upper then a else lo0 a
  match J with
  | [] => fin (RA lo hi)
  | [I] => fin (sub (RA lo hi) (RB (maxUB lo (I.lo, I.ok)) (minLB hi (I.hi, I.ok))))
  | [I1, I2] =>
    let l1 := maxUB lo (I1.lo, I1.ok)
    let h1 := minLB hi (I1.hi, I1.ok)
    let l2 := maxUB lo (I2.lo, I2.ok)
    let h2 := minLB hi (I2.hi, I2.ok)
    fin (add (sub (sub (RA lo hi) (RB l1 h1)) (RB l2 h2))
      (RA (maxUB l1 (I2.lo, I2.ok)) (minLB h1 (I2.hi, I2.ok))))
  | _ => if upper then (zeroUp, false) else zLo

/-- The sector table: angles `ψ_k` from `-π⁺` to `π⁺` (`k ≤ m`) and enclosures of `cos ψ_k`,
`sin ψ_k` (`sector_table`). -/
def sectorTable (m : Nat) : Array α × Array (Ival α × Ival α) :=
  let w := divDn (addDn piH piH) (ofDyadicUp m 0)
  let ang : Array α := (Array.range (m + 1)).map fun k =>
    if k = 0 then neg piH else if k = m then piH else addDn (neg piH) (mulDn (ofDyadicDn k 0) w)
  (ang, ang.map fun a => (cosPt a, sinPt a))

/-- The sector angles increase strictly, each sector is narrower than `3`, the second and the
last but one angle lie in `[-π, π]`, and the first and last angles are `∓π⁺` (checked once per
table). -/
def sectorOK (ang : Array α) : Bool :=
  2 ≤ ang.size &&
  ((List.range (ang.size - 1)).all fun k => ltC (ang.getD k zeroDn) (ang.getD (k + 1) zeroDn) &&
    leC (subUp (ang.getD (k + 1) zeroDn) (ang.getD k zeroDn)) (ofDyadicDn 3 0)) &&
  leC (neg piL) (ang.getD 1 zeroDn) && leC (ang.getD (ang.size - 2) zeroDn) piL &&
  leC (ang.getD 0 zeroDn) (neg piH) && leC (neg piH) (ang.getD 0 zeroDn) &&
  leC piH (ang.getD (ang.size - 1) zeroDn) && leC (ang.getD (ang.size - 1) zeroDn) piH

/-- The eleven results of `sweep_v`: shared atoms `s₂₃, s₂, s₃` (lower), `f_i` areas inside
`B(x₀, g_s)` (lower), the same inside `B(x₀, g_e)` (upper). -/
structure SweepRes (α : Type) where
  s23 : α × Bool
  s2 : α × Bool
  s3 : α × Bool
  fl : Pat4 α
  fu : Pat4 α

/-- The sure and possible radial sets of one disc in one sector. -/
structure SP (α : Type) where
  sure : RIv α
  poss : RIv α

/-- The eleven accumulators of `sweep_v`: lower bounds of the shared atoms `s₂₃, s₂, s₃` and of
the `f_i` inside `B(x₀, g_s)`, upper bounds of the `f_i` inside `B(x₀, g_e)`. -/
structure Acc (α : Type) where
  s23 : α × Bool
  s2 : α × Bool
  s3 : α × Bool
  l00 : α × Bool
  l10 : α × Bool
  l01 : α × Bool
  l11 : α × Bool
  u00 : α × Bool
  u10 : α × Bool
  u01 : α × Bool
  u11 : α × Bool

/-- The radial ends of the sure and possible sets of the seven discs in one sector. -/
structure SecSets (α : Type) where
  B2I : RIv α
  B2O : RIv α
  B3I : RIv α
  B3O : RIv α
  OO : RIv α
  P1I : RIv α
  P1O : RIv α

/-- One sector of `sweep_v`: the eleven increments (lower bounds of the shared atoms and of the
`f_i` inside `B(x₀, g_s)` when `lowOK`, upper bounds of the `f_i` inside `B(x₀, g_e)`). -/
def sweepSector (gsPos : Bool) (gs ge : α × Bool) (wl wu : α × Bool) (S : SecSets α)
    (A : Acc α) : Acc α :=
  let z : α × Bool := (zeroDn, true)
  let L (I : RIv α) : α × Bool := (I.lo, I.ok)
  let H (I : RIv α) : α × Bool := (I.hi, I.ok)
  let lowOK := gsPos && S.OO.ok && S.B2O.ok && S.B3O.ok
  let g0 : α × Bool := (gs.1, true)
  let lo5 := maxUB z (L S.P1I)
  let hi5 := minLB g0 (H S.P1I)
  let low (v : α × Bool) (lo hi : α × Bool) (J : List (RIv α)) : α × Bool :=
    if lowOK then addL v (mulL wl (meas lo hi J false)) else v
  let upOK := ge.2 && S.P1O.ok && S.B2O.ok && S.B3O.ok
  let lo6 := maxUB z (L S.P1O)
  let hi6 := minLB (ge.1, true) (H S.P1O)
  let up (v : α × Bool) (lo hi : α × Bool) (J : List (RIv α)) : α × Bool :=
    let r := addHi v (mulHi wu (meas lo hi J true))
    if upOK then r else (r.1, false)
  { s23 := low A.s23 (maxUB z (maxUB (L S.B2I) (L S.B3I))) (minLB g0 (minLB (H S.B2I) (H S.B3I)))
      [S.OO]
    s2 := low A.s2 (maxUB z (L S.B2I)) (minLB g0 (H S.B2I)) [S.B3O, S.OO]
    s3 := low A.s3 (maxUB z (L S.B3I)) (minLB g0 (H S.B3I)) [S.B2O, S.OO]
    l00 := low A.l00 lo5 hi5 [S.B2O, S.B3O]
    l10 := low A.l10 (maxUB lo5 (L S.B2I)) (minLB hi5 (H S.B2I)) [S.B3O]
    l01 := low A.l01 (maxUB lo5 (L S.B3I)) (minLB hi5 (H S.B3I)) [S.B2O]
    l11 := low A.l11 (maxUB lo5 (maxUB (L S.B2I) (L S.B3I))) (minLB hi5 (minLB (H S.B2I) (H S.B3I)))
      []
    u00 := up A.u00 lo6 hi6 [S.B2I, S.B3I]
    u10 := up A.u10 (maxUB lo6 (L S.B2O)) (minLB hi6 (H S.B2O)) [S.B3I]
    u01 := up A.u01 (maxUB lo6 (L S.B3O)) (minLB hi6 (H S.B3O)) [S.B2I]
    u11 := up A.u11 (maxUB lo6 (maxUB (L S.B2O) (L S.B3O))) (minLB hi6 (minLB (H S.B2O) (H S.B3O)))
      [] }

/-- The sure and possible sets of one disc in the sector `[ψ_q, ψ_{q+1}]` (`none`: an empty
disc). -/
def spOf (rel : Option (DiscRel α × Array (Ival α × Ival α))) (q : Nat) : SP α :=
  match rel with
  | none => ⟨RIv.emp, RIv.emp⟩
  | some (R, BE) =>
    let bb := sectorB BE q R.nh
    ⟨sureIv bb.1 R.phi, possIv bb.2 R.plo⟩

/-- `disc_rel` and `b_ends` of a disc (`none` for an empty disc). -/
def relOf (x0 y0 : α) (CS : Array (Ival α × Ival α)) (d : Disc α) :
    Option (DiscRel α × Array (Ival α × Ival α)) :=
  if d.empty then none else
    let R := discRel d x0 y0
    some (R, bEnds R CS)

/-- The relation data of a disc, as `sweep` passes it to each sector. -/
abbrev RelD (α : Type) := Option (DiscRel α × Array (Ival α × Ival α))

/-- One sector step of `sweep_v`: the sector `[ψ_q, ψ_{q+1}]` of the table `ang`. -/
def sweepStep (gsPos : Bool) (gs ge : α × Bool) (ang : Array α) (r0 r1 r2 r3 r4 r5 r6 : RelD α)
    (A : Acc α) (q : Nat) : Acc α :=
  let wl := lo0 (chk (subDn (ang.getD (q + 1) zeroDn) (ang.getD q zeroDn)))
  let wu := chk (subUp (ang.getD (q + 1) zeroDn) (ang.getD q zeroDn))
  let S : SecSets α := ⟨(spOf r0 q).sure, (spOf r1 q).poss, (spOf r2 q).sure, (spOf r3 q).poss,
    (spOf r4 q).poss, (spOf r5 q).sure, (spOf r6 q).poss⟩
  sweepSector gsPos gs ge wl wu S A

/-- The starting accumulators: zero lower and upper bounds. -/
def accInit : Acc α := ⟨zLo, zLo, zLo, zLo, zLo, zLo, zLo, zHi, zHi, zHi, zHi⟩

/-- **`sweep_v`** around `(x₀, y₀)` with the inner radius `g_s` and the outer radius `g_e`. -/
def sweep (x0 y0 : α) (gs ge : α × Bool) (D : BoxDiscs α) (ang : Array α)
    (CS : Array (Ival α × Ival α)) : SweepRes α :=
  let r0 := relOf x0 y0 CS D.b2in
  let r1 := relOf x0 y0 CS D.b2out
  let r2 := relOf x0 y0 CS D.b3in
  let r3 := relOf x0 y0 CS D.b3out
  let r4 := relOf x0 y0 CS D.oout
  let r5 := relOf x0 y0 CS D.p1in
  let r6 := relOf x0 y0 CS D.p1out
  let gsPos := gs.2 && pos gs.1
  let res := (List.range (ang.size - 1)).foldl
    (sweepStep gsPos gs ge ang r0 r1 r2 r3 r4 r5 r6) accInit
  -- the sectors cover `[-π⁺, π⁺]`: remove the doubly covered sliver from the lower bounds
  let sl := mulHi (chk (subUp piH piL)) (mulHi gs gs)
  let cut (v : α × Bool) : α × Bool := if gsPos then lo0 (subLo v sl) else v
  { s23 := cut res.s23, s2 := cut res.s2, s3 := cut res.s3
    fl := ⟨cut res.l00, cut res.l10, cut res.l01, cut res.l11⟩
    fu := ⟨res.u00, res.u10, res.u01, res.u11⟩ }

end Ovl

end Gap2

end TSPCheckL2
