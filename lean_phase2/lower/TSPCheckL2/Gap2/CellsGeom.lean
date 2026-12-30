/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.MainCell

/-!
# G12 (v), part 1: aligned cells, the cell map and the base jets in `u`

Lean version of the cell parameters, `cell_consts`, `curve_states`, `check_structure`,
`curve_jet`, `face_jet`, `d23_compose` and `base_jets_u` of `gap2/verified_proto/vp_cells.py`,
over any `DirArith` instance.

A cell is the image `x(u)` of the unit cube under the triangular map
`r₃ = (1 - u₁) r₃a + u₁ r₃b`, `s = s_lo(r₃) + u₂ (s_hi(r₃) - s_lo(r₃))`,
`φ = p_lo + f(u₃)(p_hi - p_lo)`, `f(u₃) = f_lo + u₃ (f_hi - f_lo)`, with `s` faces
`(n/d) s*(r₃) + d₀`, `s*(r₃) = A₀ + B₀ r₃`, and `φ` faces that are constants or the curves
`φ₂* = arccos(cc₂)`, `φ₃* = arccos(cc₃)`, `cc_k = (r₂² + r₃² - w_k²)/(2 r₂ r₃)`. Its Jacobian is
`(r₃b - r₃a)(s_hi - s_lo)(p_hi - p_lo)(f_hi - f_lo)`. The base jets of `vp_main` (value, first
and pure second derivatives) are formed here in the coordinates `u` over a `u`-box, so
`MainCell.geomFromBase`, `jpartJets`, `hJets` and `l12Bounds` apply unchanged; the slot `rho`
holds `ρ · Jac`.

A `u`-box is a `MainCell.Box` whose three coordinate ranges are those of `u₁, u₂, u₃`.

The level enters through `LevelC`: `r₃* = (-c - t)/(2κ - 1) = w₀/(1 - k₁)`,
`A₀ = (-c - t)/(1 - κ) = w₀/k₁`, `B₀ = (1 - 2κ)/(1 - κ) = 1 - 1/k₁`.

Departures from Python (sound; see `RECORD_S2_cells.md`): the level constants are enclosures of
the exact reals for `κ = 27/50`; sign tests are certified (`isPos`, threshold `2⁻¹²⁸`); the
structure check also requires `r₃a < r₃b` certified; trigonometric ranges of an angle interval
whose upper end lies above `π_lo` are those of `[φ_lo, π_lo]` widened to `[φ_lo, π]`
(`cos ≥ -1`, `sin ≥ 0`, `sin(φ/2) ≤ 1`).
-/

namespace TSPCheckL2

namespace Gap2

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem
open TSPCheckL2.Gap2.MainCell

variable {α : Type} [DirArith α]

/-! ## Cell parameters -/

/-- A `φ` face: a constant (an interval enclosing an exact real) or one of the curves. -/
inductive Face (α : Type) where
  | const (lo hi : α)
  | c2
  | c3

/-- The parameters `P` of a cell (`P_*` of `vp_cells.py`). The statuses `o2, o3, p32, p23` and
the curve states `st2, st3` are `1`, `0`, `-1` (and `2` for a full curve state). -/
structure CellP (α : Type) where
  r3a : α × α
  r3b : α × α
  r3aStar : Bool
  r3bStar : Bool
  sln : Nat
  sld : Nat
  slc : α
  shn : Nat
  shd : Nat
  shc : α
  tlo : Face α
  thi : Face α
  fln : Nat
  fld : Nat
  fhn : Nat
  fhd : Nat
  aligned : Bool
  st2 : Int
  st3 : Int
  o2 : Int
  o3 : Int
  p32 : Int
  p23 : Int
  col : Nat
  row : Nat
  piece : Nat

/-- `I` is certified to be the point `0` (`Gbox.zeroIv`). -/
@[inline] def zeroCert (I : Ival α) : Bool := I.ok && isNonneg I.lo && isNonpos I.hi

/-- `r₃* = w₀/(1 - k₁)` (`r3star_iv`), exactly `0` when `ct = -c - t` is certified `0` (then
`w₀ = ct/κ = 0`; the directed quotient of a subnormal `w₀` by `1 - k₁ < 1` can fail). -/
def rStar (L : LevelC α) : Ival α :=
  if zeroCert L.ct then Ival.zero else L.w0.div (Ival.one.sub L.k1)

/-- `A₀ = w₀/k₁` of `s*(r₃) = A₀ + B₀ r₃`, exactly `0` when `ct` is certified `0`. -/
def sA0 (L : LevelC α) : Ival α := if zeroCert L.ct then Ival.zero else L.w0.div L.k1

/-- `B₀ = 1 - 1/k₁`. -/
def sB0 (L : LevelC α) : Ival α := Ival.one.sub (Ival.one.div L.k1)

/-- The rational `n/d` (`_rat`). -/
def ratIv (n : Int) (d : Nat) : Ival α :=
  if n = 0 then Ival.zero else if n = (d : Int) then Ival.one else (Ival.ofInt n).div (Ival.ofNat d)

/-- An interval from a pair of ends. -/
@[inline] def pairIv (p : α × α) : Ival α := Ival.mkChk p.1 p.2 true

/-- The interval constants of a cell (`CK` of `cell_consts`). -/
structure CK (α : Type) where
  h1 : Ival α
  a0 : Ival α
  a1 : Ival α
  b0 : Ival α
  b1 : Ival α
  sw0 : Ival α
  sw1 : Ival α
  flo : Ival α
  fhi : Ival α
  df : Ival α
  r3a : Ival α
  r3b : Ival α

/-- An `s` face `(n/d) s*(r₃) + cc = c₀ + c₁ r₃` (`_face`). -/
def faceC (L : LevelC α) (n : Int) (d : Nat) (cc : Ival α) : Ival α × Ival α :=
  let g : Ival α := ratIv n d
  ((g.mul (sA0 L)).add cc, g.mul (sB0 L))

/-- **`cell_consts`**. -/
def cellConsts (L : LevelC α) (P : CellP α) : CK α :=
  let ra := pairIv P.r3a
  let rb := pairIv P.r3b
  let fl := faceC L P.sln P.sld (Ival.point P.slc)
  let fh := faceC L P.shn P.shd (Ival.point P.shc)
  let dn : Int := (P.shn : Int) * P.sld - (P.sln : Int) * P.shd
  let sw := faceC L dn (P.shd * P.sld) Ival.zero
  let c := (Ival.point P.shc).sub (Ival.point P.slc)
  ⟨raise0 (rb.sub ra), fl.1, fl.2, fh.1, fh.2, sw.1.add c, sw.2, ratIv P.fln P.fld,
    ratIv P.fhn P.fhd, ratIv ((P.fhn : Int) * P.fld - (P.fln : Int) * P.fhd) (P.fhd * P.fld), ra, rb⟩

/-! ## The cell map at grid points -/

/-- `u = 0` certified. -/
@[inline] def isZ (u : α) : Bool := leFin u zeroDn && leFin zeroUp u

/-- `u = 1` certified. -/
@[inline] def isOne (u : α) : Bool := leFin u oneDn && leFin oneUp u

/-- `r₃` at `u₁ = u` (`r3_at`). -/
def r3At (K : CK α) (u : α) : Ival α :=
  if isZ u then K.r3a else if isOne u then K.r3b else
  ((Ival.one.sub (Ival.point u)).mul K.r3a).add ((Ival.point u).mul K.r3b)

/-- `c₀ + c₁ r₃` (`_lin`). -/
@[inline] def linK (c0 c1 R : Ival α) : Ival α := c0.add (c1.mul R)

/-- `s` at `u₂ = u` for `r₃ ∈ R` (`s_at`). -/
def sAt (K : CK α) (R : Ival α) (u : α) : Ival α :=
  if isZ u then linK K.a0 K.a1 R else if isOne u then linK K.b0 K.b1 R else
  (linK K.a0 K.a1 R).add ((Ival.point u).mul (raise0 (linK K.sw0 K.sw1 R)))

/-- `f(u₃)` (`f_at`). -/
def fAt (K : CK α) (u : α) : Ival α :=
  if isZ u then K.flo else if isOne u then K.fhi else K.flo.add ((Ival.point u).mul K.df)

/-- `w₂` over `R × S` (`w2_iv`: increasing in `r₃`, decreasing in `s`). -/
def w2Iv (L : LevelC α) (R S : Ival α) : Ival α :=
  let a := w2Pt L R.lo S.hi
  let b := w2Pt L R.hi S.lo
  Ival.mkChk a.lo b.hi (R.ok && S.ok && a.ok && b.ok)

/-- `w₃` over `R` (`w3_iv`). -/
def w3Iv (L : LevelC α) (R : Ival α) : Ival α :=
  let a := w3Pt L R.lo
  let b := w3Pt L R.hi
  Ival.mkChk a.lo b.hi (R.ok && a.ok && b.ok)

/-- `r₃` and `s` at the four corners `(u₁, u₂)` of a `u`-box (`corners`). -/
structure Corners (α : Type) where
  r0 : Ival α
  r1 : Ival α
  s00 : Ival α
  s01 : Ival α
  s10 : Ival α
  s11 : Ival α

/-- **`corners`**. -/
def corners (K : CK α) (U : Box α) : Corners α :=
  let r0 := r3At K U.r3lo
  let r1 := r3At K U.r3hi
  ⟨r0, r1, sAt K r0 U.slo, sAt K r0 U.shi, sAt K r1 U.slo, sAt K r1 U.shi⟩

/-- The hull of four intervals. -/
@[inline] def hull4 (a b c d : Ival α) : Ival α := (a.hull b).hull (c.hull d)

/-- `cw₂ w₂ + cw₃ w₃ + cr₃ r₃ + cs s` over `R × S`. -/
def linAt (L : LevelC α) (R S : Ival α) (cw2 cw3 cr3 cs : Int) : Ival α :=
  let v0 : Ival α := Ival.zero
  let v1 := if cw2 = 0 then v0 else v0.add ((Ival.ofInt cw2).mul (w2Iv L R S))
  let v2 := if cw3 = 0 then v1 else v1.add ((Ival.ofInt cw3).mul (w3Iv L R))
  let v3 := if cr3 = 0 then v2 else v2.add ((Ival.ofInt cr3).mul R)
  if cs = 0 then v3 else v3.add ((Ival.ofInt cs).mul S)

/-- **`lin_corner_range`**: a function linear in `(r₃, s)` is bilinear in `(u₁, u₂)`, so its
range over the image of the `u`-box is the hull of its four corner ranges. -/
def linCorner (L : LevelC α) (C : Corners α) (cw2 cw3 cr3 cs : Int) : Ival α :=
  hull4 (linAt L C.r0 C.s00 cw2 cw3 cr3 cs) (linAt L C.r0 C.s01 cw2 cw3 cr3 cs)
    (linAt L C.r1 C.s10 cw2 cw3 cr3 cs) (linAt L C.r1 C.s11 cw2 cw3 cr3 cs)

/-- The unit `u`-box. -/
def unitBox : Box α := ⟨zeroDn, oneUp, zeroDn, oneUp, zeroDn, oneUp⟩

/-! ## Structure -/

/-- The state of one curve from `w - s` and `r₂ + r₃ - w` (`curve_states`). -/
def curveSt (f1 f2 : Ival α) : Int :=
  if posI f1 && posI f2 then 1 else if f1.ok && isNonpos f1.hi then 0
  else if f2.ok && isNonpos f2.hi then 2 else -1

/-- **`curve_states`** over the `(r₃, s)` cell. -/
def curveStates (L : LevelC α) (K : CK α) : Int × Int :=
  let C := corners K unitBox
  (curveSt (linCorner L C 1 0 0 (-1)) (linCorner L C (-1) 0 2 (-1)),
    curveSt (linCorner L C 0 1 0 (-1)) (linCorner L C 0 (-1) 2 (-1)))

/-- Equality of two ends. -/
@[inline] def eqA (a b : α) : Bool := isFin a && isFin b && le a b && le b a

/-- **`_rank`** of a `φ` face in the order `0 < φ₂* ≤ φ₃* < π`. -/
def rankF : Face α → Int
  | .c2 => 1
  | .c3 => 2
  | .const lo hi =>
    if eqA lo zeroDn && eqA hi zeroDn then 0
    else if eqA lo (piLo : α × Bool).1 && eqA hi (piHi : α × Bool).1 then 3 else -1

/-- Integer ranges of the fractions: `0 < d < 10⁶`, `n ≤ d`. -/
@[inline] def fracOk (n d : Nat) : Bool := 0 < d && n ≤ d && d < 1000000

/-- The `p` statuses of an aligned piece from the curve states and the ranks of its faces
(`none` if the faces are not consecutive in the required way). -/
def alignedP (st2 st3 rl rh : Int) : Option (Int × Int) :=
  let p32 : Option Int :=
    if st2 = 0 then some 0 else if st2 = 2 then some 1
    else if rh = 1 then some 1 else if rl < 1 then none else some 0
  let p23 : Option Int :=
    if st3 = 0 then some 0 else if st3 = 2 then some 1
    else if rh ≤ 2 then some 1 else if rl < 2 then none else some 0
  match p32, p23 with
  | some a, some b => some (a, b)
  | _, _ => none

/-- A fallback `p` status agrees with the curve state. -/
@[inline] def fbP (v st : Int) : Bool := v = -1 || (st = 0 && v = 0) || (st = 2 && v = 1)

/-- **`check_structure`**: the count statuses written in `P` hold on the cell, the cell lies in
`s ≥ 0`, and the map is a valid cell map; every claim is certified from the symbolic faces. -/
def checkStructure (L : LevelC α) (P : CellP α) (K : CK α) : Bool :=
  let rs := rStar L
  let lo3 := L.ct.certPos
  let okO3 :=
    if P.o3 = 1 then lo3 && (P.r3bStar || (rs.ok && leFin P.r3b.2 rs.lo))
    else if P.o3 = 0 then L.ct.certNonpos || P.r3aStar || (rs.ok && leFin rs.hi P.r3a.1)
    else false
  if !okO3 then false else
  if P.r3aStar && !(rs.ok && eqA P.r3a.1 rs.lo && eqA P.r3a.2 rs.hi) then false else
  if P.r3bStar && !(rs.ok && eqA P.r3b.1 rs.lo && eqA P.r3b.2 rs.hi) then false else
  if !(leFin P.r3a.1 P.r3a.2 && leFin P.r3b.1 P.r3b.2 && ltC P.r3a.2 P.r3b.1) then false else
  if !(fracOk P.sln P.sld && fracOk P.shn P.shd) then false else
  let okO2 :=
    if P.o2 = 1 then P.o3 = 1 && eqA P.shc zeroDn
    else if P.o2 = 0 then isNonneg P.slc && (P.sln = P.sld || (P.sln = 0 && P.o3 = 0))
    else false
  if !okO2 then false else
  if !(isNonneg P.slc && (P.sln = 0 || P.o3 = 1)) then false else
  let gl := P.sln * P.shd
  let gh := P.shn * P.sld
  let okS := if gl = gh then ltC P.slc P.shc
    else if gl < gh then P.o3 = 1 && leFin P.slc P.shc else false
  if !okS then false else
  if !(fracOk P.fln P.fld && fracOk P.fhn P.fhd && P.fln * P.fhd < P.fhn * P.fld) then false else
  let st := curveStates L K
  if !(P.st2 = st.1 && P.st3 = st.2) then false else
  let okF :=
    if P.aligned then
      let rl := rankF P.tlo
      let rh := rankF P.thi
      let isC2 (F : Face α) : Bool := match F with | .c2 => true | _ => false
      let isC3 (F : Face α) : Bool := match F with | .c3 => true | _ => false
      if !(0 ≤ st.1 && 0 ≤ st.2 && 0 ≤ rl && 0 ≤ rh && rl < rh && rl != 3 && rh != 0) then false
      else if rl = 0 && 2 ≤ rh && st.1 = 1 then false
      else if rl ≤ 1 && rh = 3 && st.2 = 1 then false
      else if (isC2 P.tlo || isC2 P.thi) && st.1 != 1 then false
      else if (isC3 P.tlo || isC3 P.thi) && st.2 != 1 then false
      else match alignedP st.1 st.2 rl rh with
        | some (a, b) => P.p32 = a && P.p23 = b && !(a = 1 && b = 0)
        | none => false
    else
      match P.tlo, P.thi with
      | .const a0 a1, .const b0 b1 =>
        isNonneg a0 && leFin b1 (piHi : α × Bool).1 && ltC a1 b0 && fbP P.p32 st.1 && fbP P.p23 st.2
      | _, _ => false
  okF && !(P.o2 = 1 && P.o3 = 0)

/-! ## Jets in `u` -/

/-- Status of the base jets (`ST_OK`, `ST_UNCERT`, `ST_EMPTY`). -/
inductive St where
  | ok
  | uncert
  | empty
  deriving DecidableEq, Repr

/-- An interval that came out empty (`lo > hi`, F5). -/
@[inline] def emptyI (I : Ival α) : Bool := I.ok && !(le I.lo I.hi)

/-- The value row met with `J` (`_isect`). -/
@[inline] def isectV (o : Jet α) (J : Ival α) : Jet α :=
  ⟨if o.v.ok then o.v.meet J else J, o.g, o.h⟩

/-- `arccos` of an interval in `[-1, 1]` (decreasing). -/
def acosIv (I : Ival α) : Ival α :=
  let a := acosLo (I.hi, I.ok)
  let b := acosHi (I.lo, I.ok)
  Ival.mkChk a.1 b.1 (a.2 && b.2)

/-- A one-variable function of a jet (`_fn1`): value `v`, `f' ∈ g`, `f'' ∈ h`. -/
@[inline] def fn1 (a : Jet α) (v g h : Ival α) : Jet α :=
  jCompose 2 1 (fun _ => a) v (fun _ => g) (fun _ _ => h)

/-- `[0, π_hi]`. -/
def zeroPi : Ival α := Ival.mkChk zeroDn (piHi : α × Bool).1 (piHi : α × Bool).2

/-- **`curve_jet`**: `φ_k* = arccos(cc_k)` as a `u`-jet, from the jets of `r₂, r₃, s, w_k`;
`two` selects `k = 2`. With centre values `cen = (cc, φ*)` the value rows are met with their
mean-value forms. Returns the jet, the values of `cc` and `φ*` (centre values when `cen = none`)
and the status. -/
def curveJet (L : LevelC α) (r2 r3 w : Jet α) (two : Bool) (C : Corners α)
    (cen : Option (Ival α × Ival α)) (hw : T3 α) : (Jet α × Ival α × Ival α) × St :=
  let cw2 : Int := if two then 1 else 0
  let cw3 : Int := 1 - cw2
  let N := jSub (jAdd (jMul 2 r2 r2) (jMul 2 r3 r3)) (jMul 2 w w)
  let DN := jScale twoI (jMul 2 r2 r3)
  let CC0 := jMul 2 N (jRecip 2 DN)
  let f1 := linCorner L C cw2 cw3 0 (-1)
  let f2 := linCorner L C cw2 cw3 0 1
  let f3 := linCorner L C (-cw2) (-cw3) 2 (-1)
  let f4 := linCorner L C cw2 cw3 2 (-1)
  let bad : (Jet α × Ival α × Ival α) × St := ((jZero, badIv, badIv), St.uncert)
  if !(posI f1 && posI f3 && posI f2 && posI f4) then bad else
  let d := DN.v
  if !(posI d) then bad else
  let a := (f1.mul f2).div d
  let b := (f3.mul f4).div d
  let CC1 := isectV (isectV CC0 (Ival.one.sub a)) (b.sub Ival.one)
  let CC := match cen with | some p => jTighten CC1 p.1 hw | none => CC1
  if emptyI CC.v then ((jZero, badIv, badIv), St.empty) else
  let sn := (a.mul b).sqrt
  if !(posI sn) then bad else
  let o0 := fn1 CC (acosIv CC.v) (Ival.one.div sn).neg (CC.v.div (sn.npow 3)).neg
  let o1 := match cen with | some p => jTighten o0 p.2 hw | none => o0
  let o := isectV o1 zeroPi
  if emptyI o.v then ((jZero, badIv, badIv), St.empty) else ((o, CC.v, o1.v), St.ok)

/-- **`face_jet`**. -/
def faceJet (L : LevelC α) (r2 r3 w2 w3 : Jet α) (F : Face α) (C : Corners α)
    (cen : Option (Ival α × Ival α)) (hw : T3 α) : (Jet α × Ival α × Ival α) × St :=
  match F with
  | .const lo hi =>
    let I := Ival.mkChk lo hi true
    ((jConst I, I, I), if le lo hi then St.ok else St.empty)
  | .c2 => curveJet L r2 r3 w2 true C cen hw
  | .c3 => curveJet L r2 r3 w3 false C cen hw

/-- Trigonometric ranges over an angle interval `[lo, hi]` with `0 ≤ lo`, `hi ≤ π_hi`, for angles
in `[0, π]`: `cos`, `sin`, `sin(φ/2)`, `sin²(φ/2)` and the series data. When `hi > π_lo` the
ranges of `[lo, π_lo]` are widened to `[lo, π]`. -/
structure TrigR (α : Type) where
  C : Ival α
  S : Ival α
  hs : Ival α
  sg : Ival α
  top : Bool
  hi1 : α
  T : SC2 α

/-- **`TrigR`** of `[lo, hi]`. -/
def trigR (lo hi : α) : TrigR α :=
  let top := !(le hi (piLo : α × Bool).1 && (piLo : α × Bool).2)
  let hi1 := if top then (piLo : α × Bool).1 else hi
  let T := sc2 lo hi1
  let C0 := cosIvP lo hi1 T
  let S0 := sinIvP lo hi1 T
  let hs0 := sinHalfIvP lo hi1 T
  let sg0 := sigRangeP lo hi1 T
  if !top then ⟨C0, S0, hs0, sg0, false, hi1, T⟩ else
  let m := minChk S0.lo zeroDn
  -- `sin` on `[lo, π]`: the upper end of `[lo, π_lo]` is valid when that interval does not end
  -- below `π/2` (never the case for `Float`, where `π_lo > π/2`); otherwise `1`
  let sh := if inPi lo hi1 && leFin hi1 (piHalfLo : α × Bool).1 && (piHalfLo : α × Bool).2 then oneUp
    else S0.hi
  ⟨Ival.mkChk (neg oneUp) C0.hi C0.ok, Ival.mkChk m.1 sh (S0.ok && m.2),
    Ival.mkChk hs0.lo oneUp hs0.ok, Ival.mkChk sg0.lo oneUp sg0.ok, true, hi1, T⟩

/-- `d₂₃²` over the hull box `B` (`d23sq_range`), with the widening of `trigR` at `φ = π`:
`d₂₃² ≤ s² + 4 r₃ max(r₃ - s, 0)` there. -/
def d23sqU (B : Box α) (R : TrigR α) : Ival α :=
  let d0 := d23sqRangeP { B with phhi := R.hi1 } R.T
  if !R.top then d0 else
  let hiAt (s : α) : Ival α :=
    let a0 := (Ival.point B.r3hi).sub (Ival.point s)
    let a := if a0.ok && le a0.lo zeroDn then Ival.mkChk zeroDn a0.hi a0.ok else a0
    ((Ival.point s).sqr).add (a.mul ((Ival.ofInt 4).mul (Ival.point B.r3hi)))
  let h0 := hiAt B.slo
  let h1 := hiAt B.shi
  let m := maxChk h0.hi h1.hi
  Ival.mkChk d0.lo m.1 (d0.ok && h0.ok && h1.ok && m.2)

/-- **`d23_compose`**: the jet of `d₂₃ = √(s² + 4r₂r₃ sin²(φ/2))` through `x(u)`, from the
`(r₃, s, φ)` gradient (capped as in `base_jets`) and the full Hessian over the hull of the
`u`-box; `false` if the range of `s` clamped at `0` or a capped gradient row is empty. The
derivative rows are certified only when `d₂₃ > 0` on the hull is certified. -/
def d23U (r3 s ph r2 : Jet α) : Jet α × Bool :=
  -- the ranges below are read from the ends of `r₃, s, φ`: no claim without valid value rows
  if !(r3.v.ok && s.v.ok && ph.v.ok) then (⟨badIv, bad3, bad3⟩, true) else
  let s0 := if s.v.ok && le s.v.lo zeroDn then zeroDn else s.v.lo
  -- the claims hold where `0 ≤ s ≤ r₃`: `r₃ ≥ 0` and `s ≤ r₃_hi` may be used on the hull box
  let r0 := if isNonneg r3.v.lo then r3.v.lo else zeroDn
  let s1 := if le s.v.hi r3.v.hi then s.v.hi else r3.v.hi
  if !(le s0 s1) then (jZero, false) else
  let B : Box α := ⟨r0, r3.v.hi, s0, s1, ph.v.lo, ph.v.hi⟩
  let R := trigR ph.v.lo ph.v.hi
  let d := (d23sqU B R).sqrt
  let R3 := r3.v
  let r2v := r2.v
  let sv := Ival.mkChk s0 s1 s.v.ok
  let g : T3 (Ival α) := ⟨d23G0 r2v R3 R.sg R.hs d, d23G1 sv R3 R.sg d, d23G2 r2v R3 R.S d⟩
  if posI r2v && (emptyI g.x || emptyI g.y || emptyI g.z) then (jZero, false) else
  let Dh : Fin 3 → Fin 3 → Ival α := fun i j =>
    match i, j with
    | 0, 0 => (Ival.ofInt 4).mul R.sg
    | 1, 1 => Ival.one
    | 2, 2 => (r2v.mul R3).mul R.C
    | 0, 1 | 1, 0 => (twoI.mul R.sg).neg
    | 0, 2 | 2, 0 => (r2v.add R3).mul R.S
    | 1, 2 | 2, 1 => (R3.mul R.S).neg
  let H : Fin 3 → Fin 3 → Ival α := fun i j => divZ ((Dh i j).sub ((g.get i).mul (g.get j))) d
  let Y : Fin 3 → Jet α := fun k => match k with | 0 => r3 | 1 => s | 2 => ph
  if d.ok && isPos d.lo then (jCompose 2 3 Y d (fun k => g.get k) H, true)
  else (⟨d, bad3, bad3⟩, true)

/-- The centre values of the face quantities (`Bc`): `cc` and `φ*` of the two faces, the face
difference and `φ`. -/
structure BC (α : Type) where
  ccl : Ival α
  pl : Ival α
  cch : Ival α
  ph : Ival α
  pw : Ival α
  phi : Ival α

/-- The base jets of a `u`-box with the face jets and the centre values. -/
structure BaseU (α : Type) where
  b : Base α
  fl : Jet α
  fh : Jet α
  bc : BC α

/-- The empty `BaseU` (never read when the status is not `ok`). -/
def BaseU.dummy : BaseU α :=
  ⟨⟨jZero, jZero, jZero, jZero, jZero, jZero, jZero, jZero, jZero, jZero, jZero, jZero⟩, jZero,
    jZero, ⟨badIv, badIv, badIv, badIv, badIv, badIv⟩⟩

/-- `j_tighten` with an optional centre. -/
@[inline] def tightO (o : Jet α) (c : Option (Ival α)) (hw : T3 α) : Jet α :=
  match c with
  | some v => jTighten o v hw
  | none => o

/-- **`base_jets_u`** over the `u`-box `U`: `r₃, s, φ, r₂, w₂, w₃, cos φ, sin φ, p₂, d₂₃` and
`ρ · Jac` as `u`-jets of order 2. With `cen = some Bc` the face quantities are met with their
mean-value forms around the centre values (`hw` the half-widths of `U`); with `cen = none` the
centre values are returned in `bc`. -/
def baseJetsU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (cen : Option (BC α))
    (hw : T3 α) : BaseU α × St :=
  let C := corners K U
  if emptyI C.r0 || emptyI C.r1 || emptyI C.s00 || emptyI C.s01 || emptyI C.s10 || emptyI C.s11
  then (BaseU.dummy, St.empty) else
  let r3 : Jet α := ⟨Ival.mkChk C.r0.lo C.r1.hi (C.r0.ok && C.r1.ok), ⟨K.h1, Ival.zero, Ival.zero⟩,
    zero3⟩
  let gl (u : α) : Ival α := ((Ival.one.sub (Ival.point u)).mul K.a1).add ((Ival.point u).mul K.b1)
  let sw := raise0 (linK K.sw0 K.sw1 r3.v)
  let s : Jet α := ⟨hull4 C.s00 C.s01 C.s10 C.s11, ⟨((gl U.slo).hull (gl U.shi)).mul K.h1, sw,
    Ival.zero⟩, zero3⟩
  let r2j := jSub r3 s
  let r2 : Jet α := ⟨hull4 (C.r0.sub C.s00) (C.r0.sub C.s01) (C.r1.sub C.s10) (C.r1.sub C.s11),
    r2j.g, r2j.h⟩
  let w2 : Jet α := ⟨hull4 (w2Iv L C.r0 C.s00) (w2Iv L C.r0 C.s01) (w2Iv L C.r1 C.s10)
    (w2Iv L C.r1 C.s11), T3.ofFn fun i => (L.k1.mul (r3.g.get i)).sub (L.ik.mul (s.g.get i)),
    zero3⟩
  let w3 : Jet α := ⟨w3Iv L r3.v, T3.ofFn fun i => L.k1.mul (r3.g.get i), zero3⟩
  let FLr := faceJet L r2 r3 w2 w3 P.tlo C (cen.map fun c => (c.ccl, c.pl)) hw
  if FLr.2 != St.ok then (BaseU.dummy, FLr.2) else
  let FHr := faceJet L r2 r3 w2 w3 P.thi C (cen.map fun c => (c.cch, c.ph)) hw
  if FHr.2 != St.ok then (BaseU.dummy, FHr.2) else
  let FL := FLr.1.1
  let FH := FHr.1.1
  let PW0 := jSub FH FL
  let PW := tightO ⟨raise0 PW0.v, PW0.g, PW0.h⟩ (cen.map (·.pw)) hw
  if emptyI PW.v then (BaseU.dummy, St.empty) else
  let F3 : Jet α := ⟨Ival.mkChk (fAt K U.phlo).lo (fAt K U.phhi).hi
    ((fAt K U.phlo).ok && (fAt K U.phhi).ok), ⟨Ival.zero, Ival.zero, K.df⟩, zero3⟩
  let PH0 := jAdd FL (jMul 2 F3 PW)
  let PH1 := tightO PH0 (cen.map (·.phi)) hw
  let ph := isectV PH1 zeroPi
  if emptyI ph.v then (BaseU.dummy, St.empty) else
  -- `trigR` and `d23U` read the ends of `φ`: no claim without a valid value row
  if !ph.v.ok then (BaseU.dummy, St.uncert) else
  let R := trigR ph.v.lo ph.v.hi
  let co := fn1 ph R.C R.S.neg R.C.neg
  let si := fn1 ph R.S R.C R.S.neg
  let p2x := jMul 2 r2 co
  let p2y := jMul 2 r2 si
  let dj := d23U r3 s ph r2
  if !dj.2 then (BaseU.dummy, St.empty) else
  -- ρ = 4π² r₃ r₂³ e^{-π r₃²}
  let x := piI.mul r3.v.sqr
  let e := expNegIv x
  let y := ((twoI.mul piI).mul r3.v).mul e
  let z := ((((Ival.ofInt 4).mul piI).mul x).sub (twoI.mul piI)).mul e
  let E := fn1 r3 e y.neg z
  let RHO := jScale fourPi2 (jMul 2 (jMul 2 (jMul 2 (jMul 2 r2 r2) r2) r3) E)
  -- Jacobian (r₃b - r₃a)(s_hi - s_lo)(p_hi - p_lo)(f_hi - f_lo)
  let SWJ : Jet α := ⟨sw, ⟨K.sw1.mul K.h1, Ival.zero, Ival.zero⟩, zero3⟩
  let JAC0 := jScale (K.h1.mul K.df) (jMul 2 SWJ PW)
  let JAC : Jet α := ⟨raise0 JAC0.v, JAC0.g, JAC0.h⟩
  if emptyI JAC.v then (BaseU.dummy, St.empty) else
  let rho0 := jMul 2 RHO JAC
  let rho : Jet α := ⟨raise0 rho0.v, rho0.g, rho0.h⟩
  let bc : BC α := ⟨FLr.1.2.1, FLr.1.2.2, FHr.1.2.1, FHr.1.2.2, PW.v, PH1.v⟩
  (⟨⟨r3, s, ph, r2, w2, w3, co, si, p2x, p2y, dj.1, rho⟩, FL, FH, bc⟩, St.ok)

end Cells

end Gap2

end TSPCheckL2
