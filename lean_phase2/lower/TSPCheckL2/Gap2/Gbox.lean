/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.Interval
import TSPCheck.Elem.Trig
import TSPCheckL2.Gap2.AtanFast

/-!
# Gap term, far tables: enclosure of `γ` over a box and arc half-widths

Lean version of `gbox`, `ha_minus`, `ha_plus` of `gap2/verified_proto/vp_tables.py`, over any
`DirArith` instance. The soundness theorems are in `TSPConstantL2/Gap2Cert/GboxSound.lean`.

`gboxIv P Q R r3lo r3hi slo shi` encloses `γ = (ρ² + r² - R²)/(2ρr)` over the box
`r₃ ∈ [r3lo, r3hi]`, `s ∈ [slo, shi]` for the affine forms `ρ = P(r₃, s)`, `r = Q(r₃, s)`,
`R = R(r₃, s)` with interval coefficients: the box enclosure of `γ` is intersected with the value
at the point chosen by `pickA` (the rule of `pick`) plus the mean-value error.
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith

variable {α : Type} [DirArith α]

/-- An affine form `c₀ + c₁ r₃ + c₂ s` with interval coefficients. -/
structure AffIv (α : Type) where
  c0 : Ival α
  c1 : Ival α
  c2 : Ival α

/-- The interval value of an affine form on intervals of `r₃` and `s`. -/
def AffIv.eval (A : AffIv α) (r3 s : Ival α) : Ival α :=
  (A.c0.add (A.c1.mul r3)).add (A.c2.mul s)

/-- `γ = (ρ² + r² - R²)/(2ρr)` on intervals (`gam_iv`). -/
def gamIv (ρ r R : Ival α) : Ival α :=
  ((ρ.sqr.add r.sqr).sub R.sqr).div ((Ival.ofInt 2).mul (ρ.mul r))

/-- `(ρρₓ + r rₓ - R Rₓ)/(ρ r) - γ (ρₓ/ρ + rₓ/r)` on intervals (`dgam`). -/
def dgamIv (ρ r R γ px qx Rx : Ival α) : Ival α :=
  ((((ρ.mul px).add (r.mul qx)).sub (R.mul Rx)).div (ρ.mul r)).sub
    (γ.mul ((px.div ρ).add (qx.div r)))

/-- `I` is certified to be the point `0`: valid, `0 ≤ lo` and `hi ≤ 0`. -/
def zeroIv (I : Ival α) : Bool := I.ok && isNonneg I.lo && isNonpos I.hi

/-- `I · c`, exactly `0` when `c` is certified `0`. -/
def mulZ (I c : Ival α) : Ival α := if zeroIv c then Ival.zero else I.mul c

/-- `c / I`, exactly `0` when `c` is certified `0`. -/
def divZ (c I : Ival α) : Ival α := if zeroIv c then Ival.zero else c.div I

/-- `dgamIv` with exact zeros for the terms of the coefficients certified `0`, and the value `0`
when all three are (the case `sdep = False` of `gbox`). The rounded products `ρ·0` and the
directed quotients `0/ρ` are the smallest subnormals of either sign, and `FloatDir.divDn` of such
a value by a number below `1` gives up after `tries` candidates; this cleared the flag of
`gboxIv` for the families about `p₃` (`ds`) and for every bonus family (`d3`, `ρ = a`). -/
def dgamIvZ (ρ r R γ px qx Rx : Ival α) : Ival α :=
  if zeroIv px && zeroIv qx && zeroIv Rx then Ival.zero
  else ((((mulZ ρ px).add (mulZ r qx)).sub (mulZ R Rx)).div (ρ.mul r)).sub
    (γ.mul ((divZ px ρ).add (divZ qx r)))

/-- `pick`: the point and the error for a maximum (`wantMax`) or a minimum over `[lo, hi]` of a
function with derivative in `[dl, dh]`, with a flag. -/
def pickA (lo hi dl dh : α) (wantMax : Bool) : α × α × Bool :=
  if isNonneg dl then ((if wantMax then hi else lo), zeroUp, isFin (zeroUp : α))
  else if isNonpos dh then ((if wantMax then lo else hi), zeroUp, isFin (zeroUp : α))
  else
    let m := mulDn (ofDyadicDn 1 1) (addDn lo hi)
    let hw := maxChk (subUp m lo) (subUp hi m)
    let dm := maxChk dh (neg dl)
    let e := mulUp dm.1 hw.1
    (m, e, isFin dl && isFin dh && leFin lo m && leFin m hi && hw.2 && dm.2 && isNonneg e)

/-- The result of `gboxIv`: lower and upper bounds of `γ` and a lower bound of `R` over the box. -/
structure GboxRes (α : Type) where
  gmin : α
  gmax : α
  Rmin : α
  ok : Bool

/-- **`gbox`.** -/
def gboxIv (P Q R : AffIv α) (r3lo r3hi slo shi : α) : GboxRes α :=
  let r3 := Ival.mkChk r3lo r3hi true
  let s := Ival.mkChk slo shi true
  let ρ := P.eval r3 s
  let r := Q.eval r3 s
  let Rv := R.eval r3 s
  let g := gamIv ρ r Rv
  let d3 := dgamIvZ ρ r Rv g P.c1 Q.c1 R.c1
  let ds := dgamIvZ ρ r Rv g P.c2 Q.c2 R.c2
  let a3 := pickA r3lo r3hi d3.lo d3.hi true
  let as := pickA slo shi ds.lo ds.hi true
  let gM := gamIv (P.eval (Ival.point a3.1) (Ival.point as.1))
    (Q.eval (Ival.point a3.1) (Ival.point as.1)) (R.eval (Ival.point a3.1) (Ival.point as.1))
  let b3 := pickA r3lo r3hi d3.lo d3.hi false
  let bs := pickA slo shi ds.lo ds.hi false
  let gm := gamIv (P.eval (Ival.point b3.1) (Ival.point bs.1))
    (Q.eval (Ival.point b3.1) (Ival.point bs.1)) (R.eval (Ival.point b3.1) (Ival.point bs.1))
  let hiM := minChk (addUp (addUp gM.hi a3.2.1) as.2.1) g.hi
  let loM := maxChk (subDn (subDn gm.lo b3.2.1) bs.2.1) g.lo
  ⟨loM.1, hiM.1, Rv.lo,
    leFin r3lo r3hi && leFin slo shi && Ival.certPos ρ && Ival.certPos r && g.ok && Rv.ok &&
      d3.ok && ds.ok && a3.2.2 && as.2.2 && b3.2.2 && bs.2.2 && gM.ok && gm.ok &&
      isFin (addUp (addUp gM.hi a3.2.1) as.2.1) && isFin (addUp gM.hi a3.2.1) &&
      isFin (subDn (subDn gm.lo b3.2.1) bs.2.1) && isFin (subDn gm.lo b3.2.1) && hiM.2 && loM.2⟩

/-- A half-width bound of an arc: no arc, the whole circle, or a value. -/
inductive Hw (α : Type) where
  | empty : Hw α
  | full : Hw α
  | w : α → Hw α

/-- `ha_minus`: a lower bound of the half-angle of a sure arc from an upper bound `gmax` of `γ`
and a lower bound `Rmin` of the radius (empty if the radius may be negative or `γ` may exceed
`1`). -/
def haMinus (gmax Rmin : α) : Hw α :=
  if !isNonneg Rmin then .empty
  else if Elem.leC gmax (ofDyadicDn (-1) 0) then .full
  else if Elem.acosArgOk gmax then
    let a := AF.acosLoF (gmax, true)
    if a.2 && isNonneg a.1 then .w a.1 else .empty
  else .empty

/-- `ha_plus`: an upper bound of the half-angle of a possible arc from a lower bound `gmin` of
`γ` (empty when `γ > 1` everywhere). -/
def haPlus (gmin : α) : Hw α :=
  if isPos (subDn gmin (ofDyadicUp 1 0)) && isFin (subDn gmin (ofDyadicUp 1 0)) &&
      isFin (ofDyadicUp (α := α) 1 0) && isFin gmin then .empty
  else if Elem.leC gmin (ofDyadicDn (-1) 0) then .full
  else
    let a := AF.acosHiF (gmin, isFin gmin)
    if a.2 then .w a.1 else .full

end Gap2

end TSPCheckL2
