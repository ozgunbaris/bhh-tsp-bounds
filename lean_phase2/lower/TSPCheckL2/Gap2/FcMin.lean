/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.Fc
import TSPCheckL2.Gap2.Gbox

/-!
# Gap term, far tables: lower bound of `fc` over a box with the mean-value refinement

`fcMinBox L u r3lo r3hi slo shi` is `fc_min_box` of `gap2/verified_proto/vp_tables.py`:
the plain box bounds `fbl` (`fcLoBox`) and `fbh` (`fcHiBox`) of `fc = Λ(r₂, g, ρ)/(π r₂²)`,
enclosures of the partial derivatives over the box

* `∂fc/∂r₃ = (2 g g' θ_g - 2h + 2 r₂ θ_o)/(π r₂²) - 2 fc/r₂`, `g' = 1/κ - 1`,
* `∂fc/∂s = (2/r₂)(fc - θ_o/π)`,

(`θ_o`, `θ_g` the half-angles of the lens at `o` and at `x`, `h = r₂ sin θ_o` the half chord), the
choice of `pick` for a minimum in each variable, and the value
`max(fc⁻(x₃, x_s) - e₃ - e_s, fbl)` with the point bound `fc⁻(x₃, x_s) = fcLoBox` on the box
`[x₃, x₃] × [x_s, x_s]` (`fc_pt_lo`). The operations follow the order of `fc_min_box`; the
derivative enclosures are computed with `Ival` (outward rounding), with `g = (u - c - t)/κ +
(1/κ - 1) r₃` so that `r₃` enters once. When a positivity test or a flag fails the result is
`fbl`. Soundness in `TSPConstantL2/Gap2Cert/FcMinSound.lean`.
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- The upper box bound `fbh` of `fc`: `Λ⁺(r₃^{hi} - s^{lo}, g(u, r₃^{hi}), u + r₃^{lo})` over
`π (r₃^{lo} - s^{hi})²`, at most `1`. -/
def fcHiBox (L : LevelC α) (u r3lo r3hi slo shi : α) : α × Bool :=
  let g := gPt L u r3hi
  let r2l := subDn r3lo shi
  let r2h := subUp r3hi slo
  let ρ := rhoPt u r3lo
  let fl := isFin r3lo && isFin shi && isFin r2l
  let fh := isFin r3hi && isFin slo && isFin r2h
  let lh := AF.lensHiF (r2h, fh) (g.hi, g.ok) (ρ.lo, ρ.ok)
  let den := mulLo piLo (mulLo (r2l, fl) (r2l, fl))
  minHi (divHi lh den) (cUp 1 0)

/-- `r₂ = r₃ - s` over the box. -/
@[inline] def fcA (r3lo r3hi slo shi : α) : Ival α :=
  (Ival.mkChk r3lo r3hi true).sub (Ival.mkChk slo shi true)

/-- `g = (u - c - t)/κ + (1/κ - 1) r₃` over the box. -/
@[inline] def fcB (L : LevelC α) (u r3lo r3hi : α) : Ival α :=
  (((Ival.point u).add L.ct).mul L.ik).add (L.k1.mul (Ival.mkChk r3lo r3hi true))

/-- `ρ = r₃ + u` over the box. -/
@[inline] def fcD (u r3lo r3hi : α) : Ival α := (Ival.mkChk r3lo r3hi true).add (Ival.point u)

/-- `cos θ` of the lens at the centre of the disc of radius `a`:
`(ρ² + a² - b²)/(2ρa)`. -/
@[inline] def fcCos (a b d : Ival α) : Ival α :=
  ((d.sqr.add a.sqr).sub b.sqr).div (((Ival.ofInt 2).mul d).mul a)

/-- The two derivative enclosures. -/
structure FcDer (α : Type) where
  d3 : Ival α
  ds : Ival α

/-- `∂fc/∂r₃` and `∂fc/∂s` over the box, from the enclosure `F` of `fc`. -/
def fcDer (L : LevelC α) (a b d F : Ival α) : FcDer α :=
  let two : Ival α := Ival.ofInt 2
  let ta := AF.acosIvF .both (fcCos a b d)
  let tb := AF.acosIvF .both (fcCos b a d)
  let sa := (Ival.one.sub (fcCos a b d).sqr).sqrt
  let num := ((two.mul ((b.mul L.k1).mul tb)).sub (two.mul (a.mul sa))).add (two.mul (a.mul ta))
  { d3 := (num.div (Lens.piIv.mul a.sqr)).sub ((two.mul F).div a)
    ds := (two.mul (F.sub (ta.div Lens.piIv))).div a }

/-- **`fc_min_box`**: a lower bound of `fc` over the box at the radius `r₃ + u`. -/
def fcMinBox (L : LevelC α) (u r3lo r3hi slo shi : α) : α × Bool :=
  let fb := fcLoBox L u r3lo r3hi slo shi
  let fh := fcHiBox L u r3lo r3hi slo shi
  let a := fcA r3lo r3hi slo shi
  let b := fcB L u r3lo r3hi
  let d := fcD u r3lo r3hi
  let F := Ival.mkChk fb.1 fh.1 (fb.2 && fh.2)
  let D := fcDer L a b d F
  let p3 := pickA r3lo r3hi D.d3.lo D.d3.hi false
  let ps := pickA slo shi D.ds.lo D.ds.hi false
  let fp := fcLoBox L u p3.1 p3.1 ps.1 ps.1
  let v1 := subDn fp.1 p3.2.1
  let v := subDn v1 ps.2.1
  let ok := a.certPos && b.certPos && d.certPos && D.d3.ok && D.ds.ok && p3.2.2 && ps.2.2 &&
    fp.2 && isFin v1 && isFin v && leFin r3lo r3hi && leFin slo shi && isNonneg slo
  if ok then maxLo (v, true) fb else fb

end Gap2

end TSPCheckL2
