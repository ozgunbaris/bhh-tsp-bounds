/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.Area
import TSPCheck.Elem.Trig

/-!
# Gap term, far tables: lower bound of `fc` over a box

`fcLoBox L u r3lo r3hi slo shi` is the lower end `fbl` of `fc_min_box` of
`gap2/verified_proto/vp_tables.py`: `fc = Λ(r₂, g, ρ)/(π r₂²)` with `Λ` nondecreasing in the radii
and nonincreasing in the distance, `g` nondecreasing in `r₃` (`1/κ > 1`), so
`fc ≥ Λ⁻(r₃^{lo} - s^{hi}, g(u, r₃^{lo}), u + r₃^{hi}) / (π (r₃^{hi} - s^{lo})²)`.
The mean-value refinement of `fc_min_box` is not included. Soundness in
`TSPConstantL2/Gap2Cert/FcSound.lean`.
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- The naive box lower bound of `fc` at the radius `r₃ + u`. -/
def fcLoBox (L : LevelC α) (u r3lo r3hi slo shi : α) : α × Bool :=
  let g := gPt L u r3lo
  let r2l := subDn r3lo shi
  let r2h := subUp r3hi slo
  let ρh := (rhoPt u r3hi).hi
  let fl := isFin r3lo && isFin shi && isFin r2l
  let fh := isFin r3hi && isFin slo && isFin r2h
  let ll := AF.lensLoF (r2l, fl) (g.lo, g.ok) (ρh, (rhoPt u r3hi).ok)
  let den := mulHi piHi (mulHi (r2h, fh) (r2h, fh))
  maxLo (divLo ll den) zLo

end Gap2

end TSPCheckL2
