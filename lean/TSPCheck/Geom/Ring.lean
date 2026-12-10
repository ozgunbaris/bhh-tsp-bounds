/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Geom.Lens

/-!
# Ring bounds

Owned by WP-N3 (BLUEPRINT.md Sections 2.4 and 4.2), written by its second part WP-N3b: the ring
bound of Lemma 6.6 (`lem:ring`, paper:928-957) as Proposition 6.7 (v), (vi) uses it
(paper:972-976, :4244-4248), over every instance of `TSPCheck.DirArith`. The code is total and
imports only core Lean; `TSPConstant/Geom/Ring.lean` proves it sound for every model
`TSPConstant.DirArithModel`.

| Function | Result |
|---|---|
| `psiHi s b lam` | upper bound `ψ̄` of `ψ(s; λ, b)` for `λ` in `lam` (flag: `s, λ > 0`) |
| `omegaIv a b w` | enclosure of `Ω = min (2π, max (2a + 2b - (a + b - w)₊, 2a, 2b))` |
| `arcThetaLo a b w` | lower bound of `θ = 2π - Ω(ψ', ψ'', ω)` from upper bounds |
| `ringLo s s' th` | lower bound `Δ̲ = ½ (s'² - s²) θ ≥ 0` from a lower bound of `θ` |
| `stripRingLo` | `Δ̲` of the ring `s < |q - v_i| ≤ s'` outside `B(v_j, b_j) ∪ B(v_k, b_k)` |

The cosine of `ψ(s; λ, b)` is `λ/(2s) + (s² - b²)/(2λs)`; interval arithmetic bounds it below by
`λ̲/(2s)` plus the second term at the end of `[λ̲, λ̄]` that the sign of `s² - b²` selects, as the
paper does (paper:4245-4247). The strips at a vertex end before the first `θ ≤ 0` (paper:974);
`arcThetaLo` gives the `θ` for that test.
-/

namespace TSPCheck

namespace Ring

open DirArith

variable {α : Type} [DirArith α]

/-- **Upper bound `ψ̄` of `ψ(s; λ, b)`** for every `λ` that `lam` encloses (Proposition 6.7 (v),
paper:4244-4248): the arccosine of a lower bound of `λ/(2s) + (s² - b²)/(2λs)`, at most `π`. The
flag also certifies `s > 0` and `λ > 0`. -/
def psiHi (s b : α) (lam : Ival α) : α × Bool :=
  let sp := Ival.point s
  let s2 := sp.add sp
  let c := (lam.div s2).add ((sp.sqr.sub (Ival.point b).sqr).div (lam.mul s2))
  let r := Elem.minHi (Elem.acosHi (c.lo, c.ok)) Elem.piHi
  (r.1, r.2 && lam.certPos && sp.certPos)

/-- The interval form of `Ω(a, b, w) = min (2π, max (2a + 2b - max (0, a + b - w), 2a, 2b))`
(Lemma 6.6). -/
def omegaIv (a b w : Ival α) : Ival α :=
  Ival.min (Lens.piIv.add Lens.piIv)
    (Ival.max (((a.add a).add (b.add b)).sub (Ival.max Ival.zero ((a.add b).sub w)))
      (Ival.max (a.add a) (b.add b)))

/-- **Lower bound of `θ = 2π - Ω(ψ', ψ'', ω)`** from upper bounds of `ψ'`, `ψ''` and `ω`
(Proposition 6.7 (v); `Ω` is nondecreasing, Lemma 6.6). -/
def arcThetaLo (a b w : α × Bool) : α × Bool :=
  let t := (Lens.piIv.add Lens.piIv).sub (omegaIv (Lens.ptIv a) (Lens.ptIv b) (Lens.ptIv w))
  (t.lo, a.2 && b.2 && w.2 && t.ok)

/-- **Lower bound `Δ̲ = ½ (s'² - s²) θ`** of the ring area (Proposition 6.7 (vi)) from a lower
bound `th` of `θ`; the flag also certifies `0 ≤ Δ̲`. -/
def ringLo (s s' : α) (th : α × Bool) : α × Bool :=
  let r := ((Ival.ofDyadic 1 1).mul ((Ival.point s').sqr.sub (Ival.point s).sqr)).mul
    (Lens.ptIv th)
  (r.lo, th.2 && r.ok && Elem.nonneg r.lo)

/-- **The ring bound of a strip** (Proposition 6.7 (v), (vi) with Lemma 6.6): `Δ̲` for the ring
`s < |q - v_i| ≤ s'` outside `B(v_j, b_j) ∪ B(v_k, b_k)`, from enclosures `lj`, `lk` of the sides
`λ_ij`, `λ_ik` and an upper bound `om` of the angle `ω_i`. -/
def stripRingLo (s s' bj bk : α) (lj lk : Ival α) (om : α × Bool) : α × Bool :=
  ringLo s s' (arcThetaLo (psiHi s bj lj) (psiHi s bk lk) om)

end Ring

end TSPCheck
