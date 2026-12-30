/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.FarTab

/-!
# Gap term, far tables: the tail `τ` (`tail_tau` of `gap2/verified_proto/vp_tables.py`)

`τ ≥ ∫_{|x| > r₃ + u_max, x ∉ R₂ ∪ R₃} Q(k₀, A_x) dx` for every configuration of a box (all `φ`).
The far points outside `R₂` end at `u_R` where `R₂` covers the circle `|x| = r₃ + u_R`
(`tailCov`); between `u_max` and `u_R` the checker adds `Q(k⁻, A⁻) · 2π(u_b - u)(r₃^{hi} + (u + u_b)/2)`
over steps of length `2⁻⁷` (`u < 2`) and `2⁻⁵`, with `A⁻ = A(r₃^{lo}, u)` and the sure counts of
`o, p₂, p₃ ∈ X` at `(r₃^{hi}, s^{lo}, u)`; it stops early when the rest up to `u_R`, bounded with
the same constant, is below `2⁻⁴⁰`. The Python code uses steps `0.01` and `0.05` and stops below
`10⁻¹⁸`. Soundness in `TSPConstantL2/Gap2Cert/TailSound.lean`.
-/

namespace TSPCheckL2

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-- `R₂` covers `|x| = r₃ + u_R` on the box: `u_R (1/κ - 1) + s (1/κ + 1) - 2 r₃ ≥ 0` at
`(r₃^{hi}, s^{lo})`. -/
def tailCov (L : LevelC α) (B : Box α) (uR : α) : Bool :=
  ((((Ival.point uR).mul L.k1).add ((Ival.point B.slo).mul (L.k1.add (Ival.ofInt 2)))).sub
    ((Ival.point B.r3hi).mul (Ival.ofInt 2))).certNonneg

/-- The candidate `u_R = (2 r₃^{hi} - s^{lo}(1/κ + 1))/(1/κ - 1) + 2⁻³⁰` (checked by `tailCov`). -/
def tailUR (L : LevelC α) (B : Box α) : α :=
  let N := ((Ival.point B.r3hi).mul (Ival.ofInt 2)).sub
    ((Ival.point B.slo).mul (L.k1.add (Ival.ofInt 2)))
  addUp (N.div L.k1).hi (ofDyadicUp 1 30)

/-- The test value `g - ρ` at `(r₃^{hi}, u)`. -/
def tailG (L : LevelC α) (B : Box α) (u : α) : Ival α := (gPt L u B.r3hi).sub (rhoPt u B.r3hi)

/-- The sure count `k⁻ = [o ∈ X] + [p₂ ∈ X] + [p₃ ∈ X]` for `|x| ≥ r₃ + u` on the box. -/
def tailK (L : LevelC α) (B : Box α) (u : α) : Nat :=
  (tailG L B u).certNonneg.toNat +
    ((tailG L B u).sub ((Ival.point B.r3hi).sub (Ival.point B.slo))).certNonneg.toNat +
    ((tailG L B u).sub (Ival.point B.r3hi)).certNonneg.toNat

/-- Upper bound `qUp(A⁻, k⁻)` of `Q(k₀, A_x)` for `|x| ≥ r₃ + u` on the box. -/
def tailQAt (L : LevelC α) (B : Box α) (u : α) : α × Bool :=
  withFlag (areaLo (aLo L u B.r3lo)).2 (qUp (areaLo (aLo L u B.r3lo)).1 (tailK L B u))

/-- `2π (u_b - u)(r₃^{hi} + (u + u_b)/2)` rounded up. -/
def tailFac (B : Box α) (u ub : α) : α × Bool :=
  mulHi (mulHi (mulHi (cUp 2 0) piHi) (subHi (chk ub) (chk u)))
    (addHi (chk B.r3hi) (mulHi (cUp 1 1) (addHi (chk u) (chk ub))))

/-- `τ + f q` rounded up, with its flag. -/
def tailAdd (tau : α) (f q : α × Bool) : α × Bool :=
  let m := mulUp f.1 q.1
  let s := addUp tau m
  (s, f.2 && q.2 && isFin tau && isFin f.1 && isFin q.1 && isFin m && isFin s)

/-- The step length at `u`. -/
def tailLen (u : α) : α := if leFin (ofDyadicDn 2 0) u then ofDyadicDn 1 5 else ofDyadicDn 1 7

/-- The end `min(u + len, u_R)` of the step from `u`. -/
def tailUb (uR u : α) : α := if leFin uR (addUp u (tailLen u)) then uR else addUp u (tailLen u)

/-- One step `[u, u_b]` with the constant `q`, then the early stop or the next steps `rec`. -/
def tailNext (B : Box α) (uR : α) (rec : α → α → α × Bool) (u tau ub : α) (q : α × Bool) :
    α × Bool :=
  let t1 := tailAdd tau (tailFac B u ub) q
  let ok := t1.2 && leFin u ub && leFin ub uR && isNonneg u
  let rq := mulHi (tailFac B ub uR) q
  if rq.2 && leFin rq.1 remTol then
    let t2 := tailAdd t1.1 (tailFac B ub uR) q
    (t2.1, ok && t2.2)
  else
    let r := rec ub t1.1
    (r.1, ok && r.2)

/-- The loop of `tail_tau` from `u` with the sum `τ`, at most `n` steps. -/
def tailLoop (L : LevelC α) (B : Box α) (uR : α) : Nat → α → α → α × Bool
  | 0, _, tau => (tau, false)
  | n + 1, u, tau =>
    if leFin uR u then (tau, isFin tau)
    else tailNext B uR (tailLoop L B uR n) u tau (tailUb uR u) (tailQAt L B u)

/-- **`tail_tau`**: the tail bound of a box at `U = u_max`, with its flag. -/
def tailTau (L : LevelC α) (B : Box α) (umax : α) : α × Bool :=
  let uR := tailUR L B
  let r := tailLoop L B uR 100000 umax (ofDyadicUp 0 0)
  (r.1, r.2 && tailCov L B uR && isNonneg umax && isFin (ofDyadicUp (α := α) 0 0))

end Gap2

end TSPCheckL2
