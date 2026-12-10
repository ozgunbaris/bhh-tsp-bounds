/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem

/-!
# Lens areas

Owned by WP-N3 (BLUEPRINT.md Sections 2.4 and 4.2), written by its first part WP-N3a:
enclosures in both directions of the lens area `Λ(S, T, R)`, the area of `B(o, S) ∩ B(u, T)` for
`|u| = R` (the frozen `TSPConstant.lens`), by the method of Appendix A of the paper, paragraph
"Intersection of two disks" (paper:4000-4015), over every instance of `TSPCheck.DirArith`. The
code is total and imports only core Lean; `TSPConstant/Geom/Lens.lean` proves every enclosure for
every model `TSPConstant.DirArithModel`.

`lensSide k s t ρ` (and `lensIv s t ρ`, its form with both ends) takes intervals `s`, `t`, `ρ` of
WP-N1 and follows paper:4012-4015:

1. `Λ = 0` when the data prove `S ≤ 0` or `T ≤ 0` (a disk with radius at most `0` has area `0`),
   or `|R| ≥ S + T`; `Λ = π min(S, T)²` when they prove `S, T ≥ 0` and `|R| ≤ |S - T|`;
2. otherwise, when they prove `S, T, |R| > 0`, the formula (A.1) by interval arithmetic: the
   arccosine of WP-N2a (`Elem.acosLo`, `Elem.acosHi`) needs no restriction of its argument to
   `[-1, 1]`, because `Real.arccos` restricts it, and the factors `S + T - R`, `R + S - T`,
   `R - S + T` under the root are restricted to nonnegative values (`Ival.max` with `0`); the
   result is then intersected with `[0, π min(S, T)²]`;
3. in every other case the enclosure `[0, π min(S, T)²]` (`capIv`).

The parameter `k : Side` names the ends that the caller needs: with `Side.lo` only the lower ends
of the two arccosines are computed (their upper ends are `π`), with `Side.hi` only the upper ends
(the lower ends are `0`), and with `Side.both` both. The result is a valid enclosure for every
`k`; the end that `k` does not ask for may be loose. A one-sided call evaluates two arccosines
instead of four.

The one-sided forms take bounds `(v, ok) : α × Bool` in the sense of WP-N2a
(`TSPCheck/Elem/Basic.lean`) and use the monotonicity of the areas (paper:699-700) at the point
of the bounds:

| Function | Bound of `S` | Bound of `T` | Bound of `R` | Result |
|---|---|---|---|---|
| `lensLo` | lower | lower | upper, `R ≥ 0` | lower bound of `Λ(S, T, R)` |
| `lensHi` | upper | upper | lower | upper bound of `Λ(S, T, R)` |
| `diffLo` | lower, `S ≥ 0` | upper | lower | lower bound of `π S² - Λ`, at least `0` |
| `diffHi` | upper, `S ≥ 0` | lower | upper, `R ≥ 0` | upper bound of `π S² - Λ` |
| `unionLo` | lower, `S ≥ 0` | lower, `T ≥ 0` | lower | lower bound of `π S² + π T² - Λ`, `≥ 0` |
| `unionHi` | upper, `S ≥ 0` | upper, `T ≥ 0` | upper, `R ≥ 0` | upper bound of `π S² + π T² - Λ` |

Here `π S² - Λ(S, T, R)` is the area of `B(o, S) \ B(u, T)` and `π S² + π T² - Λ(S, T, R)`
the area of `B(o, S) ∪ B(u, T)`. A negative lower bound of `S`, `T` or `R` is replaced by `0`
where the monotonicity needs it. The three means of Proposition 5.3 at the corners of a cell
(paper:677, :681) have the lower bounds `lensLo s⁻ t⁻ ρ_i` for `A₁₂`, `diffLo s⁻ t⁺ ρ_{i-1}` for
`A₁` and `diffLo t⁻ s⁺ ρ_{i-1}` for `A₂` (with `Λ(s, t, ρ) = Λ(t, s, ρ)`).

A file should not open the namespaces `TSPCheck.Elem` and `TSPCheck.Ival` together (WP-N2a); this
module writes `Elem.` and `Ival.` in front of their names.
-/

namespace TSPCheck

namespace Lens

open DirArith

/-- The ends of an enclosure that a caller needs: the lower end (`lo`), the upper end (`hi`) or
both (`both`). An end that is not asked for may be a trivial bound. -/
inductive Side where
  | lo
  | hi
  | both
  deriving Repr, DecidableEq, Inhabited

variable {α : Type} [DirArith α]

/-- The enclosure `[piLo, piHi]` of `π` (WP-N2a's bounds at 64 binary digits). -/
@[inline] def piIv : Ival α :=
  let l : α × Bool := Elem.piLo
  let h : α × Bool := Elem.piHi
  Ival.mkChk l.1 h.1 (l.2 && h.2)

/-- The enclosure of `arccos x` from an enclosure `c` of `x`, with the ends that `k` asks for:
WP-N2a's `acosLo` at the upper end of `c` gives the lower end and `acosHi` at the lower end of `c`
the upper end (the arccosine is nonincreasing); an end that `k` does not ask for is `0` or `π`. -/
def acosIv (k : Side) (c : Ival α) : Ival α :=
  match k with
  | .lo =>
    let l := Elem.acosLo (c.hi, c.ok)
    let h : α × Bool := Elem.piHi
    Ival.mkChk l.1 h.1 (l.2 && h.2)
  | .hi =>
    let l : α × Bool := Elem.zLo
    let h := Elem.acosHi (c.lo, c.ok)
    Ival.mkChk l.1 h.1 (l.2 && h.2)
  | .both =>
    let l := Elem.acosLo (c.hi, c.ok)
    let h := Elem.acosHi (c.lo, c.ok)
    Ival.mkChk l.1 h.1 (l.2 && h.2)

/-- The point interval `[v, v]` of a bound `p = (v, ok)`, valid when `ok = true`. -/
@[inline] def ptIv (p : α × Bool) : Ival α := Ival.mkChk p.1 p.1 p.2

/-- The enclosure `[0, π min(S, T)²]` of `Λ(S, T, R)` from enclosures `s`, `t` of `S`, `T`: the
lower end `0` rounded down and the upper end of `π · min(s, t)²` (paper:4014). -/
def capIv (s t : Ival α) : Ival α :=
  let u := piIv.mul (Ival.min s t).sqr
  Ival.mkChk zeroDn u.hi u.ok

/-- The formula (A.1) (paper:4004-4009) on intervals `s`, `t`, `r` of `S`, `T`, `R`, with the
factors `S + T - R`, `R + S - T`, `R - S + T` under the root restricted to nonnegative values
(paper:4013): an enclosure of `TSPConstant.lensClamp S T R`. The arccosines are computed with the
ends that `k` asks for. Valid only when `R S > 0` and `R T > 0` are proved, which the divisions
test. -/
def formIv (k : Side) (s t r : Ival α) : Ival α :=
  let s2 := s.sqr
  let t2 := t.sqr
  let r2 := r.sqr
  let rs := r.mul s
  let rt := r.mul t
  let c1 := ((r2.add s2).sub t2).div (rs.add rs)
  let c2 := ((r2.add t2).sub s2).div (rt.add rt)
  let f1 := Ival.max Ival.zero ((s.add t).sub r)
  let f2 := Ival.max Ival.zero ((r.add s).sub t)
  let f3 := Ival.max Ival.zero ((r.sub s).add t)
  let f4 := (r.add s).add t
  let q := ((f1.mul f2).mul f3).mul f4
  ((s2.mul (acosIv k c1)).add (t2.mul (acosIv k c2))).sub ((Ival.ofDyadic 1 1).mul q.sqrt)

/-- **The enclosure of the lens area `Λ(S, T, R)`** from enclosures `s`, `t`, `ρ` of `S`, `T`,
`R`, with the arccosines evaluated for the ends that `k` asks for (module docstring; paper:4002,
:4012-4015). The distance enters through `|R|` (`Ival.abs`). -/
def lensSide (k : Side) (s t ρ : Ival α) : Ival α :=
  let r := ρ.abs
  if s.certNonpos || t.certNonpos then Ival.zero
  else if s.certNonneg && t.certNonneg then
    if (s.add t).certLeIv r then Ival.zero
    else if r.certLeIv (s.sub t).abs then piIv.mul (Ival.min s t).sqr
    else if s.certPos && t.certPos && r.certPos then
      let f := formIv k s t r
      if f.ok then f.meet (capIv s t) else capIv s t
    else capIv s t
  else capIv s t

/-- **The enclosure of `Λ(S, T, R)` with both ends** (`lensSide .both`). -/
@[inline] def lensIv (s t ρ : Ival α) : Ival α := lensSide .both s t ρ

/-- **Lower bound of `Λ(S, T, R)`** from lower bounds `s` of `S` and `t` of `T` and an upper bound
`ρ` of `R ≥ 0`: the lower end of the enclosure at the point of the bounds, which is at most
`Λ(S, T, R)` because `Λ` is nondecreasing in the radii and nonincreasing in the distance
(paper:699). -/
def lensLo (s t ρ : α × Bool) : α × Bool :=
  let I := lensSide .lo (ptIv s) (ptIv t) (ptIv ρ)
  (I.lo, s.2 && t.2 && ρ.2 && I.ok)

/-- **Upper bound of `Λ(S, T, R)`** from upper bounds `s` of `S` and `t` of `T` and a lower bound
`ρ` of `R`; a negative `ρ` is replaced by `0`. -/
def lensHi (s t ρ : α × Bool) : α × Bool :=
  let I := lensSide .hi (ptIv s) (ptIv t) (Ival.max Ival.zero (ptIv ρ))
  (I.hi, s.2 && t.2 && ρ.2 && I.ok)

/-- **Lower bound of `π S² - Λ(S, T, R)`**, the area of `B(o, S) \ B(u, T)` for `S ≥ 0`, from a
lower bound `s` of `S`, an upper bound `t` of `T` and a lower bound `ρ` of `R` (the area is
nondecreasing in `S` and `|R|` and nonincreasing in `T`, paper:700); negative `s` and `ρ` are
replaced by `0`, and the result is at least `0`. -/
def diffLo (s t ρ : α × Bool) : α × Bool :=
  let sc := Ival.max Ival.zero (ptIv s)
  let d := (piIv.mul sc.sqr).sub (lensSide .hi sc (ptIv t) (Ival.max Ival.zero (ptIv ρ)))
  Elem.maxLo (d.lo, s.2 && t.2 && ρ.2 && d.ok) Elem.zLo

/-- **Upper bound of `π S² - Λ(S, T, R)`** for `S ≥ 0` and `R ≥ 0`, from an upper bound `s` of
`S`, a lower bound `t` of `T` and an upper bound `ρ` of `R`. -/
def diffHi (s t ρ : α × Bool) : α × Bool :=
  let sp := ptIv s
  let d := (piIv.mul sp.sqr).sub (lensSide .lo sp (ptIv t) (ptIv ρ))
  (d.hi, s.2 && t.2 && ρ.2 && d.ok)

/-- **Lower bound of `π S² + π T² - Λ(S, T, R)`**, the area of `B(o, S) ∪ B(u, T)` for
`S, T ≥ 0`, from lower bounds `s`, `t`, `ρ` of `S`, `T`, `R` (the area is nondecreasing in `S`,
`T` and `|R|`); negative bounds are replaced by `0`, and the result is at least `0`. -/
def unionLo (s t ρ : α × Bool) : α × Bool :=
  let sc := Ival.max Ival.zero (ptIv s)
  let tc := Ival.max Ival.zero (ptIv t)
  let u := ((piIv.mul sc.sqr).add (piIv.mul tc.sqr)).sub
    (lensSide .hi sc tc (Ival.max Ival.zero (ptIv ρ)))
  Elem.maxLo (u.lo, s.2 && t.2 && ρ.2 && u.ok) Elem.zLo

/-- **Upper bound of `π S² + π T² - Λ(S, T, R)`** for `S, T, R ≥ 0`, from upper bounds `s`, `t`,
`ρ` of `S`, `T`, `R`. -/
def unionHi (s t ρ : α × Bool) : α × Bool :=
  let sp := ptIv s
  let tp := ptIv t
  let u := ((piIv.mul sp.sqr).add (piIv.mul tp.sqr)).sub (lensSide .lo sp tp (ptIv ρ))
  (u.hi, s.2 && t.2 && ρ.2 && u.ok)

end Lens

end TSPCheck
