/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Geom.Lens
import TSPCheckL2.Gap2.AtanFast
import TSPCheckL2.Gap2.LensJet

/-!
# G12 (iii): three-disc areas and their derivative enclosures over a box (checker)

Lean version of `gap2/verified_proto/vp_geom_tri.py` (task A2b) over any `DirArith` instance.
Inputs are nine intervals `B : V9 (Ival α)` in the order `(c₀x, c₀y, r₀, c₁x, c₁y, r₁, c₂x, c₂y, r₂)`
(disc `i` is `B((cᵢx, cᵢy), rᵢ)`); the gradient and the Hessian use the same order.

* `pairB`, `pairG`: the pair data of `_dist_range`, `_pair_rel` and `_pair_geom`: the centre
  difference `w = cⱼ - cᵢ`, the distance range, the certified relation (apart, `Dᵢ ⊆ Dⱼ`,
  `Dⱼ ⊆ Dᵢ`, crossing); for a crossing pair the unit vector `u` (`unitComp`, monotonicity of
  `a/√(a² + b²)`), the half chord `h`, the signed distances `aᵢⱼ`, `aⱼᵢ` to the radical line and the
  half-angles `δᵢⱼ = arccos γᵢⱼ`, `γᵢⱼ = (d² + rᵢ² - rⱼ²)/(2drᵢ)`, each by the values at two corners
  of the box `(d, rᵢ, rⱼ)` when the three signs `sign aᵢⱼ`, `sign aⱼᵢ`, `sign(rᵢ² + rⱼ² - d²)` are
  certified, and by the natural interval extension otherwise.
* `atan2Iv` (`_atan2_iv`), `arcTest` (`_arc_test`);
* `arrCert`: the arrangement certificate of a code-4 box (not in `vp_geom_tri.py`); `gradCert`,
  `valCert`, `hessCert` use it, `core` does not. `triHess` takes the code-4 Hessian from
  `hessCertSym` and reports no Hessian where the certificate fails.
* `core` (`_core`): codes 1 (area 0), 2 (one disc), 3 (a lens), 4 (three pairwise crossing
  circles with a certified arc pattern), with the gradient
  `∂A/∂rᵢ = rᵢ Lᵢ`, `∂A/∂cᵢ = Nᵢ` (total arc angle `Lᵢ`, rotated chords `Nᵢ`) and the arc list.
* `eulerIv` (`_euler`, the Green formula), `inclusion` (`_inclusion`), `crudeGrad`
  (`_crude_grad`), `areaGrad` (`_area_grad`, `_area_grad_pos`: the value enclosure with the
  mean-value form at the midpoint).
* `vertexDalpha` (`_vertex_dalpha`), `hessArcs` (`_hess_from_arcs`): the Hessian of codes 1 to 4.
* API: `triIv`, `triAreaGrad`, `triHess` (`tri_iv`, `tri_area_grad_iv`, `tri_hess_iv`).

Departure from `vp_geom_tri.py`: code 5 (`_core_univ`, the structure-free formula, which needs
enclosures of `sin` and `cos`) is not implemented; where Python returns code 5 this checker
returns code 0 with the crude gradient of `_crude_grad`, and the mean-value refinement at a
midpoint of code 5 is skipped. The comparisons `x > y` of the Python code are `ltC y x`
(`0 < x - y` through `isPos`); the shift `k` of `_arc_test` is chosen among `-2, …, 2`;
midpoints are computed with directed rounding. Soundness in `TSPConstantL2/Gap2Cert/Tri*.lean`.
-/

namespace TSPCheckL2

namespace Gap2

namespace Tri

open TSPCheck TSPCheck.DirArith

/-! ## Nine values -/

/-- Nine values in the order `(c₀x, c₀y, r₀, c₁x, c₁y, r₁, c₂x, c₂y, r₂)`. -/
structure V9 (β : Type) where
  x0 : β
  y0 : β
  r0 : β
  x1 : β
  y1 : β
  r1 : β
  x2 : β
  y2 : β
  r2 : β
  deriving Repr

namespace V9

variable {β γ : Type}

/-- The entry `(i, c)`: `c = 0` the `x` coordinate of the centre, `1` the `y` coordinate, `2` the
radius of disc `i`. -/
def ent (v : V9 β) (i c : Fin 3) : β :=
  if i.val = 0 then (if c.val = 0 then v.x0 else if c.val = 1 then v.y0 else v.r0)
  else if i.val = 1 then (if c.val = 0 then v.x1 else if c.val = 1 then v.y1 else v.r1)
  else (if c.val = 0 then v.x2 else if c.val = 1 then v.y2 else v.r2)

@[inline] def cx (v : V9 β) (i : Fin 3) : β := v.ent i 0
@[inline] def cy (v : V9 β) (i : Fin 3) : β := v.ent i 1
@[inline] def rr (v : V9 β) (i : Fin 3) : β := v.ent i 2

/-- The entry `m = 3 i + c`. -/
def get (v : V9 β) (m : Fin 9) : β := v.ent ⟨m.val / 3, by omega⟩ ⟨m.val % 3, by omega⟩

/-- The values `f i c`. -/
def ofFn (f : Fin 3 → Fin 3 → β) : V9 β :=
  ⟨f 0 0, f 0 1, f 0 2, f 1 0, f 1 1, f 1 2, f 2 0, f 2 1, f 2 2⟩

/-- `f` applied to every entry. -/
def map (f : β → γ) (v : V9 β) : V9 γ :=
  ⟨f v.x0, f v.y0, f v.r0, f v.x1, f v.y1, f v.r1, f v.x2, f v.y2, f v.r2⟩

end V9

variable {α : Type} [DirArith α]

/-! ## Helpers -/

/-- `true` only if `a` and `b` are finite and `val a < val b` (through `isPos (b - a)`). -/
@[inline] def ltC (a b : α) : Bool := isFin a && isFin b && isPos (subDn b a)

/-- The point interval of `x`. -/
@[inline] def pt (x : α) : Ival α := Ival.point x

/-- `2`. -/
@[inline] def two : Ival α := Ival.ofInt 2

/-- `1/2`. -/
@[inline] def halfIv : Ival α := Ival.ofDyadic 1 1

/-- `2π`. -/
@[inline] def twoPiIv : Ival α := two.mul Lens.piIv

/-- `π/2`. -/
@[inline] def halfPiIv : Ival α :=
  let l : α × Bool := Elem.piHalfLo
  let h : α × Bool := Elem.piHalfHi
  Ival.mkChk l.1 h.1 (l.2 && h.2)

/-- An interval with the validity flag off. -/
@[inline] def badI : Ival α := ⟨zeroDn, zeroUp, false⟩

/-- The interval with the lower end of `lo` and the upper end of `hi`. -/
@[inline] def cornerIv (lo hi : Ival α) : Ival α := Ival.mkChk lo.lo hi.hi (lo.ok && hi.ok)

/-- `[max(lo, l), min(hi, h)]`. -/
def clampIv (I : Ival α) (l h : α) : Ival α :=
  let lo := if le l I.lo then I.lo else l
  let hi := if le I.hi h then I.hi else h
  Ival.mkChk lo hi (I.ok && isFin l && isFin h)

/-- `[max(lo, l), hi]`. -/
def clampLo (I : Ival α) (l : α) : Ival α :=
  let lo := if le l I.lo then I.lo else l
  Ival.mkChk lo I.hi (I.ok && isFin l)

/-- `[lo, min(hi, h)]`. -/
def clampHi (I : Ival α) (h : α) : Ival α :=
  let hi := if le I.hi h then I.hi else h
  Ival.mkChk I.lo hi (I.ok && isFin h)

/-- The smaller of two numbers (a choice; both must be finite). -/
@[inline] def minA (a b : α) : α := if le a b then a else b

/-- The larger of two numbers. -/
@[inline] def maxA (a b : α) : α := if le a b then b else a

/-- A midpoint of `I`, clamped to `[lo, hi]`. -/
def midOf (I : Ival α) : α :=
  let m := mulDn (addDn I.lo I.hi) (ofDyadicDn 1 1)
  let m := if le I.lo m then m else I.lo
  if le m I.hi then m else I.hi

/-- `1` if `I` is certainly positive, `-1` if certainly negative, else `0` (`_sgn`). -/
def sgnI (I : Ival α) : Int :=
  if I.ok && isPos I.lo then 1 else if I.ok && isPos (neg I.hi) then -1 else 0

/-! ## Pair data -/

/-- Relations of a pair (`REL_*` of `vp_geom_tri.py`). -/
def relUnc : Nat := 0
def relSep : Nat := 1
def relInIJ : Nat := 2
def relInJI : Nat := 3
def relCross : Nat := 4

/-- The distance data of a pair `(i, j)`: `w = cⱼ - cᵢ`, `d = |w|`, and the certified relation. -/
structure PairB (α : Type) where
  rel : Nat
  wx : Ival α
  wy : Ival α
  d : Ival α

/-- `_dist_range` and `_pair_rel` for the pair `(i, j)`. -/
def pairB (B : V9 (Ival α)) (i j : Fin 3) : PairB α :=
  let wx := (B.cx j).sub (B.cx i)
  let wy := (B.cy j).sub (B.cy i)
  let d := (wx.sqr.add wy.sqr).sqrt
  let ri := B.rr i
  let rj := B.rr j
  let rel : Nat :=
    if !(d.ok && ri.ok && rj.ok) then relUnc
    else if leFin (addUp ri.hi rj.hi) d.lo then relSep
    else if leFin (addUp d.hi ri.hi) rj.lo then relInIJ
    else if leFin (addUp d.hi rj.hi) ri.lo then relInJI
    else if ltC d.hi (addDn ri.lo rj.lo) && ltC (subUp ri.hi rj.lo) d.lo &&
        ltC (subUp rj.hi ri.lo) d.lo && isPos d.lo then relCross
    else relUnc
  ⟨rel, wx, wy, d⟩

/-- `γ = (d² + rᵢ² - rⱼ²)/(2 d rᵢ)`. -/
def gamIv (d ri rj : Ival α) : Ival α := ((d.sqr.add ri.sqr).sub rj.sqr).div (two.mul (d.mul ri))

/-- `aᵢⱼ = (d² + rᵢ² - rⱼ²)/(2d)`. -/
def aIv (d ri rj : Ival α) : Ival α := ((d.sqr.add ri.sqr).sub rj.sqr).div (two.mul d)

/-- The half chord `h = √((d + rᵢ - rⱼ)(d - rᵢ + rⱼ)(rᵢ + rⱼ - d)(rᵢ + rⱼ + d))/(2d)`, with the first
three factors clamped at `0`. -/
def hIv (d ri rj : Ival α) : Ival α :=
  let f1 := Ival.max Ival.zero ((d.add ri).sub rj)
  let f2 := Ival.max Ival.zero ((d.sub ri).add rj)
  let f3 := Ival.max Ival.zero ((ri.add rj).sub d)
  let f4 := (ri.add rj).add d
  (((f1.mul f2).mul f3).mul f4).sqrt.div (two.mul d)

/-- `I` widened so that an end of absolute value below `2⁻¹⁰⁰⁰` becomes `∓2⁻¹⁰⁰⁰` (the `Float` quotient
search of the phase-1 library fails on subnormal results; Python's `nextafter` does not). -/
def widenTiny (I : Ival α) : Ival α :=
  let t : α := ofDyadicUp 1 1000
  let l := if le (neg t) I.lo && le I.lo t then neg t else I.lo
  let h := if le (neg t) I.hi && le I.hi t then t else I.hi
  Ival.mkChk l h (I.ok && isFin t)

/-- `a/√(a² + b²)` at the point `(a, b)` (a tiny `a` widened, see `widenTiny`). -/
@[inline] def qAt (a b : α) : Ival α :=
  (widenTiny (pt a)).div (((pt a).sqr.add (pt b).sqr).sqrt)

/-- An upper bound of `|b|` over `B`: `max(b_hi, -b_lo)`, with its check. -/
def bMax (B : Ival α) : α × Bool :=
  let m := maxA (neg B.lo) B.hi
  (m, leFin (neg B.lo) m && leFin B.hi m)

/-- A lower bound of `|b| > 0` over `B` when `0 ∉ B` is certified. -/
def bMin (B : Ival α) : α × Bool :=
  if isPos B.lo then (B.lo, true) else if isPos (neg B.hi) then (neg B.hi, true) else (zeroDn, false)

/-- The upper end of `_unit_comp`: for `a_hi ≥ 0` the value at `(a_hi, bmin)` (or `1` without `bmin`),
for `a_hi ≤ 0` the value at `(a_hi, bmax)`. -/
def unitHi (A B : Ival α) : α × Bool :=
  let one : α := oneUp
  if isNonneg A.hi then
    (let m := bMin B
     if m.2 then (let q := qAt A.hi m.1; if q.ok then (q.hi, true) else (one, isFin one))
     else (one, isFin one))
  else if isNonpos A.hi then (let m := bMax B; let q := qAt A.hi m.1; (q.hi, q.ok && m.2))
  else (one, false)

/-- The lower end of `_unit_comp`: for `a_lo ≥ 0` the value at `(a_lo, bmax)`, for `a_lo ≤ 0` the
value at `(a_lo, bmin)` (or `-1` without `bmin`). -/
def unitLo (A B : Ival α) : α × Bool :=
  let one : α := oneUp
  if isNonneg A.lo then (let m := bMax B; let q := qAt A.lo m.1; (q.lo, q.ok && m.2))
  else if isNonpos A.lo then
    (let m := bMin B
     if m.2 then (let q := qAt A.lo m.1; if q.ok then (q.lo, true) else (neg one, isFin one))
     else (neg one, isFin one))
  else (neg one, false)

/-- `_unit_comp`: the range of `a/√(a² + b²)` over `a ∈ A`, `b ∈ B`: the function increases in `a`,
and for fixed `a > 0` it decreases in `|b|`, for `a < 0` it increases. `bmin` is a lower bound of
`|b|` when `0 ∉ B` is certified (otherwise the bounds `±1` are used, as Python's `bmin = 0` gives),
`bmax = max(b_hi, -b_lo)` an upper bound of `|b|`. -/
def unitComp (A B : Ival α) : Ival α :=
  let one : α := oneUp
  let h := unitHi A B
  let l := unitLo A B
  Ival.mkChk (maxA l.1 (neg one)) (minA h.1 one) (A.ok && B.ok && h.2 && l.2 && isFin one)

/-- `γᵢⱼ` over the box: the values at two corners when the signs `sB` of `d² + rⱼ² - rᵢ²` and `sC` of
`rᵢ² + rⱼ² - d²` are certified (`γ` decreases in `rⱼ`), else the natural extension. -/
def gamBox (d ri rj : Ival α) (sB sC : Int) : Ival α :=
  if sB != 0 && sC != 0 then
    cornerIv (gamIv (pt (if sB > 0 then d.lo else d.hi)) (pt (if sC > 0 then ri.lo else ri.hi))
        (pt rj.hi))
      (gamIv (pt (if sB > 0 then d.hi else d.lo)) (pt (if sC > 0 then ri.hi else ri.lo)) (pt rj.lo))
  else gamIv d ri rj

/-- `aᵢⱼ` over the box: two corners when the sign `sB` of `d² + rⱼ² - rᵢ²` is certified (`a`
increases in `rᵢ`, decreases in `rⱼ`), else the natural extension. -/
def aBox (d ri rj : Ival α) (sB : Int) : Ival α :=
  if sB != 0 then
    cornerIv (aIv (pt (if sB > 0 then d.lo else d.hi)) (pt ri.lo) (pt rj.hi))
      (aIv (pt (if sB > 0 then d.hi else d.lo)) (pt ri.hi) (pt rj.lo))
  else aIv d ri rj

/-- The half chord over the box: two corners when the signs `sA` of `d² + rᵢ² - rⱼ²` and `sB` of
`d² + rⱼ² - rᵢ²` are certified (`h²` has the sign `sB` in `rᵢ`, `sA` in `rⱼ`, `-sA sB` in `d`),
else the natural extension. -/
def hBox (d ri rj : Ival α) (sA sB : Int) : Ival α :=
  if sA != 0 && sB != 0 then
    cornerIv
      (hIv (pt (if sA * sB > 0 then d.hi else d.lo)) (pt (if sB > 0 then ri.lo else ri.hi))
        (pt (if sA > 0 then rj.lo else rj.hi)))
      (hIv (pt (if sA * sB > 0 then d.lo else d.hi)) (pt (if sB > 0 then ri.hi else ri.lo))
        (pt (if sA > 0 then rj.hi else rj.lo)))
  else hIv d ri rj

/-- The geometry of a crossing pair `(i, j)`. -/
structure PairG (α : Type) where
  ux : Ival α
  uy : Ival α
  h : Ival α
  aij : Ival α
  aji : Ival α
  dij : Ival α
  dji : Ival α

/-- `_pair_geom`: unit vector, half chord, signed distances and half-angles of a crossing pair, with
corner evaluations where the three signs are certified. -/
def pairG (ri rj : Ival α) (P : PairB α) : PairG α :=
  let d := P.d
  let rih := ri.hi
  let rjh := rj.hi
  let d2 := d.sqr
  let ri2 := ri.sqr
  let rj2 := rj.sqr
  let sA := sgnI ((d2.add ri2).sub rj2)
  let sB := sgnI ((d2.add rj2).sub ri2)
  let sC := sgnI ((ri2.add rj2).sub d2)
  let gij := gamBox d ri rj sB sC
  let gji := gamBox d rj ri sA sC
  let aij := aBox d ri rj sB
  let aji := aBox d rj ri sA
  let hh := hBox d ri rj sA sB
  { ux := unitComp P.wx P.wy
    uy := unitComp P.wy P.wx
    h := clampIv hh zeroDn (minA rih rjh)
    aij := clampIv aij (neg rih) rih
    aji := clampIv aji (neg rjh) rjh
    dij := AF.acosIvF .both gij
    dji := AF.acosIvF .both gji }

/-! ## Polar angles and arc tests -/

/-- `arctan` over an interval of either sign (odd extension of `atanLo`, `atanHi`). -/
def atanIv (T : Ival α) : Ival α :=
  let l : α × Bool :=
    if isNonneg T.lo then AF.atanLoF (T.lo, T.ok) else Elem.negB (AF.atanHiF (neg T.lo, T.ok))
  let h : α × Bool :=
    if isNonneg T.hi then AF.atanHiF (T.hi, T.ok) else Elem.negB (AF.atanLoF (neg T.hi, T.ok))
  Ival.mkChk l.1 h.1 (T.ok && l.2 && h.2 && (isNonneg T.hi || isNonpos T.hi))

/-- `N / D` for a divisor interval of one strict sign (tiny ends of `N` widened first: the `Float`
quotient search fails on subnormal quotients). -/
def quotIv (N D : Ival α) : Ival α :=
  let N := widenTiny N
  if isPos D.lo then N.div D else (N.div D.neg).neg

/-- `_atan2_iv`: the polar angle of `(x, y)` over the box `X × Y`, on a branch that is continuous on
the box; `ok = false` if the box may meet the origin. -/
def atan2Iv (Y X : Ival α) : Ival α :=
  if !(X.ok && Y.ok) then badI
  else if isPos X.lo then atanIv (quotIv Y X)
  else if isPos (neg X.hi) then (atanIv (quotIv Y X)).add Lens.piIv
  else if isPos Y.lo then halfPiIv.sub (atanIv (quotIv X Y))
  else if isPos (neg Y.hi) then (halfPiIv.neg).sub (atanIv (quotIv X Y))
  else badI

/-- The real approximation `m π` (decision threshold of the shift in `arcTest`). -/
@[inline] def piMul (m : Int) : α := mulDn (ofIntDn m) (Elem.piLo : α × Bool).1

/-- The shift `k` with `0.5 (lo + hi) ∈ [(2k - 1)π, (2k + 1)π)`, among `-2, …, 2`. -/
def shiftK (A : Ival α) : Int :=
  let s := addDn A.lo A.hi
  if le (piMul 2) s then (if le (piMul 6) s then 2 else 1)
  else if le (piMul (-2)) s then 0
  else if le (piMul (-6)) s then -1 else -2

/-- `_arc_test`: an angle interval `A` against the arc `(-δ, δ)` modulo `2π`, `δ ∈ D`. The result
`(1, R)`: every angle is strictly inside for every `δ`; `(-1, R)`: strictly outside; `(0, R)`:
undecided. `R` encloses the angle shifted by `-2πk`. -/
def arcTest (A D : Ival α) : Int × Ival α :=
  if !(A.ok && D.ok && (twoPiIv : Ival α).ok && ltC (subUp A.hi A.lo) (ofIntDn 6)) then (0, A) else
  let k := shiftK A
  let R := if k == 0 then A else A.sub ((Ival.ofInt k).mul twoPiIv)
  let tp := twoPiIv.lo
  if !R.ok then (0, R)
  else if ltC (neg D.lo) R.lo && ltC R.hi D.lo then (1, R)
  else if ltC D.hi R.lo && ltC R.hi (subDn tp D.hi) then (-1, R)
  else if ltC (subUp D.hi tp) R.lo && ltC R.hi (neg D.hi) then (-1, R)
  else (0, R)

/-! ## The structure core -/

/-- Codes of `vp_geom_tri.py`. -/
def codeNone : Nat := 0
def codeEmpty : Nat := 1
def codeDisc : Nat := 2
def codeLens : Nat := 3
def codeArcs : Nat := 4

/-- The three pairs `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
structure Pairs (β : Type) where
  p01 : β
  p02 : β
  p12 : β

/-- The pair `{i, j}` (`i ≠ j`), index `i + j - 1`. -/
def Pairs.get {β : Type} (P : Pairs β) (i j : Fin 3) : β :=
  if i.val + j.val = 1 then P.p01 else if i.val + j.val = 2 then P.p02 else P.p12

/-- The distance data of the three pairs. -/
def allPairB (B : V9 (Ival α)) : Pairs (PairB α) := ⟨pairB B 0 1, pairB B 0 2, pairB B 1 2⟩

/-- The geometry of the three pairs. -/
def allPairG (B : V9 (Ival α)) (PB : Pairs (PairB α)) : Pairs (PairG α) :=
  ⟨pairG (B.rr 0) (B.rr 1) PB.p01, pairG (B.rr 0) (B.rr 2) PB.p02, pairG (B.rr 1) (B.rr 2) PB.p12⟩

section Oriented

variable (PB : Pairs (PairB α)) (PG : Pairs (PairG α))

/-- `cⱼ - cᵢ`. -/
def wOf (i j : Fin 3) : Ival α × Ival α :=
  let P := PB.get i j
  if i.val < j.val then (P.wx, P.wy) else (P.wx.neg, P.wy.neg)

/-- The unit vector from `cᵢ` to `cⱼ`. -/
def uOf (i j : Fin 3) : Ival α × Ival α :=
  let P := PG.get i j
  if i.val < j.val then (P.ux, P.uy) else (P.ux.neg, P.uy.neg)

/-- The signed distance from `cᵢ` to the radical line of `i, j`. -/
def aOf (i j : Fin 3) : Ival α :=
  let P := PG.get i j
  if i.val < j.val then P.aij else P.aji

/-- The half-angle of the arc of circle `i` inside `Dⱼ`. -/
def delOf (i j : Fin 3) : Ival α :=
  let P := PG.get i j
  if i.val < j.val then P.dij else P.dji

/-- The half chord of the pair. -/
def hOf (i j : Fin 3) : Ival α := (PG.get i j).h

/-- The distance range of the pair. -/
def dOf (i j : Fin 3) : Ival α := (PB.get i j).d

/-- The vertex `X_ij^+` minus `cᵢ`, turned by `-90°`: `h u - a u⊥ = (h uₓ + a u_y, h u_y - a uₓ)`. -/
def rotVplus (i j : Fin 3) : Ival α × Ival α :=
  let h := hOf PG i j
  let a := aOf PG i j
  let u := uOf PG i j
  ((h.mul u.1).add (a.mul u.2), (h.mul u.2).sub (a.mul u.1))

/-- The vertex `X_ij^-` minus `cᵢ`, turned by `-90°`: `(-h uₓ + a u_y, -h u_y - a uₓ)`. -/
def rotVminus (i j : Fin 3) : Ival α × Ival α :=
  let h := hOf PG i j
  let a := aOf PG i j
  let u := uOf PG i j
  ((a.mul u.2).sub (h.mul u.1), ((h.mul u.2).add (a.mul u.1)).neg)

/-- `2 h u`: the rotated chord of the whole arc of circle `i` inside `Dⱼ`. -/
def fullArcN (i j : Fin 3) : Ival α × Ival α :=
  let h2 := two.mul (hOf PG i j)
  let u := uOf PG i j
  (h2.mul u.1, h2.mul u.2)

end Oriented

/-- A boundary arc of circle `i` from the vertex `X_{i j₀}^{s₀}` to `X_{i j₁}^{s₁}` (counterclockwise;
`s = true` is `+`). -/
structure ArcR where
  i : Fin 3
  j0 : Fin 3
  s0 : Bool
  j1 : Fin 3
  s1 : Bool
  deriving Repr, DecidableEq

/-- The two other indices of circle `i`: `j = i + 1`, `k = i + 2` modulo `3`. -/
@[inline] def nxt (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, by omega⟩
@[inline] def prv (i : Fin 3) : Fin 3 := ⟨(i.val + 2) % 3, by omega⟩

/-- The four endpoint tests of circle `i` and the reduced angles of `X_ij^±` (`j = nxt i`). -/
structure CircT (α : Type) where
  ok : Bool
  t1 : Int
  t2 : Int
  t3 : Int
  t4 : Int
  a1 : Ival α
  a2 : Ival α

/-- The angle `Δᵢ` from `c_k - cᵢ` to `cⱼ - cᵢ` (`j = nxt i`, `k = prv i`). -/
def deltaIv (PB : Pairs (PairB α)) (i : Fin 3) : Ival α :=
  let wj := wOf PB i (nxt i)
  let wk := wOf PB i (prv i)
  let cr := (wk.1.mul wj.2).sub (wk.2.mul wj.1)
  let dt := (wk.1.mul wj.1).add (wk.2.mul wj.2)
  atan2Iv cr dt

/-- The endpoint tests of circle `i`. -/
def circT (PB : Pairs (PairB α)) (PG : Pairs (PairG α)) (i : Fin 3) : CircT α :=
  let j := nxt i
  let k := prv i
  let D := deltaIv PB i
  let dij := delOf PG i j
  let dik := delOf PG i k
  let r1 := arcTest (D.add dij) dik
  let r2 := arcTest (D.sub dij) dik
  let r3 := arcTest (dik.sub D) dij
  let r4 := arcTest (dik.neg.sub D) dij
  ⟨D.ok, r1.1, r2.1, r3.1, r4.1, r1.2, r2.2⟩

/-- The test of the vertex `X_ij^s` recorded by circle `i`. -/
def vfact (T : Fin 3 → CircT α) (i j : Fin 3) (s : Bool) : Int :=
  if j = nxt i then (if s then (T i).t1 else (T i).t2) else (if s then (T i).t3 else (T i).t4)

/-- The two answers for every vertex agree (`X_ij^+ = X_ji^-`). -/
def factsOk (T : Fin 3 → CircT α) : Bool :=
  vfact T 0 1 true == vfact T 1 0 false && vfact T 0 1 false == vfact T 1 0 true &&
  vfact T 0 2 true == vfact T 2 0 false && vfact T 0 2 false == vfact T 2 0 true &&
  vfact T 1 2 true == vfact T 2 1 false && vfact T 1 2 false == vfact T 2 1 true

/-- The arcs of circle `i` from its tests: total angle `L`, rotated chords `N`, arc records. -/
structure CircA (α : Type) where
  ok : Bool
  has : Bool
  L : Ival α
  nx : Ival α
  ny : Ival α
  arcs : List ArcR

/-- `_core`, the arcs of circle `i` from the endpoint tests (cases `(e, f)` of `_core`). -/
def circA (PG : Pairs (PairG α)) (i : Fin 3) (T : CircT α) : CircA α :=
  let j := nxt i
  let k := prv i
  let dij := delOf PG i j
  let dik := delOf PG i k
  let e : Nat := (if T.t1 == 1 then 1 else 0) + (if T.t2 == 1 then 1 else 0)
  let f : Nat := (if T.t3 == 1 then 1 else 0) + (if T.t4 == 1 then 1 else 0)
  let lmax : α := mulUp (ofIntUp 2) (minA dij.hi dik.hi)
  let mk (L : Ival α) (N : Ival α × Ival α) (arcs : List ArcR) : CircA α :=
    let L' := clampHi L lmax
    ⟨L'.ok && le L'.lo L'.hi && isFin lmax, true, L', N.1, N.2, arcs⟩
  if e == 0 && f == 0 then ⟨true, false, Ival.zero, Ival.zero, Ival.zero, []⟩
  else if e == 2 && f == 0 then mk (two.mul dij) (fullArcN PG i j) [⟨i, j, false, j, true⟩]
  else if e == 0 && f == 2 then mk (two.mul dik) (fullArcN PG i k) [⟨i, k, false, k, true⟩]
  else if e == 1 && f == 1 then
    if T.t1 == 1 && T.t4 == 1 then
      let p := rotVplus PG i j
      let m := rotVminus PG i k
      mk (T.a1.add dik) (p.1.sub m.1, p.2.sub m.2) [⟨i, k, false, j, true⟩]
    else if T.t2 == 1 && T.t3 == 1 then
      let p := rotVplus PG i k
      let m := rotVminus PG i j
      mk (dik.sub T.a2) (p.1.sub m.1, p.2.sub m.2) [⟨i, j, false, k, true⟩]
    else ⟨false, false, Ival.zero, Ival.zero, Ival.zero, []⟩
  else if e == 2 && f == 2 then
    let L := (T.a1.add dik).add (dik.sub T.a2)
    let q := ((two.mul dij).add (two.mul dik)).sub twoPiIv
    let n1 := fullArcN PG i j
    let n2 := fullArcN PG i k
    mk (L.meet q) (n1.1.add n2.1, n1.2.add n2.2) [⟨i, k, false, j, true⟩, ⟨i, j, false, k, true⟩]
  else ⟨false, false, Ival.zero, Ival.zero, Ival.zero, []⟩

/-! ## The arrangement certificate of code 4 (see `arrCert`) -/

/-- The quarter turn `(x, y) ↦ (-y, x)` of every centre. -/
def rot1 (B : V9 (Ival α)) : V9 (Ival α) :=
  ⟨B.y0.neg, B.x0, B.r0, B.y1.neg, B.x1, B.r1, B.y2.neg, B.x2, B.r2⟩

/-- `q` quarter turns. -/
def rotQ : Nat → V9 (Ival α) → V9 (Ival α)
  | 0, B => B
  | q + 1, B => rot1 (rotQ q B)

/-- The principal polar angle of `(x, y)` over `X × Y`, in `(-π, π)`: the branches `x > 0`, `y > 0`,
`y < 0` of `atan2Iv`; `ok = false` if none is certified. -/
def atan2P (Y X : Ival α) : Ival α :=
  if !(X.ok && Y.ok) then badI
  else if isPos X.lo then atanIv (quotIv Y X)
  else if isPos Y.lo then halfPiIv.sub (atanIv (quotIv X Y))
  else if isPos (neg Y.hi) then (halfPiIv.neg).sub (atanIv (quotIv X Y))
  else badI

/-- The pair `(i, j)`, `i < j`, of the crossing `c`. -/
def crPair (c : Fin 6) : Fin 3 × Fin 3 :=
  if c.val / 2 = 0 then (0, 1) else if c.val / 2 = 1 then (0, 2) else (1, 2)

/-- The sign of the crossing `c`: `true` for `+`. -/
def crSign (c : Fin 6) : Bool := c.val % 2 == 0

/-- The crossing point `X = cᵢ + a u + s h u⊥` over the box. -/
def crossIv (B : V9 (Ival α)) (PG : Pairs (PairG α)) (c : Fin 6) : Ival α × Ival α :=
  let i := (crPair c).1
  let j := (crPair c).2
  let G := PG.get i j
  let hx := G.h.mul G.uy
  let hy := G.h.mul G.ux
  ((((B.cx i).add (G.aij.mul G.ux))).sub (if crSign c then hx else hx.neg),
    (((B.cy i).add (G.aij.mul G.uy))).add (if crSign c then hy else hy.neg))

/-- The exit distance of disc `i` from `z` in the direction with cosine `C` and sine `S`. -/
def radIv (B : V9 (Ival α)) (zx zy : α) (i : Fin 3) (C S : Ival α) : Ival α :=
  let w1 := (pt zx).sub (B.cx i)
  let w2 := (pt zy).sub (B.cy i)
  let P := (w1.mul C).add (w2.mul S)
  let Q := (w1.mul S).sub (w2.mul C)
  P.neg.add (((B.rr i).sqr.sub Q.sqr).sqrt)

/-- The disc with strictly the smallest exit distance among `R 0, R 1, R 2`, if certified. -/
def minIdx (R : Fin 3 → Ival α) : Option (Fin 3) :=
  let okI (I : Fin 3) : Bool :=
    (R I).ok && (List.finRange 3).all fun j => j == I || ((R j).ok && ltC (R I).hi (R j).lo)
  if okI 0 then some 0 else if okI 1 then some 1 else if okI 2 then some 2 else none

/-- The data of an arrangement certificate: the quarter turn, the point `z`, the crossings used as
breakpoints (sorted by direction) and the disc of each of the `brk.length + 1` pieces. -/
structure ArrData (α : Type) where
  q : Nat
  zx : α
  zy : α
  brk : List (Fin 6)
  idx : List (Fin 3)

/-- The third disc of the crossing `c`. -/
def crThird (c : Fin 6) : Fin 3 := if c.val / 2 = 0 then 2 else if c.val / 2 = 1 then 1 else 0

/-- The crossing `c` lies (approximately, at the box centre) in its third disc. -/
def inThird (B : V9 (Ival α)) (X : Fin 6 → Ival α × Ival α) (c : Fin 6) : Bool :=
  let k := crThird c
  let dx := subDn (midOf (X c).1) (midOf (B.cx k))
  let dy := subDn (midOf (X c).2) (midOf (B.cy k))
  let rk := midOf (B.rr k)
  le (addDn (mulDn dx dx) (mulDn dy dy)) (mulDn rk rk)

/-- `(zx, zy)` strictly inside disc `i` on the whole box. -/
def insideOk (B : V9 (Ival α)) (zx zy : α) (i : Fin 3) : Bool :=
  let e := (((pt zx).sub (B.cx i)).sqr.add ((pt zy).sub (B.cy i)).sqr)
  let r2 := (B.rr i).sqr
  e.ok && r2.ok && ltC e.hi r2.lo

/-- The depth of `(zx, zy)` in the three discs over the box, approximately: the smallest
`rᵢ,lo - (largest distance to a centre of the box)`. It only steers the choice of `z`. -/
def depthZ (B : V9 (Ival α)) (zx zy : α) : α :=
  let d (i : Fin 3) : α :=
    let ax := subDn zx (B.cx i).lo
    let bx := subDn zx (B.cx i).hi
    let ay := subDn zy (B.cy i).lo
    let by_ := subDn zy (B.cy i).hi
    let dx := maxA (maxA ax (neg ax)) (maxA bx (neg bx))
    let dy := maxA (maxA ay (neg ay)) (maxA by_ (neg by_))
    subDn (B.rr i).lo (sqrtUp (addUp (mulUp dx dx) (mulUp dy dy)))
  minA (d 0) (minA (d 1) (d 2))

/-- Compass search for a deep point: the best of the eight neighbours at distance `h`, else `h / 2`. -/
def deepZ (B : V9 (Ival α)) : Nat → α × α → α → α × α
  | 0, z, _ => z
  | n + 1, z, h =>
    let cands : List (α × α) :=
      [(addDn z.1 h, z.2), (subDn z.1 h, z.2), (z.1, addDn z.2 h), (z.1, subDn z.2 h),
        (addDn z.1 h, addDn z.2 h), (addDn z.1 h, subDn z.2 h), (subDn z.1 h, addDn z.2 h),
        (subDn z.1 h, subDn z.2 h)]
    let best := cands.foldl (fun (b : (α × α) × α × Bool) c =>
      let v := depthZ B c.1 c.2
      if le v b.2.1 then b else (c, v, true)) (z, depthZ B z.1 z.2, false)
    if best.2.2 then deepZ B n best.1 h else deepZ B n z (mulDn h (ofDyadicDn 1 1))

/-- The point `z`: the mean of the crossing points (box centres) that lie in the third disc (all six
if none does); if that mean is not certified inside the three discs, a deep point found by `deepZ`
from it. -/
def zPoint (B : V9 (Ival α)) (X : Fin 6 → Ival α × Ival α) : α × α :=
  let sel := (List.finRange 6).filter (inThird B X)
  let use := if sel.isEmpty then List.finRange 6 else sel
  let sx := use.foldl (fun a c => addDn a (midOf (X c).1)) zeroDn
  let sy := use.foldl (fun a c => addDn a (midOf (X c).2)) zeroDn
  let m : α := ofIntDn use.length
  let z0 : α × α := (divDn sx m, divDn sy m)
  if insideOk B z0.1 z0.2 0 && insideOk B z0.1 z0.2 1 && insideOk B z0.1 z0.2 2 then z0
  else deepZ B 80 z0 (mulDn (minA (midOf (B.rr 0)) (minA (midOf (B.rr 1)) (midOf (B.rr 2)))) (ofDyadicDn 1 3))

/-- Insertion of `c` into a list sorted by the lower ends of `T`. -/
def insSorted (T : Fin 6 → Ival α) (c : Fin 6) : List (Fin 6) → List (Fin 6)
  | [] => [c]
  | d :: l => if le (T c).lo (T d).lo then c :: d :: l else d :: insSorted T c l

/-- Consecutive elements strictly increasing in direction. -/
def sortedOk (T : Fin 6 → Ival α) : List (Fin 6) → Bool
  | a :: b :: l => ltC (T a).hi (T b).lo && sortedOk T (b :: l)
  | _ => true

/-- The crossing points of the box. -/
def crossX (B : V9 (Ival α)) (PG : Pairs (PairG α)) (c : Fin 6) : Ival α × Ival α :=
  crossIv B PG c

/-- The direction from `(zx, zy)` of the crossing `c`. -/
def dirT (B : V9 (Ival α)) (PG : Pairs (PairG α)) (zx zy : α) (c : Fin 6) : Ival α :=
  atan2P ((crossX B PG c).2.sub (pt zy)) ((crossX B PG c).1.sub (pt zx))

/-- The crossing `c` strictly outside its third disc on the whole box. -/
def outsideOk (B : V9 (Ival α)) (PG : Pairs (PairG α)) (c : Fin 6) : Bool :=
  let l := crThird c
  let e := ((crossX B PG c).1.sub (B.cx l)).sqr.add ((crossX B PG c).2.sub (B.cy l)).sqr
  let r2 := (B.rr l).sqr
  e.ok && r2.ok && ltC r2.hi e.lo

/-- The direction of `c` certified in `(-π, π)`. -/
def inRangeOk (B : V9 (Ival α)) (PG : Pairs (PairG α)) (zx zy : α) (c : Fin 6) : Bool :=
  let T := dirT B PG zx zy c
  (Lens.piIv : Ival α).ok && T.ok && ltC (neg (Lens.piIv : Ival α).lo) T.lo &&
    ltC T.hi (Lens.piIv : Ival α).lo

/-- The crossing `c` is a breakpoint: in its third disc at the box centre, or not certified
outside. -/
def isBrk (B : V9 (Ival α)) (PG : Pairs (PairG α)) (c : Fin 6) : Bool :=
  inThird B (crossX B PG) c || !(outsideOk B PG c)

/-- The breakpoints sorted by direction. -/
def brkList (B : V9 (Ival α)) (PG : Pairs (PairG α)) (zx zy : α) : List (Fin 6) :=
  ((List.finRange 6).filter (isBrk B PG)).foldl (fun l c => insSorted (dirT B PG zx zy) c l) []

/-- Approximate `(cos t, sin t)` for `|t| ≤ π` (Taylor polynomials of degree 13 at `t / 4`, then two
doublings). No rounding control: it only chooses a test direction, which `atan2P` then certifies. -/
def cosSinApprox (t : α) : α × α :=
  let u := mulDn t (ofDyadicDn 1 2)
  let u2 := mulDn u u
  -- terms `(-1)^k u^(2k) / (2k)!` and `(-1)^k u^(2k+1) / (2k+1)!`, `k = 0, …, 6`
  let step (k : Nat) (acc : α × α × α × α) : α × α × α × α :=
    let tc := divDn (mulDn (neg acc.2.2.1) u2) (ofIntDn ((2 * k + 1) * (2 * k + 2)))
    let ts := divDn (mulDn (neg acc.2.2.2) u2) (ofIntDn ((2 * k + 2) * (2 * k + 3)))
    (addDn acc.1 tc, addDn acc.2.1 ts, tc, ts)
  let r := (List.range 6).foldl (fun acc k => step k acc) (ofIntDn 1, u, ofIntDn 1, u)
  let dbl (cs : α × α) : α × α :=
    (subDn (mulDn (ofIntDn 2) (mulDn cs.1 cs.1)) (ofIntDn 1), mulDn (ofIntDn 2) (mulDn cs.2 cs.1))
  dbl (dbl (r.1, r.2.1))

/-- The cosine and sine of the test direction of piece `k` (`-1, 0` on the end pieces): the direction
of the middle of the gap between the direction enclosures of its two breakpoints. -/
def testDir (B : V9 (Ival α)) (PG : Pairs (PairG α)) (zx zy : α) (brk : List (Fin 6)) (k : Nat) :
    Option (Ival α × Ival α) :=
  if k = 0 ∨ k = brk.length then some (Ival.ofInt (-1), Ival.zero) else
  let T := dirT B PG zx zy
  let ca := brk.getD (k - 1) 0
  let cb := brk.getD k 0
  let ab := cosSinApprox (midOf (Ival.mkChk (T ca).hi (T cb).lo true))
  let a := ab.1
  let b := ab.2
  let Tt := atan2P (pt b) (pt a)
  if Tt.ok && ltC (T ca).hi Tt.lo && ltC Tt.hi (T cb).lo then some (qAt a b, qAt b a) else none

/-- The disc of piece `k`. -/
def idxOf (B : V9 (Ival α)) (PG : Pairs (PairG α)) (zx zy : α) (brk : List (Fin 6)) (k : Nat) : Option (Fin 3) :=
  match testDir B PG zx zy brk k with
  | none => none
  | some (C, S) => minIdx fun i => radIv B zx zy i C S

/-- The certificate for the quarter turn `q`, if all checks pass. -/
def arrCertQ (B0 : V9 (Ival α)) (q : Nat) : Option (ArrData α) :=
  let B := rotQ q B0
  let PB := allPairB B
  if !(PB.p01.rel == relCross && PB.p02.rel == relCross && PB.p12.rel == relCross) then none else
  let PG := allPairG B PB
  let z := zPoint B (crossX B PG)
  let zx := z.1
  let zy := z.2
  if !(insideOk B zx zy 0 && insideOk B zx zy 1 && insideOk B zx zy 2) then none else
  if !((List.finRange 6).all fun c => if isBrk B PG c then inRangeOk B PG zx zy c else true) then none
  else
  let brk := brkList B PG zx zy
  if !(sortedOk (dirT B PG zx zy) brk) then none else
  let idxs := (List.range (brk.length + 1)).map (idxOf B PG zx zy brk)
  if idxs.all Option.isSome then
    some ⟨q, zx, zy, brk, idxs.map fun o => o.getD 0⟩
  else none

/-- **The arrangement certificate**: the first quarter turn `q` that passes. -/
def arrCert (B : V9 (Ival α)) : Option (ArrData α) :=
  match arrCertQ B 0 with
  | some D => some D
  | none => match arrCertQ B 1 with
    | some D => some D
    | none => match arrCertQ B 2 with
      | some D => some D
      | none => arrCertQ B 3

/-! ## The gradient from the certificate (code 4)

With the breakpoints `Φ₁ < … < Φ_N` of `D` (crossing points `V_m`) and the discs `I₀, …, I_N` of the
pieces (`I₀ = I_N`), the derivative of the area along a velocity `v` is
`Σ_m Σ_i κ_{m,i} (rᵢ rᵢ' θᵢ(Φ_m) + v_{i,x} (V_m - cᵢ)_y - v_{i,y} (V_m - cᵢ)_x) + 2π r_{I₀} r'_{I₀}` with
`κ_{m,i} = 1[I_{m-1} = i] - 1[I_m = i]`. A vertex `V_m = X_ij^σ` of disc `i` is
`cᵢ + aᵢⱼ u + σ h u⊥` and `θᵢ(Φ_m) = arg(cⱼ - cᵢ) + σ δᵢⱼ + 2π k`, `k` fixed by the window
`[Φ_m - π/2, Φ_m + π/2]`. The sums are grouped by the partner `j` before the interval evaluation, as
in `_core`. -/

/-- `T + 2πm`. -/
def liftShift (T : Ival α) (m : Int) : Ival α := T.add ((Ival.ofInt m).mul twoPiIv)

/-- `T + 2π(m - 1)` lies strictly below and `T + 2π(m + 1)` strictly above `[Φ - π/2, Φ + π/2]`. -/
def liftOk (T Φ : Ival α) (m : Int) : Bool :=
  let Wl := Φ.sub halfPiIv
  let Wh := Φ.add halfPiIv
  let Sm := liftShift T (m - 1)
  let Sp := liftShift T (m + 1)
  Wl.ok && Wh.ok && Sm.ok && Sp.ok && ltC Sm.hi Wl.lo && ltC Wh.hi Sp.lo

/-- The shift of the angle `T` (modulo `2π`) into the window `[Φ - π/2, Φ + π/2]`. -/
def liftK (T Φ : Ival α) : Option Int := [0, 1, -1, 2, -2].find? (liftOk T Φ)

/-- `κ_{m,i}`: `1` if the piece `m` before the breakpoint `m + 1` belongs to disc `i`, `-1` if the piece
after it does, `0` otherwise or if both do. -/
def coefI (D : ArrData α) (m : Nat) (i : Fin 3) : Int :=
  if D.idx.getD m 0 = D.idx.getD (m + 1) 0 then 0
  else if i = D.idx.getD m 0 then 1 else if i = D.idx.getD (m + 1) 0 then -1 else 0

/-- The other disc of the crossing `c`, seen from disc `i`. -/
def vPartner (c : Fin 6) (i : Fin 3) : Fin 3 :=
  if i = (crPair c).1 then (crPair c).2 else (crPair c).1

/-- The sign of the crossing `c` in the frame of disc `i` (`X_ij^s = X_ji^{-s}`). -/
def vSign (c : Fin 6) (i : Fin 3) : Int :=
  (if crSign c then 1 else -1) * (if i = (crPair c).1 then 1 else -1)

/-- `arg(cⱼ - cᵢ)` modulo `2π`. -/
def argW (PB : Pairs (PairB α)) (i j : Fin 3) : Ival α :=
  atan2Iv (wOf PB i j).2 (wOf PB i j).1

/-- The polar angle of `X_ij^σ - cᵢ` modulo `2π`: `arg(cⱼ - cᵢ) + σ δᵢⱼ`. -/
def vAngle (PB : Pairs (PairB α)) (PG : Pairs (PairG α)) (i j : Fin 3) (σ : Int) : Ival α :=
  if σ = 1 then (argW PB i j).add (delOf PG i j) else (argW PB i j).sub (delOf PG i j)

/-- The crossing `c` is a crossing of the discs `a` and `b`. -/
def pairIs (c : Fin 6) (a b : Fin 3) : Bool := (crPair c == (a, b)) || (crPair c == (b, a))

/-- The shift `k` of the vertex of breakpoint `m + 1` seen from disc `i`. -/
def vShift (B : V9 (Ival α)) (PB : Pairs (PairB α)) (PG : Pairs (PairG α)) (D : ArrData α) (m : Nat)
    (i : Fin 3) : Option Int :=
  let c := D.brk.getD m 0
  liftK (vAngle PB PG i (vPartner c i) (vSign c i)) (dirT B PG D.zx D.zy c)

/-- The checks of breakpoint `m + 1`. -/
def vOk (B : V9 (Ival α)) (PB : Pairs (PairB α)) (PG : Pairs (PairG α)) (D : ArrData α) (m : Nat) :
    Bool :=
  let c := D.brk.getD m 0
  let a := D.idx.getD m 0
  let b := D.idx.getD (m + 1) 0
  a == b || (pairIs c a b && (vShift B PB PG D m a).isSome && (vShift B PB PG D m b).isSome)

/-- `f 0 + … + f (n - 1)` over `Int`. -/
def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => isum f n + f n

/-- `f 0 + … + f (n - 1)`. -/
def sumIv (f : Nat → Ival α) : Nat → Ival α
  | 0 => Ival.zero
  | n + 1 => (sumIv f n).add (f n)

/-- `n X`, exact zero for `n = 0`. -/
def scaleI (n : Int) (X : Ival α) : Ival α := if n = 0 then Ival.zero else (Ival.ofInt n).mul X

/-- The counts `Σ_m κ_{m,i}` over the vertices `X_ij^σ`, without and with the sign `σ`. -/
def cntA (D : ArrData α) (i j : Fin 3) : Int :=
  isum (fun m => if vPartner (D.brk.getD m 0) i = j then coefI D m i else 0) D.brk.length

def cntS (D : ArrData α) (i j : Fin 3) : Int :=
  isum (fun m => if vPartner (D.brk.getD m 0) i = j then coefI D m i * vSign (D.brk.getD m 0) i
    else 0) D.brk.length

/-- `Σ_m κ_{m,i} k_{m,i}`. -/
def cntM (B : V9 (Ival α)) (PB : Pairs (PairB α)) (PG : Pairs (PairG α)) (D : ArrData α)
    (i : Fin 3) : Int :=
  isum (fun m => coefI D m i * (vShift B PB PG D m i).getD 0) D.brk.length

/-- The entry `(i, comp)` from the partner `j`. -/
def gPart (PB : Pairs (PairB α)) (PG : Pairs (PairG α)) (D : ArrData α) (i j comp : Fin 3) :
    Ival α :=
  let nA := cntA D i j
  let nS := cntS D i j
  let a := aOf PG i j
  let u := uOf PG i j
  let h := hOf PG i j
  if comp = 0 then (scaleI nA (a.mul u.2)).add (scaleI nS (h.mul u.1))
  else if comp = 1 then ((scaleI nA (a.mul u.1)).sub (scaleI nS (h.mul u.2))).neg
  else (scaleI nA (argW PB i j)).add (scaleI nS (delOf PG i j))

/-- The gradient on the turned box `B` from the certificate `D`. -/
def gradCertQ (B : V9 (Ival α)) (D : ArrData α) : Option (V9 (Ival α)) :=
  let PB := allPairB B
  let PG := allPairG B PB
  let N := D.brk.length
  let I0 := D.idx.getD 0 0
  if !((List.range N).all (vOk B PB PG D) && I0 == D.idx.getD N 0) then none else
  some (V9.ofFn fun i comp =>
    let S := (gPart PB PG D i (nxt i) comp).add (gPart PB PG D i (prv i) comp)
    if comp = 2 then
      (B.rr i).mul (S.add (scaleI (cntM B PB PG D i + if i = I0 then 1 else 0) twoPiIv))
    else S)

/-- The gradient back in the frame before the quarter turn. -/
def unrot1 (G : V9 (Ival α)) : V9 (Ival α) :=
  ⟨G.y0, G.x0.neg, G.r0, G.y1, G.x1.neg, G.r1, G.y2, G.x2.neg, G.r2⟩

/-- `q` inverse quarter turns of a gradient. -/
def unrotQ : Nat → V9 (Ival α) → V9 (Ival α)
  | 0, G => G
  | q + 1, G => unrotQ q (unrot1 G)

/-- **The gradient of a code-4 box from the arrangement certificate** (one certificate for the box;
`gradCert` also tries pieces of the box). -/
def gradCert0 (B0 : V9 (Ival α)) : Option (V9 (Ival α)) :=
  match arrCert B0 with
  | none => none
  | some D => (gradCertQ (rotQ D.q B0) D).map (unrotQ D.q)

/-- The value from the certificate, by Euler's relation about `z` on the turned box `B` with the
gradient `G` of `gradCertQ`: `A = ½ Σᵢ (rᵢ ∂A/∂rᵢ + (cᵢ - z) · ∂A/∂cᵢ)`. -/
def valCertQ (B : V9 (Ival α)) (D : ArrData α) (G : V9 (Ival α)) : Ival α :=
  let t (i : Fin 3) : Ival α :=
    (((B.rr i).mul (G.ent i 2)).add (((B.cx i).sub (pt D.zx)).mul (G.ent i 0))).add
      (((B.cy i).sub (pt D.zy)).mul (G.ent i 1))
  halfIv.mul (((t 0).add (t 1)).add (t 2))

/-- **The value of a code-4 box from the arrangement certificate.** -/
def valCert (B0 : V9 (Ival α)) : Option (Ival α) :=
  match arrCert B0 with
  | none => none
  | some D => (gradCertQ (rotQ D.q B0) D).map (valCertQ (rotQ D.q B0) D)

/-- The output of the structure core. -/
structure Core (α : Type) where
  code : Nat
  G : V9 (Ival α)
  arcs : List ArcR
  disc : Fin 3

/-- The zero gradient. -/
def zeroG : V9 (Ival α) := V9.ofFn fun _ _ => Ival.zero

/-- A result with no certified structure. -/
def coreNone : Core α := ⟨codeNone, zeroG, [], 0⟩

/-- A result with area `0`. -/
def coreEmpty : Core α := ⟨codeEmpty, zeroG, [], 0⟩

/-- One pass of the removal of discs that contain another active disc. -/
def actStep (r01 r02 r12 : Nat) (a : Bool × Bool × Bool) : Bool × Bool × Bool :=
  let a0 := a.1
  let a1 := a.2.1
  let a2 := a.2.2
  let (a0, a1) := if a0 && a1 then
      (if r01 == relInIJ then (a0, false) else if r01 == relInJI then (false, a1) else (a0, a1))
    else (a0, a1)
  let (a0, a2) := if a0 && a2 then
      (if r02 == relInIJ then (a0, false) else if r02 == relInJI then (false, a2) else (a0, a2))
    else (a0, a2)
  let (a1, a2) := if a1 && a2 then
      (if r12 == relInIJ then (a1, false) else if r12 == relInJI then (false, a2) else (a1, a2))
    else (a1, a2)
  (a0, a1, a2)

/-- The gradient of one disc (`∂A/∂rᵢ = 2π rᵢ`). -/
def discG (B : V9 (Ival α)) (i : Fin 3) : V9 (Ival α) :=
  V9.ofFn fun i' c => if i' = i && c.val = 2 then twoPiIv.mul (B.rr i) else Ival.zero

/-- The gradient of the lens of the crossing pair `(i, j)`. -/
def lensG (B : V9 (Ival α)) (PG : Pairs (PairG α)) (i j : Fin 3) : V9 (Ival α) :=
  let n := fullArcN PG i j
  let Li := Ival.max Ival.zero (two.mul (delOf PG i j))
  let Lj := Ival.max Ival.zero (two.mul (delOf PG j i))
  V9.ofFn fun i' c =>
    if i' = i then (if c.val = 0 then n.1 else if c.val = 1 then n.2 else (B.rr i).mul Li)
    else if i' = j then (if c.val = 0 then n.1.neg else if c.val = 1 then n.2.neg else (B.rr j).mul Lj)
    else Ival.zero

/-- The gradient of the arc pattern (code 4) from the arcs of the three circles. -/
def arcsG (B : V9 (Ival α)) (A : Fin 3 → CircA α) : V9 (Ival α) :=
  V9.ofFn fun i c =>
    if (A i).has then
      (if c.val = 0 then (A i).nx else if c.val = 1 then (A i).ny
        else (B.rr i).mul (Ival.max Ival.zero (A i).L))
    else Ival.zero

/-- The number of active discs. -/
def actNum (a : Bool × Bool × Bool) : Nat :=
  (if a.1 then 1 else 0) + (if a.2.1 then 1 else 0) + (if a.2.2 then 1 else 0)

/-- The active disc when one is active. -/
def actIdx1 (a : Bool × Bool × Bool) : Fin 3 := if a.1 then 0 else if a.2.1 then 1 else 2

/-- The active pair when two are active. -/
def actIdx2 (a : Bool × Bool × Bool) : Fin 3 × Fin 3 := (if a.1 then 0 else 1, if a.2.2 then 2 else 1)

/-- The first part of `_core`: codes 1 (a radius `≤ 0` or a separated pair), 2 (one disc), 3 (a lens)
and code 0 for unclear relations; `none` when the three pairs cross. -/
def coreLow (B : V9 (Ival α)) : Option (Core α) :=
  if isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi then some coreEmpty
  else if !(isPos (B.rr 0).lo && isPos (B.rr 1).lo && isPos (B.rr 2).lo) then some coreNone
  else
  let PB := allPairB B
  if PB.p01.rel == relSep || PB.p02.rel == relSep || PB.p12.rel == relSep then some coreEmpty
  else
  let r01 := PB.p01.rel
  let r02 := PB.p02.rel
  let r12 := PB.p12.rel
  let act := actStep r01 r02 r12 (actStep r01 r02 r12 (actStep r01 r02 r12 (true, true, true)))
  let na : Nat := actNum act
  if na == 1 then
    let i : Fin 3 := actIdx1 act
    some ⟨codeDisc, discG B i, [], i⟩
  else if na == 2 then
    let i : Fin 3 := (actIdx2 act).1
    let j : Fin 3 := (actIdx2 act).2
    if (PB.get i j).rel != relCross then some coreNone
    else some ⟨codeLens, lensG B (allPairG B PB) i j, [⟨i, j, false, j, true⟩, ⟨j, i, false, i, true⟩], 0⟩
  else if !(r01 == relCross && r02 == relCross && r12 == relCross) then some coreNone
  else none

/-- The second part of `_core`: three crossing pairs (codes 4, 1 and 0). -/
def coreArcs (B : V9 (Ival α)) : Core α :=
  let PB := allPairB B
  let PG := allPairG B PB
  let T : Fin 3 → CircT α := fun i => circT PB PG i
  let T0 := T 0
  let T1 := T 1
  let T2 := T 2
  let Tf : Fin 3 → CircT α := fun i => if i.val = 0 then T0 else if i.val = 1 then T1 else T2
  let tok (t : CircT α) : Bool := t.ok && t.t1 != 0 && t.t2 != 0 && t.t3 != 0 && t.t4 != 0
  if !(tok T0 && tok T1 && tok T2 && factsOk Tf) then coreNone
  else
  let A0 := circA PG 0 T0
  let A1 := circA PG 1 T1
  let A2 := circA PG 2 T2
  if !(A0.ok && A1.ok && A2.ok) then coreNone
  else if !(A0.has || A1.has || A2.has) then coreNone
  else
  let Af : Fin 3 → CircA α := fun i => if i.val = 0 then A0 else if i.val = 1 then A1 else A2
  ⟨codeArcs, arcsG B Af, A0.arcs ++ A1.arcs ++ A2.arcs, 0⟩

/-- **`_core`**: the certified structure and the gradient enclosure over the box (code `0`: nothing
certified). -/
def core (B : V9 (Ival α)) : Core α :=
  match coreLow B with
  | some C => C
  | none => coreArcs B

/-! ## Crude gradient, inclusion bounds and the Green formula -/

/-- `_half_angle_hi`: an upper bound of the half-angle of the arc of circle `i` inside `Dⱼ`. -/
def halfAngleHi (B : V9 (Ival α)) (i j : Fin 3) : α × Bool :=
  let ri := B.rr i
  let rj := B.rr j
  let P := pairB B i j
  if isNonpos rj.hi then (zeroUp, isFin (zeroUp : α))
  else if !(isPos ri.lo) then Elem.piHi
  else if !(isPos P.d.lo) then Elem.piHi
  else
  let rjc := clampLo rj zeroDn
  let g := gamIv P.d ri rjc
  if g.ok && leFin oneUp g.lo then (zeroUp, isFin (zeroUp : α))
  else if g.ok && leFin g.lo (neg oneUp) then Elem.piHi
  else AF.acosHiF (g.lo, g.ok)

/-- `_crude_grad`: `0 ≤ ∂A/∂rᵢ ≤ Lᵢ`, `|∂A/∂cᵢ| ≤ Lᵢ` with `Lᵢ = 2 rᵢ min(δᵢⱼ, δᵢₖ)` (upper ends).
Not used by the checker (no proof); `lipG` takes its place. -/
def crudeG (B : V9 (Ival α)) : V9 (Ival α) :=
  V9.ofFn fun i c =>
    let rh := (B.rr i).hi
    let m1 := halfAngleHi B i (nxt i)
    let m2 := halfAngleHi B i (prv i)
    let m : α × Bool := if le m1.1 m2.1 then (m1.1, m1.2 && m2.2) else (m2.1, m1.2 && m2.2)
    let L := mulUp (mulUp (ofIntUp 2) m.1) rh
    let ok := (B.rr i).ok && m.2 && isFin L
    if c.val = 2 then Ival.mkChk zeroDn L ok else Ival.mkChk (neg L) L ok

/-- Lipschitz rows (`lipG`): `0 ≤ ∂A/∂rᵢ ≤ 2π rᵢ` (the area of the added annulus) and
`|∂A/∂cᵢ| ≤ 2 rᵢ` (the area of the lune `Dᵢ(c + v) \ Dᵢ(c)` is at most `2 rᵢ |v|`), upper ends of
`rᵢ`. Used where no structure is certified, in place of `_crude_grad`. -/
def lipG (B : V9 (Ival α)) : V9 (Ival α) :=
  V9.ofFn fun i c =>
    if c.val = 2 then
      Ival.mkChk zeroDn (mulUp (Elem.piHi : α × Bool).1 (mulUp (ofIntUp 2) (B.rr i).hi))
        ((B.rr i).ok && isPos (B.rr i).hi && isFin (ofIntUp 2 : α) &&
          isFin (mulUp (ofIntUp 2) (B.rr i).hi) && (Elem.piHi : α × Bool).2 &&
          isFin (mulUp (Elem.piHi : α × Bool).1 (mulUp (ofIntUp 2) (B.rr i).hi)))
    else Ival.mkChk (neg (mulUp (ofIntUp 2) (B.rr i).hi)) (mulUp (ofIntUp 2) (B.rr i).hi)
      ((B.rr i).ok && isPos (B.rr i).hi && isFin (ofIntUp 2 : α) &&
        isFin (mulUp (ofIntUp 2) (B.rr i).hi))

/-- An upper bound of `∂A/∂rᵢ` from the pair `(i, j)`: moving `rᵢ` changes `A` by at most the change
of the lens `|Dᵢ ∩ Dⱼ|`, whose `rᵢ`-partial `2 rᵢ arccos γᵢⱼ` `LensJ.lensGradIv` encloses where the
centre distance and both radii are certified positive on the box. -/
def lensRHi (B : V9 (Ival α)) (i j : Fin 3) : Option α :=
  let d := (pairB B i j).d
  let ri := B.rr i
  let rj := B.rr j
  if d.ok && ri.ok && rj.ok && isPos d.lo && isPos ri.lo && isPos rj.lo then
    let g := (LensJ.lensGradIv d.lo d.hi ri.lo ri.hi rj.lo rj.hi).2.1
    if g.ok then some g.hi else none
  else none

/-- `lipG` with the radius row `i` capped by the lens slopes `lensRHi` of the pairs `(i, i+1)`,
`(i, i+2)` where they exist. -/
def lipLG (B : V9 (Ival α)) : V9 (Ival α) :=
  V9.ofFn fun i c =>
    let l := (lipG B).ent i c
    if c.val = 2 && l.ok then
      let cap (h : α) (o : Option α) : α :=
        match o with
        | some u => if le u h then u else h
        | none => h
      Ival.mkChk zeroDn (cap (cap l.hi (lensRHi B i (nxt i))) (lensRHi B i (prv i))) true
    else l

/-- `π rᵢ²` rounded up, from the upper end of the radius. -/
def discHi (B : V9 (Ival α)) (i : Fin 3) : α :=
  mulUp (Elem.piHi : α × Bool).1 (mulUp (B.rr i).hi (B.rr i).hi)

/-- The square `rᵢ²` rounded up is finite. -/
def sqOk (B : V9 (Ival α)) (i : Fin 3) : Bool := isFin (mulUp (B.rr i).hi (B.rr i).hi)

/-- An upper bound of the lens of the discs `i, j` (pair data `P`). -/
def lensHiP (B : V9 (Ival α)) (i j : Fin 3) (P : PairB α) : α × Bool :=
  AF.lensHiF ((B.rr i).hi, true) ((B.rr j).hi, true) (P.d.lo, true)

/-- A lower bound of the lens of the discs `i, j` (pair data `P`). -/
def lensLoP (B : V9 (Ival α)) (i j : Fin 3) (P : PairB α) : α × Bool :=
  AF.lensLoF ((B.rr i).lo, true) ((B.rr j).lo, true) (P.d.hi, true)

/-- `|Dᵢ ∩ Dⱼ| + |Dᵢ ∩ Dₖ| - |Dᵢ|` rounded down. -/
def bonLo (B : V9 (Ival α)) (i : Fin 3) (Pj Pk : PairB α) (j k : Fin 3) : α × Bool :=
  let l1 := lensLoP B i j Pj
  let l2 := lensLoP B i k Pk
  let b := subDn (addDn l1.1 l2.1) (discHi B i)
  (b, l1.2 && l2.2 && isFin b && (Elem.piHi : α × Bool).2 && isFin (addDn l1.1 l2.1) &&
    isFin (discHi B i) && sqOk B i)

/-- One step of the maximum of the lower bounds. -/
def maxStep (v : α) (b : α × Bool) : α := if b.2 && le v b.1 then b.1 else v

/-- `_inclusion`: `0` or `|Dᵢ ∩ Dⱼ| + |Dᵢ ∩ Dₖ| - |Dᵢ|` below, the smallest disc and lens above. -/
def inclusion (B : V9 (Ival α)) : Ival α :=
  if isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi then
    Ival.mkChk zeroDn zeroUp true
  else
  let P01 := pairB B 0 1
  let P02 := pairB B 0 2
  let P12 := pairB B 1 2
  let l01 := lensHiP B 0 1 P01
  let l02 := lensHiP B 0 2 P02
  let l12 := lensHiP B 1 2 P12
  let hiOk := l01.2 && l02.2 && l12.2 && (B.rr 0).ok && (B.rr 1).ok && (B.rr 2).ok &&
    P01.d.ok && P02.d.ok && P12.d.ok && (Elem.piHi : α × Bool).2 && sqOk B 0 && sqOk B 1 && sqOk B 2
  let hi := minA (minA (minA (minA (minA (discHi B 0) (discHi B 1)) (discHi B 2)) l01.1) l02.1) l12.1
  let lo : α :=
    if isPos (B.rr 0).lo && isPos (B.rr 1).lo && isPos (B.rr 2).lo then
      maxStep (maxStep (maxStep zeroDn (bonLo B 0 P01 P02 1 2)) (bonLo B 1 P12 P01 2 0))
        (bonLo B 2 P02 P12 0 1)
    else zeroDn
  Ival.mkChk lo hi hiOk

/-- `_euler`: `A = (1/2) Σᵢ [rᵢ ∂A/∂rᵢ + (cᵢ - q)·∂A/∂cᵢ]`, `q` a midpoint of the first centre box. -/
def eulerIv (B : V9 (Ival α)) (G : V9 (Ival α)) : Ival α :=
  let qx := midOf B.x0
  let qy := midOf B.y0
  let term (i : Fin 3) (acc : Ival α) : Ival α :=
    let a := acc.add ((B.rr i).mul (G.rr i))
    let a := a.add (((B.cx i).sub (pt qx)).mul (G.cx i))
    a.add (((B.cy i).sub (pt qy)).mul (G.cy i))
  halfIv.mul (term 2 (term 1 (term 0 Ival.zero)))

/-- `_coincidence_possible`: two discs may coincide somewhere in the box. -/
def coincPossible (B : V9 (Ival α)) : Bool :=
  let sep (I J : Ival α) : Bool := ltC I.hi J.lo || ltC J.hi I.lo
  -- a pair counts as possibly coincident unless a separation of one coordinate is certified
  let pr (i j : Fin 3) : Bool :=
    !(sep (B.cx i) (B.cx j) || sep (B.cy i) (B.cy j) || sep (B.rr i) (B.rr j))
  pr 0 1 || pr 0 2 || pr 1 2

/-- The box is a point. -/
def isPoint (B : V9 (Ival α)) : Bool :=
  let p (I : Ival α) : Bool := le I.lo I.hi && le I.hi I.lo
  p B.x0 && p B.y0 && p B.r0 && p B.x1 && p B.y1 && p B.r1 && p B.x2 && p B.y2 && p B.r2

/-- The midpoint box. -/
def midBox (B : V9 (Ival α)) : V9 (Ival α) := B.map fun I => pt (midOf I)

/-- The midpoints lie in their intervals. -/
def midsIn (B : V9 (Ival α)) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun c =>
    leFin (B.ent i c).lo (midOf (B.ent i c)) && leFin (midOf (B.ent i c)) (B.ent i c).hi

/-- `Σᵢ Σ_c G_{ic} (B_{ic} - m_{ic})` with `m` the midpoints. -/
def mvSumC (B G : V9 (Ival α)) : Ival α :=
  let t (i c : Fin 3) : Ival α := (G.ent i c).mul ((B.ent i c).sub (pt (midOf (B.ent i c))))
  let row (i : Fin 3) : Ival α := ((t i 0).add (t i 1)).add (t i 2)
  ((row 0).add (row 1)).add (row 2)

/-- **The mean-value enclosure of the area over a code-4 box from the certificates**: the value at the
midpoint (`valCert` of the point box) plus `Σ G (B - m)` with the gradient `gradCert` of the box. -/
def valMV (B : V9 (Ival α)) : Option (Ival α) :=
  if !midsIn B then none else
  match valCert (midBox B), gradCert0 B with
  | some V, some G => some (V.add (mvSumC B G))
  | _, _ => none

/-- The sum `Σₘ Gₘ (xₘ - mₘ)` over the box, in the order of the inputs. -/
def mvSum (B M G : V9 (Ival α)) (acc : Ival α) : Ival α :=
  let t (I Mi Gi : Ival α) (a : Ival α) : Ival α := a.add (Gi.mul (I.sub Mi))
  t B.r2 M.r2 G.r2 (t B.y2 M.y2 G.y2 (t B.x2 M.x2 G.x2 (t B.r1 M.r1 G.r1 (t B.y1 M.y1 G.y1
    (t B.x1 M.x1 G.x1 (t B.r0 M.r0 G.r0 (t B.y0 M.y0 G.y0 (t B.x0 M.x0 G.x0 acc))))))))

/-! ## Sine and cosine (code 5)

Copies of `MainCell.sinCos2` and its helpers (`TSPCheckL2/Gap2/MainJet.lean` imports this file, so it
cannot be imported here; `TriUnivSound` proves the copies equal to the originals), and `iv_sin`,
`iv_cos` of `vp_interval.py` on `[-4, 4]`. -/

/-- Certified zero interval (`MainCell.isZeroI`). -/
@[inline] def tIsZeroI (I : Ival α) : Bool := I.ok && isNonpos (neg I.lo) && isNonpos I.hi

/-- `MainCell.divZ`. -/
@[inline] def tDivZ (I J : Ival α) : Ival α :=
  if tIsZeroI I then Ival.zero else
  let t : α := ofDyadicUp 1 1000
  let lo := if le (neg t) I.lo && le I.lo t then neg t else I.lo
  let hi := if le (neg t) I.hi && le I.hi t then t else I.hi
  (Ival.mkChk lo hi (I.ok && isFin t)).div J

/-- `[-1, 1]`. -/
@[inline] def tPm1 : Ival α := Ival.mkChk (neg oneUp) oneUp true

/-- `MainCell.trigLoop`. -/
def tTrigLoop (Y2 : Ival α) : Nat → Nat → Ival α → Ival α → Ival α → Ival α
  | 0, _, _, acc, t => acc.add (Ival.mkChk (neg t.hi) t.hi t.ok)
  | fuel + 1, n, M, acc, t =>
    let acc' := if n % 2 = 0 then acc.add t else acc.sub t
    let t' := tDivZ (t.mul Y2) (M.mul (M.add Ival.one))
    tTrigLoop Y2 fuel (n + 1) (M.add two) acc' t'

/-- `Y ⊆ [0, 1]` certified. -/
@[inline] def tUnitArg (Y : Ival α) : Bool := Y.ok && isNonneg Y.lo && leFin Y.hi oneDn

/-- `cos y`, `y ∈ Y ⊆ [0, 1]`. -/
def tCosSer (Y : Ival α) : Ival α :=
  if tUnitArg Y then (tTrigLoop Y.sqr 10 0 Ival.one Ival.zero Ival.one).meet tPm1 else badI

/-- `sin y`, `y ∈ Y ⊆ [0, 1]`. -/
def tSinSer (Y : Ival α) : Ival α :=
  if tUnitArg Y then (tTrigLoop Y.sqr 10 0 two Ival.zero Y).meet tPm1 else badI

/-- `(sin 2y, cos 2y)` from `(sin y, cos y)`. -/
@[inline] def tDbl (S C : Ival α) : Ival α × Ival α :=
  ((two.mul (S.mul C)).meet tPm1, (Ival.one.sub (two.mul S.sqr)).meet tPm1)

/-- `((sin φ/2, cos φ/2), (sin φ, cos φ))` at `φ ∈ [0, 4]`, with `[-t, t]` and `[1 - t, 1]` for
`|φ| ≤ t = 2⁻¹⁰⁰` (`MainCell.sinCos2`). -/
def tSinCos2 (φ : α) : (Ival α × Ival α) × (Ival α × Ival α) :=
  let t : α := ofDyadicUp 1 100
  if isFin φ && le (neg t) φ && le φ t && leFin t oneDn then
    let S := Ival.mkChk (neg t) t (isFin t)
    let C := Ival.mkChk (subDn oneDn t) oneUp (isFin t)
    ((S, C), (S, C))
  else
  let Y := (Ival.point φ).mul (Ival.ofDyadic 1 2)
  let h := tDbl (tSinSer Y) (tCosSer Y)
  (h, tDbl h.1 h.2)

/-- `(sin φ, cos φ)` at a finite `φ ∈ [-4, 4]` (a negative `φ` through `sin(-φ)`, `cos(-φ)`). -/
def tSinCosPt (φ : α) : Ival α × Ival α :=
  if !isFin φ then (tPm1, tPm1) else
  if isNonneg φ then (tSinCos2 φ).2 else
  let r := (tSinCos2 (neg φ)).2
  (r.1.neg, r.2)

/-- The hull of two enclosures with the ends replaced by `-1` or `1` where a critical point may lie
in between (`iv_sin`, `iv_cos`). -/
def tHull (A B : Ival α) (top bot : Bool) : Ival α :=
  let l := minChk A.lo B.lo
  let h := maxChk A.hi B.hi
  Ival.mkChk (if bot then neg oneUp else l.1) (if top then oneUp else h.1)
    (A.ok && B.ok && (bot || l.2) && (top || h.2) && isFin (oneUp : α))

/-- `iv_sin` on `[lo, hi] ⊆ [-4, 4]` (critical points `±π/2`), `[-1, 1]` otherwise. -/
def tSinIv (lo hi : α) : Ival α :=
  let M : α := ofIntDn 4
  if !(leFin (neg M) lo && leFin hi M && leFin lo hi) then tPm1 else
  let pl : α × Bool := Elem.piHalfLo
  let ph : α × Bool := Elem.piHalfHi
  let top := !(pl.2 && ph.2 && (ltC hi pl.1 || ltC ph.1 lo))
  let bot := !(pl.2 && ph.2 && (ltC hi (neg ph.1) || ltC (neg pl.1) lo))
  tHull (tSinCosPt lo).1 (tSinCosPt hi).1 top bot

/-- `iv_cos` on `[lo, hi] ⊆ [-4, 4]` (critical points `0`, `±π`), `[-1, 1]` otherwise. -/
def tCosIv (lo hi : α) : Ival α :=
  let M : α := ofIntDn 4
  if !(leFin (neg M) lo && leFin hi M && leFin lo hi) then tPm1 else
  let pl : α × Bool := Elem.piLo
  let ph : α × Bool := Elem.piHi
  let top := !(isPos (neg hi) || isPos lo)
  let bot := !(pl.2 && ph.2 &&
    ((ltC (neg pl.1) lo && ltC hi pl.1) || ltC ph.1 lo || ltC hi (neg ph.1)))
  tHull (tSinCosPt lo).2 (tSinCosPt hi).2 top bot

/-! ## Code 5: the structure-free arc formula (`_core_univ`) -/

/-- Code 5. -/
def codeUniv : Nat := 5

/-- Every interval of the box is valid. -/
def boxOk (B : V9 (Ival α)) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun c => (B.ent i c).ok

/-- The component `D + 2π m` of `P ∩ Q` on one circle: its length `L` is added to `acc.1`, and
`2 sin(L/2) (cos μ u - sin μ u⊥, ...)` (`μ` its midpoint) to `acc.2`. -/
def univStep (D a b ux uy : Ival α) (acc : Ival α × Ival α × Ival α) (m : Int) :
    Ival α × Ival α × Ival α :=
  let E := if m = 0 then D else D.add ((Ival.ofInt m).mul twoPiIv)
  let s := (a.add b).sub E.abs
  let c := Ival.max Ival.zero (Ival.min s (two.mul (Ival.min a b)))
  if c.ok && isNonpos c.hi then acc else
  let L := acc.1.add c
  let b0 := Ival.max (E.sub a) b.neg
  let b1 := Ival.min (E.add a) b
  let mu := clampIv ((b0.add b1).mul halfIv) (neg b.hi) b.hi
  if !(mu.ok && c.ok && b.ok) then (L, badI, badI) else
  if ltC mu.hi mu.lo then (L, acc.2) else
  let ch := c.mul halfIv
  let s2 := if ch.ok then clampLo (tSinIv ch.lo ch.hi) zeroDn else badI
  let cm := tCosIv mu.lo mu.hi
  let sm := tSinIv mu.lo mu.hi
  let vx := (cm.mul ux).sub (sm.mul uy)
  let vy := (cm.mul uy).add (sm.mul ux)
  let f := two.mul s2
  (L, acc.2.1.add (f.mul vx), acc.2.2.add (f.mul vy))

/-- `Δᵢ`: the angle from `c_k - cᵢ` to `cⱼ - cᵢ` (`j = i + 1`, `k = i + 2`). -/
def univD (PB : Pairs (PairB α)) (i : Fin 3) : Ival α :=
  let wj := wOf PB i (nxt i)
  let wk := wOf PB i (prv i)
  atan2Iv ((wk.1.mul wj.2).sub (wk.2.mul wj.1)) ((wk.1.mul wj.1).add (wk.2.mul wj.2))

/-- The arc data `(L, nₓ, n_y)` of circle `i` (`_core_univ`). -/
def univCirc (PG : Pairs (PairG α)) (i : Fin 3) (D : Ival α) : Ival α × Ival α × Ival α :=
  let u := uOf PG i (prv i)
  [-1, 0, 1].foldl (univStep D (delOf PG i (nxt i)) (delOf PG i (prv i)) u.1 u.2)
    (Ival.zero, Ival.zero, Ival.zero)

/-- **`_core_univ`**: the gradient by the structure-free arc formula (code 5), if every radius and
every centre distance is certified positive and the three angles `Δᵢ` are defined. -/
def univG (B : V9 (Ival α)) : Option (V9 (Ival α)) :=
  if !(isPos (B.rr 0).lo && isPos (B.rr 1).lo && isPos (B.rr 2).lo) then none else
  if !(boxOk B) then none else
  let PB := allPairB B
  if !(isPos PB.p01.d.lo && isPos PB.p02.d.lo && isPos PB.p12.d.lo) then none else
  if !(PB.p01.d.ok && PB.p02.d.ok && PB.p12.d.ok) then none else
  let D0 := univD PB 0
  let D1 := univD PB 1
  let D2 := univD PB 2
  if !(D0.ok && D1.ok && D2.ok) then none else
  let PG := allPairG B PB
  let A0 := univCirc PG 0 D0
  let A1 := univCirc PG 1 D1
  let A2 := univCirc PG 2 D2
  let Af : Fin 3 → Ival α × Ival α × Ival α := fun i =>
    if i.val = 0 then A0 else if i.val = 1 then A1 else A2
  some (V9.ofFn fun i c =>
    if c.val = 0 then (B.rr i).mul (Af i).2.1
    else if c.val = 1 then (B.rr i).mul (Af i).2.2
    else (B.rr i).mul (Af i).1)

/-- `_grad_any`: `core`, and code 5 where `core` certifies nothing. -/
def coreU (B : V9 (Ival α)) : Core α :=
  let C := core B
  if C.code == codeNone then
    match univG B with
    | some G => ⟨codeUniv, G, [], 0⟩
    | none => C
  else C

/-- The gradient of a box from the core `C`: for code 4 the certificate gradient `gc B` (`gradCert`),
else code 5's `univG` (not `arcsG`, which has no proof); `C.G` for codes 1, 2, 3, 5. Code 0 and code 4
without either gradient take the Lipschitz rows with lens caps `lipLG` (in place of `_crude_grad`). -/
def gradOf (gc : V9 (Ival α) → Option (V9 (Ival α))) (B : V9 (Ival α)) (C : Core α) : V9 (Ival α) :=
  if C.code == codeNone then lipLG B
  else if C.code == codeArcs then
    match gc B with
    | some G => G
    | none => match univG B with
      | some G => G
      | none => lipLG B
  else C.G

/-- `[0, min π rᵢ²]`. -/
def capIv (B : V9 (Ival α)) : Ival α :=
  Ival.mkChk zeroDn (minA (minA (discHi B 0) (discHi B 1)) (discHi B 2))
    ((Elem.piHi : α × Bool).2 && sqOk B 0 && sqOk B 1 && sqOk B 2)

/-- The value enclosure before the mean-value form: inclusion for code 0, Euler's relation for codes 2
and 3, inclusion (with the Green value on point boxes) for codes 4 and 5. -/
def baseVal (B : V9 (Ival α)) (C : Core α) (G : V9 (Ival α)) : Ival α :=
  if C.code == codeNone then inclusion B
  else if C.code == codeDisc || C.code == codeLens then (eulerIv B G).meet (capIv B)
  else
    let I := (inclusion B).meet (capIv B)
    if isPoint B then
      match valCert B with
      | some V => I.meet V
      | none => I
    else I

/-- The value at the midpoint box `M`: Euler's relation for codes 1 to 3, the Green value otherwise. -/
def midVal (gc : V9 (Ival α) → Option (V9 (Ival α))) (M : V9 (Ival α)) : Option (Ival α) :=
  let CM := coreU M
  if CM.code == codeEmpty || CM.code == codeDisc || CM.code == codeLens then
    some (eulerIv M (gradOf gc M CM))
  else valCert M

/-- The mean-value form met with `base`. -/
def mvVal (gc : V9 (Ival α) → Option (V9 (Ival α))) (B : V9 (Ival α)) (C : Core α)
    (G : V9 (Ival α)) (base : Ival α) : Ival α :=
  if C.code != codeNone && !(isPoint B) && !(coincPossible B) && midsIn B then
    match midVal gc (midBox B) with
    | some V => base.meet (mvSum B (midBox B) G V)
    | none => base
  else base

/-- The value enclosure and the gradient over a box with all radii positive or one radius `≤ 0`
(`_area_grad_pos`). -/
def areaGradPos (gc : V9 (Ival α) → Option (V9 (Ival α))) (B : V9 (Ival α)) :
    Ival α × V9 (Ival α) × Nat :=
  let C := coreU B
  if C.code == codeEmpty then (Ival.mkChk zeroDn zeroUp true, C.G, codeEmpty) else
  let G := gradOf gc B C
  (clampLo (mvVal gc B C G (baseVal B C G)) zeroDn, G, C.code)

/-- A radius interval with a lower end that is not certified positive, replaced by its upper end. -/
def raiseR (I : Ival α) : Ival α := if isPos I.lo then I else Ival.mkChk I.hi I.hi I.ok

/-- The box with such radii raised to their upper ends. -/
def raiseBox (B : V9 (Ival α)) : V9 (Ival α) :=
  V9.ofFn fun i c => if c.val = 2 then raiseR (B.ent i c) else B.ent i c

/-- **`_area_grad`**: value enclosure, gradient enclosure and code over the box. -/
def areaGrad (gc : V9 (Ival α) → Option (V9 (Ival α))) (B : V9 (Ival α)) :
    Ival α × V9 (Ival α) × Nat :=
  if !(boxOk B) then (badI, V9.ofFn fun _ _ => badI, codeNone)
  else if isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi then
    (Ival.mkChk zeroDn zeroUp true, zeroG, codeEmpty)
  else if isPos (B.rr 0).lo && isPos (B.rr 1).lo && isPos (B.rr 2).lo then areaGradPos gc B
  else
    let r2 := areaGradPos gc (raiseBox B)
    let inc := inclusion B
    let hi := if r2.1.ok && le r2.1.hi inc.hi then r2.1.hi else inc.hi
    (Ival.mkChk zeroDn hi inc.ok, lipG B, codeNone)

/-! ## Second derivatives -/

/-- `_vertex_dalpha`: for the vertex `X_ij^s` on circle `i` at the angle `α = θᵢⱼ + s δᵢⱼ`, the
enclosures of `∂α/∂xₙ` and of `cos α`, `sin α`; `ok = false` if the half chord may vanish. -/
structure VDer (α : Type) where
  ok : Bool
  D : V9 (Ival α)
  cos : Ival α
  sin : Ival α

/-- `_vertex_dalpha`. -/
def vertexDalpha (B : V9 (Ival α)) (PB : Pairs (PairB α)) (PG : Pairs (PairG α)) (i j : Fin 3)
    (s : Bool) : VDer α :=
  let d := dOf PB i j
  let h := hOf PG i j
  let aij := aOf PG i j
  let aji := aOf PG j i
  let u := uOf PG i j
  let ri := B.rr i
  let rj := B.rr j
  let dh := d.mul h
  let q0 := aji.div dh
  let q := if s then q0 else q0.neg
  let idv := Ival.one.div d
  let ax := (u.2.neg.mul idv).sub (q.mul u.1)
  let ay := (u.1.mul idv).sub (q.mul u.2)
  let vj0 := rj.div dh
  let vj := if s then vj0 else vj0.neg
  let vi0 := (((ri.sqr.add rj.sqr).sub d.sqr)).div (two.mul (dh.mul ri))
  let vi := if s then vi0.neg else vi0
  let D : V9 (Ival α) := V9.ofFn fun i' c =>
    if i' = j then (if c.val = 0 then ax else if c.val = 1 then ay else vj)
    else if i' = i then (if c.val = 0 then ax.neg else if c.val = 1 then ay.neg else vi)
    else Ival.zero
  let p1 := aij.mul u.1
  let p2 := h.mul u.2
  let co := (if s then p1.sub p2 else p1.add p2).div ri
  let p3 := aij.mul u.2
  let p4 := h.mul u.1
  let si := (if s then p3.add p4 else p3.sub p4).div ri
  let unit : Ival α := Ival.mkChk (neg oneUp) oneUp true
  ⟨isPos h.lo && isPos d.lo && h.ok && d.ok, D, co.meet unit, si.meet unit⟩

/-- The contribution of one arc to the row `(i, c)` and column `n` of the Hessian. -/
def arcTerm (ri : Ival α) (V0 V1 : VDer α) (c n : Fin 9) : Ival α :=
  let d0 := V0.D.get n
  let d1 := V1.D.get n
  if c.val = 2 then ri.mul (d1.sub d0)
  else if c.val = 0 then ri.mul ((V1.cos.mul d1).sub (V0.cos.mul d0))
  else ri.mul ((V1.sin.mul d1).sub (V0.sin.mul d0))

/-- The vertex data of an arc. -/
structure ArcV (α : Type) where
  i : Fin 3
  V0 : VDer α
  V1 : VDer α

/-- The Hessian before symmetrization: row `m = 3 i + c`, column `n`. -/
def hessRaw (B : V9 (Ival α)) (G : V9 (Ival α)) (AV : List (ArcV α)) (m n : Fin 9) : Ival α :=
  let i : Fin 3 := ⟨m.val / 3, by omega⟩
  let c : Fin 9 := ⟨m.val % 3, by omega⟩
  let ri := B.rr i
  let s := AV.foldl (fun acc a => if a.i = i then acc.add (arcTerm ri a.V0 a.V1 c n) else acc)
    Ival.zero
  let seen := AV.any fun a => a.i = i
  if seen && n.val = 3 * i.val + 2 then s.add ((widenTiny (G.get m)).div ri) else s

/-- The symmetric Hessian from the raw one: each entry is intersected with its transpose; `ok`
fails if an intersection is empty. -/
def symH (Hr : Fin 9 → Fin 9 → Ival α) : V9 (V9 (Ival α)) × Bool :=
  -- the meet with the transpose; an entry with an infinite end (`ok = false`) is replaced by the other
  let ent (m n : Fin 9) : Ival α :=
    let a := Hr m n
    let b := Hr n m
    if a.ok && b.ok then a.meet b else if a.ok then a else b
  let Hm : Fin 9 → V9 (Ival α) := fun m =>
    ⟨ent m 0, ent m 1, ent m 2, ent m 3, ent m 4, ent m 5, ent m 6, ent m 7, ent m 8⟩
  let H : V9 (V9 (Ival α)) := ⟨Hm 0, Hm 1, Hm 2, Hm 3, Hm 4, Hm 5, Hm 6, Hm 7, Hm 8⟩
  let okE (m n : Fin 9) : Bool := let e := H.get m |>.get n; e.ok && le e.lo e.hi
  let ok := (List.finRange 9).all fun m => (List.finRange 9).all fun n => okE m n
  (H, ok)

/-- The zero Hessian. -/
def zeroH : V9 (V9 (Ival α)) := V9.ofFn fun _ _ => zeroG

/-- **`_hess_from_arcs`**: the Hessian on a box with a certified structure (codes 1 to 4). -/
def hessArcs (B : V9 (Ival α)) (C : Core α) : V9 (V9 (Ival α)) × Bool :=
  if C.code == codeEmpty then (zeroH, true)
  else if C.code == codeDisc then
    (V9.ofFn fun i c => V9.ofFn fun i' c' =>
      if i = C.disc && c.val = 2 && i' = C.disc && c'.val = 2 then twoPiIv else Ival.zero, true)
  else
  let PB := allPairB B
  let PG := allPairG B PB
  let AV : List (ArcV α) := C.arcs.map fun a =>
    ⟨a.i, vertexDalpha B PB PG a.i a.j0 a.s0, vertexDalpha B PB PG a.i a.j1 a.s1⟩
  let vok := AV.all fun a => a.V0.ok && a.V1.ok
  -- the raw Hessian, computed once into a table
  let rowOf (m : Fin 9) : V9 (Ival α) :=
    ⟨hessRaw B C.G AV m 0, hessRaw B C.G AV m 1, hessRaw B C.G AV m 2, hessRaw B C.G AV m 3,
      hessRaw B C.G AV m 4, hessRaw B C.G AV m 5, hessRaw B C.G AV m 6, hessRaw B C.G AV m 7,
      hessRaw B C.G AV m 8⟩
  let R : V9 (V9 (Ival α)) := ⟨rowOf 0, rowOf 1, rowOf 2, rowOf 3, rowOf 4, rowOf 5, rowOf 6,
    rowOf 7, rowOf 8⟩
  let S := symH fun m n => (R.get m).get n
  (S.1, vok && S.2)

/-! ## The Hessian from the certificate (code 4)

Row `(i, c)` of the Hessian is the derivative of the gradient entry `(i, c)` of `gradCertQ`:
`rᵢ Σ_m κ_{m,i} (∂α, cos α ∂α, sin α ∂α)` over the vertices `V_m` of disc `i` (`α` the polar angle of
`V_m - cᵢ`, `∂α` from `vertexDalpha`), plus `G_{ic}/rᵢ` in the column `(i, 2)`. -/

instance : Inhabited (VDer α) := ⟨⟨false, zeroG, Ival.zero, Ival.zero⟩⟩

/-- The vertex data of breakpoint `m + 1` seen from disc `i`. -/
def vdOf (B : V9 (Ival α)) (PB : Pairs (PairB α)) (PG : Pairs (PairG α)) (D : ArrData α) (m : Nat)
    (i : Fin 3) : VDer α :=
  let c := D.brk.getD m 0
  vertexDalpha B PB PG i (vPartner c i) (vSign c i == 1)

/-- The term of one vertex in row `(i, c)`, column `n` (before the factor `rᵢ`). -/
def hvTerm (V : VDer α) (c : Fin 3) (n : Fin 9) : Ival α :=
  if c = 2 then V.D.get n
  else if c = 0 then V.cos.mul (V.D.get n)
  else V.sin.mul (V.D.get n)

/-- The raw Hessian on the turned box `B` from the certificate `D` and the gradient `G` of
`gradCertQ`, or `none` if a vertex datum is not certified. -/
def hessCertQ (B : V9 (Ival α)) (D : ArrData α) (G : V9 (Ival α)) : Option (V9 (V9 (Ival α))) :=
  let PB := allPairB B
  let PG := allPairG B PB
  let N := D.brk.length
  let vds : List (List (VDer α)) :=
    (List.range N).map fun m => (List.finRange 3).map fun i => vdOf B PB PG D m i
  let vd (m : Nat) (i : Fin 3) : VDer α := (vds.getD m []).getD i.val default
  let okv := (List.range N).all fun m => (List.finRange 3).all fun i =>
    coefI D m i == 0 || (vd m i).ok
  if !okv then none else
  some (V9.ofFn fun i c => V9.ofFn fun i' c' =>
    let n : Fin 9 := ⟨3 * i'.val + c'.val, by omega⟩
    let S := (B.rr i).mul (sumIv (fun m => scaleI (coefI D m i) (hvTerm (vd m i) c n)) N)
    if i' = i && c' = 2 then S.add ((widenTiny (G.ent i c)).div (B.rr i)) else S)

/-- One inverse quarter turn of a Hessian (rows and columns). -/
def unrotH1 (H : V9 (V9 (Ival α))) : V9 (V9 (Ival α)) :=
  let H' := H.map unrot1
  let ng (v : V9 (Ival α)) : V9 (Ival α) := v.map Ival.neg
  ⟨H'.y0, ng H'.x0, H'.r0, H'.y1, ng H'.x1, H'.r1, H'.y2, ng H'.x2, H'.r2⟩

/-- `q` inverse quarter turns of a Hessian. -/
def unrotHQ : Nat → V9 (V9 (Ival α)) → V9 (V9 (Ival α))
  | 0, H => H
  | q + 1, H => unrotHQ q (unrotH1 H)

/-- **The raw Hessian of a code-4 box from the arrangement certificate** (rows: derivatives of the
gradient entries). -/
def hessCert (B0 : V9 (Ival α)) : Option (V9 (V9 (Ival α))) :=
  match arrCert B0 with
  | none => none
  | some D =>
    match gradCertQ (rotQ D.q B0) D with
    | none => none
    | some G => (hessCertQ (rotQ D.q B0) D G).map (unrotHQ D.q)

/-- One entry of the meet with the transpose (as `symH`): an entry with an infinite end (`ok = false`)
is replaced by the other. -/
def symEnt (a b : Ival α) : Ival α :=
  if a.ok && b.ok then a.meet b else if a.ok then a else b

/-- **The certificate Hessian of a code-4 box met with its transpose** (the Hessian is symmetric). -/
def hessCertSym0 (B0 : V9 (Ival α)) : Option (V9 (V9 (Ival α))) :=
  (hessCert B0).map fun H => V9.ofFn fun i c => V9.ofFn fun i' c' =>
    symEnt ((H.ent i c).ent i' c') ((H.ent i' c').ent i c)

/-! ## Certificates on pieces of the box

Where the certificate of the whole box fails (two breakpoints with overlapping directions next to a
near triple point), the box is halved along its widest entry, the halves overlapping by `1/64` of the
width, at most `splitDepth` times; gradient and Hessian are the hulls over the pieces. Not in
`vp_geom_tri.py`. -/

/-- `B` with entry `(i, c)` replaced by `I`. -/
def setE (B : V9 (Ival α)) (i c : Fin 3) (I : Ival α) : V9 (Ival α) :=
  V9.ofFn fun i' c' => if i' = i ∧ c' = c then I else B.ent i' c'

/-- The entry of largest width (a choice). -/
def widest (B : V9 (Ival α)) : Fin 3 × Fin 3 :=
  let w (k : Fin 3 × Fin 3) : α := subUp (B.ent k.1 k.2).hi (B.ent k.1 k.2).lo
  let ks : List (Fin 3 × Fin 3) :=
    (List.finRange 3).flatMap fun i => (List.finRange 3).map fun c => (i, c)
  ks.foldl (fun acc k => if ltC (w acc) (w k) then k else acc) (0, 0)

/-- The two overlapping halves `[lo, q₁]`, `[q₂, hi]` (`q₂ < q₁`) of `B` along entry `k`. -/
def halves (B : V9 (Ival α)) (k : Fin 3 × Fin 3) : Option (V9 (Ival α) × V9 (Ival α)) :=
  let I := B.ent k.1 k.2
  let m := midOf I
  let e := mulUp (subUp I.hi I.lo) (ofDyadicUp 1 6)
  let q1 := addUp m e
  let q2 := subDn m e
  if I.ok && ltC q2 q1 then
    some (setE B k.1 k.2 (Ival.mkChk I.lo q1 true), setE B k.1 k.2 (Ival.mkChk q2 I.hi true))
  else none

/-- The hull of two intervals (invalid if the ends cannot be compared). -/
def hullI (a b : Ival α) : Ival α :=
  let lo := if leFin a.lo b.lo then a.lo else b.lo
  let hi := if leFin a.hi b.hi then b.hi else a.hi
  Ival.mkChk lo hi (a.ok && b.ok && (leFin a.lo b.lo || leFin b.lo a.lo) &&
    (leFin a.hi b.hi || leFin b.hi a.hi))

/-- The entrywise hull of two gradient and Hessian pairs. -/
def hullGH (P Q : V9 (Ival α) × V9 (V9 (Ival α))) : V9 (Ival α) × V9 (V9 (Ival α)) :=
  (V9.ofFn fun i c => hullI (P.1.ent i c) (Q.1.ent i c),
    V9.ofFn fun i c => V9.ofFn fun i' c' => hullI ((P.2.ent i c).ent i' c') ((Q.2.ent i c).ent i' c'))

/-- Gradient and Hessian of one certificate. -/
def certLeaf (B : V9 (Ival α)) : Option (V9 (Ival α) × V9 (V9 (Ival α))) :=
  match gradCert0 B, hessCertSym0 B with
  | some G, some H => some (G, H)
  | _, _ => none

/-- The certificates of the pieces of `B` (`d` halvings at most). -/
def certSplit : Nat → V9 (Ival α) → Option (V9 (Ival α) × V9 (V9 (Ival α)))
  | 0, _ => none
  | d + 1, B =>
    match halves B (widest B) with
    | none => none
    | some (B1, B2) =>
      let tr : V9 (Ival α) → Option (V9 (Ival α) × V9 (V9 (Ival α))) := fun S =>
        match certLeaf S with
        | some r => some r
        | none => certSplit d S
      match tr B1 with
      | none => none
      | some r1 => (tr B2).map (hullGH r1)

/-- The number of halvings. -/
def splitDepth : Nat := 10

/-- **The gradient of a code-4 box from the arrangement certificates** (of the box, else of pieces). -/
def gradCert (B : V9 (Ival α)) : Option (V9 (Ival α)) :=
  match gradCert0 B with
  | some G => some G
  | none => if (core B).code == codeArcs then (certSplit splitDepth B).map (·.1) else none

/-- **The symmetric Hessian of a code-4 box from the arrangement certificates** (of the box, else of
pieces). -/
def hessCertSym (B : V9 (Ival α)) : Option (V9 (V9 (Ival α))) :=
  match gradCert0 B with
  | some _ => hessCertSym0 B
  | none => if (core B).code == codeArcs then (certSplit splitDepth B).map (·.2) else none

/-! ## The API -/

/-- **`tri_iv`**: enclosure of `|D₀ ∩ D₁ ∩ D₂|` over the box and the code. -/
def triIv (B : V9 (Ival α)) : Ival α × Nat :=
  let r := areaGrad gradCert B
  (r.1, r.2.2)

/-- **`tri_area_grad_iv`**: value enclosure, gradient enclosure and code. -/
def triAreaGrad (B : V9 (Ival α)) : Ival α × V9 (Ival α) × Nat := areaGrad gradCert B

/-- The infinite Hessian (`hess_ok = 0`). -/
def badH : V9 (V9 (Ival α)) := V9.ofFn fun _ _ => V9.ofFn fun _ _ => badI

/-- Entry `c` of the unit vector `u` (`0`: `x`, otherwise `y`). -/
def lensUc (u : Ival α × Ival α) (c : Fin 3) : Ival α := if c.val = 0 then u.1 else u.2

/-- The centre block `A_dd u uᵀ + L (I - u uᵀ)/d` of the lens Hessian (`L = ∂A/∂d`). -/
def lensE (Hdd Lr dI : Ival α) (u : Ival α × Ival α) (c c' : Fin 3) : Ival α :=
  let p := (lensUc u c).mul (lensUc u c')
  let dl : Ival α := if c = c' then Ival.one else Ival.zero
  (Hdd.mul p).add (Lr.mul ((dl.sub p).div dI))

/-- The sign `-1` for the disc `i`. -/
def lensSg (i a : Fin 3) (I : Ival α) : Ival α := if a = i then I.neg else I

/-- Entry `((a, b), (a', b'))` of the lens Hessian in the nine coordinates. -/
def lensEnt (H : LensJ.LHess α) (u : Ival α × Ival α) (Lr dI : Ival α) (i j a b a' b' : Fin 3) :
    Ival α :=
  if (a = i ∨ a = j) ∧ (a' = i ∨ a' = j) then
    if b.val = 2 ∧ b'.val = 2 then
      (if a = i ∧ a' = i then H.aa else if a = j ∧ a' = j then H.bb else H.ab)
    else if b.val = 2 then lensSg i a' ((if a = i then H.da else H.db).mul (lensUc u b'))
    else if b'.val = 2 then lensSg i a ((if a' = i then H.da else H.db).mul (lensUc u b))
    else lensSg i a (lensSg i a' (lensE H.dd Lr dI u b b'))
  else Ival.zero

/-- The Hessian of a lens box (code 3, crossing pair `i < j`) in the nine coordinates, from the six
entries of `LensJ.lensHessIv` in `(d, rᵢ, rⱼ)` (`d = |cᵢ - cⱼ|`), the unit vector `u` from `cᵢ` to
`cⱼ` and `∂A/∂d = -2h`: the centre blocks are `±(A_dd u uᵀ - 2h (I - u uᵀ)/d)`, the mixed entries
`±A_ad u`, `±A_bd u`; `false` unless the lens test of `lensHessIv` passes with region `1`. -/
def lensH9 (B : V9 (Ival α)) (i j : Fin 3) : V9 (V9 (Ival α)) × Bool :=
  let PB := allPairB B
  let PG := allPairG B PB
  let P := PB.get i j
  let al := (B.rr i).lo
  let ah := (B.rr i).hi
  let bl := (B.rr j).lo
  let bh := (B.rr j).hi
  let hr := LensJ.lensHessIv P.d.lo P.d.hi al ah bl bh
  let reg := LensJ.lensReg (LensJ.clampLo P.d.lo) (LensJ.clampHi P.d.hi) al ah bl bh
  let ok := !hr.1 && reg == 1 && P.d.ok && (B.rr i).ok && (B.rr j).ok
  let u := uOf PG i j
  let Lr : Ival α := (two.mul (hOf PG i j)).neg
  (V9.ofFn fun a b => V9.ofFn fun a' b' => lensEnt hr.2 u Lr P.d i j a b a' b', ok)

/-- **`tri_hess_iv`**: gradient, Hessian, code and `hess_ok`. -/
def triHess (B : V9 (Ival α)) : V9 (Ival α) × V9 (V9 (Ival α)) × Nat × Bool :=
  if !(boxOk B) then (V9.ofFn fun _ _ => badI, badH, codeNone, false)
  else if isNonpos (B.rr 0).hi || isNonpos (B.rr 1).hi || isNonpos (B.rr 2).hi then
    (zeroG, zeroH, codeEmpty, true)
  else
  let C := coreU B
  if C.code == codeNone then (lipG B, badH, codeNone, false)
  else if C.code == codeUniv then (C.G, badH, codeUniv, false)
  else if C.code == codeArcs then
    match hessCertSym B with
    | some H => (C.G, H, codeArcs, true)
    | none => (C.G, badH, codeArcs, false)
  else if C.code == codeLens then
    let ij := (C.arcs.headD ⟨0, 1, false, 1, true⟩)
    let H := lensH9 B ij.i ij.j0
    if H.2 then (C.G, H.1, codeLens, true) else (C.G, badH, codeLens, false)
  else
    let H := hessArcs B C
    if H.2 then (C.G, H.1, C.code, true) else (C.G, badH, C.code, false)

end Tri

end Gap2

end TSPCheckL2
