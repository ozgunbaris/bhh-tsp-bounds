/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.T2
import TSPCheck.Lower.T2Ring.Acos

/-!
# Faster half-angles, ring bounds and free areas

Helper module of WP-N12a for the check of Proposition 8.12 (`prop:cells2`, paper:1510-1555):

* `atanLoU`, `atanHiU`, `acosLoT`, `acosHiT`: bounds of the arctangent on `[0, 1]` and of the
  arccosine. The arctangent is reduced by a table of 33 values,
  `arctan Z = arctan (k/32) + arctan ((Z - k/32)/(1 + Z k/32))` (`Real.arctan_add`), with the
  bounds of `arctan (k/32)` from WP-N2a's `Elem.atanLo`, `Elem.atanHi` (computed once) and the
  alternating series of 4 or 5 terms for the reduced argument, `|t| ≤ 1/64` up to rounding.
  WP-N2a's functions halve the argument down to `1/8` and sum 12 or 13 terms. The arccosine is
  `2 arctan √((1 - x)/(1 + x))` for `x ∈ [0, 1]`, as in WP-N2a (paper:4208), and
  `π - arccos (-x)` for `x ∈ [-1, 0]`.
* `psiHiD`, `psiLoD`: bounds of the half-angle `ψ(s; λ, b)` over an enclosure of `λ` from one
  bound of `λ/(2s) + (s² - b²)/(2λs)`, computed with scalar directed rounding as the paper's
  `cov_angle_hi` and `cov_angle_lo` do (`cert/verified.py`, `cert/verified_ext.py`), instead of
  WP-N3b's interval form `Ring.psiHi`.
* `thetaLoD`, `ringLoD`: a lower bound of `2π - Ω(a, b, ω)` (Lemma 6.6) with
  `Ω = min (2π, max (min (2a + 2b, a + b + ω), 2a, 2b))`, as the paper's `arcs_union_hi`,
  and of the ring area `½ (s'² - s²) θ`.
* `stripRingLoD`, `ringLoopD`, `ringsLoD`, `freeLoD`, `freeKD`, `ringKD`: WP-N3b's ring bound of
  Lemma 6.6 and WP-N6's free area of Lemma 8.10 with these pieces.

The values differ from WP-N2a's, WP-N3b's and WP-N6's in the last bits; the soundness proofs are in
`TSPConstant/Cert/T2RingSound/Fast.lean`. The code is total and imports only core Lean.
-/

namespace TSPCheck

namespace WP_N12a

open DirArith

variable {α : Type} [DirArith α]

/-! ## The arctangent from a table -/

/-- Lower bounds of `arctan (k/32)`, `k ≤ 32` (WP-N2a's `Elem.atanLo` at the exact `k/32`). -/
def atanTabLo : Array (α × Bool) :=
  ((List.range 33).map fun (k : Nat) => Elem.atanLo (Elem.cDn (k : Int) 5)).toArray

/-- Upper bounds of `arctan (k/32)`, `k ≤ 32` (WP-N2a's `Elem.atanHi` at the exact `k/32`). -/
def atanTabHi : Array (α × Bool) :=
  ((List.range 33).map fun (k : Nat) => Elem.atanHi (Elem.cUp (k : Int) 5)).toArray

/-- The thresholds `(2j + 1)/64`, `j < 32`, rounded down. -/
def thrTab : Array α :=
  ((List.range 32).map fun j => ofDyadicDn ((2 * j + 1 : Nat) : Int) 6).toArray

/-- Binary search for the number of thresholds at most `z`. -/
def idxLoop (z : α) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      if le (thrTab.getD mid z) z then idxLoop z f (mid + 1) hi else idxLoop z f lo mid
    else lo

/-- The index `k ≤ 32` of the table entry `k/32` next to `z ∈ [0, 1]`. Any index gives a valid
bound; this one gives `|z - k/32| ≤ 1/64` up to rounding. -/
@[inline] def tabIdx (z : α) : Nat := idxLoop z 6 0 32

/-- Lower bound of `arctan Q` at the point `Q = val q ∈ [0, 1/2]`: the alternating partial sum
with 4 terms. -/
def atanSer4 (q : α) : α × Bool :=
  Elem.mulLo (Elem.chk q) (atanHornerQ (Elem.mulLo (Elem.chk q) (Elem.chk q))
    (Elem.mulHi (Elem.chk q) (Elem.chk q)) 4 false Elem.zLo)

/-- Upper bound of `arctan Q` at the point `Q = val q ∈ [0, 1/2]`: the alternating partial sum
with 5 terms. -/
def atanSer5 (q : α) : α × Bool :=
  Elem.mulHi (Elem.chk q) (atanHornerQ (Elem.mulLo (Elem.chk q) (Elem.chk q))
    (Elem.mulHi (Elem.chk q) (Elem.chk q)) 5 false Elem.zLo)

/-- Lower bound of `arctan T` from a lower bound `t` of `T`, for `|val t| ≤ 1/2`. -/
@[inline] def atanSmallLo (t : α × Bool) : α × Bool :=
  if Elem.nonneg t.1 && Elem.leC t.1 (ofDyadicDn 1 1) then Elem.withFlag t.2 (atanSer4 t.1)
  else
    let u := DirArith.neg t.1
    if Elem.nonneg u && Elem.leC u (ofDyadicDn 1 1) then
      Elem.withFlag t.2 (Elem.negB (atanSer5 u))
    else (t.1, false)

/-- Upper bound of `arctan T` from an upper bound `t` of `T`, for `|val t| ≤ 1/2`. -/
@[inline] def atanSmallHi (t : α × Bool) : α × Bool :=
  if Elem.nonneg t.1 && Elem.leC t.1 (ofDyadicDn 1 1) then Elem.withFlag t.2 (atanSer5 t.1)
  else
    let u := DirArith.neg t.1
    if Elem.nonneg u && Elem.leC u (ofDyadicDn 1 1) then
      Elem.withFlag t.2 (Elem.negB (atanSer4 u))
    else (t.1, false)

/-- Lower bound of `arctan Z` at the point `Z = val z ∈ [0, 1]`, from the table entry `k` and a
lower bound of the reduced argument `(Z - k/32)/(1 + Z k/32)`. -/
def atanLoU (z : α) : α × Bool :=
  let k := tabIdx z
  let num := Elem.subLo (Elem.chk z) (Elem.cUp (k : Int) 5)
  let t : α × Bool :=
    if Elem.nonneg num.1 then
      Elem.divLo num (Elem.addHi (Elem.cUp 1 0) (Elem.mulHi (Elem.chk z) (Elem.cUp (k : Int) 5)))
    else if Elem.nonpos num.1 then
      Elem.negB (Elem.divHi (Elem.negB num)
        (Elem.addLo (Elem.cDn 1 0) (Elem.mulLo (Elem.chk z) (Elem.cDn (k : Int) 5))))
    else (num.1, false)
  Elem.addLo (atanTabLo.getD k Elem.zLo) (atanSmallLo t)

/-- Upper bound of `arctan Z` at the point `Z = val z ∈ [0, 1]` (as `atanLoU`). -/
def atanHiU (z : α) : α × Bool :=
  let k := tabIdx z
  let num := Elem.subHi (Elem.chk z) (Elem.cDn (k : Int) 5)
  let t : α × Bool :=
    if Elem.nonneg num.1 then
      Elem.divHi num (Elem.addLo (Elem.cDn 1 0) (Elem.mulLo (Elem.chk z) (Elem.cDn (k : Int) 5)))
    else if Elem.nonpos num.1 then
      Elem.negB (Elem.divLo (Elem.negB num)
        (Elem.addHi (Elem.cUp 1 0) (Elem.mulHi (Elem.chk z) (Elem.cUp (k : Int) 5))))
    else (num.1, false)
  Elem.addHi (atanTabHi.getD k Elem.piHalfHi) (atanSmallHi t)

/-- **Lower bound of `arccos X`** from an upper bound `x` of `X`: `2 arctan √((1 - p)/(1 + p))`
for `0 ≤ p ≤ 1` and `π - arccos (-p)` for `-1 ≤ p ≤ 0`, so that every arctangent has an argument
in `[0, 1]`. -/
def acosLoT (x : α × Bool) : α × Bool :=
  let p := x.1
  if Elem.leC p (ofDyadicDn (-1) 0) then Elem.withFlag x.2 Elem.piLo
  else if Elem.nonneg p && Elem.leC p (ofDyadicDn 1 0) then
    let z := Elem.sqrtLo (Elem.divLo (Elem.subLo (Elem.cDn 1 0) (Elem.chk p))
      (Elem.addHi (Elem.cUp 1 0) (Elem.chk p)))
    let a := atanLoU z.1
    Elem.withFlag (x.2 && z.2 && Elem.nonneg z.1 && Elem.leC z.1 (ofDyadicDn 1 0))
      (Elem.addLo a a)
  else if Elem.nonpos p && Elem.leC (ofDyadicUp (-1) 0) p then
    let z := Elem.sqrtHi (Elem.divHi (Elem.addHi (Elem.cUp 1 0) (Elem.chk p))
      (Elem.subLo (Elem.cDn 1 0) (Elem.chk p)))
    let a := atanHiU z.1
    Elem.withFlag (x.2 && z.2 && Elem.nonneg z.1 && Elem.leC z.1 (ofDyadicDn 1 0))
      (Elem.subLo Elem.piLo (Elem.addHi a a))
  else Elem.zLo

/-- **Upper bound of `arccos X`** from a lower bound `x` of `X` (as `acosLoT`), at most `π`. -/
def acosHiT (x : α × Bool) : α × Bool :=
  let p := x.1
  if Elem.leC (ofDyadicUp 1 0) p then Elem.withFlag x.2 Elem.zHi
  else if Elem.nonneg p && Elem.leC p (ofDyadicDn 1 0) then
    let z := Elem.sqrtHi (Elem.divHi (Elem.subHi (Elem.cUp 1 0) (Elem.chk p))
      (Elem.addLo (Elem.cDn 1 0) (Elem.chk p)))
    let a := atanHiU z.1
    Elem.minHi (Elem.withFlag (x.2 && z.2 && Elem.nonneg z.1 && Elem.leC z.1 (ofDyadicDn 1 0))
      (Elem.addHi a a)) Elem.piHi
  else if Elem.nonpos p && Elem.leC (ofDyadicUp (-1) 0) p then
    let z := Elem.sqrtLo (Elem.divLo (Elem.addLo (Elem.cDn 1 0) (Elem.chk p))
      (Elem.subHi (Elem.cUp 1 0) (Elem.chk p)))
    let a := atanLoU z.1
    Elem.minHi (Elem.withFlag (x.2 && z.2 && Elem.nonneg z.1 && Elem.leC z.1 (ofDyadicDn 1 0))
      (Elem.subHi Elem.piHi (Elem.addLo a a))) Elem.piHi
  else Elem.piHi

end WP_N12a

namespace T2Ring

open DirArith

variable {α : Type} [DirArith α]

/-! ## Half-angles -/

/-- A lower bound of `λ/(2s) + (s² - b²)/(2λs)` for every `λ` that `lam` encloses (the argument
of the arccosine in `ψ(s; λ, b)`), as the paper's `cov_angle_hi`. -/
@[inline] def cosLo (s b : α) (lam : Ival α) : α × Bool :=
  let s2l := Elem.addLo (Elem.chk s) (Elem.chk s)
  let s2h := Elem.addHi (Elem.chk s) (Elem.chk s)
  let t1 := Elem.divLo (lam.lo, lam.ok) s2h
  let num := Elem.subLo (Elem.mulLo (Elem.chk s) (Elem.chk s))
    (Elem.mulHi (Elem.chk b) (Elem.chk b))
  let t2 : α × Bool :=
    if Elem.nonneg num.1 then Elem.divLo num (Elem.mulHi (lam.hi, lam.ok) s2h)
    else if Elem.nonpos num.1 then
      Elem.negB (Elem.divHi (Elem.negB num) (Elem.mulLo (lam.lo, lam.ok) s2l))
    else (num.1, false)
  Elem.addLo t1 t2

/-- An upper bound of `λ/(2s) + (s² - b²)/(2λs)` for every `λ` that `lam` encloses, as the
paper's `cov_angle_lo`. -/
@[inline] def cosHi (s b : α) (lam : Ival α) : α × Bool :=
  let s2l := Elem.addLo (Elem.chk s) (Elem.chk s)
  let s2h := Elem.addHi (Elem.chk s) (Elem.chk s)
  let t1 := Elem.divHi (lam.hi, lam.ok) s2l
  let num := Elem.subHi (Elem.mulHi (Elem.chk s) (Elem.chk s))
    (Elem.mulLo (Elem.chk b) (Elem.chk b))
  let t2 : α × Bool :=
    if Elem.nonneg num.1 then Elem.divHi num (Elem.mulLo (lam.lo, lam.ok) s2l)
    else if Elem.nonpos num.1 then
      Elem.negB (Elem.divLo (Elem.negB num) (Elem.mulHi (lam.hi, lam.ok) s2h))
    else (num.1, false)
  Elem.addHi t1 t2

/-- **Upper bound `ψ̄` of `ψ(s; λ, b)`** for every `λ` in `lam`; the flag also certifies `s > 0`,
`λ > 0` and `b ≥ 0`. -/
def psiHiD (s b : α) (lam : Ival α) : α × Bool :=
  let r := Elem.minHi (WP_N12a.acosHiT (cosLo s b lam)) Elem.piHi
  (r.1, r.2 && lam.certPos && Elem.pos s && Elem.nonneg b)

/-- **Lower bound of `ψ(s; λ, b)`** for every `λ` in `lam`; the flag also certifies `s > 0`,
`λ > 0` and `b ≥ 0`. -/
def psiLoD (s b : α) (lam : Ival α) : α × Bool :=
  let r := WP_N12a.acosLoT (cosHi s b lam)
  (r.1, r.2 && lam.certPos && Elem.pos s && Elem.nonneg b)

/-! ## Ring bounds and free areas -/

/-- An upper bound of the larger of the values of two upper bounds, with a certified choice. -/
@[inline] def maxHi (a b : α × Bool) : α × Bool :=
  if le a.1 b.1 then (b.1, a.2 && b.2 && Elem.leC a.1 b.1)
  else (a.1, a.2 && b.2 && Elem.leC b.1 a.1)

/-- An upper bound of the smaller of the values of two upper bounds (either is one). -/
@[inline] def minHi (a b : α × Bool) : α × Bool := if le a.1 b.1 then a else b

/-- **Lower bound of `2π - Ω(a, b, ω)`** (Lemma 6.6) for the values `a`, `b`, `ω` of the upper
bounds `pa`, `pb`, `w` of the two half-angles and the angle:
`Ω = min (2π, max (min (2a + 2b, a + b + ω), 2a, 2b))`, rounded up, as the paper's
`arcs_union_hi`. -/
def thetaLoD (pa pb w : α × Bool) : α × Bool :=
  let a2 := Elem.addHi (Elem.chk pa.1) (Elem.chk pa.1)
  let b2 := Elem.addHi (Elem.chk pb.1) (Elem.chk pb.1)
  let s1 := Elem.addHi a2 b2
  let s2 := Elem.addHi (Elem.addHi (Elem.chk pa.1) (Elem.chk pb.1)) (Elem.chk w.1)
  let om := minHi (Elem.addHi Elem.piHi Elem.piHi) (maxHi (minHi s1 s2) (maxHi a2 b2))
  Elem.withFlag (pa.2 && pb.2 && w.2) (Elem.subLo (Elem.addLo Elem.piLo Elem.piLo) om)

/-- **Lower bound `½ (s'² - s²) θ`** of the ring area from a lower bound `th` of `θ` (WP-N3b's
`Ring.ringLo` with scalar rounding); the flag also certifies that the bound is nonnegative. -/
@[inline] def ringLoD (s s' : α) (th : α × Bool) : α × Bool :=
  let d := Elem.subLo (Elem.mulLo (Elem.chk s') (Elem.chk s'))
    (Elem.mulHi (Elem.chk s) (Elem.chk s))
  let r := Elem.mulLo (Elem.mulLo (Elem.cDn 1 1) d) th
  (r.1, th.2 && r.2 && Elem.nonneg s && Elem.nonneg r.1)

/-- The ring bound of a strip (`Ring.stripRingLo` with `psiHiD`, `thetaLoD`, `ringLoD`): `Δ̲` for
the ring `s < |q - v_i| ≤ s'` outside `B(v_j, b_j) ∪ B(v_k, b_k)`. -/
@[inline] def stripRingLoD (s s' bj bk : α) (lj lk : Ival α) (om : α × Bool) : α × Bool :=
  ringLoD s s' (thetaLoD (psiHiD s bj lj) (psiHiD s bk lk) om)

/-- `FreeArea.ringLoop` with `stripRingLoD`. -/
def ringLoopD (x1 x2 : α) (l1 l2 : Ival α) (om : α × Bool) (start step cap : α) :
    Nat → Nat → α → α × Bool → α × Bool
  | 0, _, _, acc => acc
  | n + 1, m, prev, acc =>
    let nxt := FreeArea.nextEdge start step cap n m
    if Elem.leC prev nxt && Elem.leC nxt cap then
      ringLoopD x1 x2 l1 l2 om start step cap n (m + 1) nxt
        (FreeArea.addPos acc (stripRingLoD prev nxt x1 x2 l1 l2 om))
    else ringLoopD x1 x2 l1 l2 om start step cap n (m + 1) prev acc

/-- `FreeArea.ringsLo` with `stripRingLoD`. -/
@[inline] def ringsLoD (x1 x2 : α) (l1 l2 : Ival α) (om : α × Bool) (lo hi : α) (n : Nat) :
    α × Bool :=
  if Elem.leC hi lo then Elem.zLo
  else
    let step := (Elem.divLo (Elem.subLo (Elem.chk hi) (Elem.chk lo)) (Elem.cUp n 0)).1
    ringLoopD x1 x2 l1 l2 om lo step hi n 0 lo Elem.zLo

/-- **Lemma 8.10 (free area)**: `FreeArea.freeLo` with `stripRingLoD`. -/
def freeLoD (x1 x2 : α) (l1 l2 : Ival α) (om : α × Bool) (cap : α) (n : Nat) : α × Bool :=
  let a1 := (Elem.subLo (Elem.chk x1) (l1.hi, l1.ok)).1
  let a2 := (Elem.subLo (Elem.chk x2) (l2.hi, l2.ok)).1
  ringsLoD x1 x2 l1 l2 om (FreeArea.maxM (FreeArea.maxM a1 a2) (ofDyadicDn 0 0)) cap n

/-- The free area of Lemma 8.10 at `v_k` for the radii `xe`, `xf` at `v_e`, `v_f`, up to `μ̲_k`,
with `n` rings (`T2.freeK` with `freeLoD`). -/
@[inline] def freeKD (geo : TriCell.Geo α) (k : Fin 3) (xe xf mlo : α) (n : Nat) : α × Bool :=
  let p := T2.freePair k xe xf
  freeLoD p.1 p.2 (T.sideP geo k) (T.sideQ geo k) (T.omegaAt geo k) mlo n

/-- The upper bound `ψ̄(s; λ_ef, b)` of the half-angle of `B(v_f, b)` on the circle of radius `s`
around `v_e`; shared by the ring bound `Δ̲` and the ring term `Λ̲^ring` of a strip. -/
@[inline] def psiFD (geo : TriCell.Geo α) (k : Fin 3) (s b : α) : α × Bool :=
  psiHiD s b (T.sideOpp geo k)

/-- The ring bound `Δ̲` of Lemma 6.6 at `v_e` for the radii `s < sp` and the disks `B(v_f, b)`,
`B(v_k, μ̄_k)`, from the shared half-angle `pf = psiFD geo k s b`. -/
@[inline] def ringKD (geo : TriCell.Geo α) (k : Fin 3) (s sp mk : α) (pf : α × Bool) :
    α × Bool :=
  ringLoD s sp (thetaLoD pf (psiHiD s mk (T2.sideEK geo k)) (T.omegaAt geo (T2.nearI k)))

end T2Ring

end TSPCheck
