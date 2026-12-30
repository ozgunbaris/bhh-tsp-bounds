/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.LensJet
import TSPCheckL2.Gap2.TriGeom
import TSPCheckL2.Gap2.PoisTab
import TSPCheckL2.Gap2.Area

/-!
# G12 (iv), part 1: sine and cosine, jets and the rules of Lemma 3.12

Lean version of the jet layer of `gap2/verified_proto/vp_main.py` over any `DirArith` instance.

* `sinCosQ`: enclosures of `sin`, `cos` at `y ∈ [0, 1]` by the alternating Taylor series with the
  remainder `t_N` (`vp_interval.sin_pt`, `cos_pt` use their own series); `sinCos2`: the values at
  `φ/2` and `φ` of a point `φ ∈ [0, 4]` from `y = φ/4` by two doublings; `cosIvM`, `sinIvM`,
  `sinHalfIvM`: `iv_cos`, `iv_sin` on `[φ_lo, φ_hi] ⊆ [0, π]` by monotonicity.
* `Jet`: value, the three first partial derivatives in `(r₃, s, φ)` and the three pure second
  derivatives (rows 0, 1-3, 4-6 of a Python jet). Rows that Python leaves untouched at a lower
  order are `badIv` here (they are never read).
* `jAdd`, `jSub`, `jScale`, `jMul`, `jRecip`, `jCompose`, `jTighten`, `capLo0`, `cap01`: `j_add`,
  `j_sub`, `j_scale`, `j_mul`, `j_recip`, `j_compose`, `j_tighten`, `_cap`.
* `l12Bounds`: `l12_bounds` (gradient rule and Peano rule over a region of the cell).

Departures (each of the size of a rounding): the series and the doublings of `sinCos2`; a bound is
a pair `(v, ok)` and an interval has one flag for both ends, so a Python interval with one infinite
end is invalid here (in `l12Bounds` the Peano bound is then switched off on both sides); the zero
test of `j_compose` is a certified test `0 ≤ lo`, `hi ≤ 0`.
-/

namespace TSPCheckL2

namespace Gap2

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem

variable {α : Type} [DirArith α]

/-! ## Small helpers -/

/-- Three values (coordinates `r₃`, `s`, `φ`). -/
structure T3 (β : Type) where
  x : β
  y : β
  z : β

namespace T3

variable {β γ : Type}

/-- Entry `i`. -/
@[inline] def get (v : T3 β) : Fin 3 → β
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z

/-- The values `f 0, f 1, f 2`. -/
@[inline] def ofFn (f : Fin 3 → β) : T3 β := ⟨f 0, f 1, f 2⟩

end T3

/-- `[a, b]` with the flag. -/
@[inline] def ivOf (lo hi : α × Bool) : Ival α := Ival.mkChk lo.1 hi.1 (lo.2 && hi.2)

/-- `2` as an interval. -/
@[inline] def twoI : Ival α := Ival.ofInt 2

/-- `π`. -/
@[inline] def piI : Ival α := ivOf piLo piHi

/-- `[-1, 1]`. -/
@[inline] def pm1 : Ival α := Ival.mkChk (neg oneUp) oneUp true

/-- Certified `a ≤ b`. -/
@[inline] def leC (a b : α) : Bool := leFin a b

/-- Certified `a < b` (through `isPos (b - a)`). -/
@[inline] def ltC (a b : α) : Bool := isFin a && isFin b && isPos (subDn b a)

/-- Certified zero interval (`-lo ≤ 0`, `hi ≤ 0`; the test on `-lo` also accepts `lo = -0`). -/
@[inline] def isZeroI (I : Ival α) : Bool := I.ok && isNonpos (neg I.lo) && isNonpos I.hi

/-- Certified `0 < x` for every `x` of `I` (`lo > 0` of `_nz`). -/
@[inline] def posI (I : Ival α) : Bool := I.ok && isPos I.lo

/-- Certified `x < 0` for every `x` of `I`. -/
@[inline] def negI (I : Ival α) : Bool := I.ok && isPos (neg I.hi)

/-- `_nz`: certified nonzero. -/
@[inline] def nzI (I : Ival α) : Bool := posI I || negI I

/-- `I / J`, with the exact result `0` for a certified zero `I`, and ends of absolute value at most
`2⁻¹⁰⁰⁰` widened to `∓2⁻¹⁰⁰⁰` (the quotient search of the `Float` instance fails on subnormal
quotients; `Tri.widenTiny` does the same). -/
@[inline] def divZ (I J : Ival α) : Ival α :=
  if isZeroI I then Ival.zero else
  let t : α := ofDyadicUp 1 1000
  let lo := if le (neg t) I.lo && le I.lo t then neg t else I.lo
  let hi := if le (neg t) I.hi && le I.hi t then t else I.hi
  (Ival.mkChk lo hi (I.ok && isFin t)).div J

/-! ## Sine and cosine -/

/-- The alternating series `Σ_{n < N} (-1)ⁿ tₙ` with `t_{n+1} = tₙ Y² / (m (m + 1))`, `m = 2n + 1 + e`
carried as the enclosure `M` (start `1 + e`, step `2`), widened by `± t_N`. -/
def trigLoop (Y2 : Ival α) : Nat → Nat → Ival α → Ival α → Ival α → Ival α
  | 0, _, _, acc, t => acc.add (Ival.mkChk (neg t.hi) t.hi t.ok)
  | fuel + 1, n, M, acc, t =>
    let acc' := if n % 2 = 0 then acc.add t else acc.sub t
    let t' := divZ (t.mul Y2) (M.mul (M.add Ival.one))
    trigLoop Y2 fuel (n + 1) (M.add twoI) acc' t'

/-- Number of terms of the series. -/
def trigN : Nat := 10

/-- `Y ⊆ [0, 1]` certified. -/
@[inline] def unitArg (Y : Ival α) : Bool := Y.ok && isNonneg Y.lo && leFin Y.hi oneDn

/-- `cos y` for `y ∈ Y ⊆ [0, 1]`. -/
def cosSer (Y : Ival α) : Ival α :=
  if unitArg Y then (trigLoop Y.sqr trigN 0 Ival.one Ival.zero Ival.one).meet pm1 else badIv

/-- `sin y` for `y ∈ Y ⊆ [0, 1]`. -/
def sinSer (Y : Ival α) : Ival α :=
  if unitArg Y then (trigLoop Y.sqr trigN 0 twoI Ival.zero Y).meet pm1 else badIv

/-- `(sin 2y, cos 2y)` from `(sin y, cos y)`. -/
@[inline] def dbl (S C : Ival α) : Ival α × Ival α :=
  ((twoI.mul (S.mul C)).meet pm1, (Ival.one.sub (twoI.mul S.sqr)).meet pm1)

/-- `((sin φ/2, cos φ/2), (sin φ, cos φ))` at a point `φ ∈ [0, 4]`; for `|φ| ≤ 2⁻¹⁰⁰` the sines are
`[-t, t]` and the cosines `[1 - t, 1]` with `t = 2⁻¹⁰⁰` (`φ/4` may round below `0` there). -/
def sinCos2 (φ : α) : (Ival α × Ival α) × (Ival α × Ival α) :=
  let t : α := ofDyadicUp 1 100
  if isFin φ && le (neg t) φ && le φ t && leFin t oneDn then
    let S := Ival.mkChk (neg t) t (isFin t)
    let C := Ival.mkChk (subDn oneDn t) oneUp (isFin t)
    ((S, C), (S, C))
  else
  let Y := (Ival.point φ).mul (Ival.ofDyadic 1 2)
  let h := dbl (sinSer Y) (cosSer Y)
  (h, dbl h.1 h.2)

/-- `sinCos2` at the two ends of an angle interval. -/
structure SC2 (α : Type) where
  lo : (Ival α × Ival α) × (Ival α × Ival α)
  hi : (Ival α × Ival α) × (Ival α × Ival α)

/-- `sinCos2` at both ends. -/
def sc2 (lo hi : α) : SC2 α := ⟨sinCos2 lo, sinCos2 hi⟩

/-- `[lo, hi] ⊆ [0, π]` certified. -/
@[inline] def inPi (lo hi : α) : Bool := isNonneg lo && leFin lo hi && leFin hi (piLo : α × Bool).1 && (piLo : α × Bool).2

/-- `iv_cos` on `[lo, hi] ⊆ [0, π]` (decreasing), `[-1, 1]` otherwise; `T` holds the series at
the two ends. -/
def cosIvP (lo hi : α) (T : SC2 α) : Ival α :=
  if inPi lo hi then
    let a := T.hi.2.2
    let b := T.lo.2.2
    Ival.mkChk a.lo b.hi (a.ok && b.ok)
  else pm1

/-- `iv_sin` on `[lo, hi] ⊆ [0, π]`, `[-1, 1]` otherwise. -/
def sinIvP (lo hi : α) (T : SC2 α) : Ival α :=
  if inPi lo hi then
    let a := T.lo.2.1
    let b := T.hi.2.1
    if leFin hi (piHalfLo : α × Bool).1 && (piHalfLo : α × Bool).2 then Ival.mkChk a.lo b.hi (a.ok && b.ok)
    else if leFin (piHalfHi : α × Bool).1 lo && (piHalfHi : α × Bool).2 then Ival.mkChk b.lo a.hi (a.ok && b.ok)
    else
      let m := minChk a.lo b.lo
      Ival.mkChk m.1 oneUp (a.ok && b.ok && m.2)
  else pm1

/-- `iv_sin(φ_lo/2, φ_hi/2)` for `[φ_lo, φ_hi] ⊆ [0, π]` (increasing), `[-1, 1]` otherwise. -/
def sinHalfIvP (lo hi : α) (T : SC2 α) : Ival α :=
  if inPi lo hi then
    let a := T.lo.1.1
    let b := T.hi.1.1
    Ival.mkChk a.lo b.hi (a.ok && b.ok)
  else pm1

/-- `iv_cos` on `[lo, hi]`. -/
def cosIvM (lo hi : α) : Ival α := cosIvP lo hi (sc2 lo hi)

/-- `iv_sin` on `[lo, hi]`. -/
def sinIvM (lo hi : α) : Ival α := sinIvP lo hi (sc2 lo hi)

/-- `iv_sin` of the half angles. -/
def sinHalfIvM (lo hi : α) : Ival α := sinHalfIvP lo hi (sc2 lo hi)

/-! ## Jets -/

/-- A jet over a box: value, first partial derivatives, pure second derivatives. -/
structure Jet (α : Type) where
  v : Ival α
  g : T3 (Ival α)
  h : T3 (Ival α)

/-- Three invalid rows. -/
@[inline] def bad3 : T3 (Ival α) := ⟨badIv, badIv, badIv⟩

/-- Three zero rows. -/
@[inline] def zero3 : T3 (Ival α) := ⟨Ival.zero, Ival.zero, Ival.zero⟩

/-- A constant. -/
@[inline] def jConst (I : Ival α) : Jet α := ⟨I, zero3, zero3⟩

/-- The zero jet. -/
@[inline] def jZero : Jet α := jConst Ival.zero

/-- Rowwise map of two jets. -/
@[inline] def jZip (f : Ival α → Ival α → Ival α) (a b : Jet α) : Jet α :=
  ⟨f a.v b.v, ⟨f a.g.x b.g.x, f a.g.y b.g.y, f a.g.z b.g.z⟩,
    ⟨f a.h.x b.h.x, f a.h.y b.h.y, f a.h.z b.h.z⟩⟩

/-- `j_add`. -/
@[inline] def jAdd (a b : Jet α) : Jet α := jZip Ival.add a b

/-- `j_sub`. -/
@[inline] def jSub (a b : Jet α) : Jet α := jZip Ival.sub a b

/-- `j_scale`: `c a` for a constant interval `c`. -/
@[inline] def jScale (c : Ival α) (a : Jet α) : Jet α :=
  ⟨c.mul a.v, ⟨c.mul a.g.x, c.mul a.g.y, c.mul a.g.z⟩, ⟨c.mul a.h.x, c.mul a.h.y, c.mul a.h.z⟩⟩

/-- `j_mul` at the given order. -/
def jMul (order : Nat) (a b : Jet α) : Jet α :=
  let v := a.v.mul b.v
  if order < 1 then ⟨v, bad3, bad3⟩ else
  let g := T3.ofFn fun i => ((a.g.get i).mul b.v).add (a.v.mul (b.g.get i))
  if order < 2 then ⟨v, g, bad3⟩ else
  let h := T3.ofFn fun i =>
    ((((a.h.get i).mul b.v).add (twoI.mul ((a.g.get i).mul (b.g.get i))))).add
      (a.v.mul (b.h.get i))
  ⟨v, g, h⟩

/-- `j_recip`: `1/a` (value with a positive lower end). -/
def jRecip (order : Nat) (a : Jet α) : Jet α :=
  let v := Ival.one.div a.v
  if order < 1 then ⟨v, bad3, bad3⟩ else
  let q := a.v.sqr
  let g := T3.ofFn fun i => (divZ (a.g.get i) q).neg
  if order < 2 then ⟨v, g, bad3⟩ else
  let c := q.mul a.v
  let h := T3.ofFn fun i =>
    (twoI.mul (divZ (a.g.get i).sqr c)).sub (divZ (a.h.get i) q)
  ⟨v, g, h⟩

/-- The chain-rule sum of row `i` of the gradient: `Σ_k g_k (Y_k)_i`, skipping certified zero
rows. -/
def gSum (n : Nat) (X : Fin n → Jet α) (g : Fin n → Ival α) (i : Fin 3) : Ival α :=
  (List.finRange n).foldl (fun acc k =>
    let a := (X k).g.get i
    if isZeroI a then acc else acc.add ((g k).mul a)) Ival.zero

/-- The inner sum over `m > k` of the second-order chain rule. -/
def hSumIn (n : Nat) (X : Fin n → Jet α) (H : Fin n → Fin n → Ival α) (i : Fin 3) (k : Fin n)
    (d : Ival α) (acc : Ival α) : Ival α :=
  (List.finRange n).foldl (fun acc m =>
    if k < m then
      let e := (X m).g.get i
      if isZeroI e then acc else acc.add (twoI.mul ((H k m).mul (d.mul e)))
    else acc) acc

/-- The chain-rule sum of row `i` of the pure second derivatives:
`Σ_k g_k (Y_k)_ii + Σ_k H_kk (Y_k)_i² + 2 Σ_{k < m} H_km (Y_k)_i (Y_m)_i`. -/
def hSum (n : Nat) (X : Fin n → Jet α) (g : Fin n → Ival α) (H : Fin n → Fin n → Ival α)
    (i : Fin 3) : Ival α :=
  (List.finRange n).foldl (fun acc k =>
    let a := (X k).h.get i
    let acc := if isZeroI a then acc else acc.add ((g k).mul a)
    let d := (X k).g.get i
    if isZeroI d then acc else
    hSumIn n X H i k d (acc.add ((H k k).mul d.sqr))) Ival.zero

/-- `j_compose`: `F(Y₁, …, Yₙ)` with value enclosure `val`, gradient `g` and Hessian `H` of `F`
over the box of the inputs. -/
def jCompose (order : Nat) (n : Nat) (X : Fin n → Jet α) (val : Ival α) (g : Fin n → Ival α)
    (H : Fin n → Fin n → Ival α) : Jet α :=
  if order < 1 then ⟨val, bad3, bad3⟩ else
  let gr := T3.ofFn fun i => gSum n X g i
  if order < 2 then ⟨val, gr, bad3⟩ else
  ⟨val, gr, T3.ofFn fun i => hSum n X g H i⟩

/-- `max |x|` over `I` (`_amax`): `I.hi` or `-I.lo`, with a flag for a certified comparison. -/
@[inline] def amax (I : Ival α) : α × Bool :=
  if le (neg I.lo) I.hi then (I.hi, true) else if le I.hi (neg I.lo) then (neg I.lo, true)
  else (I.hi, false)

/-- One term of the mean-value radius: `acc + max|Gᵢ| hᵢ` rounded up; skipped when
`max |Gᵢ| ≤ 0` is certified. -/
@[inline] def mvStep (acc : α × Bool) (gi : Ival α) (h : α) : α × Bool :=
  let a := amax gi
  let base := acc.2 && gi.ok && isFin gi.lo && isFin gi.hi && a.2
  if leFin a.1 zeroDn then (acc.1, base) else
  let m := mulUp a.1 h
  let acc' := addUp acc.1 m
  (acc', base && isFin h && isNonneg h && isFin m && isFin acc')

/-- The radius `Σ_i max|o_i| hwᵢ` of the mean-value form, with a flag. -/
def mvRad (o : Jet α) (hw : T3 α) : α × Bool :=
  let r := mvStep (mvStep (mvStep (zeroUp, true) o.g.x hw.x) o.g.y hw.y) o.g.z hw.z
  (r.1, r.2 && isNonneg (zeroUp : α))

/-- `j_tighten`: the value row intersected with `c + Σ_i [o_i][-hwᵢ, hwᵢ]`. -/
def jTighten (o : Jet α) (c : Ival α) (hw : T3 α) : Jet α :=
  if !c.ok then o else
  let r := mvRad o hw
  if !r.2 then o else
  let mv := Ival.mkChk (subDn c.lo r.1) (addUp c.hi r.1) true
  ⟨if o.v.ok then o.v.meet mv else mv, o.g, o.h⟩

/-- `_cap(o, 0, ∞)`. -/
@[inline] def capLo0 (o : Jet α) : Jet α :=
  if o.v.ok then
    let m := maxChk o.v.lo zeroDn
    ⟨Ival.mkChk m.1 o.v.hi m.2, o.g, o.h⟩
  else o

/-- `_cap(o, 0, 1)`: an invalid value row becomes `[0, 1]`. -/
@[inline] def cap01 (o : Jet α) : Jet α :=
  ⟨if o.v.ok then o.v.meet unitIv else unitIv, o.g, o.h⟩

/-- The value row raised to `0` (`if o[0, 0] < 0: o[0, 0] = 0`). -/
@[inline] def raise0 (I : Ival α) : Ival α :=
  if I.ok then let m := maxChk I.lo zeroDn; Ival.mkChk m.1 I.hi m.2 else I

/-! ## Lemma 3.12 on a region -/

/-- One term of the gradient radius: `acc + d w / 8` rounded up, `d = Gᵢ.hi - Gᵢ.lo` (skipped when
`d ≤ 0` is certified). -/
@[inline] def radStep (eighth : α) (acc : α × Bool) (gi wi : Ival α) : α × Bool :=
  let d := subUp gi.hi gi.lo
  let m1 := mulUp d wi.hi
  let m2 := mulUp m1 eighth
  if isNonpos d then (acc.1, acc.2 && gi.ok && wi.ok && isFin d) else
  let acc' := addUp acc.1 m2
  (acc', acc.2 && gi.ok && wi.ok && isFin d && isFin m1 && isFin m2 && isFin acc')

/-- The gradient radius `Σᵢ (Gᵢ.hi - Gᵢ.lo) wᵢ / 8`, rounded up, in the order `r₃, s, φ`. -/
def l12Rad (F : Jet α) (w : T3 (Ival α)) : α × Bool :=
  let e : α := ofDyadicUp 1 3
  let r := radStep e (radStep e (radStep e (zeroUp, true) F.g.x w.x) F.g.y w.y) F.g.z w.z
  (r.1, r.2 && isNonneg (zeroUp : α) && isFin e)

/-- One Peano term: `(lo, hi) + wᵢ²/24 · [Hᵢ.lo, Hᵢ.hi]`. -/
@[inline] def peStep (acc : (α × α) × Bool) (wi Fi : Ival α) : (α × α) × Bool :=
  let s0 := mulDn wi.lo wi.lo
  let s1 := mulUp wi.hi wi.hi
  let h0 := divDn s0 (ofIntUp 24)
  let h1 := divUp s1 (ofIntDn 24)
  let hh := Ival.mkChk h0 h1 (wi.ok && isNonneg wi.lo && isFin s0 && isFin s1 &&
    isPos (ofIntUp (α := α) 24) && isPos (ofIntDn (α := α) 24))
  let a := hh.mul (Ival.point Fi.lo)
  let b := hh.mul (Ival.point Fi.hi)
  let lo' := addDn acc.1.1 a.lo
  let hi' := addUp acc.1.2 b.hi
  ((lo', hi'), acc.2 && a.ok && b.ok && isFin lo' && isFin hi')

/-- The Peano bounds `fc + Σᵢ wᵢ²/24 · Hᵢ` (both ends). -/
def l12Peano (fc : Ival α) (F : Jet α) (w : T3 (Ival α)) : (α × α) × Bool :=
  peStep (peStep (peStep ((fc.lo, fc.hi), true) w.x F.h.x) w.y F.h.y) w.z F.h.z

/-- The bounds of the mean value over the region: gradient rule, intersected with the Peano rule
when `peano` and the three second-derivative rows are certified. -/
def l12Mean (fc : Ival α) (F : Jet α) (w : T3 (Ival α)) (peano : Bool) :
    (α × Bool) × (α × Bool) :=
  let r := l12Rad F w
  if !(fc.ok && r.2) then ((zeroDn, false), (zeroUp, false)) else
  let lo0 := subDn fc.lo r.1
  let hi0 := addUp fc.hi r.1
  if peano && F.h.x.ok && F.h.y.ok && F.h.z.ok then
    let pr := l12Peano fc F w
    if pr.2 then
      ((if le lo0 pr.1.1 then pr.1.1 else lo0, true), (if le pr.1.2 hi0 then pr.1.2 else hi0, true))
    else ((lo0, true), (hi0, true))
  else ((lo0, true), (hi0, true))

/-- One-sided bounds `(L, U)` of `∫_region F` for a region with width intervals `w`, centre value
`fc` and the jet `F` of the cell (`l12_bounds`). -/
def l12Bounds (fc : Ival α) (F : Jet α) (w : T3 (Ival α)) (peano : Bool) :
    (α × Bool) × (α × Bool) :=
  let p := l12Mean fc F w peano
  let V := (w.x.mul w.y).mul w.z
  let L := V.mul (Ival.point p.1.1)
  let U := V.mul (Ival.point p.2.1)
  ((L.lo, L.ok && p.1.2 && isFin p.1.1), (U.hi, U.ok && p.2.2 && isFin p.2.1))

end MainCell

end Gap2

end TSPCheckL2
