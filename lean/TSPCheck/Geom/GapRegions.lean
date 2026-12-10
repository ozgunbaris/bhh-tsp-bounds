/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Geom.Lens

/-!
# Regions of the gap term

Owned by WP-N7 (BLUEPRINT.md Section 4.2): enclosures of the corner probabilities of the gap term,
over every instance of `TSPCheck.DirArith`. `TSPConstant/Geom/GapRegions.lean` proves them.

* `guIv` encloses `G(r₁, r₂, r₃, τ; ρ)` of Lemma 8.23 (`lem:Gform`, paper:2055-2073), the frozen
  `TSPConstant.Gu`: the seven regions are the three rings around `o` split by `B(u, τ)` and the
  part of `B(u, τ)` outside `B(o, r₍₃₎)`; their areas come from WP-N3a's lens enclosures, which
  the caller passes for the three radii, so that the lenses of the six edges of a cell serve its
  eight corners. The sum of (8.13) runs over the admissible exponents only: the list
  `adm b₁ b₂ b_τ` of the 7-tuples that satisfy the count conditions, precomputed for the eight
  patterns of the indicators.
* `g0Iv` encloses `P^o(d₁ > r₁, d₂ > r₂, d₃ > r₃)` (`TSPConstant.G0`, Lemma 8.23 with `τ = 0`).
* `cornerIv` forms the alternating corner sum (8.12) from enclosures of the eight corners.

The indicators `ρ ≤ r₍ᵢ₎` and `ρ ≤ τ` are decided by exact integer comparisons: radii and the
distance `ρ` are integers in units of `2^-E`, the threshold `τ` an integer in units of `2^-thr`
(paper:2120-2121).

The code is total and imports only core Lean.
-/

namespace TSPCheck

namespace GapRegions

open DirArith

/-- The values `0, 1, 2` of `Fin 3`. -/
def l3 : List (Fin 3) := [0, 1, 2]

/-- The exponents `(p₁, p₂, p₃, p₄, q₁, q₂, q₃)` of one term of the sum of Lemma 8.23, 0-based:
`p0, p1, p2` count the points of `P` in the three rings inside `B(u, τ)`, `p3` those in
`B(u, τ) \ B(o, r₍₃₎)`, and `q0, q1, q2` those in the three rings outside `B(u, τ)`. -/
structure Tup where
  p0 : Fin 3
  p1 : Fin 3
  p2 : Fin 3
  p3 : Fin 3
  q0 : Fin 3
  q1 : Fin 3
  q2 : Fin 3

/-- All `3^7` exponent tuples. -/
def allTup : List Tup :=
  l3.flatMap fun p0 => l3.flatMap fun p1 => l3.flatMap fun p2 => l3.flatMap fun p3 =>
    l3.flatMap fun q0 => l3.flatMap fun q1 => l3.map fun q2 => ⟨p0, p1, p2, p3, q0, q1, q2⟩

/-- `1` for `true`, `0` for `false`. -/
@[inline] def ind (b : Bool) : Nat := if b then 1 else 0

/-- The count conditions of Lemma 8.23 for the indicators `b0, b1, b2` of `ρ ≤ r₍ᵢ₎` and `bt` of
`ρ ≤ τ`: at most `i` points of `P ∪ {u}` in `B(o, r₍ᵢ₊₁₎)` and at most two of `P ∪ {o}` in
`B(u, τ)`. -/
def condT (b0 b1 b2 bt : Bool) (t : Tup) : Bool :=
  decide (t.p0.val + t.q0.val + ind b0 ≤ 0) &&
  decide (t.p0.val + t.q0.val + (t.p1.val + t.q1.val) + ind b1 ≤ 1) &&
  decide (t.p0.val + t.q0.val + (t.p1.val + t.q1.val) + (t.p2.val + t.q2.val) + ind b2 ≤ 2) &&
  decide (t.p0.val + t.p1.val + t.p2.val + t.p3.val + ind bt ≤ 2)

/-- The admissible tuples for `b0 = false` and the patterns of `b1, b2, bt`. -/
def adm000 : List Tup := allTup.filter (condT false false false false)
/-- See `adm000`. -/
def adm001 : List Tup := allTup.filter (condT false false false true)
/-- See `adm000`. -/
def adm010 : List Tup := allTup.filter (condT false false true false)
/-- See `adm000`. -/
def adm011 : List Tup := allTup.filter (condT false false true true)
/-- See `adm000`. -/
def adm100 : List Tup := allTup.filter (condT false true false false)
/-- See `adm000`. -/
def adm101 : List Tup := allTup.filter (condT false true false true)
/-- See `adm000`. -/
def adm110 : List Tup := allTup.filter (condT false true true false)
/-- See `adm000`. -/
def adm111 : List Tup := allTup.filter (condT false true true true)

/-- The admissible tuples for `b0 = false` (closed lists, computed once). -/
def adm (b1 b2 bt : Bool) : List Tup :=
  match b1, b2, bt with
  | false, false, false => adm000
  | false, false, true => adm001
  | false, true, false => adm010
  | false, true, true => adm011
  | true, false, false => adm100
  | true, false, true => adm101
  | true, true, false => adm110
  | true, true, true => adm111

variable {α : Type} [DirArith α]

/-- The enclosure of `1/2`. -/
@[inline] def halfIv : Ival α := Ival.ofDyadic 1 1

/-- The factors `x` and `x² / 2` of one area. -/
@[inline] def fac (I : Ival α) : Ival α × Ival α := (I, I.sqr.mul halfIv)

/-- `acc · x^k / k!` for `k < 3` from the factors `F = (x, x²/2)`. -/
@[inline] def mulPw (acc : Ival α) (F : Ival α × Ival α) (k : Fin 3) : Ival α :=
  if k.val = 0 then acc else if k.val = 1 then acc.mul F.1 else acc.mul F.2

/-- One term `∏ Λᵢ^{pᵢ}/pᵢ! · Λ₄^{p₄}/p₄! · ∏ Δᵢ^{qᵢ}/qᵢ!` of Lemma 8.23. -/
def termIv (L0 L1 L2 L4 D0 D1 D2 : Ival α × Ival α) (t : Tup) : Ival α :=
  mulPw (mulPw (mulPw (mulPw (mulPw (mulPw (mulPw Ival.one L0 t.p0) L1 t.p1) L2 t.p2) L4 t.p3)
    D0 t.q0) D1 t.q1) D2 t.q2

/-- `acc + ∑_{t ∈ l} f t` with interval addition. -/
def listSum (f : Tup → Ival α) : List Tup → Ival α → Ival α
  | [], acc => acc
  | t :: ts, acc => listSum f ts (acc.add (f t))

/-- The enclosure of `e^{-x}` from an enclosure of `x ≥ 0` (WP-N2a's `expNegLo`, `expNegHi`). -/
def expIv (U : Ival α) : Ival α :=
  let l := Elem.expNegLo (U.hi, U.ok)
  let h := Elem.expNegHi (U.lo, U.ok)
  Ival.mkChk l.1 h.1 (l.2 && h.2)

/-- The radius `n · 2^-E`. -/
@[inline] def radIv (E : Nat) (n : Int) : Ival α := Ival.ofDyadic n E

/-- **The enclosure of `G(r₁, r₂, r₃, τ; ρ)`** (Lemma 8.23) at the running maxima
`R0 ≤ R1 ≤ R2` of the radii, each given as `(n, Λ)`: the radius `n · 2^-E` and an enclosure `Λ`
of the lens area `Λ(n · 2^-E, τ, ρ)`, with `τ = τN · 2^-thr` and `ρ = ρN · 2^-E`. The value is
`e^{-U}` times the sum over the admissible tuples, with `U = π R₂² + Λ₄`; it is `0` when
`ρ ≤ R₀`. -/
def guIv (E thr : Nat) (ρN τN : Int) (R0 R1 R2 : Int × Ival α) : Ival α :=
  if decide (ρN ≤ R0.1) then Ival.zero
  else
    let b1 := decide (ρN ≤ R1.1)
    let b2 := decide (ρN ≤ R2.1)
    let bt := decide (ρN * 2 ^ thr ≤ τN * 2 ^ E)
    let piI : Ival α := Lens.piIv
    let r0 := (radIv E R0.1 : Ival α).sqr
    let r1 := (radIv E R1.1 : Ival α).sqr
    let r2 := (radIv E R2.1 : Ival α).sqr
    let lam0 := R0.2
    let lam1 := R1.2.sub R0.2
    let lam2 := R2.2.sub R1.2
    let del0 := (piI.mul r0).sub lam0
    let del1 := (piI.mul (r1.sub r0)).sub lam1
    let del2 := (piI.mul (r2.sub r1)).sub lam2
    let tv : Ival α := Ival.ofDyadic τN thr
    let lam4 := (piI.mul tv.sqr).sub R2.2
    let ex := expIv ((piI.mul r2).add lam4)
    let f := termIv (fac lam0) (fac lam1) (fac lam2) (fac lam4) (fac del0) (fac del1) (fac del2)
    ex.mul (listSum f (adm b1 b2 bt) Ival.zero)

/-- **The enclosure of `P^o(d₁ > r₁, d₂ > r₂, d₃ > r₃)`** (`G0`) at the running maxima
`R0 ≤ R1 ≤ R2` (integers in units of `2^-E`): `e^{-π R₂²}(1 + D₂ + D₃ + D₂D₃ + D₃²/2)` with
`D₂ = π(R₁² - R₀²)`, `D₃ = π(R₂² - R₁²)`. -/
def g0Iv (E : Nat) (R0 R1 R2 : Int) : Ival α :=
  let piI : Ival α := Lens.piIv
  let r0 := (radIv E R0 : Ival α).sqr
  let r1 := (radIv E R1 : Ival α).sqr
  let r2 := (radIv E R2 : Ival α).sqr
  let d2 := piI.mul (r1.sub r0)
  let d3 := piI.mul (r2.sub r1)
  (expIv (piI.mul r2)).mul
    ((((Ival.one.add d2).add d3).add (d2.mul d3)).add (d3.sqr.mul halfIv))

/-- The larger of two radii with its data (the second one when they are equal). -/
@[inline] def selMax {β : Type} (x y : Int × β) : Int × β := if x.1 ≤ y.1 then y else x

/-- **The alternating corner sum (8.12)** from enclosures `f e₀ e₁ e₂` of the eight corners
(`eᵢ = true` takes the upper edge). -/
def cornerIv (f : Bool → Bool → Bool → Ival α) : Ival α :=
  (((((((f false false false).sub (f true false false)).sub (f false true false)).sub
    (f false false true)).add (f true true false)).add (f true false true)).add
    (f false true true)).sub (f true true true)

end GapRegions

end TSPCheck
