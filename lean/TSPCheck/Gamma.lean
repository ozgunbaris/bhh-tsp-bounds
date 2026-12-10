/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem

/-!
# Upper incomplete gamma functions and the size integrals `I_p`

Owned by WP-N2b (BLUEPRINT.md Sections 4.2 and 5.6): enclosures of the size integrals
`Ip p U R = 2 ∫_R^∞ t^{p-1} e^{-t²U} dt = U^{-p/2} Γ(p/2, U R²)` of `Limit/Pair` (paper:848-851,
:1410, :1673-1678, :2307), of the bins `IpBin` of `Limit/Degree` (Proposition 8.32, `prop:Mcells`,
paper:2307-2333), and of `Γ(7/2, ·)`, `Γ(9/2, ·)`, `Γ(11/2, ·)`, `Γ(n + 7/2, ·)` and `Γ(3, ·)`
(Appendix A of the paper, paragraph "Incomplete gamma function", paper:4220-4234; Lemma 8.42,
`lem:size4`, paper:2699), over every instance of `TSPCheck.DirArith`. Mathlib has no upper
incomplete gamma function, so `Γ(p/2, X)` is the size integral `Ip p 1 (√X)`, as for WP-N2a's
`gamma52Lo` (`Γ(5/2, X) = Ip 5 1 (√X)`). The code is total and imports only `TSPCheck.Elem`.

Method. Write `p = p₀ + 2n` with `p₀ ∈ {1, 2}`. The recursion `Γ(s + 1, x) = s Γ(s, x) + x^s e^{-x}`
of paper:4225 and :4232 reads `Ip (q + 2) U R = R^q e^{-R²U}/U + (q/(2U)) Ip q U R`
(`TSPConstant.Elem.Ip_add_two`); unrolled, `Ip p U R = e^{-R²U} A + B Ip p₀ U R` with
coefficients `A, B ≥ 0` that `coefLo` and `coefHi` compute from `1/U` and `R²` (all terms are
nonnegative, so the recursion loses no precision). The start values are `Ip 2 U R = e^{-R²U}/U`
and `Ip 1 U R = (2/√U) g(√U R)` with the Gaussian tail `g(y) = ∫_y^∞ e^{-t²} dt = (√π/2) erfc y`.

The factor `e^{-R²U}` is a scaled bound `(a, k)` with `e^{-R²U}` about `2^-k val a`, and the
products `a A` are formed before the division by `2^k`, so the result keeps the relative precision
of `a` also where `e^{-R²U}` is far below the unit of `Fix 64` and `A` is large. For
`R²U ≤ 46` the scaled bound is `2^k / S` with `S` an enclosure of `e^{R²U}` from its Taylor
series, whose terms are positive (`expNegPrecLo`, `expNegPrecHi`; relative precision about
`10^-19` for `Fix 64`, where the squarings of WP-N2a's `expNegScLo` lose a factor of about
`8 R²U`); above 46 it is WP-N2a's `expNegScLo`, `expNegScHi`. The Gaussian tail uses the same
exponential with WP-N2a's series of the error function (`gaussTailPrecLo`, `gaussTailPrecHi`,
paper:4212-4218). For `R²U ≥ 36` the term `B Ip 1` uses `e^{-y²}(1/(2y) - 1/(4y³)) ≤ g(y) ≤
e^{-y²}/(2y)`, that is `e^{-R²U}/(U R) · (1 - 1/(2R²U)) ≤ Ip 1 U R ≤ e^{-R²U}/(U R)`, inside the
same scaled product.

The enclosures at a point (`ipLoAt`, `ipHiAt`, `ipSeqLoAt`, `ipSeqHiAt`) take `U = val u`,
`R = val r`; the user functions take bounds in the direction that monotonicity needs, because
`Ip p U R` decreases in `U > 0` and `R ≥ 0`, a bin `Ip p U D' - Ip p U D''` (`D' ≤ D''`) decreases
in `U`, and `Γ(s, ·)` decreases. The sequence forms give `Ip p`, `Ip (p + 2)`, …, `Ip (p + 2n)` for
one exponential and one Gaussian tail, which is what a cell of `M̄` needs (`I_{2|m|+7}` for
`|m| ≤ 6`).

Functions (inputs: bounds in the direction that monotonicity needs):
* `ipLo p u r`, `ipHi p u r`: `Ip p U R` from upper (`Lo`) or lower (`Hi`) bounds of `U > 0`
  and `R ≥ 0`;
* `ipSeqLo p n u r`, `ipSeqHi p n u r`: `Ip (p + 2j) U R` for `j ≤ n` (`p ≥ 1`);
* `ipBinLo p u dlo dhi`: `IpBin p U D' (some D'')` from upper bounds of `U` and `D'` and a lower
  bound of `D''`; `ipBinHi` with the opposite bounds; `ipBinOptLo`, `ipBinOptHi` with the edge
  `D''` as an `Option` (`none` is the edge `∞`);
* `ipBinSeqLo`, `ipBinSeqHi`, `ipBinSeqOptLo`, `ipBinSeqOptHi`: the bins of `Ip (p + 2j)`,
  `j ≤ n` (`p ≥ 1`);
* `gammaLo p x`, `gammaHi p x`: `Γ(p/2, X) = Ip p 1 (√X)` from an upper or lower bound of
  `X ≥ 0`; `gammaSeqLo p n x`, `gammaSeqHi p n x`: `Γ(p/2 + j, X)` for `j ≤ n`;
* `gamma72Lo`, `gamma92Lo`, `gamma112Lo` and the `Hi` forms: `Γ(7/2, X)`, `Γ(9/2, X)`,
  `Γ(11/2, X)`; `gammaHalfLo n x`, `gammaHalfHi n x`: `Γ(n + 7/2, X) = Ip (2n + 7) 1 (√X)`;
  `gamma3Lo x`, `gamma3Hi x`: `Γ(3, X) = (X² + 2X + 2) e^{-X} = Ip 6 1 (√X)`.
* `expNegPrecLo x`, `expNegPrecHi x`: scaled bounds `(a, k)` of `e^{-X}` with relative
  precision; `gaussTailPrecLo y`, `gaussTailPrecHi y`: the Gaussian tail `g(Y)`.

A bound is a pair `(v, ok)`; `v` counts only if `ok = true` (`TSPCheck/Elem/Basic.lean`). Every
upper bound has the flag `false` unless `U > 0` and `R ≥ 0` are confirmed at run time; lower
bounds fall back to `0`. For `Fix p` the flags are `true` for valid inputs. A list entry is read
with `l[j]?`. The soundness theorems are in `TSPConstant/Num/GammaSound.lean` (namespace
`TSPConstant.Gamma`), for every model `TSPConstant.DirArithModel`.

Users: WP-N6 (`I_7`, `I_9`, `I_11` of Propositions 8.12, `prop:cells2`, and 8.18, `prop:cells3`),
WP-N8 (`I_{2n+7}` bins of Proposition 8.32) and WP-N9 (`Γ(3, ·)` and `I_6` of Lemma 8.42 for
`K(U; r₀, r₁)` of Proposition 8.47, `prop:cells4`).
-/

namespace TSPCheck

namespace Gamma

open DirArith Elem

variable {α : Type} [DirArith α]

/-! ## Building blocks -/

/-- Lower bound of `x / 2^k` for `x ≥ 0` from a lower bound `a` of `x`: the scaled bounds
`(a, k)` of `expNegScLo` divided by their scale. -/
@[inline] def scDownLo (a : α × Bool) (k : Nat) : α × Bool := divLo a (cUp ((2 : Int) ^ k) 0)

/-- Upper bound of `x / 2^k` for `x ≥ 0` from an upper bound `a` of `x`. -/
@[inline] def scDownHi (a : α × Bool) (k : Nat) : α × Bool := divHi a (cDn ((2 : Int) ^ k) 0)

/-- The start `p₀ ∈ {1, 2}` of the recursion for `Ip p`, with `p = p₀ + 2n`; `p = 0` counts as
`1`, because `Ip 0 = Ip 1` (the exponent `p - 1` of the integrand is a natural number). -/
@[inline] def ipStart (p : Nat) : Nat := if p % 2 = 0 && p != 0 then 2 else 1

/-- The number `n` of recursion steps from `p₀` to `p = p₀ + 2n` (`p ≥ 1`). -/
@[inline] def ipSteps (p : Nat) : Nat := (p - ipStart p) / 2

/-- The state `(A, B, P)` of the recursion: bounds of the coefficients `A`, `B` and of the
power `P = R^q`. -/
abbrev St (α : Type) := (α × Bool) × (α × Bool) × (α × Bool)

/-- `n` steps of the coefficient recursion with lower bounds, from lower bounds `v` of
`V = 1/U` and `r2` of `R²`: at the exponent `q` the step is
`(A, B, P) ↦ (P V + (q/2) V A, (q/2) V B, P R²)`, and `q` becomes `q + 2`. -/
def coefLo (v r2 : α × Bool) : Nat → Nat → St α → St α
  | 0, _, s => s
  | n + 1, q, s =>
    let c := mulLo (cDn q 1) v
    coefLo v r2 n (q + 2) (addLo (mulLo s.2.2 v) (mulLo c s.1), mulLo c s.2.1, mulLo s.2.2 r2)

/-- `n` steps of the coefficient recursion with upper bounds (as `coefLo`). -/
def coefHi (v r2 : α × Bool) : Nat → Nat → St α → St α
  | 0, _, s => s
  | n + 1, q, s =>
    let c := mulHi (cUp q 1) v
    coefHi v r2 n (q + 2) (addHi (mulHi s.2.2 v) (mulHi c s.1), mulHi c s.2.1, mulHi s.2.2 r2)

/-- Lower bound of `e^{-R²U} A + B I₁` for `p₀ = 1` and of `e^{-R²U} (A + B V)` for `p₀ = 2`
(`Ip 2 U R = e^{-R²U}/U`), from the scaled lower bound `e = (a, k)` of `e^{-R²U}`
(`2^-k val a ≤ e^{-R²U}`) and the state `s`. For `p₀ = 1` with `big = true` (`R²U ≥ 36`
confirmed) the term `B I₁` uses `I₁ ≥ e^{-R²U} w` with `w ≤ (1/(U R))(1 - 1/(2R²U))` inside the
scaled product; otherwise `g` is a lower bound of `I₁ = Ip 1 U R`. -/
@[inline] def combLo (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v w g : α × Bool)
    (s : St α) : α × Bool :=
  if p0 = 1 then
    if big then scDownLo (mulLo e.1 (addLo s.1 (mulLo s.2.1 w))) e.2
    else addLo (scDownLo (mulLo e.1 s.1) e.2) (mulLo s.2.1 g)
  else scDownLo (mulLo e.1 (addLo s.1 (mulLo s.2.1 v))) e.2

/-- Upper bound of the same combination; with `big = true` (`R²U ≥ 36` confirmed) the term
`B I₁` uses the tail bound `I₁ ≤ e^{-R²U} w` with `w ≥ 1/(U R)` inside the scaled product, so
that the bound keeps its relative precision for large `R²U`. -/
@[inline] def combHi (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v w g : α × Bool)
    (s : St α) : α × Bool :=
  if p0 = 1 then
    if big then scDownHi (mulHi e.1 (addHi s.1 (mulHi s.2.1 w))) e.2
    else addHi (scDownHi (mulHi e.1 s.1) e.2) (mulHi s.2.1 g)
  else scDownHi (mulHi e.1 (addHi s.1 (mulHi s.2.1 v))) e.2

/-- The lower bounds of `Ip q U R`, `Ip (q + 2) U R`, …, `Ip (q + 2n) U R` from the state at the
exponent `q`. -/
def seqLo (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v r2 w g : α × Bool) :
    Nat → Nat → St α → List (α × Bool)
  | 0, _, s => [combLo p0 big e v w g s]
  | n + 1, q, s => combLo p0 big e v w g s :: seqLo p0 big e v r2 w g n (q + 2) (coefLo v r2 1 q s)

/-- The upper bounds of `Ip q U R`, …, `Ip (q + 2n) U R` from the state at the exponent `q`. -/
def seqHi (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v r2 w g : α × Bool) :
    Nat → Nat → St α → List (α × Bool)
  | 0, _, s => [combHi p0 big e v w g s]
  | n + 1, q, s => combHi p0 big e v w g s :: seqHi p0 big e v r2 w g n (q + 2) (coefHi v r2 1 q s)

/-! ## The exponential and the Gaussian tail with relative precision -/

/-- The stop test `t · 2^72 ≤ s` of the series of `e^P` (it plays no role in soundness). -/
@[inline] def expSmall (t s : α) : Bool := le (mulUp t (ofDyadicUp ((2 : Int) ^ 72) 0)) s

/-- Upper bounds of the partial sums of `e^P = ∑ P^i/i!` at `P = val p ≥ 0`: at `(n, t, s)` the
value `t` bounds `P^n/n!` and `s` bounds `∑_{i<n} P^i/i!` from above. Returns an upper bound of
`∑_{i<N} P^i/i! + 2 P^N/N!` for an `N` with `2P ≤ N + 1`, which is at least `e^P`, or a flag
`false` when the fuel ends first. Besides `expSmall`, the loop stops when the next rounded term
is not smaller, which in fixed point happens once the terms reach the smallest positive value. -/
def expPosHiLoop (p : α) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, t, _ => (t.1, false)
  | f + 1, n, t, s =>
    let t' := divNatHi (mulHi t (chk p)) (n + 1)
    if leC (addUp p p) (ofDyadicDn (n + 1 : Nat) 0) && (expSmall t.1 s.1 || le t.1 t'.1) then
      addHi s (addHi t t)
    else expPosHiLoop p f (n + 1) t' (addHi s t)

/-- Lower bounds of the partial sums of `e^P` (every partial sum is a lower bound). -/
def expPosLoLoop (p : α) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, _, s => s
  | f + 1, n, t, s =>
    let s' := addLo s t
    if expSmall t.1 s'.1 then s'
    else expPosLoLoop p f (n + 1) (divNatLo (mulLo t (chk p)) (n + 1)) s'

/-- The least `k ≥ k₀`, at most `k₀ + f`, with `val s ≤ 2^k` confirmed by `le`: the scale of the
reciprocal (it plays no role in soundness). -/
def log2Up (s : α) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if le s (ofDyadicDn ((2 : Int) ^ k) 0) then k else log2Up s f (k + 1)

/-- **Scaled lower bound of `e^{-X}` with relative precision** from an upper bound `x` of `X`:
`(a, k)` with `2^-k val a ≤ e^{-X}`. For `0 ≤ val x ≤ 46` the value is `2^k / S`, where `S` is an
upper bound of `e^{val x}` from its Taylor series (positive terms, `e^x ≤ ∑_{i<N} x^i/i! +
2x^N/N!` for `2x ≤ N + 1`) and `k` is about `log₂ S + 64`, so that `a` keeps the relative
precision of `S`; the squarings of WP-N2a's `expNegScLo` lose a factor of about `8x` instead.
Otherwise the value is WP-N2a's `expNegScLo x`. -/
def expNegPrecLo (x : α × Bool) : (α × Bool) × Nat :=
  let p := x.1
  if nonneg p && leC p (ofDyadicDn 46 0) then
    let s := expPosHiLoop p 300 0 (cUp 1 0) zHi
    let k := log2Up s.1 100 0 + 64
    (withFlag x.2 (divLo (cDn ((2 : Int) ^ k) 0) s), k)
  else expNegScLo x

/-- **Scaled upper bound of `e^{-X}` with relative precision** from a lower bound `x` of
`X ≥ 0` (as `expNegPrecLo`, with a lower bound of `e^{val x}`). -/
def expNegPrecHi (x : α × Bool) : (α × Bool) × Nat :=
  let p := x.1
  if nonneg p && leC p (ofDyadicDn 46 0) then
    let s := expPosLoLoop p 300 0 (cDn 1 0) zLo
    let k := log2Up s.1 100 0 + 64
    (withFlag x.2 (divHi (cUp ((2 : Int) ^ k) 0) s), k)
  else expNegScHi x

/-- Lower bound of `∫_0^P e^{-t²} dt` at `P = val p ≥ 0`: WP-N2a's series with the factor
`e^{-P²}` from `expNegPrecLo`. -/
def erfIntPrecLoAt (p : α) : α × Bool :=
  let w := mulLo (chk p) (chk p)
  let e := expNegPrecLo (mulHi (chk p) (chk p))
  scDownLo (mulLo e.1 (erfSumLoLoop (addLo w w) 200 0 (chk p) zLo)) e.2

/-- Upper bound of `∫_0^P e^{-t²} dt` at `P = val p ≥ 0`. -/
def erfIntPrecHiAt (p : α) : α × Bool :=
  let w := mulHi (chk p) (chk p)
  let e := expNegPrecHi (mulLo (chk p) (chk p))
  scDownHi (mulHi e.1 (erfSumHiLoop (addHi w w) (addHi (addHi w w) (addHi w w)) 200 0 (chk p) zHi))
    e.2

/-- **Lower bound of the Gaussian tail `g(Y) = ∫_Y^∞ e^{-t²} dt`** from an upper bound `y` of
`Y`: `√π/2 - ∫_0^Y` for `Y < 6` and `e^{-Y²}(1/(2Y) - 1/(4Y³))` for `Y ≥ 6`, with the precise
exponential. -/
def gaussTailPrecLo (y : α × Bool) : α × Bool :=
  let p := y.1
  if nonneg p then
    if leC (ofDyadicUp 6 0) p then
      let e := expNegPrecLo (mulHi (chk p) (chk p))
      let c := subLo (divLo (cDn 1 1) (chk p))
        (divHi (cUp 1 2) (mulLo (chk p) (mulLo (chk p) (chk p))))
      withFlag y.2 (scDownLo (mulLo e.1 c) e.2)
    else withFlag y.2 (subLo sqrtPiHalfLo (erfIntPrecHiAt p))
  else if nonpos p then withFlag y.2 sqrtPiHalfLo
  else zLo

/-- **Upper bound of the Gaussian tail** from a lower bound `y` of `Y ≥ 0`: `√π/2 - ∫_0^Y` for
`Y < 6` and `e^{-Y²}/(2Y)` for `Y ≥ 6`, with the precise exponential. -/
def gaussTailPrecHi (y : α × Bool) : α × Bool :=
  let p := y.1
  if nonneg p then
    if leC (ofDyadicUp 6 0) p then
      let e := expNegPrecHi (mulLo (chk p) (chk p))
      withFlag y.2 (scDownHi (mulHi e.1 (divHi (cUp 1 1) (chk p))) e.2)
    else withFlag y.2 (subHi sqrtPiHalfHi (erfIntPrecLoAt p))
  else sqrtPiHalfHi

/-! ## The size integrals at a point -/

/-- Lower bounds of `Ip p U R`, `Ip (p + 2) U R`, …, `Ip (p + 2n) U R` at the point
`U = val u > 0`, `R = val r ≥ 0` (`p ≥ 1`; for `p = 0` the list starts at `Ip 1 = Ip 0`). The
exponential is computed once, scaled, and the start value `Ip 1 U R = (2/√U) g(√U R)` comes from
WP-N2a's Gaussian tail `g`. -/
def ipSeqLoAt (p n : Nat) (u r : α) : List (α × Bool) :=
  let p0 := ipStart p
  let v := divLo (cDn 1 0) (chk u)
  let r2 := mulLo (chk r) (chk r)
  let xl := mulLo r2 (chk u)
  let big := xl.2 && leC (ofDyadicUp 36 0) xl.1
  let w := mulLo (divLo (cDn 1 0) (mulHi (chk u) (chk r))) (subLo (cDn 1 0) (divHi (cUp 1 1) xl))
  let e := expNegPrecLo (mulHi (mulHi (chk r) (chk r)) (chk u))
  let g := if p0 == 1 && !big then
      mulLo (divLo (cDn 2 0) (sqrtHi (chk u))) (gaussTailPrecLo (mulHi (sqrtHi (chk u)) (chk r)))
    else zLo
  seqLo p0 big e v r2 w g n (p0 + 2 * ipSteps p)
    (coefLo v r2 (ipSteps p) p0 (zLo, cDn 1 0, if p0 = 1 then chk r else r2))

/-- Upper bounds of `Ip p U R`, …, `Ip (p + 2n) U R` at the point `U = val u`, `R = val r`; every
flag is `false` unless `U > 0` and `R ≥ 0` are confirmed. -/
def ipSeqHiAt (p n : Nat) (u r : α) : List (α × Bool) :=
  if pos u && nonneg r then
    let p0 := ipStart p
    let v := divHi (cUp 1 0) (chk u)
    let r2 := mulHi (chk r) (chk r)
    let x := mulLo (mulLo (chk r) (chk r)) (chk u)
    let big := x.2 && leC (ofDyadicUp 36 0) x.1
    let w := divHi (cUp 1 0) (mulLo (chk u) (chk r))
    let g := if p0 == 1 && !big then
        mulHi (divHi (cUp 2 0) (sqrtLo (chk u)))
          (gaussTailPrecHi (mulLo (sqrtLo (chk u)) (chk r)))
      else zHi
    seqHi p0 big (expNegPrecHi x) v r2 w g n (p0 + 2 * ipSteps p)
      (coefHi v r2 (ipSteps p) p0 (zHi, cUp 1 0, if p0 = 1 then chk r else r2))
  else List.replicate (n + 1) (u, false)

/-- Lower bound of `Ip p U R` at the point `U = val u > 0`, `R = val r ≥ 0`. -/
def ipLoAt (p : Nat) (u r : α) : α × Bool := (ipSeqLoAt p 0 u r).headD zLo

/-- Upper bound of `Ip p U R` at the point `U = val u`, `R = val r` (flag `false` unless `U > 0`
and `R ≥ 0` are confirmed). -/
def ipHiAt (p : Nat) (u r : α) : α × Bool := (ipSeqHiAt p 0 u r).headD (u, false)

/-! ## The size integrals -/

/-- **Lower bound of `Ip p U R`** from upper bounds `u` of `U > 0` and `r` of `R ≥ 0`
(`Ip` decreases in `U` and `R`). -/
def ipLo (p : Nat) (u r : α × Bool) : α × Bool :=
  if pos u.1 && nonneg r.1 then withFlag (u.2 && r.2) (ipLoAt p u.1 r.1) else zLo

/-- **Upper bound of `Ip p U R`** from lower bounds `u` of `U` and `r` of `R`; the flag is
`false` unless `val u > 0` and `val r ≥ 0` are confirmed. -/
def ipHi (p : Nat) (u r : α × Bool) : α × Bool := withFlag (u.2 && r.2) (ipHiAt p u.1 r.1)

/-- **Lower bounds of `Ip p U R`, `Ip (p + 2) U R`, …, `Ip (p + 2n) U R`** (`p ≥ 1`) from upper
bounds `u` of `U > 0` and `r` of `R ≥ 0`, with one exponential and one Gaussian tail for all. -/
def ipSeqLo (p n : Nat) (u r : α × Bool) : List (α × Bool) :=
  if pos u.1 && nonneg r.1 then (ipSeqLoAt p n u.1 r.1).map (withFlag (u.2 && r.2))
  else List.replicate (n + 1) zLo

/-- **Upper bounds of `Ip p U R`, …, `Ip (p + 2n) U R`** (`p ≥ 1`) from lower bounds `u` of `U`
and `r` of `R`. -/
def ipSeqHi (p n : Nat) (u r : α × Bool) : List (α × Bool) :=
  (ipSeqHiAt p n u.1 r.1).map (withFlag (u.2 && r.2))

/-! ## The bins of `M̄` -/

/-- **Lower bound of `IpBin p U D' (some D'') = Ip p U D' - Ip p U D''`** for `0 ≤ D' ≤ D''`,
from upper bounds `u` of `U > 0` and `dlo` of `D'` and a lower bound `dhi` of `D''`; both size
integrals are taken at the point `val u`, because the bin decreases in `U`. -/
def ipBinLo (p : Nat) (u dlo dhi : α × Bool) : α × Bool := subLo (ipLo p u dlo) (ipHi p u dhi)

/-- **Upper bound of `IpBin p U D' (some D'')`** for `0 ≤ D' ≤ D''`, from lower bounds `u` of `U`
and `dlo` of `D'` and an upper bound `dhi` of `D''`. -/
def ipBinHi (p : Nat) (u dlo dhi : α × Bool) : α × Bool := subHi (ipHi p u dlo) (ipLo p u dhi)

/-- Lower bound of `IpBin p U D' D''` with `D'' = none` for the open bin `[D', ∞)`. -/
def ipBinOptLo (p : Nat) (u dlo : α × Bool) : Option (α × Bool) → α × Bool
  | none => ipLo p u dlo
  | some d => ipBinLo p u dlo d

/-- Upper bound of `IpBin p U D' D''` with `D'' = none` for the open bin `[D', ∞)`. -/
def ipBinOptHi (p : Nat) (u dlo : α × Bool) : Option (α × Bool) → α × Bool
  | none => ipHi p u dlo
  | some d => ipBinHi p u dlo d

/-- **Lower bounds of the bins `IpBin (p + 2j) U D' (some D'')`, `j = 0, …, n`** (`p ≥ 1`), from
two sequences: the lower bounds at `D'` and the upper bounds at `D''`. -/
def ipBinSeqLo (p n : Nat) (u dlo dhi : α × Bool) : List (α × Bool) :=
  List.zipWith subLo (ipSeqLo p n u dlo) (ipSeqHi p n u dhi)

/-- **Upper bounds of the bins `IpBin (p + 2j) U D' (some D'')`, `j = 0, …, n`** (`p ≥ 1`). -/
def ipBinSeqHi (p n : Nat) (u dlo dhi : α × Bool) : List (α × Bool) :=
  List.zipWith subHi (ipSeqHi p n u dlo) (ipSeqLo p n u dhi)

/-- Lower bounds of the bins with an open upper edge for `none`. -/
def ipBinSeqOptLo (p n : Nat) (u dlo : α × Bool) : Option (α × Bool) → List (α × Bool)
  | none => ipSeqLo p n u dlo
  | some d => ipBinSeqLo p n u dlo d

/-- Upper bounds of the bins with an open upper edge for `none`. -/
def ipBinSeqOptHi (p n : Nat) (u dlo : α × Bool) : Option (α × Bool) → List (α × Bool)
  | none => ipSeqHi p n u dlo
  | some d => ipBinSeqHi p n u dlo d

/-! ## The incomplete gamma functions `Γ(p/2, X) = Ip p 1 (√X)` -/

/-- **Lower bound of `Γ(p/2, X) = Ip p 1 (√X)`** from an upper bound `x` of `X ≥ 0`. -/
def gammaLo (p : Nat) (x : α × Bool) : α × Bool := ipLo p (cUp 1 0) (sqrtHi x)

/-- **Upper bound of `Γ(p/2, X) = Ip p 1 (√X)`** from a lower bound `x` of `X ≥ 0`. -/
def gammaHi (p : Nat) (x : α × Bool) : α × Bool := ipHi p (cDn 1 0) (sqrtLo x)

/-- Lower bounds of `Γ(p/2, X)`, `Γ(p/2 + 1, X)`, …, `Γ(p/2 + n, X)` (`p ≥ 1`). -/
def gammaSeqLo (p n : Nat) (x : α × Bool) : List (α × Bool) := ipSeqLo p n (cUp 1 0) (sqrtHi x)

/-- Upper bounds of `Γ(p/2, X)`, …, `Γ(p/2 + n, X)` (`p ≥ 1`). -/
def gammaSeqHi (p n : Nat) (x : α × Bool) : List (α × Bool) := ipSeqHi p n (cDn 1 0) (sqrtLo x)

/-- Lower bound of `Γ(7/2, X) = Ip 7 1 (√X)` (paper:4225-4229). -/
def gamma72Lo (x : α × Bool) : α × Bool := gammaLo 7 x

/-- Upper bound of `Γ(7/2, X)`. -/
def gamma72Hi (x : α × Bool) : α × Bool := gammaHi 7 x

/-- Lower bound of `Γ(9/2, X) = Ip 9 1 (√X)` (paper:4232). -/
def gamma92Lo (x : α × Bool) : α × Bool := gammaLo 9 x

/-- Upper bound of `Γ(9/2, X)`. -/
def gamma92Hi (x : α × Bool) : α × Bool := gammaHi 9 x

/-- Lower bound of `Γ(11/2, X) = Ip 11 1 (√X)` (paper:4232). -/
def gamma112Lo (x : α × Bool) : α × Bool := gammaLo 11 x

/-- Upper bound of `Γ(11/2, X)`. -/
def gamma112Hi (x : α × Bool) : α × Bool := gammaHi 11 x

/-- Lower bound of `Γ(n + 7/2, X) = Ip (2n + 7) 1 (√X)` (paper:4233-4234). -/
def gammaHalfLo (n : Nat) (x : α × Bool) : α × Bool := gammaLo (2 * n + 7) x

/-- Upper bound of `Γ(n + 7/2, X)`. -/
def gammaHalfHi (n : Nat) (x : α × Bool) : α × Bool := gammaHi (2 * n + 7) x

/-- Lower bound of `Γ(3, X) = (X² + 2X + 2) e^{-X} = Ip 6 1 (√X)` (paper:2699). -/
def gamma3Lo (x : α × Bool) : α × Bool := gammaLo 6 x

/-- Upper bound of `Γ(3, X)`. -/
def gamma3Hi (x : α × Bool) : α × Bool := gammaHi 6 x

end Gamma

end TSPCheck
