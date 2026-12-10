/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Elem.Exp
import TSPCheck.Elem.Trig

/-!
# The Gaussian tail, erfc, `Θ`, `I_5` and `Γ(5/2, ·)`

Helper module of WP-N2a: enclosures of the Gaussian tail `g(y) = ∫_y^∞ e^{-t²} dt`
(`TSPConstant.Elem.gaussTail`, `= (√π/2) erfc y`), of `erfc`, of `Θ` (5.2), of the size integral
`Ip 5 U r = U^{-5/2} Γ(5/2, U r²)` of (6.4) and of `Γ(5/2, x) = Ip 5 1 (√x)`, by the method of
Appendix A of the paper, paragraphs "Error function" and "Incomplete gamma function"
(paper:4212-4234).

* `g(y) = √π/2 - ∫_0^y e^{-t²} dt`, and the integral is enclosed by the series of the paper
  (paper:4213-4217), `e^{-y²} ∑_{n<N} t_n ≤ ∫_0^y e^{-t²} dt ≤ e^{-y²} (∑_{n<N} t_n + 2 t_N)`
  with `t_n = 2^n y^{2n+1} / (1·3⋯(2n+1))`; the upper bound needs `4y² ≤ 2N + 1` (the ratio of the
  later terms is then at most `1/2`; the remainder of at most twice the first omitted term is the
  rule of paper:4233), which the code confirms before it stops. The loop stops when
  also `t_N ≤ 2^-66 ∑_{n<N} t_n` is confirmed or the rounded terms stop decreasing (at most 200
  terms). The factor `e^{-y²}` comes from
  the scaled exponential, so the large sum keeps its relative precision.
* For `y ≥ 6`: `0 ≤ g(y) ≤ e^{-y²}/(2y)` (the paper uses `erfc y ≤ e^{-y²}`).
* `Θ(a) = (3/(2√π)) g(√π a) + (a/2) e^{-πa²}` (paper:601-603) at the end of the argument range that
  monotonicity needs (`Θ` decreases).
* `Ip 5 U r = e^{-r²U} (r³/U + 3r/(2U²)) + (3/(2U²√U)) g(√U r)` (paper:4220-4224), decreasing in
  `U` and `r`.

Soundness: `TSPConstant/Num/ElemSound/Gauss.lean`.
-/

namespace TSPCheck

namespace Elem

open DirArith

variable {α : Type} [DirArith α]

/-- Lower bound of `√π / 2`. -/
@[inline] def sqrtPiHalfLo : α × Bool := mulLo (sqrtLo piLo) (cDn 1 1)

/-- Upper bound of `√π / 2`. -/
@[inline] def sqrtPiHalfHi : α × Bool := mulHi (sqrtHi piHi) (cUp 1 1)

/-- The heuristic stop test `t · 2^66 ≤ s` of the series loops (it plays no role in soundness). -/
@[inline] def erfSmall (t s : α) : Bool := le (mulUp t (ofDyadicUp (2 ^ 66) 0)) s

/-- Lower bounds of the partial sums: at `(n, t, s)` the value `t` bounds `t_n` and `s` bounds
`∑_{i<n} t_i` from below, and `w` bounds `2y²` from below. Returns a lower bound of a partial
sum. -/
def erfSumLoLoop (w : α × Bool) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, _, s => s
  | f + 1, n, t, s =>
    let s' := addLo s t
    let t' := divNatLo (mulLo t w) (2 * n + 3)
    if erfSmall t'.1 s'.1 then s' else erfSumLoLoop w f (n + 1) t' s'

/-- Upper bounds of the partial sums: at `(n, t, s)` the value `t` bounds `t_n` and `s` bounds
`∑_{i<n} t_i` from above, `w` bounds `2y²` and `w4` bounds `4y²` from above. Returns an upper
bound of `∑_{i<N} t_i + 2 t_N` for an `N` with `4y² ≤ 2N + 1`, or a flag `false`. Besides the
test `erfSmall`, the loop stops when the next upper bound is not smaller than the current one, which
in fixed point happens once the terms reach the smallest positive value. -/
def erfSumHiLoop (w w4 : α × Bool) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, t, _ => (t.1, false)
  | f + 1, n, t, s =>
    let t' := divNatHi (mulHi t w) (2 * n + 3)
    if leC w4.1 (ofDyadicDn (2 * n + 1 : Nat) 0) && (erfSmall t.1 s.1 || le t.1 t'.1) then
      withFlag w4.2 (addHi s (addHi t t))
    else erfSumHiLoop w w4 f (n + 1) t' (addHi s t)

/-- Lower bound of `∫_0^P e^{-t²} dt` at the point `P = val p ≥ 0`. -/
def erfIntLoAt (p : α) : α × Bool :=
  let w := mulLo (chk p) (chk p)
  let e := expNegScLo (mulHi (chk p) (chk p))
  let s := erfSumLoLoop (addLo w w) 200 0 (chk p) zLo
  mulLo (mulLo e.1 s) (cDn 1 e.2)

/-- Upper bound of `∫_0^P e^{-t²} dt` at the point `P = val p ≥ 0`. -/
def erfIntHiAt (p : α) : α × Bool :=
  let w := mulHi (chk p) (chk p)
  let e := expNegScHi (mulLo (chk p) (chk p))
  let s := erfSumHiLoop (addHi w w) (addHi (addHi w w) (addHi w w)) 200 0 (chk p) zHi
  mulHi (mulHi e.1 s) (cUp 1 e.2)

/-- **Upper bound of the Gaussian tail `g(Y)`** from a lower bound `y` of `Y ≥ 0`. -/
def gaussTailHi (y : α × Bool) : α × Bool :=
  let p := y.1
  if nonneg p then
    if leC (ofDyadicUp 6 0) p then
      withFlag y.2 (divHi (mulHi (expNegHi (mulLo (chk p) (chk p))) (cUp 1 1)) (chk p))
    else withFlag y.2 (subHi sqrtPiHalfHi (erfIntLoAt p))
  else sqrtPiHalfHi

/-- **Lower bound of the Gaussian tail `g(Y)`** from an upper bound `y` of `Y`. -/
def gaussTailLo (y : α × Bool) : α × Bool :=
  let p := y.1
  if nonneg p then
    if leC (ofDyadicUp 6 0) p then zLo
    else withFlag y.2 (subLo sqrtPiHalfLo (erfIntHiAt p))
  else if nonpos p then withFlag y.2 sqrtPiHalfLo
  else zLo

/-- **Lower bound of `erfc Y`** from an upper bound `y` of `Y`. -/
def erfcLo (y : α × Bool) : α × Bool := mulLo (divLo (cDn 2 0) (sqrtHi piHi)) (gaussTailLo y)

/-- **Upper bound of `erfc Y`** from a lower bound `y` of `Y ≥ 0`. -/
def erfcHi (y : α × Bool) : α × Bool := mulHi (divHi (cUp 2 0) (sqrtLo piLo)) (gaussTailHi y)

/-- **Upper bound of `Θ(A)`** (5.2) from a lower bound `a` of `A ≥ 0`. -/
def thetaHi (a : α × Bool) : α × Bool :=
  let p := a.1
  if nonneg p then
    let g := gaussTailHi (mulLo (sqrtLo piLo) (chk p))
    let c := divHi (cUp 3 0) (dblLo 1 (sqrtLo piLo))
    let e := expNegHi (mulLo piLo (mulLo (chk p) (chk p)))
    withFlag a.2 (addHi (mulHi c g) (mulHi (mulHi (chk p) (cUp 1 1)) e))
  else cUp 3 2

/-- **Lower bound of `Θ(A)`** (5.2) from an upper bound `a` of `A`. -/
def thetaLo (a : α × Bool) : α × Bool :=
  let p := a.1
  if nonneg p then
    let g := gaussTailLo (mulHi (sqrtHi piHi) (chk p))
    let c := divLo (cDn 3 0) (dblHi 1 (sqrtHi piHi))
    let e := expNegLo (mulHi piHi (mulHi (chk p) (chk p)))
    withFlag a.2 (addLo (mulLo c g) (mulLo (mulLo (chk p) (cDn 1 1)) e))
  else zLo

/-- **Lower bound of `Ip 5 U R`** from upper bounds `u` of `U > 0` and `r` of `R ≥ 0`. -/
def ip5Lo (u r : α × Bool) : α × Bool :=
  let v := u.1
  let q := r.1
  if pos v && nonneg q then
    let e := expNegLo (mulHi (chk v) (mulHi (chk q) (chk q)))
    let t1 := divLo (mulLo (chk q) (mulLo (chk q) (chk q))) (chk v)
    let t2 := divLo (mulLo (cDn 3 0) (chk q)) (mulHi (cUp 2 0) (mulHi (chk v) (chk v)))
    let d := mulHi (cUp 2 0) (mulHi (mulHi (chk v) (chk v)) (sqrtHi (chk v)))
    let g := gaussTailLo (mulHi (sqrtHi (chk v)) (chk q))
    withFlag (u.2 && r.2) (addLo (mulLo e (addLo t1 t2)) (mulLo (divLo (cDn 3 0) d) g))
  else zLo

/-- **Upper bound of `Ip 5 U R`** from lower bounds `u` of `U` and `r` of `R`, for `U > 0` and
`R ≥ 0`; the flag is `false` unless `val u > 0` and `val r ≥ 0` are confirmed. -/
def ip5Hi (u r : α × Bool) : α × Bool :=
  let v := u.1
  let q := r.1
  if pos v && nonneg q then
    let e := expNegHi (mulLo (chk v) (mulLo (chk q) (chk q)))
    let t1 := divHi (mulHi (chk q) (mulHi (chk q) (chk q))) (chk v)
    let t2 := divHi (mulHi (cUp 3 0) (chk q)) (mulLo (cDn 2 0) (mulLo (chk v) (chk v)))
    let d := mulLo (cDn 2 0) (mulLo (mulLo (chk v) (chk v)) (sqrtLo (chk v)))
    let g := gaussTailHi (mulLo (sqrtLo (chk v)) (chk q))
    withFlag (u.2 && r.2) (addHi (mulHi e (addHi t1 t2)) (mulHi (divHi (cUp 3 0) d) g))
  else (u.1, false)

/-- **Lower bound of `Γ(5/2, X) = Ip 5 1 (√X)`** from an upper bound `x` of `X ≥ 0`. -/
def gamma52Lo (x : α × Bool) : α × Bool := ip5Lo (cUp 1 0) (sqrtHi x)

/-- **Upper bound of `Γ(5/2, X) = Ip 5 1 (√X)`** from a lower bound `x` of `X ≥ 0`. -/
def gamma52Hi (x : α × Bool) : α × Bool := ip5Hi (cDn 1 0) (sqrtLo x)

end Elem

end TSPCheck
