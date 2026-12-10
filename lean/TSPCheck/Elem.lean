/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Arith.Interval
import TSPCheck.Elem.Basic
import TSPCheck.Elem.Exp
import TSPCheck.Elem.Trig
import TSPCheck.Elem.Gauss
import TSPCheck.Elem.Log

/-!
# Elementary functions

Owned by WP-N2a (BLUEPRINT.md Sections 2.4, 4.2 and 5.6): enclosures of the elementary functions
of Appendix A of the paper, paragraphs "Exponential function", "Arctangent and arccosine", "Error
function", "Incomplete gamma function" and "Angle bounds" (paper:4194-4234, :4241), over every
instance of `TSPCheck.DirArith`. The code is total and imports only core Lean;
`TSPConstant/Num/ElemSound.lean` proves every enclosure for every model
`TSPConstant.DirArithModel`.

A bound is a pair `(v, ok) : α × Bool`; `v` counts only if `ok = true`
(`TSPCheck/Elem/Basic.lean`). Each function takes bounds of its arguments in the direction that
monotonicity needs and returns a bound; the flags are `true` for `Fix p` whenever the inputs have
flag `true`. An interval `⟨lo, hi, ok⟩ : TSPCheck.Ival α` of WP-N1 gives the bounds `(lo, ok)` and
`(hi, ok)` (`TSPConstant.Elem.lo_hi_of_encl` and `TSPConstant.Elem.encl_of_lo_hi` convert the
soundness statements). A file should not open the namespaces `TSPCheck.Elem` and `TSPCheck.Ival`
together, because both declare `divLo`, `divHi`, `sqrtLo` and `sqrtHi` with different types.

| Function | Input | Output |
|---|---|---|
| `piLo`, `piHi`, `piHalfLo`, `piHalfHi` | | `π`, `π/2` (Mathlib's 20-digit bounds) |
| `expNegLo x` | upper bound of `X` | lower bound of `e^{-X}` |
| `expNegHi x` | lower bound of `X ≥ 0` | upper bound of `e^{-X}` |
| `expNegScLo x`, `expNegScHi x` | as above | scaled bounds `(a, k)`: `e^{-X}` vs. `2^-k val a` |
| `atanLo z` / `atanHi z` | lower bound of `X ≥ 0` / upper bound of `X` | `arctan X` |
| `acosLo x` / `acosHi x` | upper / lower bound of `X` | `arccos X` |
| `asinLo x` / `asinHi x` | lower / upper bound of `X` | `arcsin X` |
| `asinHiLin x` | upper bound of `X ≥ 0` | `1.05 X ≥ arcsin X` when `X ≤ 1/2`, else `π/2` (*) |
| `gaussTailLo y` / `gaussTailHi y` | upper bound / lower bound of `Y ≥ 0` | `∫_Y^∞ e^{-t²} dt` |
| `erfcLo y` / `erfcHi y` | upper bound / lower bound of `Y ≥ 0` | `erfc Y` |
| `thetaLo a` / `thetaHi a` | upper bound / lower bound of `A ≥ 0` | `Θ(A)` of (5.2) |
| `ip5Lo u r` | upper bounds of `U > 0`, `R` | lower bound of `Ip 5 U R` |
| `ip5Hi u r` | lower bounds of `U > 0`, `R ≥ 0` | upper bound of `Ip 5 U R` |
| `gamma52Lo x` / `gamma52Hi x` | upper / lower bound of `X ≥ 0` | `Γ(5/2, X) = Ip 5 1 (√X)` |
| `logRatLo p q` / `logRatHi p q` | natural numbers `p, q > 0` | `log (p/q)` |

(*) For ratios above `1/2` the value `π/2` bounds only `Real.arcsin X`, which is `π/2` for every
`X ≥ 1`. The angle margins of Proposition 6.7 use `π` there, as the paper does (paper:4241),
because the direction from a point `p` to `z` can change by `π` when the disk of radius `δ`
around `ẑ` contains `p`.

The square root is the instance's `sqrtDn`, `sqrtUp`, with the sign handling of `sqrtLo`, `sqrtHi`.
The module also imports WP-N1's `TSPCheck.Arith.Interval`, as the skeleton did, for the modules
that import it (`TSPCheck/Geom/*`); the helper modules `TSPCheck/Elem/*` import only
`TSPCheck.Arith.DR`.
-/
