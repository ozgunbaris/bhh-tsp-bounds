/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.ElemSound.Basic
import TSPConstant.Num.ElemSound.Exp
import TSPConstant.Num.ElemSound.Trig
import TSPConstant.Num.ElemSound.GaussReal
import TSPConstant.Num.ElemSound.Gauss
import TSPConstant.Num.ElemSound.Log
import TSPConstant.Num.IntervalSound
import TSPCheck.Elem

/-!
# Soundness of the elementary functions

Owned by WP-N2a (BLUEPRINT.md Sections 2.4, 4.2 and 5.6): every enclosure of `TSPCheck/Elem.lean`
is sound for every model `TSPConstant.DirArithModel` of a `TSPCheck.DirArith` instance; the proofs
use only the fields of the model and Mathlib, not the proofs of the `Fix` instance (WP-N1).

The meaning of a bound `p : α × Bool` (`TSPConstant/Num/ElemSound/Basic.lean`):
`Lo p x` is `p.2 = true → isFin p.1 = true ∧ val p.1 ≤ x`, and `Hi p x` is
`p.2 = true → isFin p.1 = true ∧ x ≤ val p.1`. The rules `lo_add`, `hi_add`, `lo_sub`, `hi_sub`,
`lo_mul`, `hi_mul`, `lo_div`, `hi_div`, `lo_divNat`, `hi_divNat`, `lo_sqrt`, `hi_sqrt`, `lo_neg`,
`hi_neg`, `lo_max`, `hi_min`, `lo_dbl`, `hi_dbl`, `lo_cDn`, `hi_cUp`, `lo_chk`, `hi_chk`,
`Lo.mono`, `Hi.mono` compose them.

| Theorem | Statement |
|---|---|
| `piLo_sound`, `piHi_sound` | `Lo piLo π`, `Hi piHi π` (also `π/2`) |
| `expNegLo_sound` | `Hi x X → Lo (expNegLo x) (Real.exp (-X))` |
| `expNegHi_sound` | `Lo x X → 0 ≤ X → Hi (expNegHi x) (Real.exp (-X))` |
| `atanLo_sound` | `Lo z X → 0 ≤ X → Lo (atanLo z) (Real.arctan X)` |
| `atanHi_sound` | `Hi z X → Hi (atanHi z) (Real.arctan X)` |
| `acosLo_sound`, `acosHi_sound` | `Hi x X → Lo (acosLo x) (Real.arccos X)`, `Lo x X → Hi …` |
| `asinLo_sound`, `asinHi_sound` | `Lo x X → Lo (asinLo x) (Real.arcsin X)`, `Hi x X → Hi …` |
| `asinHiLin_sound` | `Hi x X → 0 ≤ X → Hi (asinHiLin x) (Real.arcsin X)` |
| `gaussTailLo_sound` | `Hi y Y → Lo (gaussTailLo y) (gaussTail Y)` |
| `gaussTailHi_sound` | `Lo y Y → 0 ≤ Y → Hi (gaussTailHi y) (gaussTail Y)` |
| `erfcLo_sound`, `erfcHi_sound` | the same for `erfc = (2/√π) gaussTail` |
| `thetaLo_sound` | `Hi a A → Lo (thetaLo a) (Theta A)` |
| `thetaHi_sound` | `Lo a A → 0 ≤ A → Hi (thetaHi a) (Theta A)` |
| `ip5Lo_sound` | `Hi u U → Hi r R → 0 < U → Lo (ip5Lo u r) (Ip 5 U R)` |
| `ip5Hi_sound` | `Lo u U → Lo r R → Hi (ip5Hi u r) (Ip 5 U R)` |
| `gamma52Lo_sound`, `gamma52Hi_sound` | the same for `Γ(5/2, X) = Ip 5 1 (√X)` |
| `logRatLo_sound`, `logRatHi_sound` | `Lo (logRatLo p q) (Real.log (p / q))`, `Hi …` |

The module also imports WP-N1's `TSPConstant.Num.IntervalSound`, as the skeleton did; the helper
modules `TSPConstant/Num/ElemSound/*` import only `TSPConstant.Num.Model`, `TSPConstant.Limit.Pair`
and Mathlib, so no enclosure theorem of these modules depends on a proof of WP-N1; only the two
conversions below use WP-N1's lemmas about `Encl`.

Real facts proved on the way (`TSPConstant/Num/ElemSound/GaussReal.lean`): the closed forms
`Theta_eq` (5.2) and `Ip_five_eq` (the size integral (6.4)), the recursion `Ip_add_two` with
`Ip_one_eq`, the monotonicity `Theta_anti`, `Ip_five_anti`, `gaussTail_anti`, the series bounds
`erf_lower`, `erf_upper` and `gaussTail_le_div`. The enclosures follow Appendix A of the paper,
paragraphs "Exponential function", "Arctangent and arccosine", "Error function", "Incomplete
gamma function" and "Angle bounds" (paper:4194-4243).

This file proves the two conversions between WP-N1's enclosures `Encl I x` and the one-sided
bounds `Lo`, `Hi` (added by FIX2b, review of WP-N2a, finding 2), for the checkers that use
intervals and elementary functions together (WP-N3 to WP-N9):
`lo_hi_of_encl : Encl I x → Lo (I.lo, I.ok) x ∧ Hi (I.hi, I.ok) x` and
`encl_of_lo_hi : Lo p x → Hi q x → Encl (Ival.mkChk p.1 q.1 (p.2 && q.2)) x`. A user should not
open the namespaces `TSPCheck.Elem` and `TSPCheck.Ival` together: both declare `divLo`, `divHi`,
`sqrtLo` and `sqrtHi`, with different types, so the short names become ambiguous; write
`Elem.divLo` or `Ival.divLo` instead.
-/

namespace TSPConstant

namespace Elem

open TSPCheck

variable {α : Type} [DirArith α] [DirArithModel α]

/-- An enclosure `Encl I x` of WP-N1 gives the one-sided bounds `Lo (I.lo, I.ok) x` and
`Hi (I.hi, I.ok) x` of WP-N2a. -/
theorem lo_hi_of_encl {I : Ival α} {x : ℝ} (h : Encl I x) :
    Lo (I.lo, I.ok) x ∧ Hi (I.hi, I.ok) x :=
  ⟨fun hok => ⟨h.fin_lo hok, h.lo_le hok⟩, fun hok => ⟨h.fin_hi hok, h.le_hi hok⟩⟩

/-- A lower bound `Lo p x` and an upper bound `Hi q x` give the enclosure
`Encl (Ival.mkChk p.1 q.1 (p.2 && q.2)) x` of WP-N1. -/
theorem encl_of_lo_hi {p q : α × Bool} {x : ℝ} (hp : Lo p x) (hq : Hi q x) :
    Encl (Ival.mkChk p.1 q.1 (p.2 && q.2)) x :=
  Encl.mkChk fun hok _ _ => by
    simp only [Bool.and_eq_true] at hok
    exact ⟨(hp hok.1).2, (hq hok.2).2⟩

end Elem

end TSPConstant
