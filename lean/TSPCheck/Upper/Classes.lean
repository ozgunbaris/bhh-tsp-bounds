/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Upper.Aut
import TSPCheck.Elem.Log
import TSPCheck.Arith.Fix

/-!
# Class data of the upper bound

Owned by WP-U5 (BLUEPRINT.md Section 4.3): the gap and height classes and sub-classes of
Section 9.2 (paper:3103-3155) in integer form, for `N_g` gap classes of equal probability and
`N_y` height classes of equal width, at the scale `S = 10^E` of the certificate.

* Gap sub-classes (paper:3150-3153): a bounded gap class, and the last class when `T = 0`, is cut
  into `m` pieces of equal probability; for `T ≥ 1` the last class is cut at the survival values
  `(1 - a/N_g)(1 - j/T)^3`. `survNum a i / survDen a` is the survival value `e^{-h q_{a,i}}`
  (`TSPConstant.subEdgeSurv`), and `wNumOf a i / wDenOf a` the conditional probability
  `ω_{a,i}` of the sub-class.
* `subMom`: upper bounds of the mean `μ_{a,i}` (at scale `S`) and the variance `σ²_{a,i}` (at
  scale `S²`) of a gap given its sub-class, from Lemma 9.3 (`ub:lem:moments`) with
  `s = e^{-h q}`, `s' = e^{-h q'}`:
  `μ = (1/h)(1 + (s' log s' - s log s)/(s - s'))` and
  `σ² = (1/h²)(1 - (log s - log s')² s s'/(s - s')²)` (for `s' = 0` the same formulas give
  `(1 - log s)/h` and `1/h²`). The logarithms are enclosed by `TSPCheck.Elem.logRatLo` and
  `logRatHi` in `Fix 64`; every other operation is exact integer arithmetic followed by one
  rounding upward.
* `hUpOf n`: an upper bound at scale `S²` of the height part
  `(c_{b,u} - c_{b',v})² + τ_b² + τ_{b'}² = h² (6 n² + 1)/(6 N_y² m²)` of Definition 9.5 for the
  index difference `n = |(b m + u) - (b' m + v)|`.

The soundness is in `TSPConstant/Upper/TablesSound.lean`.
-/

namespace TSPCheck.Upper

/-- The number of sub-classes of gap class `a` (`TSPConstant.subCount`). -/
def nSubOf (Ng m T a : Nat) : Nat := if a + 1 < Ng ∨ T = 0 then m else T

/-- The numerator of the survival value `e^{-h q_{a,i}}` of the sub-class edge `i` of gap class
`a`; the denominator is `survDen Ng m T a`. -/
def survNum (Ng m T a i : Nat) : Nat :=
  if a + 1 < Ng ∨ T = 0 then m * (Ng - a) - i else (Ng - a) * (T - i) ^ 3

/-- The common denominator of the survival values of the sub-class edges of gap class `a`. -/
def survDen (Ng m T a : Nat) : Nat := if a + 1 < Ng ∨ T = 0 then m * Ng else Ng * T ^ 3

/-- The numerator of the conditional probability `ω_{a,i}` of sub-class `i` of gap class `a`. -/
def wNumOf (Ng _m T a i : Nat) : Nat :=
  if a + 1 < Ng ∨ T = 0 then 1 else (T - i) ^ 3 - (T - i - 1) ^ 3

/-- The denominator of the conditional probabilities `ω_{a,i}` of gap class `a`. -/
def wDenOf (Ng m T a : Nat) : Nat := if a + 1 < Ng ∨ T = 0 then m else T ^ 3

/-- `⌈a / d⌉` for an integer `a` and a natural number `d > 0` (`Int` division is Euclidean). -/
@[inline] def ceilDivI (a : Int) (d : Nat) : Int := -((-a) / (d : Int))

/-- `⌈a / d⌉` for natural numbers `a` and `d > 0`. -/
@[inline] def ceilDivN (a d : Nat) : Nat := (a + d - 1) / d

/-- Upper bounds of the mean (scale `S`) and the variance (scale `S²`) of a gap given one
sub-class, with the flag `ok` of the enclosures. -/
structure SubMom where
  mu : Nat
  var : Nat
  ok : Bool
  deriving Repr

/-- The bounds of Lemma 9.3 for the sub-class with survival values `s = sp/D` and `s' = tp/D`
(`0 ≤ tp < sp ≤ D`), strip height `h = hNum / 2^hExp` and scale `S = 10^E`. With
`lL ≤ 2^64 log s` and `2^64 log s' ≤ hL`:
`μ ≤ S 2^hExp (2^64 (sp - tp) + tp hL - sp lL) / (hNum 2^64 (sp - tp)) / S` and, with
`d = max(lL - hL, 0) ≤ 2^64 (log s - log s')`,
`σ² ≤ S² 2^(2 hExp) (2^128 (sp - tp)² - d² sp tp) / (hNum² 2^128 (sp - tp)²) / S²`. -/
def subMom (hNum hExp E sp tp D : Nat) : SubMom :=
  let lo := TSPCheck.Elem.logRatLo (α := Fix 64) sp D
  let hi := TSPCheck.Elem.logRatHi (α := Fix 64) tp D
  let lL : Int := lo.1.m
  let hL : Int := if tp = 0 then 0 else hi.1.m
  let dd : Nat := sp - tp
  let S : Nat := 10 ^ E
  let muNum : Int := ((S * 2 ^ hExp : Nat) : Int) *
    (((2 ^ 64 * dd : Nat) : Int) + ((tp : Int) * hL - (sp : Int) * lL))
  let muDen : Nat := hNum * 2 ^ 64 * dd
  let dLp : Nat := (lL - hL).toNat
  let varNum : Int := ((S ^ 2 * 2 ^ (2 * hExp) : Nat) : Int) *
    (((2 ^ 128 * dd ^ 2 : Nat) : Int) - ((dLp ^ 2 * sp * tp : Nat) : Int))
  let varDen : Nat := hNum ^ 2 * 2 ^ 128 * dd ^ 2
  { mu := (ceilDivI muNum muDen).toNat, var := (ceilDivI varNum varDen).toNat,
    ok := lo.2 && (tp == 0 || hi.2) && decide (tp < sp) && decide (sp ≤ D) && decide (0 < hNum) }

/-- An upper bound at scale `S² = 10^(2E)` of `h² (6 n² + 1)/(6 N_y² m²)`, the height part of
Definition 9.5 for the index difference `n` of two height sub-classes. -/
def hUpOf (hNum hExp E Ny m n : Nat) : Nat :=
  ceilDivN ((10 ^ E) ^ 2 * hNum ^ 2 * (6 * n ^ 2 + 1)) (6 * Ny ^ 2 * m ^ 2 * 2 ^ (2 * hExp))

/-- The class data of an instance: for each gap class `a`, the number of sub-classes, the bounds
of the sub-class means and variances and the weight numerators; the weight denominators; the
height bounds `hUpOf n` for `n < N_y m`; and the flag of all enclosures. -/
structure ClassData where
  nS : Array Nat
  mu : Array (Array Nat)
  var : Array (Array Nat)
  wN : Array (Array Nat)
  wD : Array Nat
  hU : Array Nat
  ok : Bool

/-- The bounds of all sub-classes of gap class `a`. -/
def subMoms (P : UInst) (a : Nat) : Array SubMom :=
  (Array.range (nSubOf P.Ng P.m P.T a)).map fun i =>
    subMom P.hNum P.hExp P.scaleExp (survNum P.Ng P.m P.T a i) (survNum P.Ng P.m P.T a (i + 1))
      (survDen P.Ng P.m P.T a)

/-- The class data of the instance `P` (Section 9.2 with the sub-classes of paper:3150-3153). -/
def classData (P : UInst) : ClassData :=
  let moms : Array (Array SubMom) := (Array.range P.Ng).map fun a => subMoms P a
  { nS := (Array.range P.Ng).map fun a => nSubOf P.Ng P.m P.T a
    mu := moms.map fun r => r.map SubMom.mu
    var := moms.map fun r => r.map SubMom.var
    wN := (Array.range P.Ng).map fun a =>
      (Array.range (nSubOf P.Ng P.m P.T a)).map fun i => wNumOf P.Ng P.m P.T a i
    wD := (Array.range P.Ng).map fun a => wDenOf P.Ng P.m P.T a
    hU := (Array.range (P.Ny * P.m)).map fun n => hUpOf P.hNum P.hExp P.scaleExp P.Ny P.m n
    ok := moms.all fun r => r.all SubMom.ok }

end TSPCheck.Upper
