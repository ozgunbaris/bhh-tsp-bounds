/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Gamma

/-!
# The size integrals of `M̄` with constants computed once

Helper module of WP-N8c for `TSPCheck.Mbar.rangeQuick`: copies of WP-N2b's bins of the size
integrals `I_{2n+7}` (`TSPCheck/Gamma.lean`, `ipBinSeqOptLo`, `ipBinSeqOptHi`), which the check of
Proposition 8.32 evaluates for every sign pattern of every cell (paper:2324-2333), and of the
error-function series of WP-N2a (`TSPCheck/Elem/Gauss.lean`) that they call. In the originals the
powers `2^k` of the scaled exponentials and of the stop tests are computed as integers and
converted at every call (`ofDyadicUp ((2 : Int)^k) 0`), which takes most of the time of a bin in
native code; here they come from the tables `pow2UpTab`, `pow2DnTab` (`k < 1100`) and the
constants `twoPow66Up`, `twoPow72Up`. The values are the same on every input and for every
instance of `DirArith` (`TSPConstant.WP_N8c.ipBinSeqOptLoQ_eq`, `ipBinSeqOptHiQ_eq`).
-/

namespace TSPCheck

namespace WP_N8c

open DirArith Elem Gamma

variable {α : Type} [DirArith α]

/-! ## Constants -/

/-- The size of the tables of powers of two. -/
def powTabSize : Nat := 1100

/-- `ofDyadicUp (2^k) 0` for `k < powTabSize`. -/
def pow2UpTab : Array α := ((List.range powTabSize).map fun k => ofDyadicUp ((2 : Int) ^ k) 0).toArray

/-- `ofDyadicDn (2^k) 0` for `k < powTabSize`. -/
def pow2DnTab : Array α := ((List.range powTabSize).map fun k => ofDyadicDn ((2 : Int) ^ k) 0).toArray

/-- `ofDyadicUp (2^k) 0`, from the table for `k < powTabSize`. -/
@[inline] def pow2Up (k : Nat) : α :=
  if k < powTabSize then pow2UpTab.getD k (ofDyadicUp ((2 : Int) ^ k) 0)
  else ofDyadicUp ((2 : Int) ^ k) 0

/-- `ofDyadicDn (2^k) 0`, from the table for `k < powTabSize`. -/
@[inline] def pow2Dn (k : Nat) : α :=
  if k < powTabSize then pow2DnTab.getD k (ofDyadicDn ((2 : Int) ^ k) 0)
  else ofDyadicDn ((2 : Int) ^ k) 0

/-- `ofDyadicUp (2^66) 0` of the stop test `Elem.erfSmall`. -/
def twoPow66Up : α := ofDyadicUp (2 ^ 66) 0

/-- `ofDyadicUp (2^72) 0` of the stop test `Gamma.expSmall`. -/
def twoPow72Up : α := ofDyadicUp ((2 : Int) ^ 72) 0

/-- `Gamma.scDownLo` with the table. -/
@[inline] def scDownLoQ (a : α × Bool) (k : Nat) : α × Bool := divLo a (chk (pow2Up k))

/-- `Gamma.scDownHi` with the table. -/
@[inline] def scDownHiQ (a : α × Bool) (k : Nat) : α × Bool := divHi a (chk (pow2Dn k))

/-! ## Series -/

/-- `Gamma.combLo` with the table. -/
@[inline] def combLoQ (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v w g : α × Bool)
    (s : St α) : α × Bool :=
  if p0 = 1 then
    if big then scDownLoQ (mulLo e.1 (addLo s.1 (mulLo s.2.1 w))) e.2
    else addLo (scDownLoQ (mulLo e.1 s.1) e.2) (mulLo s.2.1 g)
  else scDownLoQ (mulLo e.1 (addLo s.1 (mulLo s.2.1 v))) e.2

/-- `Gamma.combHi` with the table. -/
@[inline] def combHiQ (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v w g : α × Bool)
    (s : St α) : α × Bool :=
  if p0 = 1 then
    if big then scDownHiQ (mulHi e.1 (addHi s.1 (mulHi s.2.1 w))) e.2
    else addHi (scDownHiQ (mulHi e.1 s.1) e.2) (mulHi s.2.1 g)
  else scDownHiQ (mulHi e.1 (addHi s.1 (mulHi s.2.1 v))) e.2

/-- `Gamma.seqLo` with the table. -/
def seqLoQ (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v r2 w g : α × Bool) :
    Nat → Nat → St α → List (α × Bool)
  | 0, _, s => [combLoQ p0 big e v w g s]
  | n + 1, q, s =>
    combLoQ p0 big e v w g s :: seqLoQ p0 big e v r2 w g n (q + 2) (coefLo v r2 1 q s)

/-- `Gamma.seqHi` with the table. -/
def seqHiQ (p0 : Nat) (big : Bool) (e : (α × Bool) × Nat) (v r2 w g : α × Bool) :
    Nat → Nat → St α → List (α × Bool)
  | 0, _, s => [combHiQ p0 big e v w g s]
  | n + 1, q, s =>
    combHiQ p0 big e v w g s :: seqHiQ p0 big e v r2 w g n (q + 2) (coefHi v r2 1 q s)

/-- `Gamma.expSmall` with the constant. -/
@[inline] def expSmallQ (t s : α) : Bool := le (mulUp t twoPow72Up) s

/-- `Gamma.expPosHiLoop` with the constant. -/
def expPosHiLoopQ (p : α) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, t, _ => (t.1, false)
  | f + 1, n, t, s =>
    let t' := divNatHi (mulHi t (chk p)) (n + 1)
    if leC (addUp p p) (ofDyadicDn (n + 1 : Nat) 0) && (expSmallQ t.1 s.1 || le t.1 t'.1) then
      addHi s (addHi t t)
    else expPosHiLoopQ p f (n + 1) t' (addHi s t)

/-- `Gamma.expPosLoLoop` with the constant. -/
def expPosLoLoopQ (p : α) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, _, s => s
  | f + 1, n, t, s =>
    let s' := addLo s t
    if expSmallQ t.1 s'.1 then s'
    else expPosLoLoopQ p f (n + 1) (divNatLo (mulLo t (chk p)) (n + 1)) s'

/-- `Gamma.log2Up` with the table. -/
def log2UpQ (s : α) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if le s (pow2Dn k) then k else log2UpQ s f (k + 1)

/-- `Gamma.expNegPrecLo` with the tables. -/
def expNegPrecLoQ (x : α × Bool) : (α × Bool) × Nat :=
  let p := x.1
  if nonneg p && leC p (ofDyadicDn 46 0) then
    let s := expPosHiLoopQ p 300 0 (cUp 1 0) zHi
    let k := log2UpQ s.1 100 0 + 64
    (withFlag x.2 (divLo (chk (pow2Dn k)) s), k)
  else expNegScLo x

/-- `Gamma.expNegPrecHi` with the tables. -/
def expNegPrecHiQ (x : α × Bool) : (α × Bool) × Nat :=
  let p := x.1
  if nonneg p && leC p (ofDyadicDn 46 0) then
    let s := expPosLoLoopQ p 300 0 (cDn 1 0) zLo
    let k := log2UpQ s.1 100 0 + 64
    (withFlag x.2 (divHi (chk (pow2Up k)) s), k)
  else expNegScHi x

/-- `Elem.erfSmall` with the constant. -/
@[inline] def erfSmallQ (t s : α) : Bool := le (mulUp t twoPow66Up) s

/-- `Elem.erfSumLoLoop` with the constant. -/
def erfSumLoLoopQ (w : α × Bool) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, _, s => s
  | f + 1, n, t, s =>
    let s' := addLo s t
    let t' := divNatLo (mulLo t w) (2 * n + 3)
    if erfSmallQ t'.1 s'.1 then s' else erfSumLoLoopQ w f (n + 1) t' s'

/-- `Elem.erfSumHiLoop` with the constant. -/
def erfSumHiLoopQ (w w4 : α × Bool) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, t, _ => (t.1, false)
  | f + 1, n, t, s =>
    let t' := divNatHi (mulHi t w) (2 * n + 3)
    if leC w4.1 (ofDyadicDn (2 * n + 1 : Nat) 0) && (erfSmallQ t.1 s.1 || le t.1 t'.1) then
      withFlag w4.2 (addHi s (addHi t t))
    else erfSumHiLoopQ w w4 f (n + 1) t' (addHi s t)

/-- `Gamma.erfIntPrecLoAt` with the constants. -/
def erfIntPrecLoAtQ (p : α) : α × Bool :=
  let w := mulLo (chk p) (chk p)
  let e := expNegPrecLoQ (mulHi (chk p) (chk p))
  scDownLoQ (mulLo e.1 (erfSumLoLoopQ (addLo w w) 200 0 (chk p) zLo)) e.2

/-- `Gamma.erfIntPrecHiAt` with the constants. -/
def erfIntPrecHiAtQ (p : α) : α × Bool :=
  let w := mulHi (chk p) (chk p)
  let e := expNegPrecHiQ (mulLo (chk p) (chk p))
  scDownHiQ (mulHi e.1 (erfSumHiLoopQ (addHi w w) (addHi (addHi w w) (addHi w w)) 200 0 (chk p)
    zHi)) e.2

/-- `Gamma.gaussTailPrecLo` with the constants. -/
def gaussTailPrecLoQ (y : α × Bool) : α × Bool :=
  let p := y.1
  if nonneg p then
    if leC (ofDyadicUp 6 0) p then
      let e := expNegPrecLoQ (mulHi (chk p) (chk p))
      let c := subLo (divLo (cDn 1 1) (chk p))
        (divHi (cUp 1 2) (mulLo (chk p) (mulLo (chk p) (chk p))))
      withFlag y.2 (scDownLoQ (mulLo e.1 c) e.2)
    else withFlag y.2 (subLo sqrtPiHalfLo (erfIntPrecHiAtQ p))
  else if nonpos p then withFlag y.2 sqrtPiHalfLo
  else zLo

/-- `Gamma.gaussTailPrecHi` with the constants. -/
def gaussTailPrecHiQ (y : α × Bool) : α × Bool :=
  let p := y.1
  if nonneg p then
    if leC (ofDyadicUp 6 0) p then
      let e := expNegPrecHiQ (mulLo (chk p) (chk p))
      withFlag y.2 (scDownHiQ (mulHi e.1 (divHi (cUp 1 1) (chk p))) e.2)
    else withFlag y.2 (subHi sqrtPiHalfHi (erfIntPrecLoAtQ p))
  else sqrtPiHalfHi

/-! ## The size integrals and their bins -/

/-- `Gamma.ipSeqLoAt` with the constants. -/
def ipSeqLoAtQ (p n : Nat) (u r : α) : List (α × Bool) :=
  let p0 := ipStart p
  let v := divLo (cDn 1 0) (chk u)
  let r2 := mulLo (chk r) (chk r)
  let xl := mulLo r2 (chk u)
  let big := xl.2 && leC (ofDyadicUp 36 0) xl.1
  let w := mulLo (divLo (cDn 1 0) (mulHi (chk u) (chk r))) (subLo (cDn 1 0) (divHi (cUp 1 1) xl))
  let e := expNegPrecLoQ (mulHi (mulHi (chk r) (chk r)) (chk u))
  let g := if p0 == 1 && !big then
      mulLo (divLo (cDn 2 0) (sqrtHi (chk u))) (gaussTailPrecLoQ (mulHi (sqrtHi (chk u)) (chk r)))
    else zLo
  seqLoQ p0 big e v r2 w g n (p0 + 2 * ipSteps p)
    (coefLo v r2 (ipSteps p) p0 (zLo, cDn 1 0, if p0 = 1 then chk r else r2))

/-- `Gamma.ipSeqHiAt` with the constants. -/
def ipSeqHiAtQ (p n : Nat) (u r : α) : List (α × Bool) :=
  if pos u && nonneg r then
    let p0 := ipStart p
    let v := divHi (cUp 1 0) (chk u)
    let r2 := mulHi (chk r) (chk r)
    let x := mulLo (mulLo (chk r) (chk r)) (chk u)
    let big := x.2 && leC (ofDyadicUp 36 0) x.1
    let w := divHi (cUp 1 0) (mulLo (chk u) (chk r))
    let g := if p0 == 1 && !big then
        mulHi (divHi (cUp 2 0) (sqrtLo (chk u)))
          (gaussTailPrecHiQ (mulLo (sqrtLo (chk u)) (chk r)))
      else zHi
    seqHiQ p0 big (expNegPrecHiQ x) v r2 w g n (p0 + 2 * ipSteps p)
      (coefHi v r2 (ipSteps p) p0 (zHi, cUp 1 0, if p0 = 1 then chk r else r2))
  else List.replicate (n + 1) (u, false)

/-- `Gamma.ipSeqLo` with the constants. -/
def ipSeqLoQ (p n : Nat) (u r : α × Bool) : List (α × Bool) :=
  if pos u.1 && nonneg r.1 then (ipSeqLoAtQ p n u.1 r.1).map (withFlag (u.2 && r.2))
  else List.replicate (n + 1) zLo

/-- `Gamma.ipSeqHi` with the constants. -/
def ipSeqHiQ (p n : Nat) (u r : α × Bool) : List (α × Bool) :=
  (ipSeqHiAtQ p n u.1 r.1).map (withFlag (u.2 && r.2))

/-- **`Gamma.ipBinSeqOptLo` with the constants**: lower bounds of the bins of
`I_p, …, I_{p+2n}`. -/
def ipBinSeqOptLoQ (p n : Nat) (u dlo : α × Bool) : Option (α × Bool) → List (α × Bool)
  | none => ipSeqLoQ p n u dlo
  | some d => List.zipWith subLo (ipSeqLoQ p n u dlo) (ipSeqHiQ p n u d)

/-- **`Gamma.ipBinSeqOptHi` with the constants**: upper bounds of the bins. -/
def ipBinSeqOptHiQ (p n : Nat) (u dlo : α × Bool) : Option (α × Bool) → List (α × Bool)
  | none => ipSeqHiQ p n u dlo
  | some d => List.zipWith subHi (ipSeqHiQ p n u dlo) (ipSeqLoQ p n u d)

end WP_N8c

end TSPCheck
