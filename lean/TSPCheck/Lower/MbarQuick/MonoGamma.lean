/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick.Mono
import TSPCheck.Lower.MbarQuick.Gamma

/-!
# Monomorphic bins of the size integrals

Helper module of WP-N8c for `TSPCheck.Mbar.rangeQuick`: the functions of
`TSPCheck/Lower/MbarQuick/Gamma.lean` (WP-N2b's bins of the size integrals `I_{2n+7}` of
Proposition 8.32, with the powers of two in tables) and WP-N2a's scaled exponentials
(`TSPCheck/Elem/Exp.lean`) on the monomorphic bounds `FB` of
`TSPCheck/Lower/MbarQuick/Mono.lean`, with the same operations in the same order, so that they
return the same doubles and flags as the generic functions at `FloatDir.instFast`
(`TSPConstant.WP_N8c.ipBinSeqOptLoF_eq`, `ipBinSeqOptHiF_eq`).
-/

namespace TSPCheck

namespace WP_N8c

open FloatDir

/-- The state `(A, B, P)` of the coefficient recursion (`Gamma.St`). -/
structure StF where
  a : FB
  b : FB
  p : FB

/-- The state of a `StF` as a generic state. -/
def StF.toS (s : StF) : Gamma.St Float := (s.a.toP, s.b.toP, s.p.toP)

/-- `pow2Up` at `instFast`. -/
@[inline] def pow2UpF (k : Nat) : Float := @pow2Up Float instFast k
/-- `pow2Dn` at `instFast`. -/
@[inline] def pow2DnF (k : Nat) : Float := @pow2Dn Float instFast k
/-- `twoPow66Up` at `instFast`. -/
def twoPow66UpF : Float := @twoPow66Up Float instFast
/-- `twoPow72Up` at `instFast`. -/
def twoPow72UpF : Float := @twoPow72Up Float instFast
/-- `Elem.sqrtPiHalfLo` at `instFast`. -/
def sqrtPiHalfLoF : FB :=
  (fun p : Float × Bool => (⟨p.1, p.2⟩ : FB)) (@Elem.sqrtPiHalfLo Float instFast)
/-- `Elem.sqrtPiHalfHi` at `instFast`. -/
def sqrtPiHalfHiF : FB :=
  (fun p : Float × Bool => (⟨p.1, p.2⟩ : FB)) (@Elem.sqrtPiHalfHi Float instFast)

/-! ## Scaled exponentials of WP-N2a -/

/-- `Elem.expHalve`. -/
def expHalveF : Nat → Nat → FB → FB × Nat
  | 0, m, y => (y, m)
  | f + 1, m, y =>
    if le y.v (ofDyadicDnF 1 3) then (y, m) else expHalveF f (m + 1) (FB.mulHi y (FB.cUp 1 1))

/-- `Elem.expHorner`. -/
def expHornerF (yl yh : FB) : Nat → Bool → FB → FB
  | 0, _, b => b
  | j + 1, lower, b =>
    expHornerF yl yh j (!lower)
      (if lower then FB.subLo (FB.cDn 1 0) (FB.mulHi (FB.divNatHi yh (j + 1)) b)
       else FB.subHi (FB.cUp 1 0) (FB.mulLo (FB.divNatLo yl (j + 1)) b))

/-- `Elem.expSqLo`. -/
def expSqLoF : Nat → FB → Nat → FB × Nat
  | 0, a, k => (a, k)
  | i + 1, a, k =>
    let s := FB.mulLo a a
    if FB.pos s.v && le s.v (ofDyadicDnF 1 1) then expSqLoF i (FB.addLo s s) (2 * k + 1)
    else expSqLoF i s (2 * k)

/-- `Elem.expSqHi`. -/
def expSqHiF : Nat → FB → Nat → FB × Nat
  | 0, a, k => (a, k)
  | i + 1, a, k =>
    let s := FB.mulHi a a
    if le s.v (ofDyadicDnF 1 1) then expSqHiF i (FB.addHi s s) (2 * k + 1)
    else expSqHiF i s (2 * k)

/-- `Elem.expScLoAt`. -/
def expScLoAtF (p : Float) : FB × Nat :=
  let hv := expHalveF 20 0 (FB.chk p)
  let yh := hv.1
  let m := hv.2
  if FB.leC yh.v (ofDyadicDnF 1 3) then
    let yl := FB.mulLo (FB.chk p) (FB.cDn 1 m)
    let h := expHornerF yl yh 13 true (FB.cUp 1 0)
    let r := expSqLoF m (FB.subLo h (FB.cUp 1 78)) 0
    (FB.withFlag yh.ok r.1, r.2)
  else (FB.zLo, 0)

/-- `Elem.expScHiAt`. -/
def expScHiAtF (p : Float) : FB × Nat :=
  let hv := expHalveF 20 0 (FB.chk p)
  let yh := hv.1
  let m := hv.2
  if FB.leC yh.v (ofDyadicDnF 1 3) then
    let yl := FB.mulLo (FB.chk p) (FB.cDn 1 m)
    let h := expHornerF yl yh 13 false (FB.cDn 1 0)
    let r := expSqHiF m (FB.addHi h (FB.cUp 1 78)) 0
    (FB.withFlag yh.ok r.1, r.2)
  else (⟨p, false⟩, 0)

/-- `Elem.expNegScLo`. -/
def expNegScLoF (x : FB) : FB × Nat :=
  let p := x.v
  if FB.nonneg p then
    if FB.leC (ofDyadicUpF 700 0) p then (FB.zLo, 0)
    else
      let r := expScLoAtF p
      (FB.withFlag x.ok r.1, r.2)
  else if FB.nonpos p then (FB.withFlag x.ok (FB.cDn 1 0), 0)
  else (FB.zLo, 0)

/-- `Elem.expNegScHi`. -/
def expNegScHiF (x : FB) : FB × Nat :=
  let p := x.v
  if FB.nonneg p then
    if FB.leC (ofDyadicUpF 700 0) p then (FB.withFlag x.ok (FB.cUp 1 0), 1000)
    else
      let r := expScHiAtF p
      (FB.withFlag x.ok r.1, r.2)
  else (FB.cUp 1 0, 0)

/-! ## The coefficients and the series -/

/-- `Gamma.coefLo`. -/
def coefLoF (v r2 : FB) : Nat → Nat → StF → StF
  | 0, _, s => s
  | n + 1, q, s =>
    let c := FB.mulLo (FB.cDn q 1) v
    coefLoF v r2 n (q + 2)
      ⟨FB.addLo (FB.mulLo s.p v) (FB.mulLo c s.a), FB.mulLo c s.b, FB.mulLo s.p r2⟩

/-- `Gamma.coefHi`. -/
def coefHiF (v r2 : FB) : Nat → Nat → StF → StF
  | 0, _, s => s
  | n + 1, q, s =>
    let c := FB.mulHi (FB.cUp q 1) v
    coefHiF v r2 n (q + 2)
      ⟨FB.addHi (FB.mulHi s.p v) (FB.mulHi c s.a), FB.mulHi c s.b, FB.mulHi s.p r2⟩

/-- `scDownLoQ`. -/
@[inline] def scDownLoF (a : FB) (k : Nat) : FB := FB.divLo a (FB.chk (pow2UpF k))

/-- `scDownHiQ`. -/
@[inline] def scDownHiF (a : FB) (k : Nat) : FB := FB.divHi a (FB.chk (pow2DnF k))

/-- `combLoQ`. -/
@[inline] def combLoF (p0 : Nat) (big : Bool) (e : FB × Nat) (v w g : FB) (s : StF) : FB :=
  if p0 = 1 then
    if big then scDownLoF (FB.mulLo e.1 (FB.addLo s.a (FB.mulLo s.b w))) e.2
    else FB.addLo (scDownLoF (FB.mulLo e.1 s.a) e.2) (FB.mulLo s.b g)
  else scDownLoF (FB.mulLo e.1 (FB.addLo s.a (FB.mulLo s.b v))) e.2

/-- `combHiQ`. -/
@[inline] def combHiF (p0 : Nat) (big : Bool) (e : FB × Nat) (v w g : FB) (s : StF) : FB :=
  if p0 = 1 then
    if big then scDownHiF (FB.mulHi e.1 (FB.addHi s.a (FB.mulHi s.b w))) e.2
    else FB.addHi (scDownHiF (FB.mulHi e.1 s.a) e.2) (FB.mulHi s.b g)
  else scDownHiF (FB.mulHi e.1 (FB.addHi s.a (FB.mulHi s.b v))) e.2

/-- `seqLoQ`. -/
def seqLoF (p0 : Nat) (big : Bool) (e : FB × Nat) (v r2 w g : FB) :
    Nat → Nat → StF → List FB
  | 0, _, s => [combLoF p0 big e v w g s]
  | n + 1, q, s =>
    combLoF p0 big e v w g s :: seqLoF p0 big e v r2 w g n (q + 2) (coefLoF v r2 1 q s)

/-- `seqHiQ`. -/
def seqHiF (p0 : Nat) (big : Bool) (e : FB × Nat) (v r2 w g : FB) :
    Nat → Nat → StF → List FB
  | 0, _, s => [combHiF p0 big e v w g s]
  | n + 1, q, s =>
    combHiF p0 big e v w g s :: seqHiF p0 big e v r2 w g n (q + 2) (coefHiF v r2 1 q s)

/-- `expPosHiLoopQ`. -/
def expPosHiLoopF (p : Float) : Nat → Nat → FB → FB → FB
  | 0, _, t, _ => ⟨t.v, false⟩
  | f + 1, n, t, s =>
    let t' := FB.divNatHi (FB.mulHi t (FB.chk p)) (n + 1)
    if FB.leC (addUp p p) (ofDyadicDnF (n + 1 : Nat) 0) &&
        (le (mulUp t.v twoPow72UpF) s.v || le t.v t'.v) then
      FB.addHi s (FB.addHi t t)
    else expPosHiLoopF p f (n + 1) t' (FB.addHi s t)

/-- `expPosLoLoopQ`. -/
def expPosLoLoopF (p : Float) : Nat → Nat → FB → FB → FB
  | 0, _, _, s => s
  | f + 1, n, t, s =>
    let s' := FB.addLo s t
    if le (mulUp t.v twoPow72UpF) s'.v then s'
    else expPosLoLoopF p f (n + 1) (FB.divNatLo (FB.mulLo t (FB.chk p)) (n + 1)) s'

/-- `log2UpQ`. -/
def log2UpF (s : Float) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if le s (pow2DnF k) then k else log2UpF s f (k + 1)

/-- `expNegPrecLoQ`. -/
def expNegPrecLoF (x : FB) : FB × Nat :=
  let p := x.v
  if FB.nonneg p && FB.leC p (ofDyadicDnF 46 0) then
    let s := expPosHiLoopF p 300 0 (FB.cUp 1 0) FB.zHi
    let k := log2UpF s.v 100 0 + 64
    (FB.withFlag x.ok (FB.divLo (FB.chk (pow2DnF k)) s), k)
  else expNegScLoF x

/-- `expNegPrecHiQ`. -/
def expNegPrecHiF (x : FB) : FB × Nat :=
  let p := x.v
  if FB.nonneg p && FB.leC p (ofDyadicDnF 46 0) then
    let s := expPosLoLoopF p 300 0 (FB.cDn 1 0) FB.zLo
    let k := log2UpF s.v 100 0 + 64
    (FB.withFlag x.ok (FB.divHi (FB.chk (pow2UpF k)) s), k)
  else expNegScHiF x

/-- `erfSumLoLoopQ`. -/
def erfSumLoLoopF (w : FB) : Nat → Nat → FB → FB → FB
  | 0, _, _, s => s
  | f + 1, n, t, s =>
    let s' := FB.addLo s t
    let t' := FB.divNatLo (FB.mulLo t w) (2 * n + 3)
    if le (mulUp t'.v twoPow66UpF) s'.v then s' else erfSumLoLoopF w f (n + 1) t' s'

/-- `erfSumHiLoopQ`. -/
def erfSumHiLoopF (w w4 : FB) : Nat → Nat → FB → FB → FB
  | 0, _, t, _ => ⟨t.v, false⟩
  | f + 1, n, t, s =>
    let t' := FB.divNatHi (FB.mulHi t w) (2 * n + 3)
    if FB.leC w4.v (ofDyadicDnF (2 * n + 1 : Nat) 0) &&
        (le (mulUp t.v twoPow66UpF) s.v || le t.v t'.v) then
      FB.withFlag w4.ok (FB.addHi s (FB.addHi t t))
    else erfSumHiLoopF w w4 f (n + 1) t' (FB.addHi s t)

/-- `erfIntPrecLoAtQ`. -/
def erfIntPrecLoAtF (p : Float) : FB :=
  let w := FB.mulLo (FB.chk p) (FB.chk p)
  let e := expNegPrecLoF (FB.mulHi (FB.chk p) (FB.chk p))
  scDownLoF (FB.mulLo e.1 (erfSumLoLoopF (FB.addLo w w) 200 0 (FB.chk p) FB.zLo)) e.2

/-- `erfIntPrecHiAtQ`. -/
def erfIntPrecHiAtF (p : Float) : FB :=
  let w := FB.mulHi (FB.chk p) (FB.chk p)
  let e := expNegPrecHiF (FB.mulLo (FB.chk p) (FB.chk p))
  scDownHiF (FB.mulHi e.1 (erfSumHiLoopF (FB.addHi w w) (FB.addHi (FB.addHi w w) (FB.addHi w w))
    200 0 (FB.chk p) FB.zHi)) e.2

/-- `gaussTailPrecLoQ`. -/
def gaussTailPrecLoF (y : FB) : FB :=
  let p := y.v
  if FB.nonneg p then
    if FB.leC (ofDyadicUpF 6 0) p then
      let e := expNegPrecLoF (FB.mulHi (FB.chk p) (FB.chk p))
      let c := FB.subLo (FB.divLo (FB.cDn 1 1) (FB.chk p))
        (FB.divHi (FB.cUp 1 2) (FB.mulLo (FB.chk p) (FB.mulLo (FB.chk p) (FB.chk p))))
      FB.withFlag y.ok (scDownLoF (FB.mulLo e.1 c) e.2)
    else FB.withFlag y.ok (FB.subLo sqrtPiHalfLoF (erfIntPrecHiAtF p))
  else if FB.nonpos p then FB.withFlag y.ok sqrtPiHalfLoF
  else FB.zLo

/-- `gaussTailPrecHiQ`. -/
def gaussTailPrecHiF (y : FB) : FB :=
  let p := y.v
  if FB.nonneg p then
    if FB.leC (ofDyadicUpF 6 0) p then
      let e := expNegPrecHiF (FB.mulLo (FB.chk p) (FB.chk p))
      FB.withFlag y.ok (scDownHiF (FB.mulHi e.1 (FB.divHi (FB.cUp 1 1) (FB.chk p))) e.2)
    else FB.withFlag y.ok (FB.subHi sqrtPiHalfHiF (erfIntPrecLoAtF p))
  else sqrtPiHalfHiF

/-! ## The size integrals and their bins -/

/-- `ipSeqLoAtQ`. -/
def ipSeqLoAtF (p n : Nat) (u r : Float) : List FB :=
  let p0 := Gamma.ipStart p
  let v := FB.divLo (FB.cDn 1 0) (FB.chk u)
  let r2 := FB.mulLo (FB.chk r) (FB.chk r)
  let xl := FB.mulLo r2 (FB.chk u)
  let big := xl.ok && FB.leC (ofDyadicUpF 36 0) xl.v
  let w := FB.mulLo (FB.divLo (FB.cDn 1 0) (FB.mulHi (FB.chk u) (FB.chk r)))
    (FB.subLo (FB.cDn 1 0) (FB.divHi (FB.cUp 1 1) xl))
  let e := expNegPrecLoF (FB.mulHi (FB.mulHi (FB.chk r) (FB.chk r)) (FB.chk u))
  let g := if p0 == 1 && !big then
      FB.mulLo (FB.divLo (FB.cDn 2 0) (FB.sqrtHi (FB.chk u)))
        (gaussTailPrecLoF (FB.mulHi (FB.sqrtHi (FB.chk u)) (FB.chk r)))
    else FB.zLo
  seqLoF p0 big e v r2 w g n (p0 + 2 * Gamma.ipSteps p)
    (coefLoF v r2 (Gamma.ipSteps p) p0 ⟨FB.zLo, FB.cDn 1 0, if p0 = 1 then FB.chk r else r2⟩)

/-- `ipSeqHiAtQ`. -/
def ipSeqHiAtF (p n : Nat) (u r : Float) : List FB :=
  if FB.pos u && FB.nonneg r then
    let p0 := Gamma.ipStart p
    let v := FB.divHi (FB.cUp 1 0) (FB.chk u)
    let r2 := FB.mulHi (FB.chk r) (FB.chk r)
    let x := FB.mulLo (FB.mulLo (FB.chk r) (FB.chk r)) (FB.chk u)
    let big := x.ok && FB.leC (ofDyadicUpF 36 0) x.v
    let w := FB.divHi (FB.cUp 1 0) (FB.mulLo (FB.chk u) (FB.chk r))
    let g := if p0 == 1 && !big then
        FB.mulHi (FB.divHi (FB.cUp 2 0) (FB.sqrtLo (FB.chk u)))
          (gaussTailPrecHiF (FB.mulLo (FB.sqrtLo (FB.chk u)) (FB.chk r)))
      else FB.zHi
    seqHiF p0 big (expNegPrecHiF x) v r2 w g n (p0 + 2 * Gamma.ipSteps p)
      (coefHiF v r2 (Gamma.ipSteps p) p0 ⟨FB.zHi, FB.cUp 1 0, if p0 = 1 then FB.chk r else r2⟩)
  else List.replicate (n + 1) ⟨u, false⟩

/-- `ipSeqLoQ`. -/
def ipSeqLoF (p n : Nat) (u r : FB) : List FB :=
  if FB.pos u.v && FB.nonneg r.v then (ipSeqLoAtF p n u.v r.v).map (FB.withFlag (u.ok && r.ok))
  else List.replicate (n + 1) FB.zLo

/-- `ipSeqHiQ`. -/
def ipSeqHiF (p n : Nat) (u r : FB) : List FB :=
  (ipSeqHiAtF p n u.v r.v).map (FB.withFlag (u.ok && r.ok))

/-- **`ipBinSeqOptLoQ` on `FB`.** -/
def ipBinSeqOptLoF (p n : Nat) (u dlo : FB) : Option FB → List FB
  | none => ipSeqLoF p n u dlo
  | some d => List.zipWith FB.subLo (ipSeqLoF p n u dlo) (ipSeqHiF p n u d)

/-- **`ipBinSeqOptHiQ` on `FB`.** -/
def ipBinSeqOptHiF (p n : Nat) (u dlo : FB) : Option FB → List FB
  | none => ipSeqHiF p n u dlo
  | some d => List.zipWith FB.subHi (ipSeqHiF p n u dlo) (ipSeqLoF p n u d)

/-- The bins of the quick check on `Float × Bool`: `ipBinSeqOptLoF 7 6`, converted. -/
def gLoQuick (u dlo : Float × Bool) (dhi : Option (Float × Bool)) : List (Float × Bool) :=
  (ipBinSeqOptLoF 7 6 ⟨u.1, u.2⟩ ⟨dlo.1, dlo.2⟩ (dhi.map fun d => ⟨d.1, d.2⟩)).map FB.toP

/-- The upper bins of the quick check on `Float × Bool`: `ipBinSeqOptHiF 7 6`, converted. -/
def gHiQuick (u dlo : Float × Bool) (dhi : Option (Float × Bool)) : List (Float × Bool) :=
  (ipBinSeqOptHiF 7 6 ⟨u.1, u.2⟩ ⟨dlo.1, dlo.2⟩ (dhi.map fun d => ⟨d.1, d.2⟩)).map FB.toP

end WP_N8c

end TSPCheck
