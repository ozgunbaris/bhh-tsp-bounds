/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/

/-!
# A precompiled test of the J cell in `Float`

The acceptance test of WP0 (BLUEPRINT.md Section 7.2): `native_decide` on `10^5` cells of the J
grid with directed rounding in `Float` takes about 1 s when this module is precompiled
(`precompileModules = true` of the library `TSPCheck`) and about 37 s when it runs in the
interpreter (`bench_lower.md:125`, :128). The routines are those of the benchmark
`lean_work/design/bench_lower/BenchPre/FDR.lean` (a transcription of `PROJECT/cert/verified.py`):
the bound `Ḡ_ij` of one cell of Proposition 5.3 with the lens-area enclosures and the Poisson
tail bounds. Loops are structural recursions on a counter, so the code is total. The theorem that
runs the test is `TSPShardsSmall/Test/FloatJ.lean`; this module is not used by any proof.
-/

namespace TSPCheck.Test.FloatJ

/-- the adjacent double above, as `np.nextafter(x, inf)` -/
@[inline] def up (x : Float) : Float :=
  if x > 0 then (if x.isInf then x else Float.ofBits (x.toBits + 1))
  else if x == 0 then Float.ofBits 1
  else if x < 0 then Float.ofBits (x.toBits - 1)
  else x

/-- the adjacent double below, as `np.nextafter(x, -inf)` -/
@[inline] def dn (x : Float) : Float :=
  if x > 0 then Float.ofBits (x.toBits - 1)
  else if x == 0 then Float.ofBits 0x8000000000000001
  else if x < 0 then (if x.isInf then x else Float.ofBits (x.toBits + 1))
  else x

@[inline] def fmax (a b : Float) : Float := if a ≥ b then a else b

/-- a natural number below 2^53 as a double, by the C conversion of `UInt64.toFloat` (equal to `nf n`) -/
@[inline] def nf (n : Nat) : Float := n.toUInt64.toFloat
@[inline] def fmin (a b : Float) : Float := if a ≤ b then a else b

def PI_LO : Float := 3.141592653589793
def PI_HI : Float := 3.1415926535897936

def expnegHalve : Nat → Float → Nat → Float × Nat
  | 0, y, m => (y, m)
  | f + 1, y, m => if y > 0.125 then expnegHalve f (y * 0.5) (m + 1) else (y, m)

/-- a pair of doubles; a structure with two `Float` fields is one heap object with unboxed fields -/
structure F2 where
  lo : Float
  hi : Float

/-- the recursion `S_{j-1} = 1 - (y/j) S_j` for `j = jf, jf - 1, ..., 1`; `jf` is a small integer as a double -/
def expnegLoop (y : Float) : Nat → Float → Float → Float → F2
  | 0, _, lo, hi => ⟨lo, hi⟩
  | j + 1, jf, lo, hi =>
    let qlo := dn (y / jf)
    let qhi := up (y / jf)
    let nlo := dn (1.0 - up (qhi * hi))
    let nhi := up (1.0 - dn (qlo * lo))
    expnegLoop y j (jf - 1.0) nlo nhi

def squareLoop : Nat → Float → Float → F2
  | 0, lo, hi => ⟨lo, hi⟩
  | m + 1, lo, hi => squareLoop m (dn (lo * lo)) (up (hi * hi))

/-- `(lo, hi)` with `lo ≤ exp(-x) ≤ hi` for a double `x ≥ 0` (verified.py:39) -/
def expneg (x : Float) : F2 :=
  if x > 700.0 then ⟨0.0, 1e-300⟩
  else
    let (y, m) := expnegHalve 1100 x 0
    let xlo := dn (1.0 - up (y / 15.0))
    let r := expnegLoop y 14 14.0 xlo 1.0
    let lo := if r.lo > 0.0 then r.lo else 0.0
    let r := squareLoop m lo r.hi
    let lo := if r.lo < 0.0 then 0.0 else r.lo
    ⟨lo, r.hi⟩

/-- three doubles in one heap object -/
structure F3 where
  a : Float
  b : Float
  c : Float

/-- the 24 terms of the series; `d = 2n + 1` as a double, `even` says whether `n` is even -/
def atanSmallLoLoop (wlo whi : Float) : Nat → Bool → Float → Float → Float → Float → Float → F3
  | 0, _, _, pos, neg, _, phi => ⟨pos, neg, phi⟩
  | k + 1, even, d, pos, neg, plo, phi =>
    if even then
      atanSmallLoLoop wlo whi k false (d + 2.0) (dn (pos + dn (plo / d))) neg (dn (plo * wlo)) (up (phi * whi))
    else
      atanSmallLoLoop wlo whi k true (d + 2.0) pos (up (neg + up (phi / d))) (dn (plo * wlo)) (up (phi * whi))

/-- lower bound for `atan z`, `0 ≤ z ≤ 0.3` (verified.py:69) -/
def atanSmallLo (z : Float) : Float :=
  let wlo := dn (z * z)
  let whi := up (z * z)
  let r := atanSmallLoLoop wlo whi 24 true 1.0 0.0 0.0 1.0 1.0
  let neg := up (r.b + up (2.0 * up (r.c * whi)))
  let p := dn (r.a - neg)
  let r := dn (z * p)
  if r > 0.0 then r else 0.0

def atanSmallHiLoop (wlo whi : Float) : Nat → Bool → Float → Float → Float → Float → Float → F3
  | 0, _, _, pos, neg, _, phi => ⟨pos, neg, phi⟩
  | k + 1, even, d, pos, neg, plo, phi =>
    if even then
      atanSmallHiLoop wlo whi k false (d + 2.0) (up (pos + up (phi / d))) neg (dn (plo * wlo)) (up (phi * whi))
    else
      atanSmallHiLoop wlo whi k true (d + 2.0) pos (dn (neg + dn (plo / d))) (dn (plo * wlo)) (up (phi * whi))

/-- upper bound for `atan z`, `0 ≤ z ≤ 0.3` (verified.py:91) -/
def atanSmallHi (z : Float) : Float :=
  let wlo := dn (z * z)
  let whi := up (z * z)
  let r := atanSmallHiLoop wlo whi 24 true 1.0 0.0 0.0 1.0 1.0
  let pos := up (r.a + up (2.0 * r.c))
  let p := up (pos - r.b)
  up (z * p)

def doubleLoop : Nat → Float → Float
  | 0, r => r
  | k + 1, r => doubleLoop k (r * 2.0)

def atanLoReduce : Nat → Float → Nat → Float × Nat
  | 0, z, k => (z, k)
  | f + 1, z, k =>
    if z > 0.25 then
      let d := up (1.0 + up (Float.sqrt (up (1.0 + up (z * z)))))
      atanLoReduce f (dn (z / d)) (k + 1)
    else (z, k)

def atanHiReduce : Nat → Float → Nat → Float × Nat
  | 0, z, k => (z, k)
  | f + 1, z, k =>
    if z > 0.25 then
      let d := dn (1.0 + dn (Float.sqrt (dn (1.0 + dn (z * z)))))
      atanHiReduce f (up (z / d)) (k + 1)
    else (z, k)

/-- lower bound for `atan z`, `z ≥ 0` (verified.py:111) -/
def atanLo (z : Float) : Float :=
  let (z, k) := atanLoReduce 2000 z 0
  doubleLoop k (atanSmallLo z)

/-- upper bound for `atan z`, `z ≥ 0` (verified.py:124) -/
def atanHi (z : Float) : Float :=
  let (z, k) := atanHiReduce 2000 z 0
  doubleLoop k (atanSmallHi z)

/-- lower bound for `acos v'` for every `v' ≤ v` (verified.py:136) -/
def acosLo (v : Float) : Float :=
  if v ≥ 1.0 then 0.0
  else if v ≤ -1.0 then PI_LO
  else
    let num := dn (1.0 - v)
    let den := up (1.0 + v)
    let q := dn (num / den)
    if q ≤ 0.0 then 0.0
    else
      let z := dn (Float.sqrt q)
      let r := 2.0 * atanLo z
      if r < PI_LO then r else PI_LO

/-- upper bound for `acos v'` for every `v' ≥ v` (verified.py:152) -/
def acosHi (v : Float) : Float :=
  if v ≥ 1.0 then 0.0
  else
    let den := dn (1.0 + v)
    if den ≤ 0.0 then PI_HI
    else
      let num := up (1.0 - v)
      let q := up (num / den)
      let z := up (Float.sqrt q)
      let r := 2.0 * atanHi z
      if r < PI_HI then r else PI_HI

/-- `(lo, hi)` bounds for the area of `B(o,s) ∩ B(u,t)`, `|o - u| = rho` (verified.py:214) -/
def lensBounds (s t rho : Float) : F2 :=
  if s ≤ 0.0 || t ≤ 0.0 then ⟨0.0, 0.0⟩
  else
    let m := if s < t then s else t
    let M := if s < t then t else s
    let full_lo := dn (PI_LO * dn (m * m))
    let full_hi := up (PI_HI * up (m * m))
    if rho ≥ up (s + t) then ⟨0.0, 0.0⟩
    else if rho ≤ dn (M - m) || rho ≤ 0.0 then ⟨full_lo, full_hi⟩
    else
      let r2lo := dn (rho * rho); let r2hi := up (rho * rho)
      let s2lo := dn (s * s); let s2hi := up (s * s)
      let t2lo := dn (t * t); let t2hi := up (t * t)
      let n1lo := dn (dn (r2lo + s2lo) - t2hi); let n1hi := up (up (r2hi + s2hi) - t2lo)
      let d1lo := dn (2.0 * dn (rho * s)); let d1hi := up (2.0 * up (rho * s))
      let c1lo := if n1lo ≥ 0.0 then dn (n1lo / d1hi) else dn (n1lo / d1lo)
      let c1hi := if n1hi ≥ 0.0 then up (n1hi / d1lo) else up (n1hi / d1hi)
      let n2lo := dn (dn (r2lo + t2lo) - s2hi); let n2hi := up (up (r2hi + t2hi) - s2lo)
      let d2lo := dn (2.0 * dn (rho * t)); let d2hi := up (2.0 * up (rho * t))
      let c2lo := if n2lo ≥ 0.0 then dn (n2lo / d2hi) else dn (n2lo / d2lo)
      let c2hi := if n2hi ≥ 0.0 then up (n2hi / d2lo) else up (n2hi / d2hi)
      let c1lo := if c1lo < -1.0 then -1.0 else c1lo
      let c1hi := if c1hi > 1.0 then 1.0 else c1hi
      let c2lo := if c2lo < -1.0 then -1.0 else c2lo
      let c2hi := if c2hi > 1.0 then 1.0 else c2hi
      let c1hi := if c1hi < -1.0 then -1.0 else c1hi
      let c1lo := if c1lo > 1.0 then 1.0 else c1lo
      let c2hi := if c2hi < -1.0 then -1.0 else c2hi
      let c2lo := if c2lo > 1.0 then 1.0 else c2lo
      let A1lo := acosLo c1hi; let A1hi := acosHi c1lo
      let A2lo := acosLo c2hi; let A2hi := acosHi c2lo
      let f1lo := dn (dn (s + t) - rho); let f1hi := up (up (s + t) - rho)
      let f2lo := dn (dn (rho + s) - t); let f2hi := up (up (rho + s) - t)
      let f3lo := dn (dn (rho + t) - s); let f3hi := up (up (rho + t) - s)
      let f4lo := dn (dn (rho + s) + t); let f4hi := up (up (rho + s) + t)
      let f1lo := if f1lo < 0.0 then 0.0 else f1lo
      let f2lo := if f2lo < 0.0 then 0.0 else f2lo
      let f3lo := if f3lo < 0.0 then 0.0 else f3lo
      let f1hi := if f1hi < 0.0 then 0.0 else f1hi
      let f2hi := if f2hi < 0.0 then 0.0 else f2hi
      let f3hi := if f3hi < 0.0 then 0.0 else f3hi
      let Klo := dn (dn (dn (f1lo * f2lo) * f3lo) * f4lo)
      let Khi := up (up (up (f1hi * f2hi) * f3hi) * f4hi)
      let Klo := if Klo < 0.0 then 0.0 else Klo
      let sKlo := dn (Float.sqrt Klo); let sKhi := up (Float.sqrt Khi)
      let sKlo := if sKlo < 0.0 then 0.0 else sKlo
      let lo := dn (dn (dn (s2lo * A1lo) + dn (t2lo * A2lo)) - up (0.5 * sKhi))
      let hi := up (up (up (s2hi * A1hi) + up (t2hi * A2hi)) - dn (0.5 * sKlo))
      let lo := if lo < 0.0 then 0.0 else lo
      let hi := if hi > full_hi then full_hi else hi
      let lo := if lo > full_hi then full_lo else lo
      let hi := if hi < 0.0 then 0.0 else hi
      ⟨lo, hi⟩

def qhiLoop (x : Float) : Nat → Float → Float → Float → Float
  | 0, _, _, tot => tot
  | k + 1, j, term, tot =>
    let term := up (up (term * x) / j)
    qhiLoop x k (j + 1.0) term (up (tot + term))

/-- upper bound for `P(Poisson(x') ≤ m)` for all `x' ≥ x` (verified.py:285) -/
def Qhi (m : Int) (x : Float) : Float :=
  if m < 0 then 0.0
  else
    let e := (expneg x).hi
    let tot := qhiLoop x m.toNat 1.0 1.0 1.0
    let r := up (e * tot)
    if r < 1.0 then r else 1.0

def gLoop (A B : Int) (a12 a1 a2 : Float) : Nat → Nat → Float → Float → Float → Float
  | 0, _, _, _, tot => tot
  | k + 1, m, mf, pm, tot =>
    let pm := if m > 0 then up (up (pm * a12) / mf) else pm
    let tot := up (tot + up (up (pm * Qhi (A - m) a1) * Qhi (B - m) a2))
    gLoop A B a12 a1 a2 k (m + 1) (mf + 1.0) pm tot

/-- upper bound for `P(d_k(o) > s, d_k(u) > t)` over a cell (verified.py:299) -/
def Gupper (k : Int) (s_min s_max t_min t_max rho_lo rho_hi : Float) : Float :=
  let A := k - 1 - (if s_min > rho_hi then 1 else 0)
  let B := k - 1 - (if t_min > rho_hi then 1 else 0)
  if A < 0 || B < 0 then 0.0
  else
    let a12 := (lensBounds s_min t_min rho_hi).lo
    let l1 := (lensBounds s_min t_max rho_lo).hi
    let a1 := dn (dn (PI_LO * dn (s_min * s_min)) - l1)
    let l2 := (lensBounds s_max t_min rho_lo).hi
    let a2 := dn (dn (PI_LO * dn (t_min * t_min)) - l2)
    let a1 := if a1 < 0.0 then 0.0 else a1
    let a2 := if a2 < 0.0 then 0.0 else a2
    let pm := (expneg a12).hi
    let mm := if A < B then A else B
    let tot := gLoop A B a12 a1 a2 (mm.toNat + 1) 0 0.0 pm 0.0
    if tot < 1.0 then tot else 1.0

/-- one cell `(i, j)` of `J_upper`: the bound `Ḡ_ij` (verified.py:357-364) -/
def jCell (kappa c : Float) (kexp i j : Nat) : Float :=
  let n_rho := 3 * (1 <<< kexp)
  let n_sig := 1 <<< (kexp + 1)
  let drho := 6.0 / nf n_rho
  let dsig := 1.0 / nf n_sig
  let mc := -c
  let r0 := nf i * drho
  let r1 := nf (i + 1) * drho
  let a0 := dn (dn (r0 + mc) / kappa)
  let a1v := up (up (r1 + mc) / kappa)
  let sg0 := nf j * dsig
  let sg1 := nf (j + 1) * dsig
  let s_min := dn (a0 * sg0)
  let s_max := up (a1v * sg1)
  let t_min := dn (a0 * (1.0 - sg1))
  let t_max := up (a1v * (1.0 - sg0))
  Gupper 3 s_min s_max t_min t_max r0 r1

/-- The linear congruential generator of `ref_bench.py`. -/
def lcgNext (x : UInt64) : UInt64 := 6364136223846793005 * x + 1442695040888963407

/-- Draws `n` cells of the J grid with index `kexp` by the generator, requires `Ḡ ≤ 1` for each
and requires the sum, accumulated with upward rounding, to be at most `bound`. -/
def jCheckF (kexp n : Nat) (seed : UInt64) (bound : Float) : Bool :=
  go n seed 0.0
where
  /-- The loop over the remaining cells. -/
  go : Nat → UInt64 → Float → Bool
    | 0, _, s => s ≤ bound
    | k + 1, x, s =>
      let x1 := lcgNext x
      let x2 := lcgNext x1
      let i := (x1 >>> 32).toNat % (3 * 2 ^ kexp)
      let j := (x2 >>> 32).toNat % (2 ^ (kexp + 1))
      let g := jCell 0.54 (-0.08) kexp i j
      if g ≤ 1.0 then go k x2 (up (s + g)) else false

end TSPCheck.Test.FloatJ
