/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.T

/-!
# Restructured code of the T check (helper of `TSPCheck/Lower/TFast.lean`)

Helper module of package WP-N11b. The functions below compute the same values as the functions of
WP-N2a (`TSPCheck/Elem/Gauss.lean`) and WP-N5 (`TSPCheck/Lower/T.lean`) on the path from the T
check of Proposition 6.7 to the enclosures of `Γ(5/2, ·)`, for every instance of `DirArith`
(`TSPConstant/Cert/TFastSound.lean` proves each equality). They differ in one point: the
stop test `erfSmall t s` of the error-function series compares `t · 2^66` with `s`, and in compiled
code the constant `ofDyadicUp (2^66) 0` was rebuilt from the large number `2^66` at every term of
every series, about a third of the time of a T cell (WP-N11b record, section "Profile"). Here the
constant is the definition `twoPow66Up`, which the compiler evaluates once.
-/

namespace TSPCheck

namespace WP_N11b

open DirArith Elem

variable {α : Type} [DirArith α]

/-! ## The error-function series -/

/-- The constant `ofDyadicUp (2^66) 0` of the stop test of the series. -/
def twoPow66Up : α := ofDyadicUp (2 ^ 66) 0

/-- `Elem.erfSmall` with the constant `twoPow66Up`. -/
@[inline] def erfSmallT (t s : α) : Bool := le (mulUp t twoPow66Up) s

/-- `Elem.erfSumLoLoop` with `erfSmallT`. -/
def erfSumLoLoopT (w : α × Bool) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, _, s => s
  | f + 1, n, t, s =>
    let s' := addLo s t
    let t' := divNatLo (mulLo t w) (2 * n + 3)
    if erfSmallT t'.1 s'.1 then s' else erfSumLoLoopT w f (n + 1) t' s'

/-- `Elem.erfSumHiLoop` with `erfSmallT`. -/
def erfSumHiLoopT (w w4 : α × Bool) : Nat → Nat → α × Bool → α × Bool → α × Bool
  | 0, _, t, _ => (t.1, false)
  | f + 1, n, t, s =>
    let t' := divNatHi (mulHi t w) (2 * n + 3)
    if leC w4.1 (ofDyadicDn (2 * n + 1 : Nat) 0) && (erfSmallT t.1 s.1 || le t.1 t'.1) then
      withFlag w4.2 (addHi s (addHi t t))
    else erfSumHiLoopT w w4 f (n + 1) t' (addHi s t)

/-- `Elem.erfIntLoAt` with `erfSumLoLoopT`. -/
def erfIntLoAtT (p : α) : α × Bool :=
  let w := mulLo (chk p) (chk p)
  let e := expNegScLo (mulHi (chk p) (chk p))
  let s := erfSumLoLoopT (addLo w w) 200 0 (chk p) zLo
  mulLo (mulLo e.1 s) (cDn 1 e.2)

/-- `Elem.erfIntHiAt` with `erfSumHiLoopT`. -/
def erfIntHiAtT (p : α) : α × Bool :=
  let w := mulHi (chk p) (chk p)
  let e := expNegScHi (mulLo (chk p) (chk p))
  let s := erfSumHiLoopT (addHi w w) (addHi (addHi w w) (addHi w w)) 200 0 (chk p) zHi
  mulHi (mulHi e.1 s) (cUp 1 e.2)

/-- `Elem.gaussTailHi` with `erfIntLoAtT`. -/
def gaussTailHiT (y : α × Bool) : α × Bool :=
  let p := y.1
  if nonneg p then
    if leC (ofDyadicUp 6 0) p then
      withFlag y.2 (divHi (mulHi (expNegHi (mulLo (chk p) (chk p))) (cUp 1 1)) (chk p))
    else withFlag y.2 (subHi sqrtPiHalfHi (erfIntLoAtT p))
  else sqrtPiHalfHi

/-- `Elem.gaussTailLo` with `erfIntHiAtT`. -/
def gaussTailLoT (y : α × Bool) : α × Bool :=
  let p := y.1
  if nonneg p then
    if leC (ofDyadicUp 6 0) p then zLo
    else withFlag y.2 (subLo sqrtPiHalfLo (erfIntHiAtT p))
  else if nonpos p then withFlag y.2 sqrtPiHalfLo
  else zLo

/-- `Elem.ip5Lo` with `gaussTailLoT`. -/
def ip5LoT (u r : α × Bool) : α × Bool :=
  let v := u.1
  let q := r.1
  if pos v && nonneg q then
    let e := expNegLo (mulHi (chk v) (mulHi (chk q) (chk q)))
    let t1 := divLo (mulLo (chk q) (mulLo (chk q) (chk q))) (chk v)
    let t2 := divLo (mulLo (cDn 3 0) (chk q)) (mulHi (cUp 2 0) (mulHi (chk v) (chk v)))
    let d := mulHi (cUp 2 0) (mulHi (mulHi (chk v) (chk v)) (sqrtHi (chk v)))
    let g := gaussTailLoT (mulHi (sqrtHi (chk v)) (chk q))
    withFlag (u.2 && r.2) (addLo (mulLo e (addLo t1 t2)) (mulLo (divLo (cDn 3 0) d) g))
  else zLo

/-- `Elem.ip5Hi` with `gaussTailHiT`. -/
def ip5HiT (u r : α × Bool) : α × Bool :=
  let v := u.1
  let q := r.1
  if pos v && nonneg q then
    let e := expNegHi (mulLo (chk v) (mulLo (chk q) (chk q)))
    let t1 := divHi (mulHi (chk q) (mulHi (chk q) (chk q))) (chk v)
    let t2 := divHi (mulHi (cUp 3 0) (chk q)) (mulLo (cDn 2 0) (mulLo (chk v) (chk v)))
    let d := mulLo (cDn 2 0) (mulLo (mulLo (chk v) (chk v)) (sqrtLo (chk v)))
    let g := gaussTailHiT (mulLo (sqrtLo (chk v)) (chk q))
    withFlag (u.2 && r.2) (addHi (mulHi e (addHi t1 t2)) (mulHi (divHi (cUp 3 0) d) g))
  else (u.1, false)

/-! ## The T cell, level and range -/

/-- `T.stripC` with `ip5LoT` and `ip5HiT`. -/
@[inline] def stripCT (cx cy δ rbar : α) (v : Fin 3) (s bp bq dA : α) : T.SC α :=
  let r := T.radii v s bp bq
  let r2 := Elem.addHi (Elem.chk r.2.2) (Elem.chk δ)
  let u := Union3.union3Hi cx cy r.1 r.2.1 r2.1
  let c := Elem.subLo (ip5LoT (Elem.chk u.1) (Elem.chk rbar))
    (ip5HiT (Elem.addLo (Elem.chk u.1) (Elem.chk dA)) (Elem.chk rbar))
  { U := u.1, c := Elem.withFlag (r2.2 && u.2 && Elem.pos u.1) c }

/-- `T.stripLoop` with `stripCT`. -/
def stripLoopT (cx cy δ rbar d : α) (v : Fin 3) (V : T.Vert α) :
    Nat → α → α × Bool → α × Bool
  | 0, _, acc => acc
  | n + 1, sp, acc =>
    if Elem.leC sp V.mu then acc
    else
      let r := T.stepAt d V sp
      if r.ok then
        let dA := Ring.ringLo r.s sp r.th
        if dA.2 && Elem.pos dA.1 then
          let q := stripCT cx cy δ rbar v r.s r.bp r.bq dA.1
          stripLoopT cx cy δ rbar d v V n r.s
            (if q.c.2 && Elem.pos q.c.1 then Elem.addLo acc q.c else acc)
        else stripLoopT cx cy δ rbar d v V n r.s acc
      else acc

/-- `T.cellPsi` with `stripLoopT` and `ip5LoT`. -/
def cellPsiT (κ c d : α) (zlo zhi : α × Bool) (cd : TriCell.Cell α) : α × Bool :=
  let geo := cd.geo
  let A : Fin 3 → α := fun k => (T.aBar κ zhi geo k).1
  let M : Fin 3 → α := fun v => (T.muIv geo v).hi
  let rb := Elem.divHi (Elem.negB (Elem.chk c))
    (Elem.mulLo (Elem.addLo (Elem.chk κ) (Elem.chk κ)) zlo)
  let tI : Fin 3 → Ival α := fun i => T.tauIv A i
  let P : Fin 3 → Ival α := fun i => (tI i).max (Ival.point (M i))
  let r2 := Elem.addHi (Elem.chk (P 2).hi) (Elem.chk cd.delta)
  let U := Union3.union3Hi cd.zx cd.zy (P 0).hi (P 1).hi r2.1
  let ok := cd.ok && zlo.2 && zhi.2 && (T.aBar κ zhi geo 0).2 && (T.aBar κ zhi geo 1).2 &&
    (T.aBar κ zhi geo 2).2 && (T.muIv geo 0).ok && (T.muIv geo 1).ok && (T.muIv geo 2).ok &&
    (P 0).ok && (P 1).ok && (P 2).ok && rb.2 && r2.2 && U.2 && Elem.pos U.1
  if ok then
    let run (v : Fin 3) (acc : α × Bool) : α × Bool :=
      if (tI v).ok then
        stripLoopT cd.zx cd.zy cd.delta rb.1 d v (T.vertAt A M geo v) T.stripFuel (tI v).lo acc
      else acc
    run 2 (run 1 (run 0 (ip5LoT (Elem.chk U.1) (Elem.chk rb.1))))
  else (Elem.zLo.1, false)

/-- `T.cellTerm` with `cellPsiT`. -/
@[inline] def cellTermT (κ c d : α) (lev : T.Level α) (i j : Nat) : α × Bool :=
  if lev.ok && TriCell.sqInD i j lev.k then
    let ψ := cellPsiT κ c d lev.zlo lev.zhi (TriCell.cell i j lev.k)
    if ψ.2 && Elem.nonneg ψ.1 then Elem.mulLo (Elem.mulLo (Elem.cDn 1 (2 * lev.k)) lev.w) ψ
    else Elem.zLo
  else Elem.zLo

/-- `T.levelVal` with `cellTermT`. -/
def levelValT (κ c d : α) (g : TGrid) (l : Nat) : α × Bool :=
  let lev : T.Level α := T.levelAt g l
  if lev.ok then
    sumDn (fun j => sumDn (fun i => cellTermT κ c d lev i j) 0 (2 ^ (lev.k - 1))) 0 (2 ^ lev.k)
  else Elem.zLo

/-- `T.rangeVal` with `levelValT`. -/
def rangeValT (κ c : α) (g : TGrid) (l₀ l₁ : Nat) : α × Bool :=
  let d := (Ival.ofRat g.d : Ival α).hi
  let s := sumDn (fun l => levelValT κ c d g l) l₀ (l₁ - l₀)
  Elem.mulLo (Elem.mulLo (Elem.mulLo (Elem.cDn 4 0) Elem.piLo) (Elem.chk κ)) s

/-- `T.range` with `rangeValT`. -/
def rangeT (κ c : α) (g : TGrid) (l₀ l₁ : Nat) (b : α) : Bool :=
  let v := rangeValT κ c g l₀ l₁
  v.2 && Elem.leC b v.1

end WP_N11b

end TSPCheck
