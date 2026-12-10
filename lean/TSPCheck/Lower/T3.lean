/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Params
import TSPCheck.Lower.T2

/-!
# The check of `T₃` (Proposition 8.18)

Frozen grid structure and checker signatures (BLUEPRINT.md Section 5.6), owned by WP-N6. The grid
is that of Proposition 8.18 (`prop:cells3`, paper:1846-1947, grid at paper:1950-1951). A shard
proves `TSPCheck.T3.rangeFix64 g l₀ l₁ ⟨m⟩ = true` by `native_decide`;
`TSPConstant.T3Cells_of_ranges` (`TSPConstant/Cert/T3Sound.lean`) turns the shards of disjoint
level ranges into one cell family `C : T3Cells kappa0 c0` with `∑ bounds ≤ C.value`.
The signature of `T3.range` and the body of `T3.rangeFix64` are frozen; WP-N6 wrote the body of
`T3.range`.

The levels and squares are those of `TSPCheck.T2` (`T3.toT2`). For a cell and an open vertex `k`
(near vertex `e`, far vertex `f`) the code computes the numbers of Proposition 8.18:

1. `ā`, `μ̄`, `μ̲`, `λ̄_ek`, `λ̲_ek`, `σ̄ ≥ μ̄_k - μ̲_k`, `σ̄' ≥ λ̄_ek - λ̲_ek`, `(1 - κ)/κ`,
   `2 ζ_l`, `1/κ` (`kNum`) and `r̄` (`T2.rbarOf`);
2. bin `0` (`bin0`): `ν_k ≤ τ_k ≤ ϑ₀` with the thresholds at `τ_k = ν_k`; the edge `ϑ₀` is
   `λ̄_ek + σ` when `μ̲_k > λ̄_ek` is confirmed and `ν_k` otherwise;
3. the high bins `i ≥ 1` from the top (`hiLoop`): edges `g_{i-1} + σ < τ_k ≤ g_i + σ` with
   `g_i = μ̲_k - (n - i) d_ϑ` (inner edges clamped at `λ̄_ek`), thresholds (iv), each bin with its
   quadrant and strips (`binVal`, `stripLoop`): the union bound with the radius `ϑ̄_i` at `v_k`, the
   free areas `L̲`, `R̲` of (vii) by choice (A) (`lrK`: Lemma 8.10 with `nRho` rings for `L̲` and
   for `R̲` of bin `0`, Lemma 8.16(b) with four rings for `R̲`), the ring bound of Lemma 6.6 at
   `v_e`, and the terms `Υ I₉(Ū, r̄)` and `Υ (I₉(Ū, r̄) - I₉(Ū + Δ̲, r̄))`;
4. the low bins (`loLoop`, `lowTerm`): edges `g'_{i-1} + σ' < τ_k ≤ g'_i + σ'` from
   `g'_m = λ̲_ek` down while `g'_{i-1} > 0` is confirmed, thresholds (ix), and the term
   `Υ' I₁₁(Ū', r̄)`;
5. the value `Ψ_k`, replaced by `0` when it is not confirmed nonnegative, the cell term
   `h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k`, the sums over squares and levels, and the factor `4πκ`.

Choice (B) of (vii) (free areas from exact union areas, Lemma 8.17) needs lower bounds of the
areas of unions of three disks, which have no Lean proof (BLUEPRINT.md Section 8 item 6), so the
check uses choice (A) only; the record of WP-N6 gives the loss. Every test that a soundness step
needs is a positive test, and a bin or strip whose term is not confirmed positive is left out
(paper:1931). The code is total and imports only core Lean.
-/

namespace TSPCheck

/-- Grid of Proposition 8.18: squares of side `2^-hExp`, level cells `(ζ_{l-1}, ζ_l]` with
`ζ_l = l · width` up to `zetaEnd`, bins of width `dTheta`, strips of width `d` and `nRho` rings in
choice (A) of (vii). The paper's grid has `hExp = 9`, `width = 0.00125`, `zetaEnd = 0.5`,
`dTheta = 0.005`, `d = 0.04` and `nRho = 48`; the first level cell is not used (paper:1950-1952). -/
structure T3Grid where
  hExp : Nat
  width : Rat
  zetaEnd : Rat
  dTheta : Rat
  d : Rat
  nRho : Nat
  deriving Repr, DecidableEq

namespace T3

open DirArith

section Code

variable {α : Type} [DirArith α]

/-- The grid of the levels and squares, as a `T2Grid` (the levels and squares of
Proposition 8.18 are those of Proposition 8.12). -/
@[inline] def toT2 (g : T3Grid) : T2Grid := ⟨g.hExp, g.width, g.zetaEnd, g.d, g.nRho⟩

/-- `Υ = R (2L + R)/2`, rounded down; the flag also confirms `L ≥ 0` and `R ≥ 0`. -/
@[inline] def upsLo (L R : α × Bool) : α × Bool :=
  Elem.withFlag (L.2 && R.2 && Elem.nonneg L.1 && Elem.nonneg R.1)
    (Elem.mulLo (Elem.mulLo R (Elem.addLo (Elem.addLo L L) R)) (Elem.cDn 1 1))

/-- `Υ' = R (3L² + 3LR + R²)/6`, rounded down; the flag also confirms `L ≥ 0` and `R ≥ 0`. -/
@[inline] def ups3Lo (L R : α × Bool) : α × Bool :=
  let LL := Elem.mulLo L L
  let LR := Elem.mulLo L R
  let RR := Elem.mulLo R R
  let s := Elem.addLo (Elem.addLo (Elem.addLo (Elem.addLo LL LL) LL)
    (Elem.addLo (Elem.addLo LR LR) LR)) RR
  Elem.withFlag (L.2 && R.2 && Elem.nonneg L.1 && Elem.nonneg R.1)
    (Elem.divNatLo (Elem.mulLo R s) 6)

/-- The shifted-ring bound of Lemma 8.16(b) at `v_k` for the radii `xe`, `xf` at `v_e`, `v_f`,
with `n` rings from `lo` to `hi`. -/
@[inline] def shiftK (geo : TriCell.Geo α) (k : Fin 3) (xe xf lo hi : α) (n : Nat) : α × Bool :=
  let p := T2.freePair k xe xf
  FreeArea.shiftLo p.1 p.2 (T.sideP geo k) (T.sideQ geo k) (T.omegaAt geo k) lo hi n

/-- The data of one high bin of Proposition 8.18: the thresholds `Ā_e`, `Ā_f`, the lower ends
`dIn ≤ dOut` of the bin edges (the edges at a point are `dIn + σ`, `dOut + σ`), the upper bound `dU`
of the outer edge, and whether it is bin `0` (inner edge `0`). -/
structure Bin (α : Type) where
  /-- `Ā_e` -/
  Ae : α
  /-- `Ā_f` -/
  Af : α
  /-- lower end of the inner edge -/
  dIn : α
  /-- lower end of the outer edge -/
  dOut : α
  /-- upper bound of the outer edge -/
  dU : α
  /-- bin `0` -/
  zero : Bool

/-- The lower bounds `L̲`, `R̲` of Proposition 8.18 (vii), choice (A), for the radii `xe`, `xf`. -/
@[inline] def lrK (geo : TriCell.Geo α) (k : Fin 3) (B : Bin α) (xe xf : α) (nR : Nat) :
    (α × Bool) × (α × Bool) :=
  if B.zero then (Elem.zLo, T2.freeK geo k xe xf B.dOut nR)
  else (T2.freeK geo k xe xf B.dIn nR, shiftK geo k xe xf B.dIn B.dOut 4)

/-- The strip step of a high bin: `s = max (sp - d, Ā_e)`, `b = max (ā - s, Ā_f)`. -/
@[inline] def stepAt (d abar : α) (B : Bin α) (sp : α) : T2.Step α :=
  T2.stepAt d ⟨abar, B.Ae, B.Af, B.Ae, B.Af, B.Af, true⟩ sp

/-- The term `Υ (I₉(Ū, r̄) - I₉(Ū + Δ̲, r̄))` of a strip, rounded down. -/
@[inline] def stripTerm (rb U dA : α) (w : α × Bool) : α × Bool :=
  Elem.mulLo w (Elem.subLo (Gamma.ipLo 9 (Elem.chk U) (Elem.chk rb))
    (Gamma.ipHi 9 (Elem.addLo (Elem.chk U) (Elem.chk dA)) (Elem.chk rb)))

/-- **The strips of a high bin** from the upper end `sp`, at most `n` of them, while
`sp > Ā_e`; the positive terms are added to `acc` with downward rounding. -/
def stripLoop (cd : TriCell.Cell α) (k : Fin 3) (B : Bin α) (abar rb d : α) (nR : Nat) :
    Nat → α → α × Bool → α × Bool
  | 0, _, acc => acc
  | n + 1, sp, acc =>
    if Elem.leC sp B.Ae then acc
    else
      let r := stepAt d abar B sp
      if r.ok then
        let dA := T2.ringK cd.geo k r.s sp r.b B.dU
        if dA.2 && Elem.pos dA.1 then
          let U := T2.unionK cd k r.s r.b B.dU
          let lr := lrK cd.geo k B sp r.b nR
          let w := upsLo lr.1 lr.2
          let c := stripTerm rb U.1 dA.1 w
          stripLoop cd k B abar rb d nR n r.s
            (if U.2 && w.2 && c.2 && Elem.pos c.1 then Elem.addLo acc c else acc)
        else stripLoop cd k B abar rb d nR n r.s acc
      else acc

/-- `s₀ = max (Ā_e, ā - Ā_f)` of a bin, rounded up. -/
@[inline] def s0Of (abar : α) (B : Bin α) : Ival α :=
  T2.maxIv B.Ae ((Ival.point abar).sub (Ival.point B.Af)).hi

/-- The quadrant term `Υ₀ I₉(Ū₀, r̄)` of a high bin, `0` unless its numbers are confirmed. -/
@[inline] def quadTerm (cd : TriCell.Cell α) (k : Fin 3) (B : Bin α) (abar rb : α) (nR : Nat) :
    α × Bool :=
  let s0 := (s0Of abar B).hi
  let lr := lrK cd.geo k B s0 B.Af nR
  let w := upsLo lr.1 lr.2
  let U := T2.unionK cd k s0 B.Af B.dU
  let c := Elem.mulLo w (Gamma.ipLo 9 (Elem.chk U.1) (Elem.chk rb))
  if U.2 && w.2 && c.2 && Elem.pos c.1 then c else Elem.zLo

/-- **The value of a high bin** (Proposition 8.15, high bins): the quadrant term and the strips,
from the bounds `ā` and `r̄`. -/
def binVal (cd : TriCell.Cell α) (k : Fin 3) (B : Bin α) (abar rb d : α) (nR : Nat) :
    α × Bool :=
  if (s0Of abar B).ok && ((Ival.point abar).sub (Ival.point B.Af)).ok then
    stripLoop cd k B abar rb d nR T2.stripFuel (s0Of abar B).hi (quadTerm cd k B abar rb nR)
  else Elem.zLo

/-- The numbers of the open vertex `k` that Proposition 8.18 uses. -/
structure KNum (α : Type) where
  /-- `ā` -/
  abar : α
  /-- `μ̄_e` -/
  me : α
  /-- `μ̄_f` -/
  mf : α
  /-- `μ̄_k` -/
  muk : α
  /-- `μ̲_k` -/
  mlo : α
  /-- `λ̄_ek` -/
  nhi : α
  /-- `λ̲_ek` -/
  nlo : α
  /-- `σ̄ ≥ μ̄_k - μ̲_k` -/
  sig : α
  /-- `σ̄' ≥ λ̄_ek - λ̲_ek` -/
  sigp : α
  /-- `(1 - κ)/κ`, rounded up -/
  ratio : α
  /-- `2 ζ_l`, rounded up -/
  tz : α
  /-- `1/κ`, rounded up -/
  kinv : α
  /-- all numbers are confirmed -/
  ok : Bool

/-- **The numbers of the open vertex `k`** (Proposition 8.18 (i), (ii)). -/
def kNum (κ : α) (zhi : α × Bool) (geo : TriCell.Geo α) (k : Fin 3) : KNum α :=
  let ab := T.aBar κ zhi geo k
  let me := T.muIv geo (T2.nearI k)
  let mf := T.muIv geo (T2.farI k)
  let mk := T.muIv geo k
  let n := T2.sideEK geo k
  let sg := Elem.subHi (Elem.chk mk.hi) (Elem.chk mk.lo)
  let sp := Elem.subHi (Elem.chk n.hi) (Elem.chk n.lo)
  let ra := Elem.divHi (Elem.subHi (Elem.cUp 1 0) (Elem.chk κ)) (Elem.chk κ)
  let tz := Elem.mulHi (Elem.cUp 2 0) zhi
  let ki := Elem.divHi (Elem.cUp 1 0) (Elem.chk κ)
  { abar := ab.1, me := me.hi, mf := mf.hi, muk := mk.hi, mlo := mk.lo, nhi := n.hi,
    nlo := n.lo, sig := sg.1, sigp := sp.1, ratio := ra.1, tz := tz.1, kinv := ki.1,
    ok := ab.2 && me.ok && mf.ok && mk.ok && n.ok &&
      sg.2 && Elem.nonneg sg.1 && sp.2 && ra.2 && tz.2 &&
      ki.2 && Elem.nonneg n.lo && Elem.nonneg mk.lo }

/-- `2 ζ_l + x / κ - y + z`, rounded up (`x ≥ 0`). -/
@[inline] def thr (N : KNum α) (x y z : α) : α × Bool :=
  Elem.addHi (Elem.subHi (Elem.addHi (Elem.chk N.tz) (Elem.mulHi (Elem.chk N.kinv) (Elem.chk x)))
    (Elem.chk y)) (Elem.chk z)

/-- **Bin 0** (Proposition 8.18 (iii), (iv)): `ν_k ≤ τ_k ≤ ϑ₀`, thresholds at `τ_k = ν_k`. -/
@[inline] def bin0 (N : KNum α) : Bin α × Bool :=
  let af := T2.maxIv N.mf (thr N N.muk N.nlo (ofDyadicUp 0 0)).1
  let ae2 := Elem.addHi (Elem.chk N.tz) (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.nhi))
  let ae := T2.maxIv N.me ae2.1
  let proper := Elem.leC N.nhi N.mlo && !(Elem.leC N.mlo N.nhi)
  let du := Elem.addHi (Elem.chk N.nhi) (Elem.chk N.sig)
  ({ Ae := ae.hi, Af := af.hi, dIn := ofDyadicDn 0 0,
      dOut := if proper then N.nhi else N.nlo, dU := if proper then du.1 else N.nhi,
      zero := true },
    af.ok && (thr N N.muk N.nlo (ofDyadicUp 0 0)).2 && ae2.2 && ae.ok && du.2 &&
      Elem.pos (if proper then N.nhi else N.nlo))

/-- **High bin with the edges `dIn < dOut`** (Proposition 8.18 (iii), (iv) for `i ≥ 1`). -/
@[inline] def binI (N : KNum α) (dIn dOut : α) : Bin α × Bool :=
  let cf := thr N N.mlo dIn (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.sig)).1
  let af := T2.maxIv N.mf cf.1
  let ce := thr N N.nhi dIn (ofDyadicUp 0 0)
  let ae := T2.maxIv N.me ce.1
  let du := Elem.addHi (Elem.chk dOut) (Elem.chk N.sig)
  ({ Ae := ae.hi, Af := af.hi, dIn, dOut, dU := du.1, zero := false },
    cf.2 && (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.sig)).2 && af.ok && ce.2 && ae.ok && du.2)

/-- `acc + v` rounded down when `v` is confirmed positive, else `acc`. -/
@[inline] def addPos (acc v : α × Bool) : α × Bool := FreeArea.addPos acc v

/-- The inner edge `max (μ̲_k - (m + 1) d_ϑ, λ̄_ek)` of the `(m + 1)`-th high bin from the top. -/
@[inline] def nextIn (N : KNum α) (dth : α) (m : Nat) : α :=
  let t := (Elem.subLo (Elem.chk N.mlo)
    (Elem.mulHi (Elem.cUp ((m + 1 : Nat) : Int) 0) (Elem.chk dth))).1
  if Elem.leC t N.nhi then N.nhi else t

/-- **The high bins `i ≥ 1`** from the top: the bin with the outer edge `dOut` and the inner edge
`max (μ̲_k - (m + 1) d_ϑ, λ̄_ek)`, then the bins below it, at most `n` of them. -/
def hiLoop (cd : TriCell.Cell α) (k : Fin 3) (N : KNum α) (rb d dth : α) (nR : Nat) :
    Nat → Nat → α → α × Bool → α × Bool
  | 0, _, _, acc => acc
  | n + 1, m, dOut, acc =>
    if Elem.leC dOut N.nhi then acc
    else
      let dIn := nextIn N dth m
      let gap := Elem.subLo (Elem.chk dOut) (Elem.chk dIn)
      if Elem.leC N.nhi dIn && gap.2 && Elem.pos gap.1 then
        let B := binI N dIn dOut
        hiLoop cd k N rb d dth nR n (m + 1) dIn
          (if B.2 then addPos acc (binVal cd k B.1 N.abar rb d nR) else acc)
      else acc

/-- The data of one low bin (Proposition 8.18 (ix)). -/
@[inline] def lowTerm (cd : TriCell.Cell α) (k : Fin 3) (N : KNum α) (rb : α) (nR : Nat)
    (gIn gOut : α) : α × Bool :=
  let af := T2.maxIv N.mf (thr N N.muk gIn (ofDyadicUp 0 0)).1
  let ce := thr N N.nlo gIn (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.sigp)).1
  let ae := T2.maxIv N.me ce.1
  let s := T2.maxIv ae.hi ((Ival.point N.abar).sub (Ival.point af.hi)).hi
  let du := Elem.addHi (Elem.chk gOut) (Elem.chk N.sigp)
  let U := T2.unionK cd k s.hi af.hi du.1
  let L := T2.freeK cd.geo k s.hi af.hi gIn nR
  let R := shiftK cd.geo k s.hi af.hi gIn gOut 4
  let w := ups3Lo L R
  let c := Elem.mulLo w (Gamma.ipLo 11 (Elem.chk U.1) (Elem.chk rb))
  if af.ok && (thr N N.muk gIn (ofDyadicUp 0 0)).2 && ce.2 &&
      (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.sigp)).2 && ae.ok && s.ok &&
      ((Ival.point N.abar).sub (Ival.point af.hi)).ok && du.2 && U.2 && w.2 && c.2 &&
      Elem.pos c.1 then c
  else Elem.zLo

/-- **The low bins** from the top: the bin with the outer edge `gOut` and the inner edge
`gOut - d_ϑ`, then the bins below it while the inner edge is confirmed positive. -/
def loLoop (cd : TriCell.Cell α) (k : Fin 3) (N : KNum α) (rb dth : α) (nR : Nat) :
    Nat → α → α × Bool → α × Bool
  | 0, _, acc => acc
  | n + 1, gOut, acc =>
    let gIn := (Elem.subLo (Elem.chk gOut) (Elem.chk dth)).1
    let gap := Elem.subLo (Elem.chk gOut) (Elem.chk gIn)
    if Elem.pos gIn && gap.2 && Elem.pos gap.1 then
      loLoop cd k N rb dth nR n gIn (addPos acc (lowTerm cd k N rb nR gIn gOut))
    else acc

/-- The largest number of bins of one open vertex. -/
def binFuel : Nat := 2 ^ 20

/-- The flags of the numbers of the open vertex `k` of a cell. -/
@[inline] def kOk (κ c : α) (zlo zhi : α × Bool) (cd : TriCell.Cell α) (k : Fin 3) : Bool :=
  cd.ok && zlo.2 && zhi.2 && (kNum κ zhi cd.geo k).ok && (T2.rbarOf κ c zlo).2

/-- **The value `Ψ^hi_{Z,l,k} + Ψ^lo_{Z,l,k}`** of the open vertex `k` of a cell
(Proposition 8.18 with Proposition 8.15), rounded down; the flag is `false` when a number is not
confirmed. -/
def kPsi (κ c : α) (dd : α × α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : α × Bool :=
  let d := dd.1
  let dth := dd.2
  if kOk κ c zlo zhi cd k then
    let N := kNum κ zhi cd.geo k
    let rb := (T2.rbarOf κ c zlo).1
    let B0 := bin0 N
    let v0 := if B0.2 then binVal cd k B0.1 N.abar rb d nR else Elem.zLo
    let proper := Elem.leC N.nhi N.mlo && !(Elem.leC N.mlo N.nhi)
    let vh := if proper then hiLoop cd k N rb d dth nR binFuel 0 N.mlo v0 else v0
    loLoop cd k N rb dth nR binFuel N.nlo vh
  else (Elem.zLo.1, false)

/-- `Ψ_{Z,l,k}` when it is confirmed nonnegative, else `0`. -/
@[inline] def kPsiNN (κ c : α) (dd : α × α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : α × Bool :=
  if (kPsi κ c dd nR zlo zhi cd k).2 && Elem.nonneg (kPsi κ c dd nR zlo zhi cd k).1 then
    kPsi κ c dd nR zlo zhi cd k
  else Elem.zLo

/-- The cell value `∑_k Ψ_{Z,l,k}`, rounded down. -/
def cellPsi (κ c : α) (dd : α × α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α) :
    α × Bool :=
  Elem.addLo (Elem.addLo (kPsiNN κ c dd nR zlo zhi cd 0) (kPsiNN κ c dd nR zlo zhi cd 1))
    (kPsiNN κ c dd nR zlo zhi cd 2)

/-- The term `h² (ζ_l - ζ_{l-1}) ∑_k Ψ_{Z,l,k}` of the square `(i, j)` at the level `lev`,
rounded down; `0` for squares outside `D`. -/
@[inline] def cellTerm (κ c : α) (dd : α × α) (g : T3Grid) (lev : T2.Level α) (i j : Nat) :
    α × Bool :=
  if lev.ok && TriCell.sqInD i j g.hExp then
    Elem.mulLo (Elem.mulLo (Elem.cDn 1 (2 * g.hExp)) lev.w)
      (cellPsi κ c dd g.nRho lev.zlo lev.zhi (TriCell.cell i j g.hExp))
  else Elem.zLo

/-- The sum of the cell terms of the level `l` over its squares, rounded down. -/
def levelVal (κ c : α) (dd : α × α) (g : T3Grid) (l : Nat) : α × Bool :=
  let lev : T2.Level α := T2.levelAt (toT2 g) l
  if lev.ok then
    sumDn (fun j => sumDn (fun i => cellTerm κ c dd g lev i j) 0 (2 ^ (g.hExp - 1))) 0
      (2 ^ g.hExp)
  else Elem.zLo

/-- The part `4πκ ∑ h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` of the sum of Proposition 8.18 over the levels
`l₀ ≤ l < l₁`, rounded down, with its flag. -/
def rangeVal (κ c : α) (g : T3Grid) (l₀ l₁ : Nat) : α × Bool :=
  let dd := ((Ival.ofRat g.d : Ival α).hi, (Ival.ofRat g.dTheta : Ival α).hi)
  let s := sumDn (fun l => levelVal κ c dd g l) l₀ (l₁ - l₀)
  Elem.mulLo (Elem.mulLo (Elem.mulLo (Elem.cDn 4 0) Elem.piLo) (Elem.chk κ)) s

end Code

/-- **The check of Proposition 8.18** on the level cells `l₀ ≤ l < l₁` of `g`: `true` only if the
cells of these levels form a family of admissible cells in the sense of `TSPConstant.T3Cell`
whose sum `4πκ ∑ h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` (high and low bins together) is at least `b`, at the
constants `κ` and `c` and with directed rounding. Its meaning is fixed by
`TSPConstant.T3Cells_of_ranges`. -/
def range {α : Type} [DirArith α] (κ c : α) (g : T3Grid) (l₀ l₁ : Nat) (b : α) : Bool :=
  let v := rangeVal κ c g l₀ l₁
  v.2 && Elem.leC b v.1

/-- The monomorphic check that a shard evaluates: `range` in `Fix 64` at `κ₀`, `c₀`. -/
def rangeFix64 (g : T3Grid) (l₀ l₁ : Nat) (b : Fix 64) : Bool :=
  range kappa0Fix64 c0Fix64 g l₀ l₁ b

/-- The bound that `rangeFix64 g l₀ l₁` compares with `b`, with its flag: a shard with this bound
(or a smaller one) passes when the flag is `true`. Precompiled, for the shard generator. -/
def rangeValFix64 (g : T3Grid) (l₀ l₁ : Nat) : Fix 64 × Bool :=
  rangeVal kappa0Fix64 c0Fix64 g l₀ l₁

/-- The values `Ψ_{Z,l,k}` (`k = 0, 1, 2`) in `Fix 64` at `κ₀`, `c₀` for bounds `zlo`, `zhi` of
the level edges, the strip step `d`, the bin width `dth`, `nR` rings and the square `(i, j)` of
side `2^-hk`. Precompiled, for regression tests. -/
def kPsiFix64 (zlo zhi d dth : Fix 64) (nR : Nat) (i j : Int) (hk : Nat) :
    (Fix 64 × Bool) × (Fix 64 × Bool) × (Fix 64 × Bool) :=
  (kPsi kappa0Fix64 c0Fix64 (d, dth) nR (zlo, true) (zhi, true) (TriCell.cell i j hk) 0,
    kPsi kappa0Fix64 c0Fix64 (d, dth) nR (zlo, true) (zhi, true) (TriCell.cell i j hk) 1,
    kPsi kappa0Fix64 c0Fix64 (d, dth) nR (zlo, true) (zhi, true) (TriCell.cell i j hk) 2)

end T3

end TSPCheck
