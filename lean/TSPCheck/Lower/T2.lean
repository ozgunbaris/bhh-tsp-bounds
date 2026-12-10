/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Params
import TSPCheck.Lower.T
import TSPCheck.Geom.FreeArea
import TSPCheck.Gamma

/-!
# The check of `T₂` (Proposition 8.12)

Frozen grid structure and checker signatures (BLUEPRINT.md Section 5.6), owned by WP-N6. The grid
is that of Proposition 8.12 (`prop:cells2`, paper:1488-1531, grid at paper:1534-1535). A shard
proves `TSPCheck.T2.rangeFix64 g l₀ l₁ ⟨m⟩ = true` by `native_decide`;
`TSPConstant.T2Cells_of_ranges` (`TSPConstant/Cert/T2Sound.lean`) turns the shards of disjoint
level ranges into one cell family `C : T2Cells kappa0 c0` with `∑ bounds ≤ C.value`.
The signature of `T2.range` and the body of `T2.rangeFix64` are frozen; WP-N6 wrote the body of
`T2.range`.

Levels are numbered from `1`: the level cell `l` is `(ζ_{l-1}, ζ_l]` with the exact edges
`ζ_m = m · width`. A level is used when `l ≥ 2` (for `c < 0` the first level cell has `r̄ = ∞`)
and `ζ_{l-1} < zetaEnd`. Its squares are the squares `(i, j)` of side `h = 2^-hExp` with
`0 ≤ i < 2^(hExp-1)`, `0 ≤ j < 2^hExp` that lie in `D` (WP-N3b's exact test `TriCell.sqInD`).

For a cell and an open vertex `k` (near vertex `e`, far vertex `f`, `TSPConstant.nearV`,
`TSPConstant.farV`) the code computes the numbers of Proposition 8.12 (i) to (vi), rounded as the
proposition requires:

1. `ā = 2 ζ_l + λ̄_ef / κ`, `Ā_f = max (μ̄_f, 2 ζ_l + (1 - κ) μ̄_k / κ)`,
   `Ā_e = max (μ̄_e, 2 ζ_l + λ̄_ek / κ - μ̲_k)` (`kNum`), `r̄ = -c / (2 κ ζ_{l-1})`;
2. `s₀ = max (Ā_e, ā - Ā_f)`, the union bound `Ū₀` of the disks with radii `s₀`, `Ā_f`, `μ̄_k` at
   `v_e`, `v_f`, `v_k` (radius at `v_3` increased by `δ`), and the free area `Λ̲₀` of Lemma 8.10
   (`FreeArea.freeLo` at `v_k` with `nRho` rings up to `μ̲_k`);
3. the strips `s_j = max (s_{j-1} - d, Ā_e)`, `b_j = max (ā - s_j, Ā_f)` (`stripLoop`), each with
   the ring bound `Δ̲_j` of Lemma 6.6 at `v_e` for the disks `B(v_f, b_j)`, `B(v_k, μ̄_k)`, the
   union bound `Ū_j` and the free area `Λ̲_j` for the radii `(s_{j-1}, b_j)`, and the term
   `Λ̲_j (I₇(Ū_j, r̄) - I₇(Ū_j + Δ̲_j, r̄))`, added when it is positive;
4. the value `Ψ_k = Λ̲₀ I₇(Ū₀, r̄) + ∑_j …`, replaced by `0` when it is not confirmed nonnegative,
   the cell term `h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k`, the sums over the squares and levels with downward
   rounding, and the factor `4πκ`.

The term `Λ̲^ring_j I₇(Ū_j, r̄)` of Proposition 8.9 (Lemma 8.11, `lem:ringin`) is taken as `0`,
which is a valid lower bound. Every test that a soundness step needs is a positive test, so a
failed test drops a strip or a term and never makes a bound invalid. The code is total and imports
only core Lean.
-/

namespace TSPCheck

/-- Grid of Proposition 8.12: squares of side `2^-hExp`, level cells `(ζ_{l-1}, ζ_l]` with
`ζ_l = l · width` up to `zetaEnd`, strip step `d` and `nRho` rings in the bounds of Lemma 8.10.
The paper's grid has `hExp = 10`, `width = 0.000625`, `zetaEnd = 0.575`, `d = 0.02` and
`nRho = 192`; the first level cell is not used (paper:1534-1536). -/
structure T2Grid where
  hExp : Nat
  width : Rat
  zetaEnd : Rat
  d : Rat
  nRho : Nat
  deriving Repr, DecidableEq

namespace T2

open DirArith

section Code

variable {α : Type} [DirArith α]

/-! ## Levels -/

/-- The data of the level cell `(ζ_{l-1}, ζ_l]`. -/
structure Level (α : Type) where
  /-- lower bound of `ζ_{l-1}` -/
  zlo : α × Bool
  /-- upper bound of `ζ_l` -/
  zhi : α × Bool
  /-- lower bound of the width `ζ_l - ζ_{l-1}` -/
  w : α × Bool
  /-- the level is used, and its edges and width are positive -/
  ok : Bool

/-- **The level cell `l` of the grid `g`**: the bounds of its edges `(l - 1) · width`,
`l · width` and of the width, and whether it is used (`l ≥ 2`, `0 < width` and
`ζ_{l-1} < zetaEnd`, with positivity tests). -/
def levelAt (g : T2Grid) (l : Nat) : Level α :=
  let e0 : Ival α := Ival.ofRat (((l - 1 : Nat) : Rat) * g.width)
  let e1 : Ival α := Ival.ofRat ((l : Rat) * g.width)
  let w : Ival α := Ival.ofRat g.width
  { zlo := (e0.lo, e0.ok), zhi := (e1.hi, e1.ok), w := (w.lo, w.ok),
    ok := decide (2 ≤ l) && decide (0 < g.width) &&
      decide (((l - 1 : Nat) : Rat) * g.width < g.zetaEnd) && e0.ok && Elem.pos e0.lo &&
      e1.ok && w.ok && Elem.pos w.lo }

/-! ## The vertices of an open vertex -/

/-- The near vertex `e` of the open vertex `k` on `D` (`TSPConstant.nearV`). -/
@[inline] def nearI (k : Fin 3) : Fin 3 := T.sel3 2 2 0 k

/-- The far vertex `f` of the open vertex `k` on `D` (`TSPConstant.farV`). -/
@[inline] def farI (k : Fin 3) : Fin 3 := T.sel3 1 0 1 k

/-- The enclosure of the side `λ_ek`. -/
@[inline] def sideEK (geo : TriCell.Geo α) (k : Fin 3) : Ival α :=
  T.sel3 geo.l02 geo.l12 geo.l02 k

/-- The radii at the vertices `0, 1, 2` of the disks with radii `xe`, `xf`, `xk` at `v_e`, `v_f`,
`v_k`. -/
@[inline] def radK (k : Fin 3) (xe xf xk : α) : α × α × α :=
  T.sel3 (xk, xf, xe) (xf, xk, xe) (xe, xf, xk) k

/-- The radii at `v_{k+1}`, `v_{k+2}` of the disks with radii `xe`, `xf` at `v_e`, `v_f`. -/
@[inline] def freePair (k : Fin 3) (xe xf : α) : α × α := T.sel3 (xf, xe) (xe, xf) (xe, xf) k

/-- The radii at `v_{e+1}`, `v_{e+2}` of the disks with radii `xf`, `xk` at `v_f`, `v_k`. -/
@[inline] def ringPair (k : Fin 3) (xf xk : α) : α × α := T.sel3 (xk, xf) (xf, xk) (xf, xk) k

/-- The larger of two numbers as an interval, whose upper end bounds both. -/
@[inline] def maxIv (a b : α) : Ival α := (Ival.point a).max (Ival.point b)

/-! ## The numbers of an open vertex -/

/-- The numbers of Proposition 8.12 (i), (iii) for one open vertex. -/
structure KNum (α : Type) where
  /-- `ā` -/
  abar : α
  /-- `Ā_e` -/
  Ae : α
  /-- `Ā_f` -/
  Af : α
  /-- `s₀` -/
  s0 : α
  /-- `μ̄_k` -/
  muk : α
  /-- `μ̲_k` -/
  mlo : α
  /-- all numbers are confirmed -/
  ok : Bool

/-- `2 ζ_l + λ̄_ek / κ - μ̲_k`, rounded up. -/
@[inline] def aeArg (κ : α) (zhi : α × Bool) (geo : TriCell.Geo α) (k : Fin 3) : α × Bool :=
  Elem.subHi (Elem.addHi (Elem.mulHi (Elem.cUp 2 0) zhi)
    (Elem.divHi ((sideEK geo k).hi, (sideEK geo k).ok) (Elem.chk κ)))
    ((T.muIv geo k).lo, (T.muIv geo k).ok)

/-- `2 ζ_l + (1 - κ) μ̄_k / κ`, rounded up. -/
@[inline] def afArg (κ : α) (zhi : α × Bool) (geo : TriCell.Geo α) (k : Fin 3) : α × Bool :=
  Elem.addHi (Elem.mulHi (Elem.cUp 2 0) zhi)
    (Elem.mulHi (Elem.divHi (Elem.subHi (Elem.cUp 1 0) (Elem.chk κ)) (Elem.chk κ))
      ((T.muIv geo k).hi, (T.muIv geo k).ok))

/-- **The numbers of the open vertex `k`** (Proposition 8.12 (i), (iii)). -/
def kNum (κ : α) (zhi : α × Bool) (geo : TriCell.Geo α) (k : Fin 3) : KNum α :=
  let ab := T.aBar κ zhi geo k
  let ae := maxIv (T.muIv geo (nearI k)).hi (aeArg κ zhi geo k).1
  let af := maxIv (T.muIv geo (farI k)).hi (afArg κ zhi geo k).1
  let s0 := maxIv ae.hi ((Ival.point ab.1).sub (Ival.point af.hi)).hi
  { abar := ab.1, Ae := ae.hi, Af := af.hi, s0 := s0.hi, muk := (T.muIv geo k).hi,
    mlo := (T.muIv geo k).lo,
    ok := ab.2 && (T.muIv geo (nearI k)).ok && (T.muIv geo (farI k)).ok && (T.muIv geo k).ok &&
      (aeArg κ zhi geo k).2 && (afArg κ zhi geo k).2 && ae.ok && af.ok &&
      ((Ival.point ab.1).sub (Ival.point af.hi)).ok && s0.ok }

/-- The bound `r̄ = -c / (2 κ ζ_{l-1})`, rounded up. -/
@[inline] def rbarOf (κ c : α) (zlo : α × Bool) : α × Bool :=
  Elem.divHi (Elem.negB (Elem.chk c)) (Elem.mulLo (Elem.addLo (Elem.chk κ) (Elem.chk κ)) zlo)

/-- The union bound of the disks with radii `xe`, `xf`, `xk` at `v_e`, `v_f`, `v_k`, with the
radius at the vertex `2` increased by `δ`; the flag also confirms that the bound is positive. -/
@[inline] def unionK (cd : TriCell.Cell α) (k : Fin 3) (xe xf xk : α) : α × Bool :=
  let r := radK k xe xf xk
  let r2 := Elem.addHi (Elem.chk r.2.2) (Elem.chk cd.delta)
  let u := Union3.union3Hi cd.zx cd.zy r.1 r.2.1 r2.1
  (u.1, r2.2 && u.2 && Elem.pos u.1)

/-- The free area of Lemma 8.10 at `v_k` for the radii `xe`, `xf` at `v_e`, `v_f`, up to `μ̲_k`,
with `n` rings. -/
@[inline] def freeK (geo : TriCell.Geo α) (k : Fin 3) (xe xf mlo : α) (n : Nat) : α × Bool :=
  let p := freePair k xe xf
  FreeArea.freeLo p.1 p.2 (T.sideP geo k) (T.sideQ geo k) (T.omegaAt geo k) mlo n

/-- The ring bound `Δ̲` of Lemma 6.6 at `v_e` for the radii `s < sp` and the disks `B(v_f, b)`,
`B(v_k, μ̄_k)`. -/
@[inline] def ringK (geo : TriCell.Geo α) (k : Fin 3) (s sp b mk : α) : α × Bool :=
  let p := ringPair k b mk
  Ring.stripRingLo s sp p.1 p.2 (T.sideP geo (nearI k)) (T.sideQ geo (nearI k))
    (T.omegaAt geo (nearI k))

/-- One strip step of Proposition 8.12 (iii): the lower end `s = max (sp - d, Ā_e)`, the radius
`b = max (ā - s, Ā_f)` and the flag that `Ā_e ≤ s < sp` and `b` are confirmed. -/
structure Step (α : Type) where
  /-- the lower end `s_j` -/
  s : α
  /-- the radius `b_j` -/
  b : α
  /-- the step is confirmed -/
  ok : Bool

/-- **One strip step** from the upper end `sp = s_{j-1}`. -/
@[inline] def stepAt (d : α) (N : KNum α) (sp : α) : Step α :=
  let t := Elem.subLo (Elem.chk sp) (Elem.chk d)
  let s := if Elem.leC t.1 N.Ae then N.Ae else t.1
  let gap := Elem.subLo (Elem.chk sp) (Elem.chk s)
  let bI := ((Ival.point N.abar).sub (Ival.point s)).max (Ival.point N.Af)
  { s, b := bI.hi, ok := Elem.leC N.Ae s && gap.2 && Elem.pos gap.1 && bI.ok }

/-- The term `Λ̲ (I₇(Ū, r̄) - I₇(Ū + Δ̲, r̄))` of a strip, rounded down. -/
@[inline] def stripTerm (rb U L dA : α) : α × Bool :=
  Elem.mulLo (Elem.chk L) (Elem.subLo (Gamma.ipLo 7 (Elem.chk U) (Elem.chk rb))
    (Gamma.ipHi 7 (Elem.addLo (Elem.chk U) (Elem.chk dA)) (Elem.chk rb)))

/-- **The strips of the open vertex `k`** from the upper end `sp`, at most `n` of them, while
`sp > Ā_e`; the positive terms are added to `acc` with downward rounding. -/
def stripLoop (cd : TriCell.Cell α) (k : Fin 3) (N : KNum α) (rb d : α) (nR : Nat) :
    Nat → α → α × Bool → α × Bool
  | 0, _, acc => acc
  | n + 1, sp, acc =>
    if Elem.leC sp N.Ae then acc
    else
      let r := stepAt d N sp
      if r.ok then
        let dA := ringK cd.geo k r.s sp r.b N.muk
        if dA.2 && Elem.pos dA.1 then
          let U := unionK cd k r.s r.b N.muk
          let L := freeK cd.geo k sp r.b N.mlo nR
          let c := stripTerm rb U.1 L.1 dA.1
          stripLoop cd k N rb d nR n r.s
            (if U.2 && L.2 && Elem.pos L.1 && c.2 && Elem.pos c.1 then Elem.addLo acc c else acc)
        else stripLoop cd k N rb d nR n r.s acc
      else acc

/-- The largest number of strips of one open vertex. -/
def stripFuel : Nat := 2 ^ 22

/-- The flags of the numbers of the open vertex `k` of a cell. -/
@[inline] def kOk (κ c : α) (zlo zhi : α × Bool) (cd : TriCell.Cell α) (k : Fin 3) : Bool :=
  cd.ok && zlo.2 && zhi.2 && (kNum κ zhi cd.geo k).ok && (rbarOf κ c zlo).2 &&
    (unionK cd k (kNum κ zhi cd.geo k).s0 (kNum κ zhi cd.geo k).Af
      (kNum κ zhi cd.geo k).muk).2

/-- The quadrant term `Λ̲₀ I₇(Ū₀, r̄)`, `0` when `Λ̲₀` is not confirmed positive. -/
@[inline] def quadTerm (cd : TriCell.Cell α) (k : Fin 3) (N : KNum α) (rb : α) (nR : Nat) :
    α × Bool :=
  let L := freeK cd.geo k N.s0 N.Af N.mlo nR
  if L.2 && Elem.pos L.1 then
    Elem.mulLo L (Gamma.ipLo 7 (Elem.chk (unionK cd k N.s0 N.Af N.muk).1) (Elem.chk rb))
  else Elem.zLo

/-- **The value `Ψ_{Z,l,k}`** of the open vertex `k` of a cell (Proposition 8.12 with
Proposition 8.9), rounded down, for the square data `cd`, bounds `zlo` of `ζ_{l-1}` and `zhi` of
`ζ_l`, the strip step `d` and `nR` rings; the flag is `false` when a number is not confirmed. -/
def kPsi (κ c d : α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α) (k : Fin 3) :
    α × Bool :=
  if kOk κ c zlo zhi cd k then
    stripLoop cd k (kNum κ zhi cd.geo k) (rbarOf κ c zlo).1 d nR stripFuel
      (kNum κ zhi cd.geo k).s0 (quadTerm cd k (kNum κ zhi cd.geo k) (rbarOf κ c zlo).1 nR)
  else (Elem.zLo.1, false)

/-- `Ψ_{Z,l,k}` when it is confirmed nonnegative, else `0`. -/
@[inline] def kPsiNN (κ c d : α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : α × Bool :=
  if (kPsi κ c d nR zlo zhi cd k).2 && Elem.nonneg (kPsi κ c d nR zlo zhi cd k).1 then
    kPsi κ c d nR zlo zhi cd k
  else Elem.zLo

/-- The cell value `∑_k Ψ_{Z,l,k}`, rounded down. -/
def cellPsi (κ c d : α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α) : α × Bool :=
  Elem.addLo (Elem.addLo (kPsiNN κ c d nR zlo zhi cd 0) (kPsiNN κ c d nR zlo zhi cd 1))
    (kPsiNN κ c d nR zlo zhi cd 2)

/-- The term `h² (ζ_l - ζ_{l-1}) ∑_k Ψ_{Z,l,k}` of the square `(i, j)` at the level `lev`,
rounded down; `0` for squares outside `D`. -/
@[inline] def cellTerm (κ c d : α) (g : T2Grid) (lev : Level α) (i j : Nat) : α × Bool :=
  if lev.ok && TriCell.sqInD i j g.hExp then
    Elem.mulLo (Elem.mulLo (Elem.cDn 1 (2 * g.hExp)) lev.w)
      (cellPsi κ c d g.nRho lev.zlo lev.zhi (TriCell.cell i j g.hExp))
  else Elem.zLo

/-- The sum of the cell terms of the level `l` over its squares, rounded down. -/
def levelVal (κ c d : α) (g : T2Grid) (l : Nat) : α × Bool :=
  let lev : Level α := levelAt g l
  if lev.ok then
    sumDn (fun j => sumDn (fun i => cellTerm κ c d g lev i j) 0 (2 ^ (g.hExp - 1))) 0
      (2 ^ g.hExp)
  else Elem.zLo

/-- The part `4πκ ∑ h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` of the sum of Proposition 8.12 over the levels
`l₀ ≤ l < l₁`, rounded down, with its flag. -/
def rangeVal (κ c : α) (g : T2Grid) (l₀ l₁ : Nat) : α × Bool :=
  let d := (Ival.ofRat g.d : Ival α).hi
  let s := sumDn (fun l => levelVal κ c d g l) l₀ (l₁ - l₀)
  Elem.mulLo (Elem.mulLo (Elem.mulLo (Elem.cDn 4 0) Elem.piLo) (Elem.chk κ)) s

end Code

/-- **The check of Proposition 8.12** on the level cells `l₀ ≤ l < l₁` of `g`: `true` only if the
cells of these levels form a family of admissible cells in the sense of `TSPConstant.T2Cell`
whose sum `4πκ ∑ h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` is at least `b`, at the constants `κ` and `c` and
with directed rounding. Its meaning is fixed by `TSPConstant.T2Cells_of_ranges`. -/
def range {α : Type} [DirArith α] (κ c : α) (g : T2Grid) (l₀ l₁ : Nat) (b : α) : Bool :=
  let v := rangeVal κ c g l₀ l₁
  v.2 && Elem.leC b v.1

/-- The monomorphic check that a shard evaluates: `range` in `Fix 64` at `κ₀`, `c₀`. -/
def rangeFix64 (g : T2Grid) (l₀ l₁ : Nat) (b : Fix 64) : Bool :=
  range kappa0Fix64 c0Fix64 g l₀ l₁ b

/-- The bound that `rangeFix64 g l₀ l₁` compares with `b`, with its flag: a shard with this bound
(or a smaller one) passes when the flag is `true`. Precompiled, for the shard generator. -/
def rangeValFix64 (g : T2Grid) (l₀ l₁ : Nat) : Fix 64 × Bool :=
  rangeVal kappa0Fix64 c0Fix64 g l₀ l₁

/-- The values `Ψ_{Z,l,k}` (`k = 0, 1, 2`) in `Fix 64` at `κ₀`, `c₀` for bounds `zlo`, `zhi` of
the level edges, the strip step `d`, `nR` rings and the square `(i, j)` of side `2^-hk`.
Precompiled, for regression tests. -/
def kPsiFix64 (zlo zhi d : Fix 64) (nR : Nat) (i j : Int) (hk : Nat) :
    (Fix 64 × Bool) × (Fix 64 × Bool) × (Fix 64 × Bool) :=
  (kPsi kappa0Fix64 c0Fix64 d nR (zlo, true) (zhi, true) (TriCell.cell i j hk) 0,
    kPsi kappa0Fix64 c0Fix64 d nR (zlo, true) (zhi, true) (TriCell.cell i j hk) 1,
    kPsi kappa0Fix64 c0Fix64 d nR (zlo, true) (zhi, true) (TriCell.cell i j hk) 2)

end T2

end TSPCheck
