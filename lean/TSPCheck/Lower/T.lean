/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Params
import TSPCheck.Geom.TriCell
import TSPCheck.Geom.Ring
import TSPCheck.Geom.Union3

/-!
# The check of `T` (Proposition 6.7)

Owned by WP-N5 (BLUEPRINT.md Sections 4.2 and 5.6): the check of the cell sum of Proposition 6.7
(`prop:Tcells`, paper:961-1000) on the grid of paper:1056-1058, with directed rounding over every
instance of `TSPCheck.DirArith`. A shard proves `TSPCheck.T.rangeFix64 g l₀ l₁ ⟨m⟩ = true` by
`native_decide` and imports only this module; `TSPConstant.TCells_of_ranges`
(`TSPConstant/Cert/TSound.lean`) turns the shards of the level ranges `cut k ≤ l < cut (k + 1)`
into one cell family `C : TCells kappa0 c0` with `∑ bounds ≤ C.value`. Ranges may leave levels
out, because omitted cells only lower the bound (paper:1024). The grid structure, the signature of
`T.range` and the body of `T.rangeFix64` are frozen.

Levels are numbered from `1`: the level cell `l` is `(ζ_{l-1}, ζ_l]` with the edges
`ζ_m = ∑_{j<m} w1 · ratio^j` (`ζ_0 = 0`, widths `ζ_l - ζ_{l-1} = w1 · ratio^{l-1}`). The edges are
these exact numbers; the code bounds them by `m` rounded steps (`edgeAt`), from `g` and `l` alone,
so that the cells of different shards are disjoint. A level is used when `l ≥ 2` (for `c < 0` the
first level cell has `r̄ = ∞`) and `ζ_{l-1} < zetaEnd`, so the last level is the first whose upper
edge is at or above `zetaEnd`; its squares have the side `2^-hExpFine` when `ζ_l ≤ zetaSplit` and
`2^-hExpCoarse` otherwise. The squares `(i, j)` of side `h = 2^-k` with `0 ≤ i < 2^(k-1)`,
`0 ≤ j < 2^k` that lie in `D` (WP-N3b's exact test `TriCell.sqInD`) are the squares of the level.

For a cell the code computes the numbers of Proposition 6.7 (i) to (vi), rounded as
Remark 6.8 (`rem:rounding`, paper:1002-1010) prescribes:

1. the sides and the angle bounds of the square (`TriCell.cell`, WP-N3b), `μ̄_v` (`muIv`),
   `ā = 2 ζ_l + λ̄ / κ` for the three pairs (`aBar`), `τ̄_i` both ways (`tauIv`),
   `τ⁺_i = max (τ̄_i, μ̄_i)` and `r̄ = -c / (2 κ ζ_{l-1})`;
2. the union bound `Ū⁺ = U_ẑ(τ⁺₁, τ⁺₂, τ⁺₃ + δ)` (`Union3.union3Hi`) and its value `I(Ū⁺, r̄)`
   (WP-N2a's `ip5Lo`);
3. for every vertex `v` with `τ̄_v > μ̄_v` the strips `s_{v,n} = max (s_{v,n-1} - d, μ̄_v)` from
   `s_{v,0} = τ̄_v` rounded down (`stripLoop`), each with the radii `b = max (ā - s, μ̄)`, the
   lower bound `θ` of `2π - Ω` (the strips end before the first `θ ≤ 0`), the ring bound
   `Δ̲ = ½ (s_{v,n-1}² - s_{v,n}²) θ` (`Ring.ringLo`), and, when `Δ̲ > 0`, the union bound
   `Ū_{v,n}` and the contribution `I(Ū, r̄) - I(Ū + Δ̲, r̄)`, added when it is positive, as the
   paper's program does (`PROJECT/cert/verified_ext_u.py:59-113`);
4. the cell term `h² (ζ_l - ζ_{l-1}) Ψ`, summed over the squares and levels with downward rounding,
   and the factor `4πκ`.

Every test that a soundness step needs (an order of two numbers, a sign, a flag) is a positive
test, so a failed test drops a strip, the strips of a vertex or a cell, and never makes a bound
invalid. The code is total and imports only core Lean. Its soundness is proved in
`TSPConstant/Cert/TSound.lean` for every model `TSPConstant.DirArithModel`.
-/

namespace TSPCheck

/-- Grid of Proposition 6.7. Level cells `(ζ_{l-1}, ζ_l]` for `l ≥ 1` with `ζ_0 = 0` and widths
`ζ_l - ζ_{l-1} = w1 · ratio^{l-1}` up to the first edge at or above `zetaEnd`; squares of side
`2^-hExpFine` for the cells with `ζ_l ≤ zetaSplit` and `2^-hExpCoarse` above; strip step `d`.
The paper's grid T-f has `w1 = 0.00075`, `ratio = 1.001`, `zetaEnd = 5.5042`,
`zetaSplit = 1.00049`, `hExpFine = 9`, `hExpCoarse = 8` and `d = 0.00125` (paper:1056-1058); the
first level cell is not used for `c < 0`. The checker may round the edges, as the paper's program
does. -/
structure TGrid where
  w1 : Rat
  ratio : Rat
  zetaEnd : Rat
  zetaSplit : Rat
  hExpFine : Nat
  hExpCoarse : Nat
  d : Rat
  deriving Repr, DecidableEq

namespace T

open DirArith

section Code

variable {α : Type} [DirArith α]

/-- `x0`, `x1`, `x2` at the indices `0`, `1`, `2` of `Fin 3`. -/
@[inline] def sel3 {β : Type} (x0 x1 x2 : β) (i : Fin 3) : β :=
  if i.val = 0 then x0 else if i.val = 1 then x1 else x2

/-! ## Level edges -/

/-- Bounds of the edge `ζ_m = ∑_{j<m} w1 · ratio^j` (`eLo`, `eHi`) and of the width
`w1 · ratio^m` of the next level cell (`wLo`, `wHi`). -/
structure Edge (α : Type) where
  /-- lower bound of `ζ_m` -/
  eLo : α × Bool
  /-- upper bound of `ζ_m` -/
  eHi : α × Bool
  /-- lower bound of `w1 · ratio^m` -/
  wLo : α × Bool
  /-- upper bound of `w1 · ratio^m` -/
  wHi : α × Bool

/-- One step `m ↦ m + 1` of the edge bounds, with bounds `rLo`, `rHi` of `ratio`. -/
@[inline] def edgeStep (rLo rHi : α × Bool) (e : Edge α) : Edge α :=
  ⟨Elem.addLo e.eLo e.wLo, Elem.addHi e.eHi e.wHi, Elem.mulLo e.wLo rLo, Elem.mulHi e.wHi rHi⟩

/-- `m` steps of the edge bounds. -/
def edgeIter (rLo rHi : α × Bool) : Nat → Edge α → Edge α
  | 0, e => e
  | m + 1, e => edgeIter rLo rHi m (edgeStep rLo rHi e)

/-- The bounds of the edge `ζ_m` of the grid `g` and of the width `w1 · ratio^m`, computed from
`g` and `m` alone. -/
def edgeAt (g : TGrid) (m : Nat) : Edge α :=
  let w : Ival α := Ival.ofRat g.w1
  let r : Ival α := Ival.ofRat g.ratio
  edgeIter (r.lo, r.ok) (r.hi, r.ok) m ⟨Elem.zLo, Elem.zHi, (w.lo, w.ok), (w.hi, w.ok)⟩

/-- The data of the level cell `(ζ_{l-1}, ζ_l]`. -/
structure Level (α : Type) where
  /-- lower bound of `ζ_{l-1}` -/
  zlo : α × Bool
  /-- upper bound of `ζ_l` -/
  zhi : α × Bool
  /-- lower bound of the width `ζ_l - ζ_{l-1}` -/
  w : α × Bool
  /-- the squares of the level have the side `2^-k` -/
  k : Nat
  /-- the level is used, and its edges are positive and increasing -/
  ok : Bool

/-- **The level cell `l` of the grid `g`**: the bounds of its edges and width, the side of its
squares, and whether it is used (`l ≥ 2` and `ζ_{l-1} < zetaEnd`, with positivity tests). -/
def levelAt (g : TGrid) (l : Nat) : Level α :=
  let e : Edge α := edgeAt g (l - 1)
  let zhi := Elem.addHi e.eHi e.wHi
  let zs : Ival α := Ival.ofRat g.zetaSplit
  let ze : Ival α := Ival.ofRat g.zetaEnd
  { zlo := e.eLo, zhi := zhi, w := e.wLo,
    k := if Elem.leC zhi.1 zs.lo then g.hExpFine else g.hExpCoarse,
    ok := decide (2 ≤ l) && decide (0 < g.w1) && decide (0 < g.ratio) && e.eLo.2 &&
      Elem.pos e.eLo.1 && zhi.2 && e.wLo.2 && Elem.pos e.wLo.1 && !(Elem.leC ze.hi e.eLo.1) }

/-! ## The numbers of one cell -/

/-- The enclosure of the side `λ_{v,v+1}`. -/
@[inline] def sideP (geo : TriCell.Geo α) (v : Fin 3) : Ival α := sel3 Ival.one geo.l12 geo.l02 v

/-- The enclosure of the side `λ_{v,v+2}`. -/
@[inline] def sideQ (geo : TriCell.Geo α) (v : Fin 3) : Ival α := sel3 geo.l02 Ival.one geo.l12 v

/-- The enclosure of the side `λ_{k+1,k+2}` opposite the vertex `k`. -/
@[inline] def sideOpp (geo : TriCell.Geo α) (k : Fin 3) : Ival α :=
  sel3 geo.l12 geo.l02 Ival.one k

/-- The upper bound `ω̄_v` of the angle at the vertex `v` (Proposition 6.7 (iii)). -/
@[inline] def omegaAt (geo : TriCell.Geo α) (v : Fin 3) : α × Bool :=
  (sel3 geo.om0 geo.om1 geo.om2 v, geo.ok)

/-- The enclosure of the longer side `μ_v` at the vertex `v`; its upper end is `μ̄_v`
(Proposition 6.7 (i)). -/
@[inline] def muIv (geo : TriCell.Geo α) (v : Fin 3) : Ival α := (sideP geo v).max (sideQ geo v)

/-- `ā = 2 ζ_l + λ̄ / κ` for the pair opposite the vertex `k`, rounded up (Proposition 6.7 (ii)). -/
@[inline] def aBar (κ : α) (zhi : α × Bool) (geo : TriCell.Geo α) (k : Fin 3) : α × Bool :=
  Elem.addHi (Elem.mulHi (Elem.cUp 2 0) zhi)
    (Elem.divHi ((sideOpp geo k).hi, (sideOpp geo k).ok) (Elem.chk κ))

/-- The enclosure of `τ̄_i = (ā_{i+1} + ā_{i+2} - ā_i) / 2` (Proposition 6.7 (ii)) for the
numbers `A k` of the pairs opposite the vertices. -/
@[inline] def tauIv (A : Fin 3 → α) (i : Fin 3) : Ival α :=
  (((Ival.point (A (i + 1))).add (Ival.point (A (i + 2)))).sub (Ival.point (A i))).mul
    (Ival.ofDyadic 1 1)

/-- The numbers of the strips at one vertex `v`. -/
structure Vert (α : Type) where
  /-- `μ̄_v` -/
  mu : α
  /-- `μ̄_{v+1}` -/
  muP : α
  /-- `μ̄_{v+2}` -/
  muQ : α
  /-- `ā_{v,v+1}` -/
  aP : α
  /-- `ā_{v,v+2}` -/
  aQ : α
  /-- enclosure of `λ_{v,v+1}` -/
  lP : Ival α
  /-- enclosure of `λ_{v,v+2}` -/
  lQ : Ival α
  /-- `ω̄_v` -/
  om : α × Bool

/-- The numbers of the strips at the vertex `v`, from the numbers `A k` of the pairs opposite the
vertices and the bounds `M v = μ̄_v`. -/
@[inline] def vertAt (A M : Fin 3 → α) (geo : TriCell.Geo α) (v : Fin 3) : Vert α :=
  { mu := M v, muP := M (v + 1), muQ := M (v + 2), aP := A (v + 2), aQ := A (v + 1),
    lP := sideP geo v, lQ := sideQ geo v, om := omegaAt geo v }

/-- One strip step (Proposition 6.7 (v)). -/
structure Step (α : Type) where
  /-- the lower end `s_{v,n}` -/
  s : α
  /-- `b^{v+1}_{v,n}` -/
  bp : α
  /-- `b^{v+2}_{v,n}` -/
  bq : α
  /-- the lower bound `θ_{v,n}` of `2π - Ω` -/
  th : α × Bool
  /-- `μ̄_v ≤ s < s_{v,n-1}`, the radii and `θ > 0` are confirmed -/
  ok : Bool

/-- **One strip step** from the upper end `sp = s_{v,n-1}`: the lower end
`s = max (sp - d, μ̄_v)`, the radii `b = max (ā - s, μ̄)` at the other two vertices, the lower bound
`θ` of `2π - Ω(ψ̄, ψ̄, ω̄_v)` (Lemma 6.6 with WP-N3b's `psiHi`), and `ok` when `μ̄_v ≤ s < sp` and
`θ > 0` are confirmed. -/
@[inline] def stepAt (d : α) (V : Vert α) (sp : α) : Step α :=
  let t := Elem.subLo (Elem.chk sp) (Elem.chk d)
  let s := if Elem.leC t.1 V.mu then V.mu else t.1
  let gap := Elem.subLo (Elem.chk sp) (Elem.chk s)
  let bI := ((Ival.point V.aP).sub (Ival.point s)).max (Ival.point V.muP)
  let cI := ((Ival.point V.aQ).sub (Ival.point s)).max (Ival.point V.muQ)
  let th := Ring.arcThetaLo (Ring.psiHi s bI.hi V.lP) (Ring.psiHi s cI.hi V.lQ) V.om
  { s, bp := bI.hi, bq := cI.hi, th,
    ok := Elem.leC V.mu s && gap.2 && Elem.pos gap.1 && bI.ok && cI.ok && th.2 &&
      Elem.pos th.1 }

/-- The radii at the vertices `0, 1, 2` of a strip at the vertex `v` with the lower end `s` at
`v`, the radius `bp` at `v + 1` and `bq` at `v + 2`. -/
@[inline] def radii (v : Fin 3) (s bp bq : α) : α × α × α :=
  sel3 (s, bp, bq) (bq, s, bp) (bp, bq, s) v

/-- The union bound of a strip and its contribution. -/
structure SC (α : Type) where
  /-- the union bound `Ū_{v,n}` -/
  U : α
  /-- lower bound of `I(Ū, r̄) - I(Ū + Δ̲, r̄)` -/
  c : α × Bool

/-- The union bound `Ū_{v,n}` of a strip, with the radius at the vertex `2` increased by `δ`, and
the lower bound of its contribution `I(Ū, r̄) - I(Ū + Δ̲, r̄)` (Proposition 6.7 (vi)). -/
@[inline] def stripC (cx cy δ rbar : α) (v : Fin 3) (s bp bq dA : α) : SC α :=
  let r := radii v s bp bq
  let r2 := Elem.addHi (Elem.chk r.2.2) (Elem.chk δ)
  let u := Union3.union3Hi cx cy r.1 r.2.1 r2.1
  let c := Elem.subLo (Elem.ip5Lo (Elem.chk u.1) (Elem.chk rbar))
    (Elem.ip5Hi (Elem.addLo (Elem.chk u.1) (Elem.chk dA)) (Elem.chk rbar))
  { U := u.1, c := Elem.withFlag (r2.2 && u.2 && Elem.pos u.1) c }

/-- **The strips at the vertex `v`** from the upper end `sp`, at most `n` of them, while
`sp > μ̄_v`; the positive contributions are added to `acc` with downward rounding. -/
def stripLoop (cx cy δ rbar d : α) (v : Fin 3) (V : Vert α) :
    Nat → α → α × Bool → α × Bool
  | 0, _, acc => acc
  | n + 1, sp, acc =>
    if Elem.leC sp V.mu then acc
    else
      let r := stepAt d V sp
      if r.ok then
        let dA := Ring.ringLo r.s sp r.th
        if dA.2 && Elem.pos dA.1 then
          let q := stripC cx cy δ rbar v r.s r.bp r.bq dA.1
          stripLoop cx cy δ rbar d v V n r.s
            (if q.c.2 && Elem.pos q.c.1 then Elem.addLo acc q.c else acc)
        else stripLoop cx cy δ rbar d v V n r.s acc
      else acc

/-- The largest number of strips at one vertex. -/
def stripFuel : Nat := 2 ^ 22

/-- **The value `Ψ_{Z,l}` of a cell** (Proposition 6.7 with Definition 6.4), rounded down, for
the square data `cd` of `TriCell.cell`, a lower bound `zlo` of `ζ_{l-1}`, an upper bound `zhi` of
`ζ_l` and the strip step `d`; the flag is `false` when a number of the cell is not confirmed. -/
def cellPsi (κ c d : α) (zlo zhi : α × Bool) (cd : TriCell.Cell α) : α × Bool :=
  let geo := cd.geo
  let A : Fin 3 → α := fun k => (aBar κ zhi geo k).1
  let M : Fin 3 → α := fun v => (muIv geo v).hi
  let rb := Elem.divHi (Elem.negB (Elem.chk c))
    (Elem.mulLo (Elem.addLo (Elem.chk κ) (Elem.chk κ)) zlo)
  let tI : Fin 3 → Ival α := fun i => tauIv A i
  let P : Fin 3 → Ival α := fun i => (tI i).max (Ival.point (M i))
  let r2 := Elem.addHi (Elem.chk (P 2).hi) (Elem.chk cd.delta)
  let U := Union3.union3Hi cd.zx cd.zy (P 0).hi (P 1).hi r2.1
  let ok := cd.ok && zlo.2 && zhi.2 && (aBar κ zhi geo 0).2 && (aBar κ zhi geo 1).2 &&
    (aBar κ zhi geo 2).2 && (muIv geo 0).ok && (muIv geo 1).ok && (muIv geo 2).ok &&
    (P 0).ok && (P 1).ok && (P 2).ok && rb.2 && r2.2 && U.2 && Elem.pos U.1
  if ok then
    let run (v : Fin 3) (acc : α × Bool) : α × Bool :=
      if (tI v).ok then
        stripLoop cd.zx cd.zy cd.delta rb.1 d v (vertAt A M geo v) stripFuel (tI v).lo acc
      else acc
    run 2 (run 1 (run 0 (Elem.ip5Lo (Elem.chk U.1) (Elem.chk rb.1))))
  else (Elem.zLo.1, false)

/-- The term `h² (ζ_l - ζ_{l-1}) Ψ_{Z,l}` of the square `(i, j)` at the level `lev`, rounded down;
`0` for squares outside `D` and for cells whose value is not confirmed nonnegative. -/
@[inline] def cellTerm (κ c d : α) (lev : Level α) (i j : Nat) : α × Bool :=
  if lev.ok && TriCell.sqInD i j lev.k then
    let ψ := cellPsi κ c d lev.zlo lev.zhi (TriCell.cell i j lev.k)
    if ψ.2 && Elem.nonneg ψ.1 then Elem.mulLo (Elem.mulLo (Elem.cDn 1 (2 * lev.k)) lev.w) ψ
    else Elem.zLo
  else Elem.zLo

/-- The sum of the cell terms of the level `l` over its squares, rounded down. -/
def levelVal (κ c d : α) (g : TGrid) (l : Nat) : α × Bool :=
  let lev : Level α := levelAt g l
  if lev.ok then
    sumDn (fun j => sumDn (fun i => cellTerm κ c d lev i j) 0 (2 ^ (lev.k - 1))) 0 (2 ^ lev.k)
  else Elem.zLo

/-- The part `4πκ ∑ h² (ζ_l - ζ_{l-1}) Ψ` of the sum of Proposition 6.7 over the levels
`l₀ ≤ l < l₁`, rounded down, with its flag. -/
def rangeVal (κ c : α) (g : TGrid) (l₀ l₁ : Nat) : α × Bool :=
  let d := (Ival.ofRat g.d : Ival α).hi
  let s := sumDn (fun l => levelVal κ c d g l) l₀ (l₁ - l₀)
  Elem.mulLo (Elem.mulLo (Elem.mulLo (Elem.cDn 4 0) Elem.piLo) (Elem.chk κ)) s

end Code

/-- **The check of Proposition 6.7** on the level cells `l₀ ≤ l < l₁` of `g`: `true` only if the
cells of these levels (all squares of `D` of the side of the level) form a family of admissible
cells in the sense of `TSPConstant.TCell` whose sum `4πκ ∑ h² (ζ_l - ζ_{l-1}) Ψ` is at least `b`,
at the constants `κ` and `c` and with directed rounding. Its meaning is fixed by
`TSPConstant.TCells_of_ranges`. -/
def range {α : Type} [DirArith α] (κ c : α) (g : TGrid) (l₀ l₁ : Nat) (b : α) : Bool :=
  let v := rangeVal κ c g l₀ l₁
  v.2 && Elem.leC b v.1

/-- The monomorphic check that a shard evaluates: `range` in `Fix 64` at `κ₀`, `c₀`. -/
def rangeFix64 (g : TGrid) (l₀ l₁ : Nat) (b : Fix 64) : Bool :=
  range kappa0Fix64 c0Fix64 g l₀ l₁ b

/-- The bound that `rangeFix64 g l₀ l₁` compares with `b`, with its flag: a shard with this bound
(or a smaller one) passes when the flag is `true`. Precompiled, for the shard generator. -/
def rangeValFix64 (g : TGrid) (l₀ l₁ : Nat) : Fix 64 × Bool :=
  rangeVal kappa0Fix64 c0Fix64 g l₀ l₁

/-- The cell value `cellPsi` in `Fix 64` at `κ₀`, `c₀` for given bounds `zlo`, `zhi` of the level
edges, the strip step `d` and the square `(i, j)` of side `2^-k`. Precompiled, for regression
tests. -/
def cellPsiFix64 (zlo zhi d : Fix 64) (i j : Int) (k : Nat) : Fix 64 × Bool :=
  cellPsi kappa0Fix64 c0Fix64 d (zlo, true) (zhi, true) (TriCell.cell i j k)

end T

end TSPCheck
