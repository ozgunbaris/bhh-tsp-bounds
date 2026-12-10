/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Gap

/-!
# The fast check of the gap term (Proposition 8.24 and the sum (8.15))

Owned by WP-N7b (finding 1 of the review of WP-N7). Not frozen. The check `blockLevels` computes
the same lower bound of the sum (8.15) (paper:2111-2121) as `TSPCheck.Gap.cellLevels`, with the
same cells, rings, bins, thresholds and numbers of rings `L` of Proposition 8.24
(`prop:gapcells`, paper:2075-2108), but it shares work between the cells of one slice
`s < d₃ ≤ s'` as the paper's program does (`level_E_v` of `cert/aoverified.py`):

* the rings `[a + l h, a + (l + 1) h)` of all cells start at multiples of `h`, so ring `l` of the
  cell with edge `a` is the absolute ring `a/h + l`; for each absolute ring and each bin of the
  slice, the lens areas of the cell edges, the bin edges and the corner values of Lemma 8.23 are
  computed once (on demand, through `Thunk`) and serve all cells of the slice;
* the factor `e^{-U}` of Lemma 8.23 depends only on the largest radius `R₂` of a corner, so it is
  computed once per radius (`Ent.top`);
* the sum over the admissible exponent tuples of Lemma 8.23 is evaluated in a factored form
  (`polyIv`) with about a fifth of the products of `GapRegions.guIv`;
* the search for `ρ̄` (`Gap.findL`) runs once per slice: `ρ̄` is the same absolute radius for all
  cells of a slice.

The meaning of `blockLevels` is fixed by `TSPConstant.GapData_of_fastBlocks`
(`TSPConstant/Cert/GapFastSound.lean`). The cells are ordered by `fastCells` (`s` slowest, then
`a`, then `b`), so that a block of consecutive indices consists of whole or partial slices.

The code is total and imports only core Lean.
-/

namespace TSPCheck

namespace GapFast

open DirArith GapRegions Gap

variable {α : Type} [DirArith α]

/-! ## The polynomial of Lemma 8.23 -/

/-- The truncated exponential series `∑_{q ≤ m} y^q / q!` for `m ≤ 2`, `0` for `m < 0`. -/
def fIv (m : Int) (y : Ival α) : Ival α :=
  if m < 0 then Ival.zero
  else if m = 0 then Ival.one
  else if m = 1 then Ival.one.add y
  else (Ival.one.add y).add (y.sqr.mul halfIv)

/-- `a · fIv m y`, without the product when `m = 0`. -/
def mulF (a : Ival α) (m : Int) (y : Ival α) : Ival α :=
  if m < 0 then Ival.zero
  else if m = 0 then a
  else a.mul (fIv m y)

/-- `x · Q(A, m)` with `Q(A, m) = ∑_{q₁ ≤ A, q₁ + q₂ ≤ m} y₁^{q₁} y₂^{q₂} / (q₁! q₂!)` for
`A ≤ 1`: `0` for `A < 0`, `x F_m(y₂)` for `A = 0`, `x F_m(y₂) + x y₁ F_{m-1}(y₂)` for `A = 1`. -/
def mulQ (x : Ival α) (A m : Int) (y1 y2 : Ival α) : Ival α :=
  if A < 0 then Ival.zero
  else if A = 0 then mulF x m y2
  else
    let u := mulF x m y2
    if m - 1 < 0 then u else u.add (mulF (x.mul y1) (m - 1) y2)

/-- **The sum of Lemma 8.23** over the admissible exponents for `ρ > R₀` (so `p₁ = q₁ = 0`), with
the indicators `b1` of `ρ ≤ R₁`, `b2` of `ρ ≤ R₂` and `bt` of `ρ ≤ τ`: at most `A = 1 - b1`
points in the first ring, `B = 2 - b2` in the first two rings, `M = 2 - bt` in `B(u, τ)`. The
areas are `x1, x2` (the rings inside `B(u, τ)`), `y1, y2` (the rings outside it) and `z` (the part
of `B(u, τ)` outside `B(o, R₂)`). Grouped by the number `k = p₂ + p₃` of points of the rings inside
`B(u, τ)`: `∑_k C_k F_{M-k}(z)`. -/
def polyIv (b1 b2 bt : Bool) (x1 y1 x2 y2 z : Ival α) : Ival α :=
  let A : Int := if b1 then 0 else 1
  let B : Int := if b2 then 1 else 2
  let M : Int := if bt then 1 else 2
  let t0 := mulQ (fIv M z) A B y1 y2
  let t1 := mulF ((mulQ x1 (A - 1) (B - 1) y1 y2).add (mulQ x2 A (B - 1) y1 y2)) (M - 1) z
  let t2 : Ival α := if M < 2 ∨ B < 2 then Ival.zero
    else mulF ((mulQ (x1.mul x2) (A - 1) (B - 2) y1 y2).add
      (mulQ (x2.sqr.mul halfIv) A (B - 2) y1 y2)) (M - 2) z
  (t0.add t1).add t2

/-! ## Radii with their areas -/

/-- A radius `n · 2^-E` at one ring and bin, with the enclosures of its lens area
`Λ(n 2^-E, τ, ρ)`, of `π (n 2^-E)²`, and (computed when first used) of `Λ₄ = π τ² - Λ` and
`e^{-(π (n 2^-E)² + Λ₄)}`, the two quantities of Lemma 8.23 that depend only on `R₂`. -/
structure Ent (α : Type) where
  n : Int
  lam : Ival α
  psq : Ival α
  top : Thunk (Ival α × Ival α)

/-- The data `Ent` of the radius `n · 2^-E` for the threshold `τv`, the distance `ρv` and the
enclosure `ptau` of `π τ²`. -/
def mkEnt (E : Nat) (τv ρv ptau : Ival α) (n : Int) : Ent α :=
  let lam := Lens.lensIv (radIv E n) τv ρv
  let psq := Lens.piIv.mul (radIv E n : Ival α).sqr
  ⟨n, lam, psq, Thunk.mk fun _ => let z := ptau.sub lam; (z, expIv (psq.add z))⟩

/-- The larger of two radii (the second one when they are equal), as `GapRegions.selMax`. -/
@[inline] def selMaxE (x y : Ent α) : Ent α := if x.n ≤ y.n then y else x

/-- **The enclosure of `G(r₁, r₂, r₃, τ; ρ)`** (Lemma 8.23) at the running maxima `R0 ≤ R1 ≤ R2`,
`0` when `ρ ≤ R₀`; `bt` is the indicator of `ρ ≤ τ`. -/
def guIvF (ρN : Int) (bt : Bool) (R0 R1 R2 : Ent α) : Ival α :=
  if decide (ρN ≤ R0.n) then Ival.zero
  else
    let x1 := R1.lam.sub R0.lam
    let x2 := R2.lam.sub R1.lam
    let y1 := (R1.psq.sub R0.psq).sub x1
    let y2 := (R2.psq.sub R1.psq).sub x2
    let t := R2.top.get
    t.2.mul (polyIv (decide (ρN ≤ R1.n)) (decide (ρN ≤ R2.n)) bt x1 y1 x2 y2 t.1)

/-! ## One bin of one ring -/

/-- The data of one bin of one ring: the partner distance `ρ = xl + 2^-E`, the threshold `τ`,
the indicator of `ρ ≤ τ`, the enclosures of `τ`, `ρ`, `π τ²`, and the two bin edges. -/
structure Ctx (α : Type) where
  ρN : Int
  bt : Bool
  τv : Ival α
  ρv : Ival α
  ptau : Ival α
  S0 : Ent α
  S1 : Ent α

/-- The data of bin `i` (the bin `(sN + i h, sN + (i + 1) h]`) of the ring starting at `xl`,
at the level `ξN`. -/
def mkCtx (g : GapGrid) (ξN sN xl : Int) (i : Nat) : Ctx α :=
  let E := g.epsExp
  let h := hN g
  let ρN := xl + 1
  let σ'N := sN + ((i : Int) + 1) * h
  let τN := thrN g xl ξN σ'N
  let τv : Ival α := Ival.ofDyadic τN g.thrExp
  let ρv : Ival α := radIv E ρN
  let ptau := Lens.piIv.mul τv.sqr
  ⟨ρN, decide (ρN * 2 ^ g.thrExp ≤ τN * 2 ^ E), τv, ρv, ptau,
    mkEnt E τv ρv ptau (sN + (i : Int) * h), mkEnt E τv ρv ptau σ'N⟩

/-- The data of the cell edge with index `e`. -/
@[inline] def entOf (g : GapGrid) (C : Ctx α) (e : Nat) : Ent α :=
  mkEnt g.epsExp C.τv C.ρv C.ptau (edge g e)

/-- The corners with the edges `A` of `d₁` and `B` of `d₂` and the lower (first) and upper
(second) bin edge of `d₃`. -/
def cornerPair (C : Ctx α) (A B : Ent α) : Ival α × Ival α :=
  let R1 := selMaxE A B
  (guIvF C.ρN C.bt A R1 (selMaxE R1 C.S0), guIvF C.ρN C.bt A R1 (selMaxE R1 C.S1))

/-- The alternating corner sum (8.12) of one cell from its corner pairs. -/
@[inline] def cornerOfPairs (f : Bool → Bool → Ival α × Ival α) : Ival α :=
  cornerIv fun e0 e1 e2 => if e2 then (f e0 e1).2 else (f e0 e1).1

/-- `1` for `true`, `0` for `false`. -/
@[inline] def bit (b : Bool) : Nat := if b then 1 else 0

/-- **One bin of one ring of one cell** (the reference form, without sharing): the corner sum of
`Gu` for the bin `i` of the cell `x` and its ring `l`. -/
def binIvF (g : GapGrid) (x : Cell) (ξN : Int) (l i : Nat) : Ival α :=
  let C : Ctx α := mkCtx g ξN (edge g x.2.2) (edge g x.1 + (l : Int) * hN g) i
  cornerOfPairs fun e0 e1 => cornerPair C (entOf g C (x.1 + bit e0)) (entOf g C (x.2.1 + bit e1))

/-- **`N̄_ξ(C)` of (8.14)** with `L` rings (the reference form), and the flag that `g > 0` is
certified, as `Gap.nbarIv`. -/
def nbarIvF (κ c : α) (g : GapGrid) (x : Cell) (ξN : Int) (L : Nat) : Ival α × Bool :=
  let h := hN g
  let aN := edge g x.1
  let fin := Ival.sum (fun l => (ringW g (aN + (l : Int) * h)).mul
    (Ival.sum (fun i => binIvF g x ξN l i) 0 (nBins g))) 0 L
  let t := tailIv κ c g (aN + (L : Int) * h) ξN (edge g (x.2.2 + 1))
  (fin.add t.2, t.1.certPos)

/-- The contribution of the cell `x` at the level `ξ = ξN · 2^-E` (the reference form), as
`Gap.contrib`. -/
def contribOf (P : Ival α) (N : Ival α × Bool) : (α × Bool) × Bool :=
  let v := (Ival.point P.lo).sub (N.1.mul halfIv)
  if N.2 && v.certPos then ((v.lo, true), true) else (Elem.zLo, false)

/-- The contribution of the cell `x` at the level `ξN` (the reference form). -/
def contribF (κ c : α) (g : GapGrid) (x : Cell) (ξN : Int) : (α × Bool) × Bool :=
  contribOf (plowIv g x)
    (nbarIvF κ c g x ξN (findL κ c g (edge g x.1) ξN (edge g (x.2.2 + 1))))

/-! ## Shared tables of one slice -/

/-- The bounding box of the cells of a slice: the edge indices `[e0, e1)` of the lens table and
the corner indices `[i0, i1) × [j0, j1)`. Only the speed depends on it. -/
structure Box where
  e0 : Nat
  e1 : Nat
  i0 : Nat
  i1 : Nat
  j0 : Nat
  j1 : Nat

/-- The box of the cells `cs`. -/
def boxOf (cs : List Cell) : Box :=
  let i0 := cs.foldl (fun m x => min m x.1) (cs.headD (0, 0, 0)).1
  let i1 := cs.foldl (fun m x => max m (x.1 + 2)) 0
  let j0 := cs.foldl (fun m x => min m x.2.1) (cs.headD (0, 0, 0)).2.1
  let j1 := cs.foldl (fun m x => max m (x.2.1 + 2)) 0
  ⟨min i0 j0, max i1 j1, i0, i1, j0, j1⟩

/-- The tables of one bin of one ring: the data `C`, the edge data from edge index `e0` on,
and the corner pairs from `(i0, j0)` on. -/
structure Tab (α : Type) where
  C : Ctx α
  e0 : Nat
  ents : Array (Thunk (Ent α))
  i0 : Nat
  j0 : Nat
  cors : Array (Array (Thunk (Ival α × Ival α)))

/-- The edge data of index `e` from the table `ents` that starts at `e0` (computed directly
outside the table). -/
def entLook (g : GapGrid) (C : Ctx α) (e0 : Nat) (ents : Array (Thunk (Ent α))) (e : Nat) :
    Ent α :=
  if h : e0 ≤ e ∧ e - e0 < ents.size then (ents[e - e0]'h.2).get else entOf g C e

/-- The corner pair of the edge indices `ii`, `jj` from the tables (computed directly outside
the table). -/
def Tab.cor (g : GapGrid) (T : Tab α) (ii jj : Nat) : Ival α × Ival α :=
  if h : T.i0 ≤ ii ∧ ii - T.i0 < T.cors.size then
    let row := T.cors[ii - T.i0]'h.2
    if h' : T.j0 ≤ jj ∧ jj - T.j0 < row.size then (row[jj - T.j0]'h'.2).get
    else cornerPair T.C (entLook g T.C T.e0 T.ents ii) (entLook g T.C T.e0 T.ents jj)
  else cornerPair T.C (entLook g T.C T.e0 T.ents ii) (entLook g T.C T.e0 T.ents jj)

/-- The tables of bin `i` of the ring starting at `xl` for the cells in the box `bx`. -/
def mkTab (g : GapGrid) (ξN sN xl : Int) (bx : Box) (i : Nat) : Tab α :=
  let C : Ctx α := mkCtx g ξN sN xl i
  let ents : Array (Thunk (Ent α)) :=
    Array.ofFn (n := bx.e1 - bx.e0) fun q => Thunk.mk fun _ => entOf g C (bx.e0 + q)
  let cors : Array (Array (Thunk (Ival α × Ival α))) :=
    Array.ofFn (n := bx.i1 - bx.i0) fun a => Array.ofFn (n := bx.j1 - bx.j0) fun b =>
      Thunk.mk fun _ => cornerPair C (entLook g C bx.e0 ents (bx.i0 + a))
        (entLook g C bx.e0 ents (bx.j0 + b))
  ⟨C, bx.e0, ents, bx.i0, bx.j0, cors⟩

/-- One bin of one ring of the cell `x` from the shared tables. -/
@[inline] def binOfTab (g : GapGrid) (T : Tab α) (x : Cell) : Ival α :=
  cornerOfPairs fun e0 e1 => T.cor g (x.1 + bit e0) (x.2.1 + bit e1)

/-- The table of bin `i` from the array of the ring (computed directly outside the array). -/
@[inline] def tabAt (g : GapGrid) (ξN sN xl : Int) (bx : Box) (tabs : Array (Tab α)) (i : Nat) :
    Tab α :=
  if h : i < tabs.size then tabs[i] else mkTab g ξN sN xl bx i

/-- **One ring of a slice**: the absolute ring `il` (starting at `xl = il · h`) adds its term
`π((xl + h)² - xl²) ∑_i (bin i)` to the sum of every cell whose rings have started. -/
def ringStep (g : GapGrid) (ξN sN : Int) (bx : Box) (il : Nat) (st : List (Cell × Ival α)) :
    List (Cell × Ival α) :=
  let xl : Int := (il : Int) * hN g
  let w : Ival α := ringW g xl
  let tabs : Array (Tab α) := Array.ofFn (n := nBins g) fun i => mkTab g ξN sN xl bx i
  st.map fun p =>
    if p.1.1 * nBins g ≤ il then
      (p.1, p.2.add (w.mul (Ival.sum (fun i => binOfTab g (tabAt g ξN sN xl bx tabs i) p.1) 0
        (nBins g))))
    else p

/-- The rings `il, …, il + n - 1` of a slice. -/
def ringLoop (g : GapGrid) (ξN sN : Int) (bx : Box) :
    Nat → Nat → List (Cell × Ival α) → List (Cell × Ival α)
  | _, 0, st => st
  | il, n + 1, st => ringLoop g ξN sN bx (il + 1) n (ringStep g ξN sN bx il st)

/-- **The contributions of the cells `cs` of the slice `k` at the level `ξN`**, with the work
shared between the cells: `ρ̄` once per slice, then all rings from the first edge `a` of the cells
to `ρ̄`. For cells of the slice `k` with `a < s'` this is `cs.map (contribF κ c g · ξN)`
(`TSPConstant.WP_N7b.sliceContribs_eq`). -/
def sliceContribs (κ c : α) (g : GapGrid) (ξN : Int) (k : Nat) (cs : List Cell) :
    List (Cell × ((α × Bool) × Bool)) :=
  match cs with
  | [] => []
  | x0 :: _ =>
    let sN := edge g k
    let s'N := edge g (k + 1)
    let ilEnd := (k + 1) * nBins g + findL κ c g s'N ξN s'N
    let ilStart := cs.foldl (fun m x => min m (x.1 * nBins g)) (x0.1 * nBins g)
    let st := ringLoop g ξN sN (boxOf cs) ilStart (ilEnd - ilStart)
      (cs.map fun x => (x, (Ival.zero : Ival α)))
    st.map fun p =>
      let L := ilEnd - p.1.1 * nBins g
      let t := tailIv κ c g (edge g p.1.1 + (L : Int) * hN g) ξN s'N
      (p.1, contribOf (plowIv g p.1) (p.2.add t.2, t.1.certPos))

/-! ## Levels and blocks -/

/-- **One level of one slice**: the lower bound of `∑_C (P̲(C) - N̄_{ξ_j}(C)/2)₊` over the cells
`cs` of the slice `k`, and the cells with a positive value, as `Gap.levelEval`. -/
def levelEvalS (κ c : α) (g : GapGrid) (j k : Nat) (cs : List Cell) :
    (α × Bool) × List Cell :=
  let rs := sliceContribs κ c g (xiNum g j) k cs
  (loSum (rs.map fun r => r.2.1) Elem.zLo, (rs.filter fun r => r.2.2).map Prod.fst)

/-- The levels `j, …, j + n - 1` of the slice `k`, each weighted with its step, as `Gap.run`. -/
def runS (κ c : α) (g : GapGrid) (k : Nat) : Nat → Nat → List Cell → α × Bool → α × Bool
  | 0, _, _, acc => acc
  | n + 1, j, cs, acc =>
    let r := levelEvalS κ c g j k cs
    let d : α × Bool := Elem.cDn (stepAt g.epsExp g.levels j : Int) g.epsExp
    runS κ c g k n (j + 1) r.2 (Elem.addLo acc (Elem.mulLo d r.1))

/-- All cells of the grid in the order of the blocks: `s` slowest, then `a`, then `b`. -/
def fastCells (g : GapGrid) : List Cell :=
  (List.range g.nS).flatMap fun k => (List.range g.nA).flatMap fun i =>
    (List.range g.nB).map fun j => (i, j, k)

/-- The cells of the sum (8.15) whose index in `fastCells g` lies in `[u₀, u₁)`. -/
def fastSlice (α : Type) [DirArith α] (g : GapGrid) (u₀ u₁ : Nat) : List Cell :=
  (((fastCells g).drop u₀).take (u₁ - u₀)).filter (plowOk (α := α) g)

/-- The index of the cell `(i, j, k)` in `fastCells g`. -/
def fastIndex (g : GapGrid) (x : Cell) : Nat := (x.2.2 * g.nA + x.1) * g.nB + x.2.1

/-- The lower bound that `blockLevels` compares with `b`: the sum over the slices `k` of the
levels `j₀ ≤ j < j₁` of the cells of the block in the slice `k`. -/
def blockVal (κ c : α) (g : GapGrid) (u₀ u₁ j₀ j₁ : Nat) : α × Bool :=
  let U := fastSlice α g u₀ u₁
  loSum ((List.range g.nS).map fun k =>
    runS κ c g k (j₁ - j₀) j₀ (U.filter fun x => x.2.2 == k) Elem.zLo) Elem.zLo

/-- **The fast check of a block of (8.15)** (not frozen): `true` only if the part of (8.15) from
the cells with index in `[u₀, u₁)` of `fastCells g` and the levels `j₀ ≤ j < j₁` is at least `b`.
Its meaning is fixed by `TSPConstant.GapData_of_fastBlocks`. -/
def blockLevels (κ c : α) (g : GapGrid) (u₀ u₁ j₀ j₁ : Nat) (b : α) : Bool :=
  gridOk g && decide (j₀ ≤ j₁) && decide (j₁ ≤ nlev g) &&
    (let r := blockVal κ c g u₀ u₁ j₀ j₁
     r.2 && Elem.leC b r.1)

/-- The monomorphic block check that a shard evaluates: `blockLevels` in `Fix 64` at `κ₀`,
`c₀`. -/
def blockLevelsFix64 (g : GapGrid) (u₀ u₁ j₀ j₁ : Nat) (b : Fix 64) : Bool :=
  blockLevels kappa0Fix64 c0Fix64 g u₀ u₁ j₀ j₁ b

/-- The bound and flag that `blockLevelsFix64` compares with `b`. -/
def blockValFix64 (g : GapGrid) (u₀ u₁ j₀ j₁ : Nat) : Fix 64 × Bool :=
  blockVal kappa0Fix64 c0Fix64 g u₀ u₁ j₀ j₁

/-- The number of cells of the grid, the end of the last block. -/
def nFast (g : GapGrid) : Nat := g.nS * g.nA * g.nB

/-! ## Entry points for tests (`Fix 64`) -/

/-- The contributions of the cells `cs` of the slice `k` at the level `j` in `Fix 64`. -/
def sliceContribsFix64 (g : GapGrid) (j k : Nat) (cs : List Cell) :
    List (Cell × ((Fix 64 × Bool) × Bool)) :=
  sliceContribs kappa0Fix64 c0Fix64 g (xiNum g j) k cs

/-- The contribution of one cell at the level `j` in `Fix 64` (the reference form). -/
def contribFFix64 (g : GapGrid) (x : Cell) (j : Nat) : (Fix 64 × Bool) × Bool :=
  contribF kappa0Fix64 c0Fix64 g x (xiNum g j)

/-- One level of one slice in `Fix 64`. -/
def levelEvalSFix64 (g : GapGrid) (j k : Nat) (cs : List Cell) :
    (Fix 64 × Bool) × List Cell :=
  levelEvalS kappa0Fix64 c0Fix64 g j k cs

/-- The number of rings beyond `s'` of the slice `k` at the level `j` in `Fix 64`, and whether
the search of `findL` ran out of fuel (finding 2 of the review of WP-N7: then no tail below
`2^-47` was certified, and the cells of the slice may contribute `0`). -/
def sliceRingsFix64 (g : GapGrid) (j k : Nat) : Nat × Bool :=
  let m := findL kappa0Fix64 c0Fix64 g (edge g (k + 1)) (xiNum g j) (edge g (k + 1))
  (m, decide (m = 2 ^ (g.hExp + 3)))

end GapFast

end TSPCheck
