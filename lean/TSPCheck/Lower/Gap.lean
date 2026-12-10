/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Params
import TSPCheck.Geom.GapRegions

/-!
# The check of the gap term (Proposition 8.24 and the sum (8.15))

Frozen grid structure and checker signatures (BLUEPRINT.md Section 5.6), owned by WP-N7. The grid
is that of the verified sum (8.15) (paper:2111-2121). A shard proves
`TSPCheck.Gap.levelsFix64 g j₀ j₁ ⟨m⟩ = true` by `native_decide`;
`TSPConstant.GapData_of_levels` (`TSPConstant/Cert/GapSound.lean`) turns the shards of disjoint
level ranges into one `A : GapData kappa0 c0` with `∑ bounds ≤ A.value`.

The signature of `Gap.levels` and the body of `Gap.levelsFix64` are frozen; WP-N7 wrote the body
of `Gap.levels`.

## The checker

All lengths are integers in units of `2^-E` with `E = epsExp` (cell edges `i · 2^(E-cellExp)`,
ring edges `a + l · 2^(E-hExp)`, the partner at `a + l h + 2^-E`, the levels `ξ_j`), and the
thresholds `τ` are integers in units of `2^-thrExp`. The thresholds
`max 0 ⌊2^thrExp ((l - c₀ - ξ)/κ₀ - ε - σ_{i+1})⌋ / 2^thrExp` are computed in exact integer
arithmetic from the numerators of `κ₀` and `c₀` (paper:2120-2121), so the indicators of
Lemma 8.23 are exact integer comparisons; the areas, exponentials and the tail of (8.14) are
enclosed by interval arithmetic in `α` (WP-N1, WP-N2a, WP-N3a) with the machine `κ` and `c`.

* Cells: `(i, j, k)` with `i < nA`, `j < nB`, `k < nS`, the box `a < d₁ ≤ a'`, `b < d₂ ≤ b'`,
  `s < d₃ ≤ s'` with edges at the multiples of `2^-cellExp`. A cell is used when
  `a < b'`, `b < s'`, `a < s'` and the lower end of the enclosure of `P^o(C)` (the corner sum of
  `G0`) is positive (`initCells`).
* `N̄_ξ(C)` (`nbarIv`): rings `[a + l h, a + (l+1) h)` for `l < L`, bins `(s + i h, s + (i+1) h]`
  for `i < 2^(hExp-cellExp)`, the corner sums of `Gu` (`GapRegions.guIv`) at the partner distance
  `a + l h + ε`, and the tail bound at `ρ̄ = a + L h`, where `L` is the first number with
  `ρ̄ ≥ s'` at which the enclosure of the tail is below `2^-47` (`findL`, as the paper's program
  takes the first `ρ̄` with tail below `10^-14`).
* A level `j` adds `(ξ_j - ξ_{j-1})` times the sum over the candidate cells of the lower ends of
  `P̲(C) - N̄_{ξ_j}(C)/2` that are certified positive; the cells with a positive value stay
  candidates for the next level of the range (any subset of the cells gives a lower bound).
-/

namespace TSPCheck

/-- Grid of the sum (8.15). Cells with edges at the multiples of `2^-cellExp` and
`a' ≤ nA · 2^-cellExp`, `b' ≤ nB · 2^-cellExp`, `s' ≤ nS · 2^-cellExp`; rings and bins of width
`2^-hExp` and the shift `ε = 2^-epsExp` of Proposition 8.24; thresholds rounded downward to
multiples of `2^-thrExp`; the levels `ξ_j` have the steps of `levels`, a list of pairs
`(e, n)`: `n` steps of `2^-e`, one piece after the other. The paper's grid has `cellExp = 4`,
`nA = 40`, `nB = 44`, `nS = 48`, `hExp = 8`, `epsExp = 20`, `thrExp = 30` and the steps `2^-10`
up to `2^-5`, `2^-9` up to `2^-3` and `2^-8` above, 199 levels in all (paper:2118-2121), that is
`levels = [(10, 32), (9, 48), (8, 119)]`. -/
structure GapGrid where
  cellExp : Nat
  nA : Nat
  nB : Nat
  nS : Nat
  hExp : Nat
  epsExp : Nat
  thrExp : Nat
  levels : List (Nat × Nat)
  deriving Repr, DecidableEq

namespace Gap

open DirArith GapRegions

/-- The numerator of `κ₀ = kNum / 2^50`. -/
def kNum : Int := 607985949695017

/-- The numerator of `c₀ = cNum / 2^56`. -/
def cNum : Int := -5764607523034235

/-- The number of levels of the grid. -/
def nlev (g : GapGrid) : Nat := (g.levels.map Prod.snd).sum

/-- The step `ξ_t - ξ_{t-1}` of level `t` (0-based) in units of `2^-E`. -/
def stepAt (E : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (e, n) :: rest, t => if t < n then 2 ^ (E - e) else stepAt E rest (t - n)

/-- The level `ξ_j` (0-based) in units of `2^-epsExp`. -/
def xiNum (g : GapGrid) : Nat → Nat
  | 0 => stepAt g.epsExp g.levels 0
  | j + 1 => xiNum g j + stepAt g.epsExp g.levels (j + 1)

/-- The conditions on the grid: `cellExp ≤ hExp < epsExp` and every level step `2^-e` with
`e ≤ epsExp`. -/
def gridOk (g : GapGrid) : Bool :=
  decide (g.cellExp ≤ g.hExp) && decide (g.hExp < g.epsExp) &&
    g.levels.all fun p => decide (p.1 ≤ g.epsExp)

/-- The cell width `2^-cellExp` in units of `2^-E`. -/
@[inline] def uC (g : GapGrid) : Int := 2 ^ (g.epsExp - g.cellExp)

/-- The ring width `h = 2^-hExp` in units of `2^-E`. -/
@[inline] def hN (g : GapGrid) : Int := 2 ^ (g.epsExp - g.hExp)

/-- The number of bins of width `h` in a cell. -/
@[inline] def nBins (g : GapGrid) : Nat := 2 ^ (g.hExp - g.cellExp)

/-- The cell edge with index `i` in units of `2^-E`. -/
@[inline] def edge (g : GapGrid) (i : Nat) : Int := (i : Int) * uC g

/-- A cell `(i, j, k)`: `a = edge i`, `b = edge j`, `s = edge k`. -/
abbrev Cell := Nat × Nat × Nat

/-- All cells of the grid. -/
def allCells (g : GapGrid) : List Cell :=
  (List.range g.nA).flatMap fun i => (List.range g.nB).flatMap fun j =>
    (List.range g.nS).map fun k => (i, j, k)

/-- The cells that can have positive probability: `a < b'`, `b < s'`, `a < s'`. -/
def mask (g : GapGrid) (x : Cell) : Bool :=
  decide (edge g x.1 < edge g (x.2.1 + 1)) && decide (edge g x.2.1 < edge g (x.2.2 + 1)) &&
    decide (edge g x.1 < edge g (x.2.2 + 1))

variable {α : Type} [DirArith α]

/-- **The enclosure of `P^o(C)`**: the corner sum (8.12) of `G0` at the running maxima of the
corners of the cell. -/
def plowIv (g : GapGrid) (x : Cell) : Ival α :=
  cornerIv fun e0 e1 e2 =>
    let r0 := edge g (if e0 then x.1 + 1 else x.1)
    let r1 := max r0 (edge g (if e1 then x.2.1 + 1 else x.2.1))
    let r2 := max r1 (edge g (if e2 then x.2.2 + 1 else x.2.2))
    g0Iv g.epsExp r0 r1 r2

/-- A cell is used when `mask` holds and `P̲(C) > 0` is certified. -/
def plowOk (g : GapGrid) (x : Cell) : Bool := mask g x && (plowIv g x : Ival α).certPos

/-- The cells of the sum (8.15). -/
def initCells (α : Type) [DirArith α] (g : GapGrid) : List Cell :=
  (allCells g).filter (plowOk (α := α) g)

/-- **The exact threshold** `max 0 ⌊2^thr ((x - c₀ - ξ)/κ₀ - 2^-E - σ')⌋` for `x = xN · 2^-E`,
`ξ = ξN · 2^-E`, `σ' = sN · 2^-E` (paper:2120-2121), an integer in units of `2^-thr`. -/
def thrN (g : GapGrid) (xN ξN sN : Int) : Int :=
  let P := (xN - ξN) * 2 ^ 56 - cNum * 2 ^ g.epsExp
  max 0 ((P - (1 + sN) * kNum * 2 ^ 6) * 2 ^ g.thrExp / (kNum * 2 ^ (g.epsExp + 6)))

/-- The enclosures of `g = (ρ̄ - c - ξ)/κ - s'` and of the last term
`κ max(κ, ρ̄/g) e^{-π g²} (π² g⁴/2 + 2π g² + 3)` of (8.14), for `ρ̄ = rN · 2^-E`,
`ξ = ξN · 2^-E`, `s' = sN · 2^-E`. -/
def tailIv (κ c : α) (g : GapGrid) (rN ξN sN : Int) : Ival α × Ival α :=
  let E := g.epsExp
  let kv := Ival.point κ
  let rv : Ival α := radIv E rN
  let gv := (((rv.sub (Ival.point c)).sub (radIv E ξN)).div kv).sub (radIv E sN)
  let piI : Ival α := Lens.piIv
  let pg2 := piI.mul gv.sqr
  let poly := (((piI.sqr.mul (gv.npow 4)).mul halfIv).add ((Ival.ofNat 2).mul pg2)).add
    (Ival.ofNat 3)
  (gv, ((kv.mul (Ival.max kv (rv.div gv))).mul (expIv pg2)).mul poly)

/-- The exponent of the tail tolerance `2^-47` that ends the search for `ρ̄`. -/
def tailTol : Nat := 47

/-- The search of `findL`: the first `k` (from the start value, at most `fuel` steps) at which
`g > 0` and the tail at `a + k h` are certified below `2^-47`. -/
def findLLoop (κ c : α) (g : GapGrid) (aN ξN sN : Int) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k =>
    let t := tailIv κ c g (aN + (k : Int) * hN g) ξN sN
    if t.1.certPos && t.2.certLe (ofDyadicDn 1 tailTol) then k
    else findLLoop κ c g aN ξN sN f (k + 1)

/-- The number `L` of rings: `ρ̄ = a + L h` is the first multiple of `h` with `ρ̄ ≥ s'` whose tail
bound is certified below `2^-47`, searched over `8 · 2^hExp` steps. -/
def findL (κ c : α) (g : GapGrid) (aN ξN sN : Int) : Nat :=
  findLLoop κ c g aN ξN sN (2 ^ (g.hExp + 3)) ((sN - aN) / hN g).toNat

/-- The corner sum of `Gu` for the bin `(σ, σ']` of the cell `x` and the ring `l`: the lenses
of the six edges are computed once and serve the eight corners. -/
def binIv (g : GapGrid) (x : Cell) (ξN : Int) (l i : Nat) : Ival α :=
  let E := g.epsExp
  let thr := g.thrExp
  let h := hN g
  let xl := edge g x.1 + (l : Int) * h
  let ρN := xl + 1
  let σN := edge g x.2.2 + (i : Int) * h
  let σ'N := edge g x.2.2 + ((i : Int) + 1) * h
  let τN := thrN g xl ξN σ'N
  let τv : Ival α := Ival.ofDyadic τN thr
  let ρv : Ival α := radIv E ρN
  let lens (n : Int) : Int × Ival α := (n, Lens.lensIv (radIv E n) τv ρv)
  let A0 := lens (edge g x.1)
  let A1 := lens (edge g (x.1 + 1))
  let B0 := lens (edge g x.2.1)
  let B1 := lens (edge g (x.2.1 + 1))
  let S0 := lens σN
  let S1 := lens σ'N
  cornerIv fun e0 e1 e2 =>
    let cA := if e0 then A1 else A0
    let R1 := selMax cA (if e1 then B1 else B0)
    let R2 := selMax R1 (if e2 then S1 else S0)
    guIv E thr ρN τN cA R1 R2

/-- The weight `π((l + h)² - l²)` of the ring starting at `xl = a + l h`. -/
def ringW (g : GapGrid) (xl : Int) : Ival α :=
  Lens.piIv.mul ((radIv g.epsExp (xl + hN g)).sqr.sub (radIv g.epsExp xl).sqr)

/-- **The enclosure of `N̄_ξ(C)`** of (8.14) with `L` rings, and the flag that `g > 0` is
certified. -/
def nbarIv (κ c : α) (g : GapGrid) (x : Cell) (ξN : Int) (L : Nat) : Ival α × Bool :=
  let h := hN g
  let aN := edge g x.1
  let fin := Ival.sum (fun l => (ringW g (aN + (l : Int) * h)).mul
    (Ival.sum (fun i => binIv g x ξN l i) 0 (nBins g))) 0 L
  let t := tailIv κ c g (aN + (L : Int) * h) ξN (edge g (x.2.2 + 1))
  (fin.add t.2, t.1.certPos)

/-- The contribution of the cell `x` at the level `ξ = ξN · 2^-E`: a lower bound of
`(P̲(C) - N̄_ξ(C)/2)₊` and whether it is certified positive. -/
def contrib (κ c : α) (g : GapGrid) (x : Cell) (ξN : Int) : (α × Bool) × Bool :=
  let P : Ival α := plowIv g x
  let L := findL κ c g (edge g x.1) ξN (edge g (x.2.2 + 1))
  let N := nbarIv κ c g x ξN L
  let v := (Ival.point P.lo).sub (N.1.mul halfIv)
  if N.2 && v.certPos then ((v.lo, true), true) else (Elem.zLo, false)

/-- The sum of lower bounds `acc + ∑ r` with `Elem.addLo`. -/
def loSum : List (α × Bool) → α × Bool → α × Bool
  | [], acc => acc
  | r :: rs, acc => loSum rs (Elem.addLo acc r)

/-- **One level**: a lower bound of `∑_C (P̲(C) - N̄_{ξ_j}(C)/2)₊` over the cells `cs`, and the
cells with a positive value. -/
def levelEval (κ c : α) (g : GapGrid) (j : Nat) (cs : List Cell) : (α × Bool) × List Cell :=
  let ξN : Int := xiNum g j
  let rs := cs.map fun x => (x, contrib κ c g x ξN)
  (loSum (rs.map fun r => r.2.1) Elem.zLo, (rs.filter fun r => r.2.2).map Prod.fst)

/-- The levels `j, …, j + n - 1`, each weighted with its step `ξ_j - ξ_{j-1}`. -/
def run (κ c : α) (g : GapGrid) : Nat → Nat → List Cell → α × Bool → α × Bool
  | 0, _, _, acc => acc
  | n + 1, j, cs, acc =>
    let r := levelEval κ c g j cs
    let d : α × Bool := Elem.cDn (stepAt g.epsExp g.levels j : Int) g.epsExp
    run κ c g n (j + 1) r.2 (Elem.addLo acc (Elem.mulLo d r.1))

/-- The lower bound that `levels` compares with `b`. -/
def levelsVal (κ c : α) (g : GapGrid) (j₀ j₁ : Nat) : α × Bool :=
  run κ c g (j₁ - j₀) j₀ (initCells α g) Elem.zLo

set_option linter.unusedVariables false in
/-- **The check of the sum (8.15)** on the levels `j₀ ≤ j < j₁` of `g` (0-based: level `j` is
`ξ_{j+1}` of (8.15)): `true` only if the part `∑_j (ξ_j - ξ_{j-1}) ∑_C (P̲(C) - N̄_{ξ_j}(C)/2)₊` of
(8.15) from these levels, over all cells of `g` and with the data of Proposition 8.24 at each
level, is at least `b`, at the constants `κ` and `c` and with directed rounding. Its meaning is
fixed by `TSPConstant.GapData_of_levels`. -/
def levels {α : Type} [DirArith α] (κ c : α) (g : GapGrid) (j₀ j₁ : Nat) (b : α) : Bool :=
  gridOk g && decide (j₀ ≤ j₁) && decide (j₁ ≤ nlev g) &&
    (let r := levelsVal κ c g j₀ j₁
     r.2 && Elem.leC b r.1)

/-- The monomorphic check that a shard evaluates: `levels` in `Fix 64` at `κ₀`, `c₀`. -/
def levelsFix64 (g : GapGrid) (j₀ j₁ : Nat) (b : Fix 64) : Bool :=
  levels kappa0Fix64 c0Fix64 g j₀ j₁ b

/-- The bound and flag that `levelsFix64 g j₀ j₁` compares with `b` (not frozen). -/
def levelsValFix64 (g : GapGrid) (j₀ j₁ : Nat) : Fix 64 × Bool :=
  levelsVal kappa0Fix64 c0Fix64 g j₀ j₁

/-- The cells of the sum (8.15) whose index in `allCells g` lies in `[i₀, i₁)` (not frozen). -/
def sliceCells (α : Type) [DirArith α] (g : GapGrid) (i₀ i₁ : Nat) : List Cell :=
  (((allCells g).drop i₀).take (i₁ - i₀)).filter (plowOk (α := α) g)

/-- The lower bound that `cellLevels` compares with `b` (not frozen). -/
def cellLevelsVal (κ c : α) (g : GapGrid) (i₀ i₁ j₀ j₁ : Nat) : α × Bool :=
  run κ c g (j₁ - j₀) j₀ (sliceCells α g i₀ i₁) Elem.zLo

/-- **The check of a block of (8.15)** (not frozen): `levels` restricted to the cells with index
in `[i₀, i₁)` of `allCells g`. Its meaning is fixed by `TSPConstant.GapData_of_cellLevels`; blocks
over disjoint cell ranges run as independent shards. -/
def cellLevels (κ c : α) (g : GapGrid) (i₀ i₁ j₀ j₁ : Nat) (b : α) : Bool :=
  gridOk g && decide (j₀ ≤ j₁) && decide (j₁ ≤ nlev g) &&
    (let r := cellLevelsVal κ c g i₀ i₁ j₀ j₁
     r.2 && Elem.leC b r.1)

/-- The monomorphic block check that a shard evaluates: `cellLevels` in `Fix 64` (not frozen). -/
def cellLevelsFix64 (g : GapGrid) (i₀ i₁ j₀ j₁ : Nat) (b : Fix 64) : Bool :=
  cellLevels kappa0Fix64 c0Fix64 g i₀ i₁ j₀ j₁ b

/-- The bound and flag that `cellLevelsFix64` compares with `b` (not frozen). -/
def cellLevelsValFix64 (g : GapGrid) (i₀ i₁ j₀ j₁ : Nat) : Fix 64 × Bool :=
  cellLevelsVal kappa0Fix64 c0Fix64 g i₀ i₁ j₀ j₁

/-- The number of cells of the grid, the end of the last cell range (not frozen). -/
def nCells (g : GapGrid) : Nat := g.nA * g.nB * g.nS

/-- `P^o(C)` of one cell in `Fix 64`, for regression tests (not frozen). -/
def plowFix64 (g : GapGrid) (x : Cell) : Ival (Fix 64) := plowIv g x

/-- `N̄_ξ(C)` of one cell at the level `j` in `Fix 64` with its `L`, for regression tests (not
frozen). -/
def nbarFix64 (g : GapGrid) (x : Cell) (j : Nat) : (Ival (Fix 64) × Bool) × Nat :=
  let ξN : Int := xiNum g j
  let L := findL kappa0Fix64 c0Fix64 g (edge g x.1) ξN (edge g (x.2.2 + 1))
  (nbarIv kappa0Fix64 c0Fix64 g x ξN L, L)

/-- The contribution of one cell at the level `j` in `Fix 64` (not frozen). -/
def contribFix64 (g : GapGrid) (x : Cell) (j : Nat) : (Fix 64 × Bool) × Bool :=
  contrib kappa0Fix64 c0Fix64 g x (xiNum g j)

/-- One level over given cells in `Fix 64` (not frozen). -/
def levelEvalFix64 (g : GapGrid) (j : Nat) (cs : List Cell) : (Fix 64 × Bool) × List Cell :=
  levelEval kappa0Fix64 c0Fix64 g j cs

/-- The cells of the sum in `Fix 64` (not frozen). -/
def initCellsFix64 (g : GapGrid) : List Cell := initCells (Fix 64) g

end Gap

end TSPCheck
