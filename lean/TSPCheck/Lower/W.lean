/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.Params
import TSPCheck.Gamma
import TSPCheck.Geom.Group4

/-!
# The check of `W` (Proposition 8.47)

Frozen grid structure and checker signatures (BLUEPRINT.md Section 5.6), owned by WP-N9. The grid
is that of the verified sum (8.32) (paper:2884-2886). A shard proves
`TSPCheck.W.rangeFix64 g k₀ k₁ ⟨m⟩ = true` by `native_decide`;
`TSPConstant.W_def_ge_of_ranges` (`TSPConstant/Cert/WSound.lean`) turns the shards of disjoint
ranges into `∑ bounds ≤ W_def kappa0 c0`. The signature of `W.range` and the body of
`W.rangeFix64` are frozen; WP-N9 wrote the body of `W.range`.

**Shard unit.** The index `t` of a range counts the coarse squares `Z_n(i, j)` of `v`,
`t = 2 n i + (j + n)` for `0 ≤ i < n`, `-n ≤ j < n`; a range `k₀ ≤ t < k₁` covers the cells
`(i, j, k, l)` of the set `𝓡` of Proposition 8.47 whose first square has an index in the range.
The index grows with `j`, whereas `Group4.keyLe` orders by `-j`, so a range that crosses from `i`
to `i + 1` is not a block of consecutive cells of `𝓡` in the order `keyLe`; disjoint ranges still
cover disjoint sets of cells. Counting by first squares lets a shard start without enumerating
the cells before it. Every first square of a cell of `𝓡` has `0 ≤ i ≤ (n - 1) / 2` and `j ≥ 0`,
so shards should be balanced by the number of fine cells, not by the width of the range.

**The sum.** For a cell `C ∈ 𝓡` (`Group4.isRep`) with `|Σ C| = Group4.mult`, the check adds a
lower bound of
`|Σ C| (π/4) (n q s)⁻⁴ ∑_τ IpBin 7 Ū_C r_{τ-1} r_τ ∑_{F ⊂ C} ν_F L_{F,τ}`,
where `IpBin 7 U a b = 2 ∫_a^b r⁶ e^{-r² U} dr` (`ipBinLo 7`, WP-N2b; this replaces the bound
`K` of Lemma 8.42, which it improves), `Ū_C` is the area bound of Lemma 8.44 (`areaHi`), `ν_F` the
count of Lemma 8.45 (`Group4.nu`) and `L_{F,τ}` the bound `(Δ̲ - M̂*)₊` of Lemma 8.43 (`fineL`)
at the levels `ς⁺ = -c/r_{τ-1}`, `ς⁻ = -c/r_τ`. Every operation rounds in the direction that
keeps the sum a lower bound, and every omitted term is nonnegative.

Departures from the paper's program (`cert/verified_g4j.py`), all of them sound for a lower
bound: a size interval or a fine cell gets the value `0` whenever a cheap test shows that its
bound is at most `0`, and no path of Lemma 8.43 (iv) is skipped; a candidate `k` of the farthest
point of `v` is dropped when `λ̄_{kv} ≤ λ̲_{lv}` for some `l ≠ k` (a shape with this property has
two equal distances or does not have `k` as farthest point; the shapes with two equal distances
form a null set, `volume_not_distinct6`); the area of the union of three disks is WP-N3b's
`union3Hi` (inclusion and exclusion with the triangle-plus-caps bound) with the centre reflected
into the upper half plane.
-/

namespace TSPCheck

/-- Grid of the sum (8.32): coarse squares of side `1/n`, fine squares of side `1/(n q)`,
sub-squares of side `1/(n q s)`, size edges `r_0 = r0` and `r_τ = r_{τ-1} · ratio` up to the first
edge at or above `rEnd`. The paper's grid has `n = 200`, `q = 2`, `s = 2`, `r0 = 0.08`,
`ratio = 1.015` and `rEnd = 2.5`, which gives 232 size intervals (paper:2885-2886). -/
structure WGrid where
  n : Nat
  q : Nat
  s : Nat
  r0 : Rat
  ratio : Rat
  rEnd : Rat
  deriving Repr, DecidableEq

namespace W

open DirArith Elem Group4

variable {α : Type} [DirArith α]

/-! ## Small containers -/

/-- Six numbers, one per pair of the four points `o, e₁, v, z` (indices `0, 1, 2, 3`), in the
order `01, 02, 03, 12, 13, 23`. -/
structure Six (β : Type) where
  e0 : β
  e1 : β
  e2 : β
  e3 : β
  e4 : β
  e5 : β

/-- The entry of a pair index. -/
@[inline] def Six.get {β : Type} (s : Six β) : Nat → β
  | 0 => s.e0
  | 1 => s.e1
  | 2 => s.e2
  | 3 => s.e3
  | 4 => s.e4
  | _ => s.e5

/-- All six flags are `true`. -/
@[inline] def Six.allOk (s : Six (α × Bool)) : Bool :=
  s.e0.2 && s.e1.2 && s.e2.2 && s.e3.2 && s.e4.2 && s.e5.2

/-- The twelve paths through the four points, as triples of pair indices. -/
def paths : List (Nat × Nat × Nat) :=
  [(1, 5, 4), (2, 5, 3), (0, 4, 5), (2, 4, 3), (0, 3, 5), (1, 3, 4), (0, 2, 5), (4, 2, 1),
    (0, 1, 5), (3, 1, 2), (1, 0, 4), (3, 0, 2)]

/-- For each point `x`, the six ordered pairs `(p, p')` of the other points, as the pair indices
of `{x, p}` and `{p, p'}` (the differences `w_{xp} - w_{pp'}` of the degree term). -/
def degPairs : Nat → List (Nat × Nat)
  | 0 => [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5)]
  | 1 => [(0, 1), (0, 2), (3, 1), (3, 5), (4, 2), (4, 5)]
  | 2 => [(1, 0), (1, 2), (3, 0), (3, 4), (5, 2), (5, 4)]
  | _ => [(2, 0), (2, 1), (4, 0), (4, 3), (5, 1), (5, 3)]

/-! ## Bound combinators -/

/-- `max (x, 0)` from a lower bound of `x`. -/
@[inline] def posLo (p : α × Bool) : α × Bool := if p.2 && nonneg p.1 then p else zLo

/-- `max (x, 0)` from an upper bound of `x`. -/
@[inline] def posHi (p : α × Bool) : α × Bool :=
  if nonneg p.1 then p else ((zHi : α × Bool).1, (zHi : α × Bool).2 && p.2 && nonpos p.1)

/-- The smaller of two numbers with flags; a lower bound of `x` if one of them is. -/
@[inline] def minLo2 (a b : α × Bool) : α × Bool :=
  if le a.1 b.1 then (a.1, a.2 && b.2 && isFin a.1 && isFin b.1)
  else (b.1, a.2 && b.2 && isFin a.1 && isFin b.1 && le b.1 a.1)

/-- The larger of two numbers with flags; an upper bound of `x` if one of them is. -/
@[inline] def maxHi2 (a b : α × Bool) : α × Bool :=
  if le a.1 b.1 then (b.1, a.2 && b.2 && isFin a.1 && isFin b.1)
  else (a.1, a.2 && b.2 && isFin a.1 && isFin b.1 && le b.1 a.1)

/-- The smallest of a list (flag `false` for the empty list). -/
def minLoL : List (α × Bool) → α × Bool
  | [] => (zLo.1, false)
  | [a] => a
  | a :: l => minLo2 a (minLoL l)

/-- The largest of the entries with flag `true` of the first component; flag `false` if no entry
has it. -/
def maxHiF : List (Bool × (α × Bool)) → Option (α × Bool) → α × Bool
  | [], none => (zHi.1, false)
  | [], some a => a
  | (f, a) :: l, acc =>
    if f then maxHiF l (some (match acc with | none => a | some b => maxHi2 b a))
    else maxHiF l acc

/-- The largest of a list of lower bounds (`maxLo` of WP-N2a). -/
def maxLoL : List (α × Bool) → α × Bool
  | [] => zLo
  | [a] => a
  | a :: l => maxLo a (maxLoL l)

/-- The bound `p` with the finiteness of its value added to its flag. -/
@[inline] def finF (p : α × Bool) : α × Bool := (p.1, p.2 && isFin p.1)

/-- Rounded-down sum of a list. -/
@[specialize] def sumLoL {β : Type} (f : β → α × Bool) : List β → α × Bool
  | [] => zLo
  | x :: l => addLo (f x) (sumLoL f l)

/-- Rounded-down sum of `f t` for `t₀ ≤ t < t₀ + k`. -/
@[specialize] def sumLoN (f : Nat → α × Bool) (t0 : Nat) : Nat → α × Bool
  | 0 => zLo
  | k + 1 => addLo (sumLoN f t0 k) (f (t0 + k))

/-! ## Distances and the numbers `a_e` on a cell (Lemma 8.43 (i), (ii)) -/

/-- Lower bound of `√I / N`. -/
@[inline] def lamLo (I N : Nat) : α × Bool := divNatLo (sqrtLo (cDn I 0)) N

/-- Upper bound of `√I / N`. -/
@[inline] def lamHi (I N : Nat) : α × Bool := divNatHi (sqrtHi (cUp I 0)) N

/-- Squared-distance bounds of the five distances of a cell `Z_N(X, Y) × Z_N(X', Y')` in units
`1/N²`, the upper ones cut at `N²` (Proposition 8.47 (i)); order `02, 12, 03, 13, 23`. -/
structure DI where
  l02 : Nat
  h02 : Nat
  l12 : Nat
  h12 : Nat
  l03 : Nat
  h03 : Nat
  l13 : Nat
  h13 : Nat
  l23 : Nat
  h23 : Nat

/-- The five intervals of a cell. -/
def dists (N : Nat) (X Y X' Y' : Int) : DI :=
  let c := fun h : Nat => min h (N * N)
  { l02 := boxLo X (X + 1) Y (Y + 1), h02 := c (boxHi X (X + 1) Y (Y + 1))
    l12 := boxLo (X - N) (X + 1 - N) Y (Y + 1), h12 := c (boxHi (X - N) (X + 1 - N) Y (Y + 1))
    l03 := boxLo X' (X' + 1) Y' (Y' + 1), h03 := c (boxHi X' (X' + 1) Y' (Y' + 1))
    l13 := boxLo (X' - N) (X' + 1 - N) Y' (Y' + 1),
    h13 := c (boxHi (X' - N) (X' + 1 - N) Y' (Y' + 1))
    l23 := boxLo (X - X' - 1) (X - X' + 1) (Y - Y' - 1) (Y - Y' + 1),
    h23 := c (boxHi (X - X' - 1) (X - X' + 1) (Y - Y' - 1) (Y - Y' + 1)) }

/-- Candidates for the farthest point of `v` (`o`, `e₁`, `z`) and of `z` (`o`, `e₁`, `v`): a
candidate is dropped when its upper bound is at most the lower bound of another distance. -/
structure Far where
  v0 : Bool
  v1 : Bool
  vz : Bool
  z0 : Bool
  z1 : Bool
  zv : Bool

/-- The candidates of a cell. -/
def far (D : DI) : Far :=
  { v0 := !(decide (D.h02 ≤ D.l12) || decide (D.h02 ≤ D.l23))
    v1 := !(decide (D.h12 ≤ D.l02) || decide (D.h12 ≤ D.l23))
    vz := !(decide (D.h23 ≤ D.l02) || decide (D.h23 ≤ D.l12))
    z0 := !(decide (D.h03 ≤ D.l13) || decide (D.h03 ≤ D.l23))
    z1 := !(decide (D.h13 ≤ D.l03) || decide (D.h13 ≤ D.l23))
    zv := !(decide (D.h23 ≤ D.l03) || decide (D.h23 ≤ D.l13)) }

/-- Lower and upper bounds of the brackets `κ(1 + λ_{kx}) - λ_{ix}` of `a_{ix}` (8.31): the own
bracket `κ - (1-κ) λ_{ix}` (`k = i`) and the brackets with the other unit point (`q`) and with
the other free point (`vz`). The upper bound uses the candidates `Fown`, `Foth`, `Fvz`. -/
def aUnit (κ : α) (dl dh ql qh vzl vzh : α × Bool) (Fown Foth Fvz : Bool) :
    (α × Bool) × (α × Bool) :=
  let K := chk κ
  let one := cDn 1 0
  let oneU := cUp 1 0
  let k1l := subLo one K
  let k1h := subHi oneU K
  let lo := maxLoL [subLo K (mulHi k1h dh), subLo (mulLo K (addLo one ql)) dh,
    subLo (mulLo K (addLo one vzl)) dh]
  let hi := maxHiF [(Fown, subHi K (mulLo k1l dl)), (Foth, subHi (mulHi K (addHi oneU qh)) dl),
    (Fvz, subHi (mulHi K (addHi oneU vzh)) dl)] none
  (lo, hi)

/-- Lower and upper bounds of `a_{vz} = κ (μ_v + μ_z) - λ_{vz}` from its nine brackets
`κ λ_{kv} + κ λ_{lz} - λ_{vz}` (8.31). -/
def aVZ (κ : α) (v0l v0h v1l v1h z0l z0h z1l z1h vzl vzh : α × Bool) (F : Far) :
    (α × Bool) × (α × Bool) :=
  let K := chk κ
  let one := cDn 1 0
  let oneU := cUp 1 0
  let k1l := subLo one K
  let k1h := subHi oneU K
  let tkl := subLo (addLo K K) oneU
  let tkh := subHi (addHi K K) one
  -- brackets with k = z, l = v: (2κ - 1) λ_vz
  let bzvLo := if nonneg tkl.1 && tkl.2 then mulLo tkl vzl else (tkl.1, false)
  let bzvHi := mulHi (posHi tkh) vzh
  -- k = z, l ∈ {o, e₁}: κ λ_{lz} - (1 - κ) λ_vz; k ∈ {o, e₁}, l = v: κ λ_{kv} - (1 - κ) λ_vz
  let side := fun (xl : α × Bool) => subLo (mulLo K xl) (mulHi k1h vzh)
  let sideH := fun (xh : α × Bool) => subHi (mulHi K xh) (mulLo k1l vzl)
  -- k ∈ {o, e₁}, l ∈ {o, e₁}: κ (λ_{kv} + λ_{lz}) - λ_vz
  let both := fun (xl yl : α × Bool) => subLo (mulLo K (addLo xl yl)) vzh
  let bothH := fun (xh yh : α × Bool) => subHi (mulHi K (addHi xh yh)) vzl
  let lo := maxLoL [bzvLo, side z0l, side z1l, side v0l, side v1l, both v0l z0l, both v0l z1l,
    both v1l z0l, both v1l z1l]
  let hi := maxHiF [(F.vz && F.zv, bzvHi), (F.vz && F.z0, sideH z0h), (F.vz && F.z1, sideH z1h),
    (F.v0 && F.zv, sideH v0h), (F.v1 && F.zv, sideH v1h), (F.v0 && F.z0, bothH v0h z0h),
    (F.v0 && F.z1, bothH v0h z1h), (F.v1 && F.z0, bothH v1h z0h), (F.v1 && F.z1, bothH v1h z1h)]
    none
  (lo, hi)

/-- Data of a fine cell: the count `ν`, bounds of the six numbers `a_e` and the candidates. -/
structure FineRec (α : Type) where
  nu : Nat
  alo : Six (α × Bool)
  ahi : Six (α × Bool)
  F : Far

/-- The bounds `a̲_e ≤ a_e ≤ ā_e` of a cell with the distance intervals `D` (grid `N`). -/
def aBounds (κ : α) (N : Nat) (D : DI) (F : Far) : Six (α × Bool) × Six (α × Bool) :=
  let v0l := lamLo D.l02 N
  let v0h := lamHi D.h02 N
  let v1l := lamLo D.l12 N
  let v1h := lamHi D.h12 N
  let z0l := lamLo D.l03 N
  let z0h := lamHi D.h03 N
  let z1l := lamLo D.l13 N
  let z1h := lamHi D.h13 N
  let vzl := lamLo D.l23 N
  let vzh := lamHi D.h23 N
  let K := chk κ
  let a01l := subLo (addLo K K) (cUp 1 0)
  let a01h := subHi (addHi K K) (cDn 1 0)
  let a02 := aUnit κ v0l v0h v1l v1h vzl vzh F.v0 F.v1 F.vz
  let a03 := aUnit κ z0l z0h z1l z1h vzl vzh F.z0 F.z1 F.zv
  let a12 := aUnit κ v1l v1h v0l v0h vzl vzh F.v1 F.v0 F.vz
  let a13 := aUnit κ z1l z1h z0l z0h vzl vzh F.z1 F.z0 F.zv
  let a23 := aVZ κ v0l v0h v1l v1h z0l z0h z1l z1h vzl vzh F
  (⟨a01l, a02.1, a03.1, a12.1, a13.1, a23.1⟩, ⟨a01h, a02.2, a03.2, a12.2, a13.2, a23.2⟩)

/-- The fine cell with the fine squares `(X, Y)`, `(X', Y')` (grid `N = n q`, `s` sub-squares per
side); `none` when `ν = 0` or a flag is `false`. -/
def fineRec (κ : α) (N s : Nat) (X Y X' Y' : Int) : Option (FineRec α) :=
  let m := nu N s X Y X' Y'
  if m = 0 then none
  else
    let D := dists N X Y X' Y'
    let F := far D
    let ab := aBounds κ N D F
    if ab.1.allOk && ab.2.allOk then some ⟨m, ab.1, ab.2, F⟩ else none

/-! ## The reduced term on a fine cell and a size interval (Lemma 8.43) -/

/-- Lower bound of `max_σ (∑_{e∈Q} w_e - ∑_S w_{σ(S)})` for the path `q` and the triples
`S₀ = {e₁, v, z}` (`b0`) and `S₁ = {o, v, z}` (`b1`), from lower bounds `wl` and upper bounds `wu`
of the excesses: a selected pair inside `Q` cancels a lower bound, one outside counts its upper
bound. -/
def pathY (wl wu : Six (α × Bool)) (b0 b1 : Bool) (q : Nat × Nat × Nat) : α × Bool :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2
  let sQ := addLo (addLo (wl.get a) (wl.get b)) (wl.get c)
  let inQ := fun e : Nat => e == a || e == b || e == c
  let cost0 := fun e : Nat => if inQ e then wl.get e else wu.get e
  let cost1 := fun e0 e : Nat => if inQ e && e != e0 then wl.get e else wu.get e
  match b0, b1 with
  | false, false => sQ
  | true, false => maxLoL ([3, 4, 5].map fun e => subLo sQ (cost0 e))
  | false, true => maxLoL ([1, 2, 5].map fun e => subLo sQ (cost0 e))
  | true, true => maxLoL ([3, 4, 5].flatMap fun e0 => [1, 2, 5].map fun e =>
      subLo sQ (addHi (cost0 e0) (cost1 e0 e)))

/-- Lower bound of `Δ'(G)` for the triples `T = (b0, b1)`: the minimum over the twelve paths. -/
def deltaT (wl wu : Six (α × Bool)) (b0 b1 : Bool) : α × Bool :=
  minLoL (paths.map (pathY wl wu b0 b1))

/-- Upper bound of the degree term `M*_x` of the point `x`. -/
def degHi (wl wu : Six (α × Bool)) (x : Nat) : α × Bool :=
  let m := (degPairs x).foldl (fun acc pq => minHi acc (subHi (wu.get pq.1) (wl.get pq.2)))
    (subHi (wu.get ((degPairs x).headD (0, 0)).1) (wl.get ((degPairs x).headD (0, 0)).2))
  divNatHi (posHi m) 2

/-- The sets of triples that the candidates allow: `(S₀ present, S₁ present)`, where `S₀` is
present when `o` is the farthest point of `v` or of `z`, and `S₁` when `e₁` is. -/
def tSets (F : Far) : List (Bool × Bool) :=
  [(F.vz && F.zv, (false, false)),
    ((F.v0 && F.zv) || (F.vz && F.z0) || (F.v0 && F.z0), (true, false)),
    ((F.v1 && F.zv) || (F.vz && F.z1) || (F.v1 && F.z1), (false, true)),
    ((F.v0 && F.z1) || (F.v1 && F.z0), (true, true))].filterMap
    fun p => if p.1 then some p.2 else none

/-- The number of pairs whose lower bound of `a_e` exceeds the level `sp`. -/
def posCount (R : FineRec α) (sp : α × Bool) : Nat :=
  (if le R.alo.e0.1 sp.1 then 0 else 1) + (if le R.alo.e1.1 sp.1 then 0 else 1) +
    (if le R.alo.e2.1 sp.1 then 0 else 1) + (if le R.alo.e3.1 sp.1 then 0 else 1) +
    (if le R.alo.e4.1 sp.1 then 0 else 1) + (if le R.alo.e5.1 sp.1 then 0 else 1)

/-- A lower bound `(Δ̲ - M̂*)₊` of `χ₄ / r` on the fine cell for the size interval with the levels
`sp ≥ -c/r` and `sm ≤ -c/r` (Lemma 8.43); `zLo` when a cheap test shows that it is `0`. -/
def fineL (R : FineRec α) (sp sm : α × Bool) : α × Bool :=
  -- fewer than three positive lower bounds of the excess: some path has the sum 0
  if posCount R sp < 3 then zLo
  else
    let wlf := fun p : α × Bool => posLo (subLo p sp)
    let whf := fun p : α × Bool => posHi (subHi p sm)
    let wl : Six (α × Bool) := ⟨wlf R.alo.e0, wlf R.alo.e1, wlf R.alo.e2, wlf R.alo.e3,
      wlf R.alo.e4, wlf R.alo.e5⟩
    let wu : Six (α × Bool) := ⟨whf R.ahi.e0, whf R.ahi.e1, whf R.ahi.e2, whf R.ahi.e3,
      whf R.ahi.e4, whf R.ahi.e5⟩
    if wl.allOk && wu.allOk then
      let M := addHi (addHi (degHi wl wu 0) (degHi wl wu 1)) (addHi (degHi wl wu 2)
        (degHi wl wu 3))
      -- the plain path sums bound Δ̲ from above
      let P := minLoL (paths.map fun q => addLo (addLo (wl.get q.1) (wl.get q.2.1))
        (wl.get q.2.2))
      if le P.1 M.1 then zLo
      else
        let D := minLoL ((tSets R.F).map fun t => deltaT wl wu t.1 t.2)
        let L := subLo D M
        if L.2 then L else zLo
    else zLo

/-! ## The area bound on a coarse cell (Lemma 8.44) -/

/-- Enclosure of `t / N`. -/
@[inline] def coordIv (t : Int) (N : Nat) : Ival α := Ival.div (Ival.ofInt t) (Ival.ofNat N)

/-- A machine centre `ĉ` of the interval `[t/N, (t+1)/N]` and an upper bound of
`max (|t/N - ĉ|, |(t+1)/N - ĉ|)`. -/
def centre (t : Int) (N : Nat) : α × (α × Bool) :=
  let cc := (Ival.div (Ival.ofInt (2 * t + 1)) (Ival.ofNat (2 * N))).lo
  let p := Ival.point cc
  let d := (((coordIv t N).sub p).abs.max ((coordIv (t + 1) N).sub p).abs)
  (cc, (d.hi, d.ok))

/-- Upper bound of `|B(o,1) ∪ B(e₁,1) ∪ B((cx, cy), R)|`, with the centre reflected into the upper
half plane. -/
@[inline] def u3Hi (cx cy R : α) : α × Bool :=
  let o : α := ofDyadicUp 1 0
  let cy' := if nonneg cy then cy else neg cy
  withFlag (isFin o && isFin cy) (Union3.union3Hi cx cy' o o R)

/-- **Upper bound `Ū_C` of `U₄` on the coarse cell `Z_n(i, j) × Z_n(k, l)`** (Lemma 8.44): the
smallest of the three bounds of the lemma, with `μ̄_v`, `μ̄_z` from the distance intervals of the
coarse cell and the disks `B̂_v = B(v̂, μ̄_v + δ)`, `B̂_z = B(ẑ, μ̄_z + δ')`. -/
def areaHi (n : Nat) (C : Idx) : α × Bool :=
  let i := C.1
  let j := C.2.1
  let k := C.2.2.1
  let l := C.2.2.2
  let D := dists n i j k l
  let vx := centre i n
  let vy := centre j n
  let zx := centre k n
  let zy := centre l n
  let dv := sqrtHi (addHi (mulHi vx.2 vx.2) (mulHi vy.2 vy.2))
  let dz := sqrtHi (addHi (mulHi zx.2 zx.2) (mulHi zy.2 zy.2))
  let mv := maxHi2 (lamHi D.h02 n) (maxHi2 (lamHi D.h12 n) (lamHi D.h23 n))
  let mz := maxHi2 (lamHi D.h03 n) (maxHi2 (lamHi D.h13 n) (lamHi D.h23 n))
  let Rv := addHi mv dv
  let Rz := addHi mz dz
  let Uv := u3Hi vx.1 vy.1 Rv.1
  let Uz := u3Hi zx.1 zy.1 Rz.1
  let px := Ival.point vx.1
  let py := Ival.point vy.1
  let qx := Ival.point zx.1
  let qy := Ival.point zy.1
  let o : Ival α := Ival.zero
  let e : Ival α := Ival.one
  let dHi := fun (I : Ival α) => (I.hi, I.ok)
  let one := cDn 1 0
  let lv := maxLoL [Lens.lensLo (chk Rv.1) one (dHi (Union3.distIv px py o o)),
    Lens.lensLo (chk Rv.1) one (dHi (Union3.distIv px py e o)),
    Lens.lensLo (chk Rv.1) (chk Rz.1) (dHi (Union3.distIv px py qx qy))]
  let lz := maxLoL [Lens.lensLo (chk Rz.1) one (dHi (Union3.distIv qx qy o o)),
    Lens.lensLo (chk Rz.1) one (dHi (Union3.distIv qx qy e o)),
    Lens.lensLo (chk Rz.1) (chk Rv.1) (dHi (Union3.distIv px py qx qy))]
  let U2lo := subLo (addLo piLo piLo) (Lens.lensHi (cUp 1 0) (cUp 1 0) (cDn 1 0))
  let A1 := subHi (addHi Uv (Union3.diskHi Rz.1)) lz
  let A2 := subHi (addHi Uz (Union3.diskHi Rv.1)) lv
  let A3 := subHi (addHi Uv Uz) U2lo
  let ok := Rv.2 && Rz.2 && Elem.nonneg Rv.1 && Elem.nonneg Rz.1
  withFlag ok (minHi A1 (minHi A2 A3))

/-! ## The sum -/

/-- A size interval `[lo, hi]` with an upper bound `sp` of `-c/lo` and a lower bound `sm` of
`-c/hi`. -/
structure Bin (α : Type) where
  lo : α
  hi : α
  sp : α × Bool
  sm : α × Bool

/-- The size intervals from the edge `e` on: `e' = e · ratio` rounded down, up to the first edge
at or above `rEnd` (at most `fuel` intervals). -/
def mkBins (c ratio rEnd : α) : Nat → α → List (Bin α)
  | 0, _ => []
  | f + 1, e =>
    if le rEnd e then []
    else
      let e' := mulDn e ratio
      ⟨e, e', divHi (chk (neg c)) (chk e), divLo (chk (neg c)) (chk e')⟩ :: mkBins c ratio rEnd f e'

/-- The edges are increasing. -/
def binsOk : List (Bin α) → Bool
  | [] => true
  | b :: l => leC b.lo b.hi && binsOk l

/-- The records of the fine cells `(q i + a, q j + b) × (q k + a₂, q l + b₂)` of the coarse cell
`C = (i, j, k, l)` with `ν > 0`. -/
def fineRecs (κ : α) (g : WGrid) (C : Idx) : List (FineRec α) :=
  let q := g.q
  (List.range q).flatMap fun a : Nat => (List.range q).flatMap fun b : Nat =>
    (List.range q).flatMap fun a2 : Nat => (List.range q).filterMap fun b2 : Nat =>
      fineRec κ (g.n * q) g.s (q * C.1 + a) (q * C.2.1 + b) (q * C.2.2.1 + a2)
        (q * C.2.2.2 + b2)

/-- The value of the coarse cell `C` without the factor `|Σ C| (π/4) (n q s)⁻⁴`:
`∑_τ IpBin 7 Ū r_{τ-1} r_τ ∑_F ν_F L_{F,τ}`, rounded down. -/
def cellSum (κ : α) (g : WGrid) (bins : List (Bin α)) (C : Idx) : α × Bool :=
  let recs : List (FineRec α) := fineRecs κ g C
  if recs.isEmpty then zLo
  else
    let U := areaHi g.n C
    sumLoL (fun bn : Bin α =>
      let S := sumLoL (fun R : FineRec α => mulLo (cDn R.nu 0) (finF (fineL R bn.sp bn.sm))) recs
      if Elem.nonpos S.1 then zLo
      else mulLo S (finF (Gamma.ipBinLo 7 U (chk bn.lo) (chk bn.hi)))) bins

/-- The coarse squares `Z_n(k, l)` with `0 ≤ k < n`, `-n ≤ l < n` that can meet the lens. -/
@[inline] def nearLens (n : Nat) (k l : Int) : Bool :=
  decide (boxLo k (k + 1) l (l + 1) ≤ n * n) &&
    decide (boxLo (k - n) (k + 1 - n) l (l + 1) ≤ n * n)

/-- Two coarse squares have points within distance `1`. -/
@[inline] def nearPair (n : Nat) (i j k l : Int) : Bool :=
  decide (boxLo (i - k - 1) (i - k + 1) (j - l - 1) (j - l + 1) < n * n)

/-- The contribution of the cells of `𝓡` whose first square has the index `t`. -/
def vsquare (κ : α) (g : WGrid) (bins : List (Bin α)) (t : Nat) : α × Bool :=
  let n := g.n
  let i : Int := (t / (2 * n) : Nat)
  let j : Int := ((t % (2 * n) : Nat) : Int) - n
  if decide (i < n) && nearLens n i j then
    sumLoN (fun u =>
      let k : Int := (u / (2 * n) : Nat)
      let l : Int := ((u % (2 * n) : Nat) : Int) - n
      let C : Idx := (i, j, k, l)
      if nearLens n k l && nearPair n i j k l && isRep n C then
        mulLo (cDn (mult n C) 0) (cellSum κ g bins C)
      else zLo) 0 (2 * n * n)
  else zLo

/-- The size intervals of the grid. -/
def bins (c : α) (g : WGrid) : List (Bin α) :=
  mkBins c (Ival.ofRat g.ratio).lo (Ival.ofRat g.rEnd).hi 100000 (Ival.ofRat g.r0).lo

/-- **The check of Proposition 8.47** on the coarse cells `k₀ ≤ k < k₁` of `𝓡`: `true` only if the
part of the sum (8.32) from these cells, with all their fine cells and size intervals, is at least
`b`, at the constants `κ` and `c` and with directed rounding. Its meaning is fixed by
`TSPConstant.W_def_ge_of_ranges`; the module docstring gives the unit of the range. -/
def range {α : Type} [DirArith α] (κ c : α) (g : WGrid) (k₀ k₁ : Nat) (b : α) : Bool :=
  let bs := bins c g
  let N4 := (g.n * g.q * g.s) ^ 4
  let tot := sumLoN (vsquare κ g bs) k₀ (k₁ - k₀)
  let v := divNatLo (divNatLo (mulLo piHalfLo tot) 2) N4
  decide (0 < g.n) && decide (0 < g.q) && decide (0 < g.s) && isFin κ && isFin c &&
    Elem.pos (Ival.ofRat g.r0 : Ival α).lo && binsOk bs && v.2 && leC b v.1

/-- The monomorphic check that a shard evaluates: `range` in `Fix 64` at `κ₀`, `c₀`. -/
def rangeFix64 (g : WGrid) (k₀ k₁ : Nat) (b : Fix 64) : Bool :=
  range kappa0Fix64 c0Fix64 g k₀ k₁ b

end W

end TSPCheck
