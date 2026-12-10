/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Geom.Union4
import TSPCheck.Gamma
import TSPCheck.Lower.Params

/-!
# The check of `M̄`: cells, pairs of squares and ranges

Helper module of WP-N8 (written by WP-N8b) for the body of `TSPCheck.Mbar.range`
(`TSPCheck/Lower/Mbar.lean`): the sum (8.23) of Proposition 8.32 (`prop:Mcells`,
paper:2310-2383) on the grid of paper:2387-2400, as the paper's program `cert/verified_deg.py`
(`M_lower`, `pair_cell_value`, `level_radii`, `cell_bounds`, `cell_event`) computes it, with
directed rounding over every instance of `TSPCheck.DirArith`.

* `squares g`: the squares `Z` of side `h = 2^-hExp` in the closed upper half-plane with
  `μ_Z > 0`, where `μ_Z` is `(h 2^-subExp)²` times the number of sub-squares whose farthest corner
  lies in the closed unit disk (exact integer test), in the order of `iy`, then `ix`;
* `geo`: the bounds of items (i), (ii) over a pair of squares, with Lemma 8.31 (`lem:Mgrad`,
  `gradBound`) for `θ`;
* `radii`: the radii and limits of items (iii)-(v) at the level `l` and the bin `b`, with
  `τ̄_b = 2 b ϑ = -c/(κ D_b)` exactly;
* `cellVal`: the lower bound of `Ψ` (paper:2324-2333): the areas `P(J)`, `Q(J)` of the
  intersections of the disks (`Union4.interIv`), `N(J) = P(J) - Q(J)`, the Venn atoms and
  `U_ε = π + ∑ ± N(J)`, the bins `I_{2|m|+7}` by WP-N2b's `ipBinSeqOptLo`, `ipBinSeqOptHi`, and
  the sums over the counts `m` (`phiRec`);
* `pairVal`, `rangeSum`, `rangeVal`: the sums over levels and bins, over the pairs of a class
  (one pair per class of Proposition 8.32 times the size of its class, as `M_lower` does), and
  over a range of first squares.

The loops stop early where the paper's program stops (a cell with status `0`); skipping a cell is
always sound, because every cell contributes a nonnegative term.
-/

namespace TSPCheck

namespace Mbar


open DirArith Union4

variable {α : Type} [DirArith α]

/-- The grid parameters of `TSPCheck.MbarGrid` (the module `TSPCheck/Lower/Mbar.lean` imports this
one, so the frozen structure is not available here). -/
structure Cfg where
  hExp : Nat
  subExp : Nat
  width : Rat
  nLevels : Nat
  theta : Rat
  nBins : Nat

/-! ## Squares -/

/-- The number of the `2^subExp × 2^subExp` sub-squares of the square `[ix h, (ix+1) h] ×
[iy h, (iy+1) h]` (`h = 2^-hExp`, `iy ≥ 0`) whose corner farthest from the origin lies in the
closed unit disk (exact integer test). -/
def subCount (hExp subExp : Nat) (ix : Int) (iy : Nat) : Nat :=
  let s := 2 ^ subExp
  let N : Int := 2 ^ (hExp + subExp)
  (List.range s).foldl (fun acc (a : Nat) => (List.range s).foldl (fun acc (b : Nat) =>
      let u0 : Int := ix * s + a
      let fx : Int := max u0.natAbs (u0 + 1).natAbs
      let ty : Int := iy * s + b + 1
      if fx * fx + ty * ty ≤ N * N then acc + 1 else acc) acc) 0

/-- The squares of the upper half-plane with `μ_Z > 0`, as `(ix, iy, count)`, in the order of
`iy`, then `ix` (the first squares of the check). -/
def squares (g : Cfg) : List (Int × Nat × Nat) :=
  let n := 2 ^ g.hExp
  (List.range n).flatMap fun (iy : Nat) => (List.range (2 * n)).filterMap fun (t : Nat) =>
    let ix : Int := (t : Int) - n
    let c := subCount g.hExp g.subExp ix iy
    if c == 0 then none else some (ix, iy, c)

/-! ## Geometry of a pair of squares -/

/-- Bounds over the cell of a pair of squares (paper:2312-2322, items (i), (ii)): `rh j ≥ |ξ_j|`,
`rl j ≤ |ξ_j|`, `ll i j ≤ |ξ_i - ξ_j| ≤ lh i j`, `th j ≤ θ_j`; `dl j` is `δ_j`. -/
structure Geo (α : Type) where
  dl : Nat → α
  rh : Nat → α
  rl : Nat → α
  ll : Nat → Nat → α
  lh : Nat → Nat → α
  th : Nat → α
  ok : Bool

/-- The sites `a 0 = a₁`, `a 1 = a₂`, `a 2 = (1, 0)` as point enclosures. -/
def siteX (a1x a2x : α) : Nat → α
  | 0 => a1x
  | 1 => a2x
  | _ => ofDyadicDn 1 0

def siteY (a1y a2y : α) : Nat → α
  | 0 => a1y
  | 1 => a2y
  | _ => zeroDn

/-- Lemma 8.31 (`lem:Mgrad`): a lower bound of `|ξ_i - ξ_j| - |ξ_i|` from the centres, or `none`
when a hypothesis is not confirmed. -/
def gradBound (aix aiy ajx ajy di dj : α) : Option (Ival α) :=
  let ex := (pt aix).sub (pt ajx)
  let ey := (pt aiy).sub (pt ajy)
  let lij := (ex.sqr.add ey.sqr).sqrt
  let li := ((pt aix).sqr.add (pt aiy).sqr).sqrt
  let dsum := (pt di).add (pt dj)
  if ((pt di).sub li).neg.certPos && (dsum.sub lij).neg.certPos then
    let e1x := ex.div lij
    let e1y := ey.div lij
    let e2x := (pt aix).div li
    let e2y := (pt aiy).div li
    let nrm := ((e1x.sub e2x).sqr.add (e1y.sub e2y).sqr).sqrt
    let sq2 := (Ival.ofNat 2).sqrt
    let chi := nrm.add (sq2.mul ((dsum.div lij).add ((pt di).div li)))
    let G := Ival.min chi (Ival.ofNat 2)
    some (((lij.sub li).sub (pt dj)).sub ((pt di).mul G))
  else none

/-- The bounds of a pair of squares with centres `a₁`, `a₂` (exact) and `δ`. -/
def geo (a1x a1y a2x a2y δ : α) : Geo α :=
  let ax := siteX a1x a2x
  let ay := siteY a1y a2y
  let dl : Nat → α := fun j => if j == 2 then zeroDn else δ
  let nrm := fun j => ((pt (ax j)).sqr.add (pt (ay j)).sqr).sqrt
  let dist := fun i j =>
    (((pt (ax i)).sub (pt (ax j))).sqr.add ((pt (ay i)).sub (pt (ay j))).sqr).sqrt
  let rhI := fun j => if j == 2 then Ival.one else (nrm j).add (pt δ)
  let rlI := fun j => if j == 2 then Ival.one else Ival.max Ival.zero ((nrm j).sub (pt δ))
  let llI := fun i j => Ival.max Ival.zero (((dist i j).sub (pt (dl i))).sub (pt (dl j)))
  let lhI := fun i j => ((dist i j).add (pt (dl i))).add (pt (dl j))
  let thij := fun i j =>
    let b := (llI i j).sub (rhI i)
    if i == 2 then b
    else match gradBound (ax i) (ay i) (ax j) (ay j) (dl i) (dl j) with
      | some g => if g.ok && le b.lo g.lo then g else b
      | none => b
  let thI := fun j =>
    let i1 := (j + 1) % 3
    let i2 := (j + 2) % 3
    Ival.min (thij i1 j) (thij i2 j)
  let ok := (List.range 3).all (fun j => (rhI j).ok && (rlI j).ok && (thI j).ok) &&
    (List.range 3).all (fun i => (List.range 3).all fun j =>
      i == j || ((llI i j).ok && (lhI i j).ok))
  ⟨dl, fun j => (rhI j).hi, fun j => (rlI j).lo, fun i j => (llI i j).lo, fun i j => (lhI i j).hi,
    fun j => (thI j).lo, ok⟩

/-! ## Radii and counts of a cell -/

/-- The radii and limits of a cell (paper:2316-2323, items (iii)-(v)). -/
structure Rad (α : Type) where
  pres : Nat → Bool
  rlo : Nat → α
  rup : Nat → α
  kl : Nat → Int
  ku : Nat → Int

/-- The status of a cell: `0` empty for this and all larger shifts, `1` not usable, `2` usable,
with its radii. `s2` encloses `2 η_l + τ̄_b`, `z2` encloses `2 η_l`. -/
def radii (κ : α) (G : Geo α) (s2 z2 : Ival α) : Nat × Rad α :=
  let sj := fun j => (s2.add ((pt (G.rh j)).div (pt κ))).sub Ival.one
  let pres := fun j => !(isNonpos (sj j).hi)
  let rloI := fun j => (sj j).add (pt (G.dl j))
  let rlo := fun j => if pres j then (rloI j).hi else ofDyadicDn (-1) 0
  let rupI := fun j => ((Ival.one.add ((pt (G.th j)).div (pt κ))).sub z2).sub (pt (G.dl j))
  let rup := fun j => (rupI j).lo
  -- a point counts unless its lower bound is certified above the lower radius
  let far := fun (b r : α) => ((pt b).sub (pt r)).certPos
  let cntL := fun j =>
    if pres j then
      (if far (G.rl j) (rlo j) then 0 else 1) +
        (if far (G.ll ((j + 1) % 3) j) (rlo j) then 0 else 1) +
        (if far (G.ll ((j + 2) % 3) j) (rlo j) then 0 else 1)
    else 0
  let cntU := fun j =>
    (if leFin (G.rh j) (rup j) then 1 else 0) +
      (if leFin (G.lh ((j + 1) % 3) j) (rup j) then 1 else 0) +
      (if leFin (G.lh ((j + 2) % 3) j) (rup j) then 1 else 0)
  let kl : Nat → Int := fun j => 2 - (cntL j : Int)
  let ku : Nat → Int := fun j => 2 - (cntU j : Int)
  let R : Rad α := ⟨pres, rlo, rup, kl, ku⟩
  let okj := fun j => (sj j).ok && (rupI j).ok && isPos (rup j) &&
    (!(pres j) || ((rloI j).ok && isPos (rlo j) && leFin (rlo j) (rup j))) &&
    decide (0 ≤ kl j)
  if (List.range 3).all okj then
    (if (List.range 3).all (fun j => decide (ku j ≤ kl j)) then 2 else 1, R)
  else (0, R)

/-! ## The value of a cell -/

/-- The seven atoms: memberships in the sites `0, 1, 2`. -/
def atomMasks : List (Bool × Bool × Bool) :=
  [(true, false, false), (false, true, false), (false, false, true), (true, true, false),
    (true, false, true), (false, true, true), (true, true, true)]

/-- `∑_m ∏ α^m/m! G_{|m|}` over the counts within the capacities (lower or upper bounds). -/
def phiRec (lower : Bool) (G : List (α × Bool)) :
    List ((Bool × Bool × Bool) × (α × Bool)) → Int → Int → Int → Nat → α × Bool → α × Bool
  | [], _, _, _, cnt, prod =>
    let g := G.getD cnt (zeroDn, false)
    if lower then Elem.mulLo prod g else Elem.mulHi prod g
  | (msk, a) :: rest, c1, c2, c3, cnt, prod =>
    let fits := fun (x : Int) => (!msk.1 || decide (x ≤ c1)) && (!msk.2.1 || decide (x ≤ c2)) &&
      (!msk.2.2 || decide (x ≤ c3))
    let sub := fun (x : Int) (c : Int) (b : Bool) => if b then c - x else c
    let t0 := phiRec lower G rest c1 c2 c3 cnt prod
    let t1 := if fits 1 then
        phiRec lower G rest (sub 1 c1 msk.1) (sub 1 c2 msk.2.1) (sub 1 c3 msk.2.2) (cnt + 1)
          (if lower then Elem.mulLo prod a else Elem.mulHi prod a)
      else (zeroDn, true)
    let t2 := if fits 2 then
        let a2 := if lower then Elem.divNatLo (Elem.mulLo a a) 2
          else Elem.divNatHi (Elem.mulHi a a) 2
        phiRec lower G rest (sub 2 c1 msk.1) (sub 2 c2 msk.2.1) (sub 2 c3 msk.2.2) (cnt + 2)
          (if lower then Elem.mulLo prod a2 else Elem.mulHi prod a2)
      else (zeroDn, true)
    if lower then Elem.addLo t0 (Elem.addLo t1 t2) else Elem.addHi t0 (Elem.addHi t1 t2)

/-- The code `∑_{j ∈ J} (1 + e_j) 3^j` of the intersection of the disks of the sites `J` chosen by
`e` (`1` lower, `2` upper). -/
def code (e : Nat) (J : List Nat) : Nat :=
  J.foldl (fun acc j => acc + (1 + (e >>> j) % 2) * 3 ^ j) 0

/-- The disks of a code (`none` when a lower disk is absent). -/
def codeDisks (L U : Nat → Dk α) (pres : Nat → Bool) (c : Nat) : Option (List (Dk α)) :=
  (List.range 3).foldl (fun acc j =>
    match acc with
    | none => none
    | some ds =>
      let t := (c / 3 ^ j) % 3
      if t == 0 then some ds
      else if t == 1 then (if pres j then some (ds ++ [L j]) else none)
      else some (ds ++ [U j])) (some [])

/-- The enclosures `P(c) = |⋂ X|` and `Q(c) = |B(o,1) ∩ ⋂ X|` for the codes `c < 27`. -/
def interTables (L U : Nat → Dk α) (pres : Nat → Bool) : List (Ival α × Ival α) :=
  (List.range 27).map fun c =>
    match codeDisks L U pres c with
    | none => (Ival.zero, Ival.zero)
    | some [] => (Ival.zero, Ival.zero)
    | some ds => (interIv ds, interIv (⟨zeroDn, zeroDn, ofDyadicDn 1 0⟩ :: ds))

/-- `N(J) = P - Q` for the sites `J` and the pattern `e`. -/
def nIv (T : List (Ival α × Ival α)) (e : Nat) (J : List Nat) : Ival α :=
  let pq := T.getD (code e J) (Ival.zero, Ival.zero)
  pq.1.sub pq.2

/-- The value of a usable cell: the signed sum of `Ψ` (paper:2324-2333), a lower bound. -/
def cellVal (a1x a1y a2x a2y : α) (R : Rad α) (dlo : Ival α) (dhi : Option (Ival α)) :
    α × Bool :=
  let L := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩ : Dk α)
  let U := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rup j⟩ : Dk α)
  let T := interTables L U R.pres
  let term := fun (e : Nat) =>
    let lim := fun j => if (e >>> j) % 2 == 1 then R.ku j else R.kl j
    let lower := (e % 2 + (e >>> 1) % 2 + (e >>> 2) % 2) % 2 == 0
    if decide (lim 0 < 0) || decide (lim 1 < 0) || decide (lim 2 < 0) then
      ((zeroDn : α), true)
    else
      let n1 := nIv T e [0]
      let n2 := nIv T e [1]
      let n3 := nIv T e [2]
      let n12 := nIv T e [0, 1]
      let n13 := nIv T e [0, 2]
      let n23 := nIv T e [1, 2]
      let n123 := nIv T e [0, 1, 2]
      let al : List (Ival α) := [((n1.sub n12).sub n13).add n123, ((n2.sub n12).sub n23).add n123,
        ((n3.sub n13).sub n23).add n123, n12.sub n123, n13.sub n123, n23.sub n123, n123]
      let Uv := ((((((Lens.piIv.add n1).add n2).add n3).sub n12).sub n13).sub n23).add n123
      let bnd := fun (I : Ival α) => if lower then Elem.maxLo (I.lo, I.ok) Elem.zLo
        else (I.hi, I.ok)
      let atoms := List.zip atomMasks (al.map bnd)
      let Gs := if lower then
          Gamma.ipBinSeqOptLo 7 6 (Uv.hi, Uv.ok) (dlo.hi, dlo.ok) (dhi.map fun D => (D.lo, D.ok))
        else Gamma.ipBinSeqOptHi 7 6 (Uv.lo, Uv.ok) (dlo.lo, dlo.ok) (dhi.map fun D => (D.hi, D.ok))
      phiRec lower Gs atoms (lim 0) (lim 1) (lim 2) 0
        (if lower then Elem.cDn 1 0 else Elem.cUp 1 0)
  let pos := (List.range 8).foldl (fun acc e =>
    if (e % 2 + (e >>> 1) % 2 + (e >>> 2) % 2) % 2 == 0 then Elem.addLo acc (term e) else acc)
    Elem.zLo
  let neg := (List.range 8).foldl (fun acc e =>
    if (e % 2 + (e >>> 1) % 2 + (e >>> 2) % 2) % 2 == 1 then Elem.addHi acc (term e) else acc)
    Elem.zHi
  Elem.subLo pos neg

/-! ## The sum over a pair of squares -/

/-- The bin edge `D_b = -c/(2 κ b ϑ)` (`b ≥ 1`). -/
def binEdge (κ c : α) (θ : Rat) (b : Nat) : Ival α :=
  (pt c).neg.div (((Ival.ofNat 2).mul (pt κ)).mul ((Ival.ofNat b).mul (Ival.ofRat θ)))

/-- The bins `b, b+1, …` of one level (at most `f` bins): the sum of `w Ψ`. -/
def binLoop (κ c : α) (g : Cfg) (a1x a1y a2x a2y : α) (G : Geo α) (l : Nat) (w : Ival α) :
    Nat → Nat → α × Bool → (α × Bool) × Bool
  | 0, _, acc => (acc, false)
  | f + 1, b, acc =>
    let z2 := (Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)
    let s2 := z2.add ((Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta))
    let st := radii κ G s2 z2
    if st.1 == 0 then (acc, b == 1)
    else if st.1 == 1 then binLoop κ c g a1x a1y a2x a2y G l w f (b + 1) acc
    else
      let dlo := binEdge κ c g.theta b
      let dhi := if b == 1 then none else some (binEdge κ c g.theta (b - 1))
      let v := cellVal a1x a1y a2x a2y st.2 dlo dhi
      let acc' := if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo (w.lo, w.ok) v) else acc
      binLoop κ c g a1x a1y a2x a2y G l w f (b + 1) acc'

/-- The levels `l, l+1, …, nLevels`. -/
def levelLoop (κ c : α) (g : Cfg) (a1x a1y a2x a2y : α) (G : Geo α) :
    Nat → Nat → α × Bool → α × Bool
  | 0, _, acc => acc
  | f + 1, l, acc =>
    let r := binLoop κ c g a1x a1y a2x a2y G l (Ival.ofRat g.width) g.nBins 1 acc
    if r.2 then r.1 else levelLoop κ c g a1x a1y a2x a2y G f (l + 1) r.1

/-- The sum `∑_l (η_l - η_{l-1}) ∑_b Ψ` of a pair of squares (paper:2334-2336). -/
def pairVal (κ c : α) (g : Cfg) (ixa : Int) (iya : Nat) (ixb iyb : Int) : α × Bool :=
  let k := g.hExp + 1
  let a1x : α := ofDyadicDn (2 * ixa + 1) k
  let a1y : α := ofDyadicDn (2 * (iya : Int) + 1) k
  let a2x : α := ofDyadicDn (2 * ixb + 1) k
  let a2y : α := ofDyadicDn (2 * iyb + 1) k
  let δI : Ival α := (Ival.ofDyadic 1 (g.hExp + 1)).mul (Ival.ofNat 2).sqrt
  let δ := δI.hi
  -- the centres, `1` and `0` are exact, `δ ≥ h/√2`, and the grid has `ϑ > 0`, `width > 0`
  let exact := leFin (ofDyadicUp (2 * ixa + 1) k) a1x &&
    leFin (ofDyadicUp (2 * (iya : Int) + 1) k) a1y && leFin (ofDyadicUp (2 * ixb + 1) k) a2x &&
    leFin (ofDyadicUp (2 * iyb + 1) k) a2y && leFin (ofDyadicUp 1 0) (ofDyadicDn 1 0 : α) &&
    leFin (zeroUp : α) zeroDn && δI.ok && decide (0 < g.theta) && decide (0 < g.width)
  let G := geo a1x a1y a2x a2y δ
  if exact && G.ok then levelLoop κ c g a1x a1y a2x a2y G g.nLevels 1 Elem.zLo
  else Elem.zLo

/-- The sum over the first squares `k₀ ≤ k < k₁` of `μ_{Z₁} μ_{Z₂}` times the size of the class
times the value of the pair (without the factor `πκ/2`). -/
def rangeSum (κ c : α) (g : Cfg) (k₀ k₁ : Nat) : α × Bool :=
  let sq := squares g
  let u := 2 * (g.hExp + g.subExp)
  (List.range (k₁ - k₀)).foldl (fun acc t =>
    match sq.drop (k₀ + t) with
    | [] => acc
    | (ixa, iya, ca) :: rest =>
      let one := fun (ib : Nat) (ixb : Int) (iyb : Nat) (cb : Nat) (acc : α × Bool) =>
        [false, true].foldl (fun acc sgn =>
          let iyb' : Int := if sgn then -(iyb : Int) - 1 else iyb
          let v := pairVal κ c g ixa iya ixb iyb'
          let sym : Nat := if ib == 0 then 2 else 4
          let wgt := Elem.cDn ((sym * ca * cb : Nat) : Int) (2 * u)
          if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo wgt v) else acc) acc
      let acc1 := one 0 ixa iya ca acc
      (rest.zip (List.range rest.length)).foldl (fun acc q =>
        one (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc) acc1) Elem.zLo

/-- The value: `(π κ / 2)` times the range sum, rounded down. -/
def rangeVal (κ c : α) (g : Cfg) (k₀ k₁ : Nat) : α × Bool :=
  let s := rangeSum κ c g k₀ k₁
  Elem.mulLo (Elem.mulLo (Elem.divNatLo Elem.piLo 2) (Elem.chk κ)) s

/-- `pairVal` in `Fix 64` at `κ₀`, `c₀`: a compiled entry for measurements and regressions. -/
def pairValFix64 (g : Cfg) (ixa : Int) (iya : Nat) (ixb iyb : Int) : Fix 64 × Bool :=
  pairVal kappa0Fix64 c0Fix64 g ixa iya ixb iyb

end Mbar

end TSPCheck
