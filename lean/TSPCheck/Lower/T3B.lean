/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.T3
import TSPCheck.Arith.FloatDir.Fast
import TSPCheck.Geom.Union3Lo

/-!
# The check of `T₃` with choice (B) of the free areas (Proposition 8.18 (vii))

Owned by WP-N12b. The check of WP-N6 (`TSPCheck/Lower/T3.lean`) with the free areas `L̲`, `R̲` of
Proposition 8.18 (vii) taken by choice (B) (exact areas, Lemma 8.17, `lem:freeexact`,
paper:1830-1862) when the unions involved are certified, and by choice (A) (ring sums, as in
`T3.lrK`) otherwise, as the paper's program does (paper:1975-1977; `cert/verified_ext_u3.py`,
`free_LR` with `umode = 2`). Everything else is the code of `TSPCheck.T3`, which this module calls
where it does not depend on the free areas.

The loops stop as the paper's program does: a bin whose disk `B(v_k, ρ⁺)` is covered by
`B(v_f, A_f)` (test `covered`) and all lower bins have free area `0`, and the union bound and the
size integral of a quadrant or strip are computed only when its weight `Υ` is confirmed positive.

Choice (B) for the open vertex `k` with near vertex `e` and far vertex `f`, the radii `x_e`, `x_f`
and a bin with the edges `ρ⁻ < ρ⁺` (bin `0`: `ρ⁻ = 0`): with `x_e⁺ = x_e + δ` and `x_f⁺ = x_f`
(`k = 0, 1`) or `x_f + δ` (`k = 2`), both rounded up, let `Λ̂(ρ)` be the area of `B(v̂_k, ρ)`
outside `B(v̂_e, x_e⁺) ∪ B(v̂_f, x_f⁺)` for the triangle `(0,0), (1,0), ẑ` of the cell centre
(`Union3Lo.sdiff2C`, inclusion and exclusion with an exact triple intersection). Then
`L̲ = max (0, lower end of Λ̂(ρ⁻))` and `R̲ = max (0, lower end of Λ̂(ρ⁺) - upper end of Λ̂(ρ⁻))`;
for bin `0`, `L̲ = 0` and `R̲ = max (0, lower end of Λ̂(ρ⁺))`. Since `Λ̂(ρ) = Û₃(ρ) - Û₂` in the
notation of Lemma 8.17, these are the numbers of (vii)(B) (the union of the two enlarged disks
cancels, so it is not computed).

The low bins use the same rule with their edges `g'_{i-1} < g'_i` (choice (A) there is the pair
`T2.freeK`, `T3.shiftK` of `T3.lowTerm`, which is `T3.lrK` of a bin that is not bin `0`).
-/

namespace TSPCheck

namespace T3B

open DirArith

section Code

variable {α : Type} [DirArith α]

/-! ## Choice (B) of the free areas -/

/-- The disk record with radius `r` at the vertex `i` of the triangle `(0,0), (1,0), ẑ` of the
cell centre `ẑ = (zx, zy)`. -/
@[inline] def vdk (cd : TriCell.Cell α) (i : Fin 3) (r : α) : Union4.Dk α :=
  T.sel3 ⟨zeroDn, zeroDn, r⟩ ⟨oneDn, zeroDn, r⟩ ⟨cd.zx, cd.zy, r⟩ i

/-- `x_e⁺ = x_e + δ`, rounded up (the near vertex `v_e` is `z` for `k = 0, 1` and `(0,0)` for
`k = 2`, which moves with `z` relative to `v_k = z`). -/
@[inline] def plusE (cd : TriCell.Cell α) (xe : α) : α × Bool :=
  Elem.addHi (Elem.chk xe) (Elem.chk cd.delta)

/-- `x_f⁺`: `x_f` for `k = 0, 1` and `x_f + δ` rounded up for `k = 2`. -/
@[inline] def plusF (cd : TriCell.Cell α) (k : Fin 3) (xf : α) : α × Bool :=
  if k.val = 2 then Elem.addHi (Elem.chk xf) (Elem.chk cd.delta) else Elem.chk xf

/-- `Λ̂(ρ)`: the enclosure of the area of `B(v̂_k, ρ)` outside `B(v̂_e, x⁺) ∪ B(v̂_f, y⁺)` for the
triangle with the vertex `ẑ`, with the exactness flag of the triple intersection; `side = .hi`
computes only the upper ends of the lenses, which suffices for the lower end of `Λ̂(ρ)`. -/
@[inline] def lamHat (side : Lens.Side) (cd : TriCell.Cell α) (k : Fin 3) (xp yp ρ : α) :
    Ival α × Bool :=
  Union3Lo.sdiff2S side (vdk cd k ρ) (vdk cd (T2.nearI k) xp) (vdk cd (T2.farI k) yp)

/-- **Choice (B) of Proposition 8.18 (vii)** (Lemma 8.17) for a bin with the edges `dIn < dOut`
(`zero`: bin `0`, inner edge `0`) and the radii `xe`, `xf` at `v_e`, `v_f`: `(L̲, R̲)` and the flag
that the enlarged radii, the exactness test of the vertices `(0,0)`, `(1,0)` and every union
involved are certified. -/
def freeB (cd : TriCell.Cell α) (k : Fin 3) (zero : Bool) (dIn dOut xe xf : α) :
    (α × Bool) × (α × Bool) × Bool :=
  let xp := plusE cd xe
  let yp := plusF cd k xf
  let base := xp.2 && yp.2 && Union3Lo.exactOK α
  let o := lamHat .hi cd k xp.1 yp.1 dOut
  if zero then
    (Elem.zLo, Elem.maxLo (o.1.lo, o.1.ok) Elem.zLo, base && o.1.ok && o.2)
  else
    let i := lamHat .both cd k xp.1 yp.1 dIn
    (Elem.maxLo (i.1.lo, i.1.ok) Elem.zLo,
      Elem.maxLo (Elem.subLo (o.1.lo, o.1.ok) (i.1.hi, i.1.ok)) Elem.zLo,
      base && o.1.ok && o.2 && i.1.ok && i.2)

/-- **The free areas `L̲`, `R̲` of Proposition 8.18 (vii)**: choice (B) when it is certified,
choice (A) (`T3.lrK`) otherwise. -/
@[inline] def lrK (cd : TriCell.Cell α) (k : Fin 3) (B : T3.Bin α) (xe xf : α) (nR : Nat) :
    (α × Bool) × (α × Bool) :=
  let b := freeB cd k B.zero B.dIn B.dOut xe xf
  if b.2.2 then (b.1, b.2.1) else T3.lrK cd.geo k B xe xf nR

/-! ## The check of WP-N6 with these free areas -/

/-- The enclosure of the far side `λ_fk` at the open vertex `k`. -/
@[inline] def sideFK (geo : TriCell.Geo α) (k : Fin 3) : Ival α :=
  T.sel3 Ival.one Ival.one geo.l12 k

/-- The test of the paper's program (`cert/verified_ext_u3.py`, `dn(Af - Lhi[k, f]) >= d_out`) that
`B(v_k, ρ)` lies in `B(v_f, A_f)`, so that a bin with the outer edge `ρ` and the threshold `A_f`
and every lower bin have free area `0`; it only stops loops, so its soundness is not needed. -/
@[inline] def covered (geo : TriCell.Geo α) (k : Fin 3) (Af ρ : α) : Bool :=
  Elem.leC ρ (Elem.subLo (Elem.chk Af) ((sideFK geo k).hi, (sideFK geo k).ok)).1

/-- **The strips of a high bin** (`T3.stripLoop` with `T3B.lrK`); the union bound and the size
integral of a strip are computed only when its weight `Υ` is confirmed positive. -/
def stripLoop (cd : TriCell.Cell α) (k : Fin 3) (B : T3.Bin α) (abar rb d : α) (nR : Nat) :
    Nat → α → α × Bool → α × Bool
  | 0, _, acc => acc
  | n + 1, sp, acc =>
    if Elem.leC sp B.Ae then acc
    else
      let r := T3.stepAt d abar B sp
      if r.ok then
        let dA := T2.ringK cd.geo k r.s sp r.b B.dU
        if dA.2 && Elem.pos dA.1 then
          let lr := lrK cd k B sp r.b nR
          let w := T3.upsLo lr.1 lr.2
          if w.2 && Elem.pos w.1 then
            let U := T2.unionK cd k r.s r.b B.dU
            let c := T3.stripTerm rb U.1 dA.1 w
            stripLoop cd k B abar rb d nR n r.s
              (if U.2 && c.2 && Elem.pos c.1 then Elem.addLo acc c else acc)
          else stripLoop cd k B abar rb d nR n r.s acc
        else stripLoop cd k B abar rb d nR n r.s acc
      else acc

/-- The quadrant term of a high bin (`T3.quadTerm` with `T3B.lrK`; the union bound and the size
integral only when `Υ₀` is confirmed positive). -/
@[inline] def quadTerm (cd : TriCell.Cell α) (k : Fin 3) (B : T3.Bin α) (abar rb : α) (nR : Nat) :
    α × Bool :=
  let s0 := (T3.s0Of abar B).hi
  let lr := lrK cd k B s0 B.Af nR
  let w := T3.upsLo lr.1 lr.2
  if w.2 && Elem.pos w.1 then
    let U := T2.unionK cd k s0 B.Af B.dU
    let c := Elem.mulLo w (Gamma.ipLo 9 (Elem.chk U.1) (Elem.chk rb))
    if U.2 && c.2 && Elem.pos c.1 then c else Elem.zLo
  else Elem.zLo

/-- **The value of a high bin** (`T3.binVal` with `T3B.lrK`). -/
def binVal (cd : TriCell.Cell α) (k : Fin 3) (B : T3.Bin α) (abar rb d : α) (nR : Nat) :
    α × Bool :=
  if (T3.s0Of abar B).ok && ((Ival.point abar).sub (Ival.point B.Af)).ok then
    stripLoop cd k B abar rb d nR T2.stripFuel (T3.s0Of abar B).hi (quadTerm cd k B abar rb nR)
  else Elem.zLo

/-- **The high bins `i ≥ 1`** from the top (`T3.hiLoop` with `T3B.binVal`); the loop stops at the
first bin whose disk `B(v_k, ρ⁺)` is covered by `B(v_f, A_f)` (`covered`), as the paper's program
does, because that bin and all lower bins have free area `0`. -/
def hiLoop (cd : TriCell.Cell α) (k : Fin 3) (N : T3.KNum α) (rb d dth : α) (nR : Nat) :
    Nat → Nat → α → α × Bool → α × Bool
  | 0, _, _, acc => acc
  | n + 1, m, dOut, acc =>
    if Elem.leC dOut N.nhi then acc
    else
      let dIn := T3.nextIn N dth m
      let gap := Elem.subLo (Elem.chk dOut) (Elem.chk dIn)
      if Elem.leC N.nhi dIn && gap.2 && Elem.pos gap.1 then
        let B := T3.binI N dIn dOut
        if covered cd.geo k B.1.Af dOut then acc
        else
          hiLoop cd k N rb d dth nR n (m + 1) dIn
            (if B.2 then T3.addPos acc (binVal cd k B.1 N.abar rb d nR) else acc)
      else acc

/-- The bin of the free areas of a low bin with the edges `gIn < gOut` (not bin `0`). -/
@[inline] def lowBin (gIn gOut : α) : T3.Bin α :=
  { Ae := gOut, Af := gOut, dIn := gIn, dOut := gOut, dU := gOut, zero := false }

/-- The threshold `Ā'_f` of the low bin with the inner edge `gIn`. -/
@[inline] def lowAf (N : T3.KNum α) (gIn : α) : Ival α :=
  T2.maxIv N.mf (T3.thr N N.muk gIn (ofDyadicUp 0 0)).1

/-- **One low bin** (`T3.lowTerm` with the free areas of `T3B.lrK`; the union bound and the size
integral only when `Υ'` is confirmed positive). -/
@[inline] def lowTerm (cd : TriCell.Cell α) (k : Fin 3) (N : T3.KNum α) (rb : α) (nR : Nat)
    (gIn gOut : α) : α × Bool :=
  let af := lowAf N gIn
  let ce := T3.thr N N.nlo gIn (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.sigp)).1
  let ae := T2.maxIv N.me ce.1
  let s := T2.maxIv ae.hi ((Ival.point N.abar).sub (Ival.point af.hi)).hi
  let du := Elem.addHi (Elem.chk gOut) (Elem.chk N.sigp)
  let lr := lrK cd k (lowBin gIn gOut) s.hi af.hi nR
  let w := T3.ups3Lo lr.1 lr.2
  if w.2 && Elem.pos w.1 then
    let U := T2.unionK cd k s.hi af.hi du.1
    let c := Elem.mulLo w (Gamma.ipLo 11 (Elem.chk U.1) (Elem.chk rb))
    if af.ok && (T3.thr N N.muk gIn (ofDyadicUp 0 0)).2 && ce.2 &&
        (Elem.mulHi (Elem.chk N.ratio) (Elem.chk N.sigp)).2 && ae.ok && s.ok &&
        ((Ival.point N.abar).sub (Ival.point af.hi)).ok && du.2 && U.2 && c.2 &&
        Elem.pos c.1 then c
    else Elem.zLo
  else Elem.zLo

/-- **The low bins** from the top (`T3.loLoop` with `T3B.lowTerm`); the loop stops at the first
bin whose disk `B(v_k, g'_i)` is covered by `B(v_f, Ā'_f)`, as the paper's program does. -/
def loLoop (cd : TriCell.Cell α) (k : Fin 3) (N : T3.KNum α) (rb dth : α) (nR : Nat) :
    Nat → α → α × Bool → α × Bool
  | 0, _, acc => acc
  | n + 1, gOut, acc =>
    let gIn := (Elem.subLo (Elem.chk gOut) (Elem.chk dth)).1
    let gap := Elem.subLo (Elem.chk gOut) (Elem.chk gIn)
    if Elem.pos gIn && gap.2 && Elem.pos gap.1 then
      if covered cd.geo k (lowAf N gIn).hi gOut then acc
      else loLoop cd k N rb dth nR n gIn (T3.addPos acc (lowTerm cd k N rb nR gIn gOut))
    else acc

/-- The value of the high bins (bin `0`, skipped when its disk is covered as in the paper's
program, and the bins `i ≥ 1`) of the open vertex `k`. -/
@[inline] def hiPart (cd : TriCell.Cell α) (k : Fin 3) (N : T3.KNum α) (rb d dth : α) (nR : Nat) :
    α × Bool :=
  let B0 := T3.bin0 N
  let v0 := if B0.2 && !(covered cd.geo k B0.1.Af B0.1.dOut) then
      binVal cd k B0.1 N.abar rb d nR
    else Elem.zLo
  let proper := Elem.leC N.nhi N.mlo && !(Elem.leC N.mlo N.nhi)
  if proper then hiLoop cd k N rb d dth nR T3.binFuel 0 N.mlo v0 else v0

/-- **The value `Ψ^hi_{Z,l,k} + Ψ^lo_{Z,l,k}`** of the open vertex `k` of a cell
(`T3.kPsi` with the free areas of `T3B.lrK`). -/
def kPsi (κ c : α) (dd : α × α) (nR : Nat) (zlo zhi : α × Bool) (cd : TriCell.Cell α)
    (k : Fin 3) : α × Bool :=
  let d := dd.1
  let dth := dd.2
  if T3.kOk κ c zlo zhi cd k then
    let N := T3.kNum κ zhi cd.geo k
    let rb := (T2.rbarOf κ c zlo).1
    loLoop cd k N rb dth nR T3.binFuel N.nlo (hiPart cd k N rb d dth nR)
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

/-- The term `h² (ζ_l - ζ_{l-1}) ∑_k Ψ_{Z,l,k}` of the square `(i, j)` at the level `lev`. -/
@[inline] def cellTerm (κ c : α) (dd : α × α) (g : T3Grid) (lev : T2.Level α) (i j : Nat) :
    α × Bool :=
  if lev.ok && TriCell.sqInD i j g.hExp then
    Elem.mulLo (Elem.mulLo (Elem.cDn 1 (2 * g.hExp)) lev.w)
      (cellPsi κ c dd g.nRho lev.zlo lev.zhi (TriCell.cell i j g.hExp))
  else Elem.zLo

/-- The sum of the cell terms of the level `l` over its squares, rounded down. -/
def levelVal (κ c : α) (dd : α × α) (g : T3Grid) (l : Nat) : α × Bool :=
  let lev : T2.Level α := T2.levelAt (T3.toT2 g) l
  if lev.ok then
    sumDn (fun j => sumDn (fun i => cellTerm κ c dd g lev i j) 0 (2 ^ (g.hExp - 1))) 0
      (2 ^ g.hExp)
  else Elem.zLo

/-- The sum of Proposition 8.18 over the levels `l₀ ≤ l < l₁`, rounded down, with its flag. -/
def rangeVal (κ c : α) (g : T3Grid) (l₀ l₁ : Nat) : α × Bool :=
  let dd := ((Ival.ofRat g.d : Ival α).hi, (Ival.ofRat g.dTheta : Ival α).hi)
  let s := sumDn (fun l => levelVal κ c dd g l) l₀ (l₁ - l₀)
  Elem.mulLo (Elem.mulLo (Elem.mulLo (Elem.cDn 4 0) Elem.piLo) (Elem.chk κ)) s

/-- The sum of the cell terms of the row `j` (the squares `(i, j)`, `i < 2^(hExp - 1)`) of the
level `l`, rounded down; `0` when the level is not used. -/
def rowVal (κ c : α) (dd : α × α) (g : T3Grid) (l j : Nat) : α × Bool :=
  let lev : T2.Level α := T2.levelAt (T3.toT2 g) l
  if lev.ok then sumDn (fun i => cellTerm κ c dd g lev i j) 0 (2 ^ (g.hExp - 1))
  else Elem.zLo

/-- **The sum of a block of rows**: the rows `t₀ ≤ t < t₁` in the order of the levels and the rows
(`t = l · 2^hExp + j` is the row `j` of the level `l`), times `4πκ`, rounded down, with its flag.
The blocks `[cut k, cut (k + 1))` of a monotone sequence `cut` cover disjoint sets of cells, and a
block can be smaller than a level (one level of the paper's grid has 80,142 cells). -/
def blockVal (κ c : α) (g : T3Grid) (t₀ t₁ : Nat) : α × Bool :=
  let dd := ((Ival.ofRat g.d : Ival α).hi, (Ival.ofRat g.dTheta : Ival α).hi)
  let s := sumDn (fun t => rowVal κ c dd g (t / 2 ^ g.hExp) (t % 2 ^ g.hExp)) t₀ (t₁ - t₀)
  Elem.mulLo (Elem.mulLo (Elem.mulLo (Elem.cDn 4 0) Elem.piLo) (Elem.chk κ)) s

end Code

/-- **The check of Proposition 8.18 with choice (B) on a block of rows** `t₀ ≤ t < t₁` (row
`t mod 2^hExp` of the level `t / 2^hExp`): `true` only if the cells of these rows form a family
of admissible cells of `TSPConstant.T3Cell` whose sum is at least `b`. -/
def block {α : Type} [DirArith α] (κ c : α) (g : T3Grid) (t₀ t₁ : Nat) (b : α) : Bool :=
  let v := blockVal κ c g t₀ t₁
  v.2 && Elem.leC b v.1

/-- **The monomorphic `Float` check of a shard by rows**: `block` in `Float` (WP-N11b's instance)
at `κ₀`, `c₀`. -/
def blockFloat (g : T3Grid) (t₀ t₁ : Nat) (b : Float) : Bool :=
  @block Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g t₀ t₁ b

/-- The bound and flag that `blockFloat g t₀ t₁` compares with `b`. -/
def blockValFloat (g : T3Grid) (t₀ t₁ : Nat) : Float × Bool :=
  @blockVal Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g t₀ t₁

/-- **The check of Proposition 8.18 with choice (B)** on the level cells `l₀ ≤ l < l₁` of `g`:
`true` only if these cells form a family of admissible cells of `TSPConstant.T3Cell` whose sum is
at least `b`. -/
def range {α : Type} [DirArith α] (κ c : α) (g : T3Grid) (l₀ l₁ : Nat) (b : α) : Bool :=
  let v := rangeVal κ c g l₀ l₁
  v.2 && Elem.leC b v.1

/-- **The monomorphic `Float` check of a shard**: `range` in `Float` (WP-N11b's instance with the
fast conversions) at `κ₀`, `c₀`. -/
def rangeFloat (g : T3Grid) (l₀ l₁ : Nat) (b : Float) : Bool :=
  @range Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁ b

/-- The bound and flag that `rangeFloat g l₀ l₁` compares with `b`. -/
def rangeValFloat (g : T3Grid) (l₀ l₁ : Nat) : Float × Bool :=
  @rangeVal Float FloatDir.instFast FloatDir.kappa0Fast FloatDir.c0Fast g l₀ l₁

end T3B

end TSPCheck
