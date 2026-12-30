/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick

/-!
# The claim term C3 to C8: cells, boxes, pairs of squares and ranges

The cell sum (5.7) of Proposition 5.12 of `paper/proof_note_lower_06690_v3.md` (`lean_lower2/PLAN.md`
Section 3.4), as `mft/impl/claim/verified_claim.py` computes it (`claim_geometry`, `class_list`,
`share_of`, `box_radii`, `boxes_value`, `pair_claim_value`, `claim_lower`), on the primitives of the
phase-1 quick check of `M̄` (`TSPCheck/Lower/MbarQuick`): the bounds of a pair of squares
(`Mbar.geo`, `WP_N8c.geoV`), the radii and limits of a site (`WP_N8c.SiteR`), the value of a set of
disks and limits (`WP_N8c.cellQ`, `Mbar.cellVal` of phase 1), the bin edges and the squares.
`TSPConstantL2/ClaimCert/` proves the box and cell levels (`box_adm`, `boxVal_sound`,
`claimCell_of_bin`); the soundness of the loops (a `ClaimCells` from `rangeQuickFloat`) is open
(`RECORD_S4_claim.md`).

A cell `(Z₁, Z₂, level l, bin b)` carries one box per joint class `(c₀, c₁, c₂)` of the three
nearest points `x₁, x₂, x₃` of `o` (codes `cA`, `cB`, `cO`, `cCl`, `cM`; `cP` is the phase-1 rule).
The radii of a box (`boxC`) follow `box_radii` of the Python code:

* share `s_j` (`fullShare`): `1` in class `A` and at `x₃` in the classes `O`, `Cl`, `M`; `1/2`
  otherwise; `η/s_j` is enclosed by `z1 = l w` (share `1`) or `z2 = 2 l w` (share `1/2`);
* partners: `{x₁, x₂}`, and `{x_j, x₃}` when both are in class `Cl` and each may be the nearest
  star point of the other (`pn`); in mode `0` every pair;
* lower end `L_j = max(σ_j, class end)` with `σ_j ≤ η/s_j + ρ_j/κ - 1 + 2bϑ`, class end `ρ_j`
  (`O`, `M`) or `μ_j` (`Cl`); lower disk at `L_j + δ_j`, cap `2 - #(known points possibly within)`;
* upper end `H_j`: `min(ρ_j, U_j)` with strict counts for `A`; `μ_j` with cap `0` (when
  `U_j ≥ μ̄_j`) or `min(μ_j, U_j)` for `O`; `U_j` for `M`, `Cl`, and no upper disk without a
  partner; `U_j = min over partners i of 1 + θ_ij/κ - η/s_i`; upper disk at `H_j - δ_j`, cap
  `2 - #(known points surely within)`; a negative cap means no upper disk (limit `-1`);
* class `B` only at `x₃`: both disks `B(ξ₃, 1)` with caps `2 - K₃` and `1 - K₃` when every star point
  is surely nearer or surely farther than `1` from `ξ₃`, and `σ₃ < 1`.

The value of a cell is the sum over the usable boxes (status `2`) of the positive values `cellQ`
(each a lower bound of `MDisks.Psi` of its disks); the first positive value enters exactly, as in
the Python code. The loops over bins, levels, pairs of squares and first squares are those of
`WP_N8c.binLoopQ`, `levelLoopQ`, `pairValQ` and `rangeSumQ`, without the memo of tables (each box
computes its own table, entries on first use).

Mode `0` runs every cell with one box of the phase-1 rule (`cP`: share `1/2`, every pair a
partner, no class ends, the point `o` counted in an upper disk when its upper distance bound is at
most the radius) through the same loops; it reproduces `TSPCheck.Mbar.rangeValQuickCut` bit for
bit (tests in `RECORD_S4_claim.md`). Mode `1` is Mfc.5t.
-/

namespace TSPCheckL2

namespace Claim

open TSPCheck TSPCheck.DirArith TSPCheck.Union4 TSPCheck.Mbar TSPCheck.WP_N8c

variable {α : Type} [DirArith α]

/-! ## Classes -/

/-- Class `A` (`d_j < ρ_j`). -/
def cA : Nat := 0
/-- Class `B` (`d_j = ρ_j`, only at `x₃`). -/
def cB : Nat := 1
/-- Class `O` (`ρ_j < d_j ≤ μ_j`). -/
def cO : Nat := 2
/-- Class `Cl` (`d_j > μ_j`). -/
def cCl : Nat := 3
/-- Class `M` (`d_j > ρ_j`). -/
def cM : Nat := 4
/-- The phase-1 rule (mode `0`). -/
def cP : Nat := 5

/-- `true` when the share of the class `c` at the site `j` is `1` (else `1/2`). -/
@[inline] def fullShare (j c : Nat) : Bool :=
  c == cA || ((c == cO || c == cCl || c == cM) && j == 2)

/-! ## The bounds of a pair of squares for the box rules -/

/-- The enclosure of `|ξ_i - ξ_j| - |ξ_i|` over the cell of a pair of squares: the part `thij` of
`Mbar.geo`, whose minimum over the two `i ≠ j` is `θ_j` of phase 1. -/
def thijC (a1x a1y a2x a2y δ : α) (i j : Nat) : Ival α :=
  let ax := siteX a1x a2x
  let ay := siteY a1y a2y
  let dl : Nat → α := fun j => if j == 2 then zeroDn else δ
  let nrm := fun j => ((pt (ax j)).sqr.add (pt (ay j)).sqr).sqrt
  let dist := fun i j =>
    (((pt (ax i)).sub (pt (ax j))).sqr.add ((pt (ay i)).sub (pt (ay j))).sqr).sqrt
  let rhI := fun j => if j == 2 then Ival.one else (nrm j).add (pt δ)
  let llI := fun i j => Ival.max Ival.zero (((dist i j).sub (pt (dl i))).sub (pt (dl j)))
  let b := (llI i j).sub (rhI i)
  if i == 2 then b
  else match gradBound (ax i) (ay i) (ax j) (ay j) (dl i) (dl j) with
    | some g => if g.ok && le b.lo g.lo then g else b
    | none => b

/-- The bounds that the box rules add to those of `Mbar.geo` (`claim_geometry`): `θ_ij`
(`thIJ = th i j`, lower bounds of `|ξ_i - ξ_j| - |ξ_i|`), whether `x_i` may be the nearest star
point of `x_j` (`pnJI`), bounds `μ̄_j ≥ μ_j ≥ μ_j^-` of `μ_j = min_{i ≠ j} max(ρ_j, λ_ij)`, and the
test that every star point is surely nearer or surely farther than `1` from `ξ₃`, with the number
`K₃` of the surely nearer ones. -/
structure CGeo (α : Type) where
  th01 : α
  th02 : α
  th10 : α
  th12 : α
  th20 : α
  th21 : α
  pn02 : Bool
  pn20 : Bool
  pn12 : Bool
  pn21 : Bool
  mub0 : α
  mub1 : α
  mub2 : α
  mul0 : α
  mul1 : α
  mul2 : α
  k3ok : Bool
  K3 : Nat
  ok : Bool

/-- `th i j` (`i ≠ j`). -/
@[inline] def CGeo.th (G : CGeo α) (i j : Nat) : α :=
  if i == 0 then (if j == 1 then G.th01 else G.th02)
  else if i == 1 then (if j == 0 then G.th10 else G.th12)
  else (if j == 0 then G.th20 else G.th21)

/-- `true` unless `x_i` is surely farther from `x_j` than `x_l`: `!(λ_ij^- > λ_lj^+)`. -/
@[inline] def mayNear (llIJ lhLJ : α) : Bool := !((pt llIJ).sub (pt lhLJ)).certPos

/-- The interval of `min(max(p, a), max(p, b))`. -/
@[inline] def minMax (p a b : α) : Ival α :=
  Ival.min (Ival.max (pt p) (pt a)) (Ival.max (pt p) (pt b))

/-- The bounds of `CGeo` from the bounds `V` of `Mbar.geo` and the centres. -/
def cgeo (a1x a1y a2x a2y δ : α) (V : GeoV α) : CGeo α :=
  let t := thijC a1x a1y a2x a2y δ
  let t01 := t 0 1
  let t02 := t 0 2
  let t10 := t 1 0
  let t12 := t 1 2
  let t20 := t 2 0
  let t21 := t 2 1
  let mb0 := minMax V.rh0 V.lh10 V.lh20
  let mb1 := minMax V.rh1 V.lh21 V.lh01
  let mb2 := minMax V.rh2 V.lh02 V.lh12
  let ml0 := minMax V.rl0 V.ll10 V.ll20
  let ml1 := minMax V.rl1 V.ll21 V.ll01
  let ml2 := minMax V.rl2 V.ll02 V.ll12
  let lt0 := ((pt V.rl2).sub (pt V.lh02)).certPos
  let lt1 := ((pt V.rl2).sub (pt V.lh12)).certPos
  let gt0 := ((pt V.ll02).sub (pt V.rh2)).certPos
  let gt1 := ((pt V.ll12).sub (pt V.rh2)).certPos
  { th01 := t01.lo, th02 := t02.lo, th10 := t10.lo, th12 := t12.lo, th20 := t20.lo,
    th21 := t21.lo,
    pn02 := mayNear V.ll20 V.lh10, pn20 := mayNear V.ll02 V.lh12,
    pn12 := mayNear V.ll21 V.lh01, pn21 := mayNear V.ll12 V.lh02,
    mub0 := mb0.hi, mub1 := mb1.hi, mub2 := mb2.hi, mul0 := ml0.lo, mul1 := ml1.lo,
    mul2 := ml2.lo,
    k3ok := (lt0 || gt0) && (lt1 || gt1),
    K3 := (if lt0 then 1 else 0) + (if lt1 then 1 else 0),
    ok := t01.ok && t02.ok && t10.ok && t12.ok && t20.ok && t21.ok && mb0.ok && mb1.ok &&
      mb2.ok && ml0.ok && ml1.ok && ml2.ok }

/-! ## The radii of a box -/

/-- The radii and limits of a site `j` in a class `c ≠ B` (`box_radii`): `sj` encloses
`η_l/s_j + ρ̄_j/κ - 1 + 2bϑ ≥ σ_j`, `rh`, `dl`, `rl`, `mub`, `mul` are the bounds of the site, `llA`,
`llB`, `lhA`, `lhB` those of the distances to the two other sites, and `U` encloses the partner
end `U_j` (`none` without a partner). -/
def siteC (sj : Ival α) (rh dl rl llA llB lhA lhB mub mul : α) (c : Nat)
    (U : Option (Ival α)) : SiteR α :=
  let lowE := if c == cA || c == cP then sj
    else if c == cCl then Ival.max sj (pt mub) else Ival.max sj (pt rh)
  let pres := !(isNonpos lowE.hi)
  let rloI := lowE.add (pt dl)
  let rlo := if pres then rloI.hi else ofDyadicDn (-1) 0
  let far := fun (b r : α) => ((pt b).sub (pt r)).certPos
  let cntL : Int :=
    if pres then
      (if far rl rlo then 0 else 1) + (if far llA rlo then 0 else 1) +
        (if far llB rlo then 0 else 1)
    else 0
  let kl : Int := 2 - cntL
  -- the upper end: radius, count of the known points surely within it, flag
  let up : α × Int × Bool :=
    if c == cA then
      let Hc := match U with
        | some u => Ival.min (pt rl) u
        | none => pt rl
      let rupI := Hc.sub (pt dl)
      let t := rupI.lo
      let rup := subDn t tiny
      ((rup, (if isPos (subDn rup rh) then 1 else 0) + (if leFin lhA rup then 1 else 0) +
        (if leFin lhB rup then 1 else 0), rupI.ok && isPos (subDn t rup)))
    else if c == cO then
      let muRule := match U with
        | some u => u.ok && leFin mub u.lo
        | none => true
      if muRule then
        let rupI := (pt mul).sub (pt dl)
        (rupI.lo, 2, rupI.ok)
      else
        let Hc := match U with
          | some u => Ival.min (pt mul) u
          | none => pt mul
        let rupI := Hc.sub (pt dl)
        let rup := rupI.lo
        (rup, (if leFin rh rup then 1 else 0) + (if leFin lhA rup then 1 else 0) +
          (if leFin lhB rup then 1 else 0), rupI.ok)
    else
      match U with
      | some u =>
        let rupI := u.sub (pt dl)
        let rup := rupI.lo
        (rup, (if leFin rh rup then 1 else 0) + (if leFin lhA rup then 1 else 0) +
          (if leFin lhB rup then 1 else 0), rupI.ok)
      | none => (if pres then rlo else ofDyadicDn 1 0, 3, true)
  let rup := up.1
  let ku : Int := 2 - up.2.1
  let ok := lowE.ok && up.2.2 && isPos rup &&
    (!pres || (rloI.ok && isPos rlo && leFin rlo rup)) && decide (0 ≤ kl)
  ⟨pres, rlo, rup, kl, ku, ok⟩

/-- The site `x₃` in class `B`: both disks `B(ξ₃, 1)` with the limits `2 - K₃` and `1 - K₃`; usable
when `K₃` is constant on the cell (`k3ok`) and `σ₃ < 1` (`sj` encloses an upper bound of `σ₃`
for the share `1/2`). -/
def siteB (sj : Ival α) (rl : α) (k3ok : Bool) (K3 : Nat) : SiteR α :=
  let one : α := ofDyadicDn 1 0
  ⟨true, one, one, 2 - (K3 : Int), 1 - (K3 : Int), k3ok && ((pt rl).sub sj).certPos⟩

/-- The terms of a pair of squares that do not depend on the level: `ρ̄_j/κ` and
`1 + θ_ij/κ` (`tIJ`, partner `i` of the site `j`). -/
structure PairK (α : Type) where
  rk0 : Ival α
  rk1 : Ival α
  rk2 : Ival α
  t01 : Ival α
  t02 : Ival α
  t10 : Ival α
  t12 : Ival α
  t20 : Ival α
  t21 : Ival α

/-- `PairK` of a pair of squares. -/
def pairK (κ : α) (V : GeoV α) (C : CGeo α) : PairK α :=
  let tk := fun (th : α) => Ival.one.add ((pt th).div (pt κ))
  ⟨(pt V.rh0).div (pt κ), (pt V.rh1).div (pt κ), (pt V.rh2).div (pt κ), tk C.th01, tk C.th02,
    tk C.th10, tk C.th12, tk C.th20, tk C.th21⟩

/-- The partner ends `1 + θ_ij/κ - η_l/s_i` of one level: `hIJ` for the share `1/2` of `i` (`z2`
encloses `2η_l`), `fIJ` for the share `1` (`z1` encloses `η_l`). -/
structure LevU (α : Type) where
  h01 : Ival α
  h02 : Ival α
  h10 : Ival α
  h12 : Ival α
  h20 : Ival α
  h21 : Ival α
  f01 : Ival α
  f10 : Ival α
  f20 : Ival α
  f21 : Ival α

/-- `LevU` of a level. -/
def levU (K : PairK α) (z1 z2 : Ival α) : LevU α :=
  ⟨K.t01.sub z2, K.t02.sub z2, K.t10.sub z2, K.t12.sub z2, K.t20.sub z2, K.t21.sub z2,
    K.t01.sub z1, K.t10.sub z1, K.t20.sub z1, K.t21.sub z1⟩

/-- The partner end of the site `j` in the class `c`: `fa` says that the partner `x_{j'}`
(`j' = 1 - j` for `j < 2`) has share `1`; `pf` (for `j < 2`) says that `x₃` is a partner; for
`j = 2`, `fa` and `pf` say that `x₁`, `x₂` are partners (both with share `1/2`, class `Cl`). In the
phase-1 rule (`cP`) every pair is a partner and every share is `1/2`. -/
def uEnd (W : LevU α) (j c : Nat) (fa pf : Bool) : Option (Ival α) :=
  if c == cP then
    some (if j == 0 then Ival.min W.h10 W.h20 else if j == 1 then Ival.min W.h21 W.h01
      else Ival.min W.h02 W.h12)
  else if j == 0 then
    let u := if fa then W.f10 else W.h10
    some (if pf then Ival.min u W.f20 else u)
  else if j == 1 then
    let u := if fa then W.f01 else W.h01
    some (if pf then Ival.min W.f21 u else u)
  else if fa then (if pf then some (Ival.min W.h02 W.h12) else some W.h02)
  else (if pf then some W.h12 else none)

/-- The site `j` of a box in the class `c` with the partner flags `fa`, `pf` of `uEnd`; `sH`, `sF`
enclose `η_l/s_j + ρ̄_j/κ - 1 + 2bϑ` for the shares `1/2` and `1`. -/
def siteOf (V : GeoV α) (C : CGeo α) (W : LevU α) (sH sF : Ival α) (j c : Nat) (fa pf : Bool) :
    SiteR α :=
  let sj := if fullShare j c then sF else sH
  let U := uEnd W j c fa pf
  if j == 0 then siteC sj V.rh0 V.dl0 V.rl0 V.ll10 V.ll20 V.lh10 V.lh20 C.mub0 C.mul0 c U
  else if j == 1 then siteC sj V.rh1 V.dl1 V.rl1 V.ll21 V.ll01 V.lh21 V.lh01 C.mub1 C.mul1 c U
  else if c == cB then siteB sH V.rl2 C.k3ok C.K3
  else siteC sj V.rh2 V.dl2 V.rl2 V.ll02 V.ll12 V.lh02 V.lh12 C.mub2 C.mul2 c U

/-- The index of a site result in the table of a cell. -/
@[inline] def sIdx (c : Nat) (fa pf : Bool) : Nat := 4 * c + (if fa then 2 else 0) + (if pf then 1 else 0)

/-- The table of the results of the site `j` of a cell (each entry computed on first use). -/
def siteTab (V : GeoV α) (C : CGeo α) (W : LevU α) (sH sF : Ival α) (j : Nat) :
    Array (Thunk (SiteR α)) :=
  ((List.range 24).map fun i =>
    Thunk.mk fun _ => siteOf V C W sH sF j (i / 4) ((i / 2) % 2 == 1) (i % 2 == 1)).toArray

/-- The partner flags of a box: `x₁` with `x₃` (`pf0`) and `x₂` with `x₃` (`pf1`). -/
@[inline] def pfl (C : CGeo α) (c0 c1 c2 : Nat) : Bool × Bool :=
  (c0 == cCl && c2 == cCl && C.pn02 && C.pn20, c1 == cCl && c2 == cCl && C.pn12 && C.pn21)

/-- The default site (never used: the indices of `boxC` lie below 24). -/
instance : Inhabited (SiteR α) := ⟨⟨false, zeroDn, zeroDn, 0, 0, false⟩⟩

/-- The status and the radii of the box with the classes `c0, c1, c2` (`box_radii`) from the site
tables `T0`, `T1`, `T2` of the cell: status `0` (not usable at this level and bin), `1` (an upper
limit above the lower one) or `2` (usable). -/
def boxC (C : CGeo α) (T0 T1 T2 : Array (Thunk (SiteR α))) (c0 c1 c2 : Nat) : Nat × RadV α :=
  let pf := pfl C c0 c1 c2
  let a := (T0.getD (sIdx c0 (c1 == cA) pf.1) default).get
  let b := (T1.getD (sIdx c1 (c0 == cA) pf.2) default).get
  let d := (T2.getD (sIdx c2 pf.1 pf.2) default).get
  let R : RadV α := ⟨a, b, d⟩
  if a.ok && b.ok && d.ok then
    (if decide (a.ku ≤ a.kl) && decide (b.ku ≤ b.kl) && decide (d.ku ≤ d.kl) then 2 else 1, R)
  else (0, R)

/-! ## The boxes of a cell -/

/-- `x_j` and `x₃` may form a triple of `𝓕⁺` with `o` (`rel` of `claim_geometry`). -/
@[inline] def rel (C : CGeo α) (j : Nat) : Bool :=
  if j == 0 then C.pn02 && C.pn20
  else if j == 1 then C.pn12 && C.pn21
  else (C.pn02 && C.pn20) || (C.pn12 && C.pn21)

/-- The classes of the site `j` (`class_list`): mode `0` the phase-1 rule; mode `1` the class `A`,
the class `B` at `x₃`, and `O`, `Cl` where the closedness of `x_j` can decide an `𝓕⁺` status, else
`M`. -/
def classList (mode : Nat) (C : CGeo α) (j : Nat) : List Nat :=
  if mode == 0 then [cP]
  else [cA] ++ (if j == 2 then [cB] else []) ++ (if rel C j then [cO, cCl] else [cM])

/-- The joint classes of a cell, in the order of `boxes_value` (site `0` outermost). -/
def boxList (mode : Nat) (C : CGeo α) : List (Nat × Nat × Nat) :=
  (classList mode C 0).flatMap fun c0 => (classList mode C 1).flatMap fun c1 =>
    (classList mode C 2).map fun c2 => (c0, c1, c2)

/-- The table of the 27 codes of a box, each entry computed on first use. -/
def freshTab (ops : Ops α) (L U : Nat → Dk α) (pres : Nat → Bool) : Tab α :=
  ((List.range 27).map fun c => Thunk.mk fun _ => codeVal ops L U pres c).toArray

/-- The value of a usable box: `WP_N8c.cellQ` with its own table. -/
def boxVal (ops : Ops α) (a1x a1y a2x a2y : α) (R : RadV α) (dlo : Ival α)
    (dhi : Option (Ival α)) : α × Bool :=
  let L := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rlo j⟩ : Dk α)
  let U := fun j => (⟨siteX a1x a2x j, siteY a1y a2y j, R.rup j⟩ : Dk α)
  cellQ ops R dlo dhi (freshTab ops L U R.pres)

/-- One box of a cell: the largest status so far and the sum of the positive values so far
(`none` before the first). `val = false` skips the values (bins `b < bMin`); `skipU` skips a box
whose upper disk `j < 2` with `k̄_j ≥ 0` lies in `B(o, 1)` (its value is `0` in the Python code). -/
def boxStep (ops : Ops α) (a1x a1y a2x a2y n0 n1 : α) (C : CGeo α)
    (T0 T1 T2 : Array (Thunk (SiteR α))) (dlo : Ival α) (dhi : Option (Ival α)) (val : Bool)
    (acc : Nat × Option (α × Bool)) (cs : Nat × Nat × Nat) : Nat × Option (α × Bool) :=
  let r := boxC C T0 T1 T2 cs.1 cs.2.1 cs.2.2
  let st := max acc.1 r.1
  if r.1 == 2 && val && !(skipU n0 n1 r.2) then
    let v := boxVal ops a1x a1y a2x a2y r.2 dlo dhi
    if v.2 && Elem.pos v.1 then
      (st, some (match acc.2 with
        | none => v
        | some s => Elem.addLo s v))
    else (st, acc.2)
  else (st, acc.2)

/-- The status of a cell (the largest status of its boxes) and the sum of the positive values of
its usable boxes (`boxes_value`); `sH`, `sF` enclose `η_l/s + ρ̄_j/κ - 1 + 2bϑ` for the shares
`1/2`, `1` at the sites `j = 0, 1, 2`. -/
def cellC (ops : Ops α) (a1x a1y a2x a2y n0 n1 : α) (V : GeoV α) (C : CGeo α) (W : LevU α)
    (bl : List (Nat × Nat × Nat)) (sH0 sH1 sH2 sF0 sF1 sF2 dlo : Ival α)
    (dhi : Option (Ival α)) (val : Bool) : Nat × Option (α × Bool) :=
  let T0 := siteTab V C W sH0 sF0 0
  let T1 := siteTab V C W sH1 sF1 1
  let T2 := siteTab V C W sH2 sF2 2
  bl.foldl (boxStep ops a1x a1y a2x a2y n0 n1 C T0 T1 T2 dlo dhi val) (0, none)

/-! ## The loops -/

/-- The bins `b, b+1, …` of one level (at most `f` bins), as `WP_N8c.binLoopQ`. -/
def binLoopC (κ c : α) (g : Cfg) (ops : Ops α) (bMin : Nat) (a1x a1y a2x a2y n0 n1 : α)
    (V : GeoV α) (C : CGeo α) (K : PairK α) (W : LevU α) (bl : List (Nat × Nat × Nat))
    (w z1 z2 : Ival α) :
    Nat → Nat → α × Bool → (α × Bool) × Bool
  | 0, _, acc => (acc, false)
  | f + 1, b, acc =>
    let sh := (Ival.ofNat (2 * b)).mul (Ival.ofRat g.theta)
    let z2s := z2.add sh
    let z1s := z1.add sh
    let sH := fun (rk : Ival α) => (z2s.add rk).sub Ival.one
    let sF := fun (rk : Ival α) => (z1s.add rk).sub Ival.one
    let dlo := binEdge κ c g.theta b
    let dhi := if b == 1 then none else some (binEdge κ c g.theta (b - 1))
    let r := cellC ops a1x a1y a2x a2y n0 n1 V C W bl (sH K.rk0) (sH K.rk1) (sH K.rk2)
      (sF K.rk0) (sF K.rk1) (sF K.rk2) dlo dhi (!decide (b < bMin))
    if r.1 == 0 then (acc, b == 1)
    else
      let acc' := match r.2 with
        | some v => if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo (w.lo, w.ok) v)
            else acc
        | none => acc
      binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K W bl w z1 z2 f (b + 1) acc'

/-- The levels `l, l+1, …, nLevels`, as `WP_N8c.levelLoopQ`. -/
def levelLoopC (κ c : α) (g : Cfg) (ops : Ops α) (bMin : Nat) (a1x a1y a2x a2y n0 n1 : α)
    (V : GeoV α) (C : CGeo α) (K : PairK α) (bl : List (Nat × Nat × Nat)) :
    Nat → Nat → α × Bool → α × Bool
  | 0, _, acc => acc
  | f + 1, l, acc =>
    let z2 := (Ival.ofNat (2 * l)).mul (Ival.ofRat g.width)
    let z1 := (Ival.ofNat l).mul (Ival.ofRat g.width)
    let r := binLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K (levU K z1 z2) bl
      (Ival.ofRat g.width) z1 z2 g.nBins 1 acc
    if r.2 then r.1
    else levelLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C K bl f (l + 1) r.1

/-- The sum of a pair of squares, as `WP_N8c.pairValQ`. -/
def pairValC (κ c : α) (g : Cfg) (ops : Ops α) (mode bMin : Nat) (ixa : Int) (iya : Nat)
    (ixb iyb : Int) : α × Bool :=
  let k := g.hExp + 1
  let a1x : α := ofDyadicDn (2 * ixa + 1) k
  let a1y : α := ofDyadicDn (2 * (iya : Int) + 1) k
  let a2x : α := ofDyadicDn (2 * ixb + 1) k
  let a2y : α := ofDyadicDn (2 * iyb + 1) k
  let δI : Ival α := (Ival.ofDyadic 1 (g.hExp + 1)).mul (Ival.ofNat 2).sqrt
  let δ := δI.hi
  let exact := leFin (ofDyadicUp (2 * ixa + 1) k) a1x &&
    leFin (ofDyadicUp (2 * (iya : Int) + 1) k) a1y && leFin (ofDyadicUp (2 * ixb + 1) k) a2x &&
    leFin (ofDyadicUp (2 * iyb + 1) k) a2y && leFin (ofDyadicUp 1 0) (ofDyadicDn 1 0 : α) &&
    leFin (zeroUp : α) zeroDn && δI.ok && decide (0 < g.theta) && decide (0 < g.width)
  let V := geoV (geo a1x a1y a2x a2y δ)
  let C := cgeo a1x a1y a2x a2y δ V
  let n0 := (((pt a1x).sqr.add (pt a1y).sqr).sqrt).hi
  let n1 := (((pt a2x).sqr.add (pt a2y).sqr).sqrt).hi
  if exact && V.ok && (mode == 0 || C.ok) then
    levelLoopC κ c g ops bMin a1x a1y a2x a2y n0 n1 V C (pairK κ V C) (boxList mode C)
      g.nLevels 1 Elem.zLo
  else Elem.zLo

/-- The sum over the first squares `k₀ ≤ k < k₁`, as `WP_N8c.rangeSumQ`. -/
def rangeSumC (κ c : α) (g : Cfg) (ops : Ops α) (mode bMin : Nat) (k₀ k₁ : Nat) : α × Bool :=
  let sq := squares g
  let u := 2 * (g.hExp + g.subExp)
  (List.range (k₁ - k₀)).foldl (fun acc t =>
    match sq.drop (k₀ + t) with
    | [] => acc
    | (ixa, iya, ca) :: rest =>
      let one := fun (ib : Nat) (ixb : Int) (iyb : Nat) (cb : Nat) (acc : α × Bool) =>
        [false, true].foldl (fun acc sgn =>
          let iyb' : Int := if sgn then -(iyb : Int) - 1 else iyb
          let v := pairValC κ c g ops mode bMin ixa iya ixb iyb'
          let sym : Nat := if ib == 0 then 2 else 4
          let wgt := Elem.cDn ((sym * ca * cb : Nat) : Int) (2 * u)
          if v.2 && Elem.pos v.1 then Elem.addLo acc (Elem.mulLo wgt v) else acc) acc
      let acc1 := one 0 ixa iya ca acc
      (rest.zip (List.range rest.length)).foldl (fun acc q =>
        one (q.2 + 1) q.1.1 q.1.2.1 q.1.2.2 acc) acc1) Elem.zLo

/-- The value: `(π κ / 2)` times the range sum, rounded down, as `WP_N8c.rangeValQ`. -/
def rangeValC (κ c : α) (g : Cfg) (ops : Ops α) (mode bMin : Nat) (k₀ k₁ : Nat) : α × Bool :=
  let s := rangeSumC κ c g ops mode bMin k₀ k₁
  Elem.mulLo (Elem.mulLo (Elem.divNatLo Elem.piLo 2) (Elem.chk κ)) s

end Claim

end TSPCheckL2
