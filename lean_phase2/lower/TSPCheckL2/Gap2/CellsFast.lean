/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.CellsBox
import TSPCheckL2.Gap2.MainFast

/-!
# A faster `cellBoundsC` with the same values

`Cells.Fast.cellBoundsCF L P` computes `Cells.cellBoundsC L P` over any `DirArith` instance with the
three-disc jets of `MainCell.Fast.geomFromBaseF` (`triJetF`: the arrangement certificate of a box
computed once and shared by the gradient, value and Hessian certificates) in place of
`geomFromBase`, in the centre values (`pointEvalBF`) and the box jets (`boxJetsBF`) of every
`u`-box. `TSPConstantL2/Gap2Cert/CellsFastEq.lean` proves `cellBoundsCF L P = cellBoundsC L P` for
every instance and every input (from `MainFastEq.geomFromBaseF_fun`), so every soundness theorem
about `cellBoundsC` applies to it unchanged. Since speed round 4 the centre point geometry of each
region of the cell (`geoTC`) is computed once and shared by the cell's bounds (`uboxBoundsG`) and
the refinement of the region (`refineUG`).
-/

namespace TSPCheckL2

namespace Gap2

namespace Cells

namespace Fast

open TSPCheck TSPCheck.DirArith TSPCheck.Elem
open TSPCheckL2.Gap2.MainCell

variable {α : Type} [DirArith α]

/-- `pointEvalB` with `geomFromBaseF`. -/
def pointEvalBF (b : Base α) (ks : List (Nat × Nat)) : GeoC α × List (StateC α) :=
  let X := MainCell.Fast.geomFromBaseF 0 none hw0 b
  let T := fillTabs X
  let st := ks.map fun k =>
    let JP := jpartJets 0 X T k.1 k.2 none hw0
    let H := hJets 0 X JP none hw0
    (⟨JP.centre, fun q => (H.h q).v⟩ : StateC α)
  (X.centre, st)

/-- `centreIntegrandsB` with `pointEvalBF`. -/
def centreIntegrandsBF (b : Base α) (ks : List (Nat × Nat)) :
    GeoC α × List (StateC α) × List (Fin 9 → Ival α) :=
  let r := pointEvalBF b ks
  let rc := r.1.rho
  (r.1, r.2, r.2.map fun S => fun q => if q = 0 then rc else raise0 (rc.mul (S.h q)))

/-- The point geometry of `pointEvalBF b` (it does not depend on the count states). -/
def pointGeoBF (b : Base α) : Geo α × Tabs α :=
  let X := MainCell.Fast.geomFromBaseF 0 none hw0 b
  (X, fillTabs X)

/-- `centreIntegrandsBF b ks` from the point geometry `XT = pointGeoBF b`. -/
def centreIntegrandsBG (XT : Geo α × Tabs α) (ks : List (Nat × Nat)) :
    GeoC α × List (StateC α) × List (Fin 9 → Ival α) :=
  let X := XT.1
  let T := XT.2
  let st := ks.map fun k =>
    let JP := jpartJets 0 X T k.1 k.2 none hw0
    let H := hJets 0 X JP none hw0
    (⟨JP.centre, fun q => (H.h q).v⟩ : StateC α)
  let rc := X.centre.rho
  (X.centre, st, st.map fun S => fun q => if q = 0 then rc else raise0 (rc.mul (S.h q)))

/-- The centre point geometry of the `u`-box `U`, computed when first needed. -/
def geoTC (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) : Thunk (Geo α × Tabs α) :=
  Thunk.mk fun _ => pointGeoBF (centreBase L P K U).1.b

/-- A thunk of the point geometry of the empty base (for the regions `k ≥ nreg`, never forced). -/
def geoDummy : Thunk (Geo α × Tabs α) := Thunk.mk fun _ => pointGeoBF (BaseU.dummy : BaseU α).b

/-- `boxJetsB` with `geomFromBaseF`. -/
def boxJetsBF (b : Base α) (order : Nat) (C : GeoC α) (S : List (StateC α))
    (ks : List (Nat × Nat)) (hw : T3 α) : Geo α × List (HJ α) :=
  let X := MainCell.Fast.geomFromBaseF order (some C) hw b
  let T := fillTabs X
  let res := (ks.zip S).map fun p =>
    let JP := jpartJets order X T p.1.1 p.1.2 (some p.2.jp) hw
    hJets order X JP (some p.2.h) hw
  (X, res)

/-- `uboxBounds` with `centreIntegrandsBF` and `boxJetsBF`. -/
def uboxBoundsF (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) : UOut α :=
  let rows0 (D : Fin 5 → (α × Bool) × (α × Bool)) := zeroRowsU D nreg
  let inf : Fin 5 → (α × Bool) × (α × Bool) := fun _ => noD
  let empty : UOut α := ⟨rows0 inf, .trivial, false, 2⟩
  if !checkStructure L P K then ⟨rows0 inf, .trivial, false, 1⟩ else
  let RU := regionsC U
  let ks : List (Fin 5) := (List.finRange 5).filter (·.val < nreg)
  let XpA : Array (BaseU α × St) := (List.finRange 5).toArray.map fun k =>
    if k.val < nreg then centreBase L P K (RU k) else (BaseU.dummy, St.uncert)
  let Xp (k : Fin 5) : BaseU α × St := XpA.getD k.val (BaseU.dummy, St.uncert)
  if ks.any fun k => (Xp k).2 = St.empty then empty else
  if (Xp 0).2 != St.ok then ⟨rows0 inf, .trivial, false, 1⟩ else
  let hw := hwOf U
  let bx := baseJetsU L P K U (some (Xp 0).1.bc) hw
  if bx.2 = St.empty then empty else
  if bx.2 != St.ok then ⟨rows0 inf, .trivial, false, 1⟩ else
  let Xc := (Xp 0).1.b
  let X := tighten4 bx.1.b Xc hw
  let W (k : Fin 5) : T3 (Ival α) := widths (RU k)
  let r2pos := posI X.r2.v
  let DA : Array ((α × Bool) × (α × Bool)) := (List.finRange 5).toArray.map fun k =>
    if k.val ≥ nreg then noD
    else if r2pos then
      (if (Xp k).2 = St.ok then l12Bounds (Xp k).1.b.rho.v X.rho (W k) true else noD)
    else ((zeroDn, true), rhoMaxU K X (W k))
  let D (k : Fin 5) : (α × Bool) × (α × Bool) := DA.getD k.val noD
  let w2 := X.w2.v
  let w3 := X.w3.v
  if !(w2.ok && w3.ok) || le w2.hi zeroDn || le w3.hi zeroDn then ⟨rows0 D, .zero, false, 0⟩ else
  let corner := le X.s.v.lo zeroDn && le X.ph.v.lo zeroDn
  if !(isPos w2.lo && isPos w3.lo) || !r2pos || corner then ⟨rows0 D, .trivial, corner, 0⟩ else
  match boxStates P X Xc hw with
  | none => empty
  | some st =>
  let ns := st.length
  if ns ≥ 3 || ns = 0 then ⟨rows0 D, .drop3, false, 0⟩ else
  let kk : List (Nat × Nat) :=
    match st with
    | [a] => [a]
    | [a, b] => [(min a.1 b.1, min a.2 b.2), a, b]
    | _ => []
  let sres : Int := if ns = 1 then singFreeSplitU L P K U X Xc hw else 0
  if sres < 0 then empty else
  let order := if sres = 1 then 2 else 1
  let C0 := centreIntegrandsBF Xc kk
  let J := boxJetsBF X order C0.1 C0.2.1 kk hw
  let peano := order = 2 && J.1.hok
  let FcA : Array (Option (List (Fin 9 → Ival α))) := (List.finRange 5).toArray.map fun k =>
    if k.val = 0 then some C0.2.2
    else if k.val < nreg && (Xp k).2 = St.ok then some (centreIntegrandsBF (Xp k).1.b kk).2.2
    else none
  let FJ := J.2.map (·.f)
  let rowOf (k : Fin 5) : MRow α :=
    let Dk := D k
    let Dp := Dk.2.1
    let Wk := W k
    let bnd : Array (Array ((α × Bool) × (α × Bool))) :=
      match FcA.getD k.val none with
      | some fcs => ((fcs.zip FJ).map fun p =>
          (List.finRange 9).toArray.map fun q =>
            if q.val = 0 then noD else l12Bounds (p.1 q) (p.2 q) Wk peano).toArray
      | none => #[]
    let LB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val noD).1
    let UB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val noD).2
    let Dm := if Dk.1.2 then Dk.1.1 else zeroDn
    if ns = 1 then
      ⟨clampLo (LB 0 1), fun ab => clampLo (LB 0 ⟨2 + ab.val, by have := ab.isLt; omega⟩),
        fun v => clampV Dp (UB 0 ⟨6 + v.val, by have := v.isLt; omega⟩), Dp, Dm, Dk.2.2⟩
    else
      ⟨clampLo (LB 0 1), fun ab => if ab.val = 0 then clampLo (LB 0 2) else zeroDn,
        fun v =>
          let a := UB 1 ⟨6 + v.val, by have := v.isLt; omega⟩
          let b := UB 2 ⟨6 + v.val, by have := v.isLt; omega⟩
          clampV Dp (addUp a.1 b.1, a.2 && b.2 && isFin (addUp a.1 b.1)), Dp, Dm, Dk.2.2⟩
  ⟨ks.map rowOf, if ns = 1 then (if peano then .peano else .plain) else .count2, false, 0⟩

/-- `uboxBoundsF` with the centre point geometry of region `k` read from `GT k` (meant to be
`pointGeoBF (centreBase L P K (regionsC U k)).1.b` for `k < nreg`, `geoDummy` otherwise), so that a
region and its refinement share it. -/
def uboxBoundsG (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat)
    (GT : Fin 5 → Thunk (Geo α × Tabs α)) : UOut α :=
  let rows0 (D : Fin 5 → (α × Bool) × (α × Bool)) := zeroRowsU D nreg
  let inf : Fin 5 → (α × Bool) × (α × Bool) := fun _ => noD
  let empty : UOut α := ⟨rows0 inf, .trivial, false, 2⟩
  if !checkStructure L P K then ⟨rows0 inf, .trivial, false, 1⟩ else
  let RU := regionsC U
  let ks : List (Fin 5) := (List.finRange 5).filter (·.val < nreg)
  let XpA : Array (BaseU α × St) := (List.finRange 5).toArray.map fun k =>
    if k.val < nreg then centreBase L P K (RU k) else (BaseU.dummy, St.uncert)
  let Xp (k : Fin 5) : BaseU α × St := XpA.getD k.val (BaseU.dummy, St.uncert)
  if ks.any fun k => (Xp k).2 = St.empty then empty else
  if (Xp 0).2 != St.ok then ⟨rows0 inf, .trivial, false, 1⟩ else
  let hw := hwOf U
  let bx := baseJetsU L P K U (some (Xp 0).1.bc) hw
  if bx.2 = St.empty then empty else
  if bx.2 != St.ok then ⟨rows0 inf, .trivial, false, 1⟩ else
  let Xc := (Xp 0).1.b
  let X := tighten4 bx.1.b Xc hw
  let W (k : Fin 5) : T3 (Ival α) := widths (RU k)
  let r2pos := posI X.r2.v
  let DA : Array ((α × Bool) × (α × Bool)) := (List.finRange 5).toArray.map fun k =>
    if k.val ≥ nreg then noD
    else if r2pos then
      (if (Xp k).2 = St.ok then l12Bounds (Xp k).1.b.rho.v X.rho (W k) true else noD)
    else ((zeroDn, true), rhoMaxU K X (W k))
  let D (k : Fin 5) : (α × Bool) × (α × Bool) := DA.getD k.val noD
  let w2 := X.w2.v
  let w3 := X.w3.v
  if !(w2.ok && w3.ok) || le w2.hi zeroDn || le w3.hi zeroDn then ⟨rows0 D, .zero, false, 0⟩ else
  let corner := le X.s.v.lo zeroDn && le X.ph.v.lo zeroDn
  if !(isPos w2.lo && isPos w3.lo) || !r2pos || corner then ⟨rows0 D, .trivial, corner, 0⟩ else
  match boxStates P X Xc hw with
  | none => empty
  | some st =>
  let ns := st.length
  if ns ≥ 3 || ns = 0 then ⟨rows0 D, .drop3, false, 0⟩ else
  let kk : List (Nat × Nat) :=
    match st with
    | [a] => [a]
    | [a, b] => [(min a.1 b.1, min a.2 b.2), a, b]
    | _ => []
  let sres : Int := if ns = 1 then singFreeSplitU L P K U X Xc hw else 0
  if sres < 0 then empty else
  let order := if sres = 1 then 2 else 1
  let C0 := centreIntegrandsBG (GT 0).get kk
  let J := boxJetsBF X order C0.1 C0.2.1 kk hw
  let peano := order = 2 && J.1.hok
  let FcA : Array (Option (List (Fin 9 → Ival α))) := (List.finRange 5).toArray.map fun k =>
    if k.val = 0 then some C0.2.2
    else if k.val < nreg && (Xp k).2 = St.ok then some (centreIntegrandsBG (GT k).get kk).2.2
    else none
  let FJ := J.2.map (·.f)
  let rowOf (k : Fin 5) : MRow α :=
    let Dk := D k
    let Dp := Dk.2.1
    let Wk := W k
    let bnd : Array (Array ((α × Bool) × (α × Bool))) :=
      match FcA.getD k.val none with
      | some fcs => ((fcs.zip FJ).map fun p =>
          (List.finRange 9).toArray.map fun q =>
            if q.val = 0 then noD else l12Bounds (p.1 q) (p.2 q) Wk peano).toArray
      | none => #[]
    let LB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val noD).1
    let UB (j : Nat) (q : Fin 9) : (α × Bool) := ((bnd.getD j #[]).getD q.val noD).2
    let Dm := if Dk.1.2 then Dk.1.1 else zeroDn
    if ns = 1 then
      ⟨clampLo (LB 0 1), fun ab => clampLo (LB 0 ⟨2 + ab.val, by have := ab.isLt; omega⟩),
        fun v => clampV Dp (UB 0 ⟨6 + v.val, by have := v.isLt; omega⟩), Dp, Dm, Dk.2.2⟩
    else
      ⟨clampLo (LB 0 1), fun ab => if ab.val = 0 then clampLo (LB 0 2) else zeroDn,
        fun v =>
          let a := UB 1 ⟨6 + v.val, by have := v.isLt; omega⟩
          let b := UB 2 ⟨6 + v.val, by have := v.isLt; omega⟩
          clampV Dp (addUp a.1 b.1, a.2 && b.2 && isFin (addUp a.1 b.1)), Dp, Dm, Dk.2.2⟩
  ⟨ks.map rowOf, if ns = 1 then (if peano then .peano else .plain) else .count2, false, 0⟩

/-- `refineU` with `uboxBoundsF`. -/
def refineUF (L : LevelC α) (P : CellP α) (K : CK α) : Nat → Nat → Nat → Box α → MRow α × Bool
  | 0, _, _, U =>
    let r := uboxBoundsF L P K U 1
    (r.rows.headD zeroRow, r.badp = 2)
  | fuel + 1, m, c, U =>
    let r := uboxBoundsF L P K U 1
    let multi := (r.type = .count2 || r.type = .drop3) && 0 < m
    let corner := r.corner && 0 < c
    if multi || corner then
      (halves U).foldl (fun acc H =>
        let x := refineUF L P K fuel (if multi then m - 1 else m) (if corner then c - 1 else c) H
        (addRow acc.1 x.1, acc.2 || x.2)) (zeroRow, r.badp = 2)
    else (r.rows.headD zeroRow, r.badp = 2)

/-- `refineUF` with `uboxBoundsG`: the centre point geometry `g` of `U` is given (from the parent
region), the halves get theirs from `geoTC`. -/
def refineUG (L : LevelC α) (P : CellP α) (K : CK α) :
    Nat → Nat → Nat → Box α → Thunk (Geo α × Tabs α) → MRow α × Bool
  | 0, _, _, U, g =>
    let r := uboxBoundsG L P K U 1 fun k => if k.val = 0 then g else geoDummy
    (r.rows.headD zeroRow, r.badp = 2)
  | fuel + 1, m, c, U, g =>
    let r := uboxBoundsG L P K U 1 fun k => if k.val = 0 then g else geoDummy
    let multi := (r.type = .count2 || r.type = .drop3) && 0 < m
    let corner := r.corner && 0 < c
    if multi || corner then
      (halves U).foldl (fun acc H =>
        let x := refineUG L P K fuel (if multi then m - 1 else m) (if corner then c - 1 else c) H
          (geoTC L P K H)
        (addRow acc.1 x.1, acc.2 || x.2)) (zeroRow, r.badp = 2)
    else (r.rows.headD zeroRow, r.badp = 2)

/-- The centre point geometries of the five regions of the unit `u`-box, as thunks (one array,
built once per cell, so that each thunk is forced at most once). -/
def geoR5 (L : LevelC α) (P : CellP α) (K : CK α) : Array (Thunk (Geo α × Tabs α)) :=
  #[geoTC L P K (regionsC unitBox 0), geoTC L P K (regionsC unitBox 1),
    geoTC L P K (regionsC unitBox 2), geoTC L P K (regionsC unitBox 3),
    geoTC L P K (regionsC unitBox 4)]

/-- **`cellBoundsC`** with `uboxBoundsG` and `refineUG`: the centre point geometry of each of the
four regions is computed once (`geoTC`, a `Thunk`) and shared by the cell's bounds and the
refinement of that region. Equal to `cellBoundsC` (`CellsFastEq.cellBoundsCF_eq`). -/
def cellBoundsCF (L : LevelC α) (P : CellP α) : CellOut α :=
  let K := cellConsts L P
  let G := geoR5 L P K
  let r := uboxBoundsG L P K unitBox 5 fun k => G.getD k.val geoDummy
  if r.badp != 0 then ⟨r.rows, r.type, r.corner, true⟩ else
  let dep0 : Option Nat :=
    if r.type = .count2 || r.type = .drop3 then some 1 else if r.type = .plain then some 0 else none
  let cdep : Nat := if r.corner then 2 else 0
  let dep : Option Nat := if r.corner then some (dep0.getD 1) else dep0
  match dep with
  | none => ⟨r.rows, r.type, r.corner, false⟩
  | some d =>
    let RU := regionsC (unitBox : Box α)
    let sub := [1, 2, 3, 4].map fun (k : Fin 5) =>
      refineUG L P K (d + cdep) d cdep (RU k) (G.getD k.val geoDummy)
    if sub.any (·.2) then
      ⟨zeroRowsU (fun _ => noD) 5, .trivial, r.corner, true⟩
    else
    let subR := sub.map (·.1)
    let refined := subR.foldl addRow zeroRow :: subR
    ⟨(r.rows.zip refined).map fun p => if p.2.ok then bestRow p.1 p.2 else p.1, r.type, r.corner,
      false⟩

end Fast

end Cells

end Gap2

end TSPCheckL2
