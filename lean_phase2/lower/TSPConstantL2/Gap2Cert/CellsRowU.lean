/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsRhoU

/-!
# G12 (v): `uboxBounds` restated

`uboxBounds_eq` restates `TSPCheckL2.Gap2.Cells.uboxBounds` (by `rfl`) with named parts: the
centre runs of the regions (`xpU`), the box run (`bxU`), the tightened base jets (`xU`), the pairs
`D` (`dU`), the centre integrands of the regions (`fcU`) and the rows (`rowO`, equal to
`MainCell.rowCore` with the centre integrands `o.getD []`, `rowO_eq`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Box Base Jet MRow row0 CType l12Bounds widths hwOf posI clampLo
  clampV)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP CK St BaseU baseJetsU centreBase regionsC noD zeroRowsU rhoMaxU
  tighten4 boxStates singFreeSplitU centreIntegrandsB boxJetsB UOut uboxBounds checkStructure)

variable {α : Type} [DirArith α]

/-- `Xp k` of `uboxBounds`: the centre run of region `k`. -/
def xpU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) (k : Fin 5) :
    BaseU α × St :=
  ((List.finRange 5).toArray.map fun k =>
    if k.val < nreg then centreBase L P K (regionsC U k) else (BaseU.dummy, St.uncert)).getD k.val
    (BaseU.dummy, St.uncert)

/-- `bx` of `uboxBounds`: the run on the box with the centre data of region `0`. -/
def bxU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) : BaseU α × St :=
  baseJetsU L P K U (some (xpU L P K U nreg 0).1.bc) (hwOf U)

/-- `X` of `uboxBounds`: the tightened base jets. -/
def xU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) : Base α :=
  tighten4 (bxU L P K U nreg).1.b (xpU L P K U nreg 0).1.b (hwOf U)

/-- `D k` of `uboxBounds`. -/
def dU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) (k : Fin 5) :
    (α × Bool) × (α × Bool) :=
  ((List.finRange 5).toArray.map fun k =>
    if k.val ≥ nreg then noD
    else if posI (xU L P K U nreg).r2.v then
      (if (xpU L P K U nreg k).2 = St.ok then
        l12Bounds (xpU L P K U nreg k).1.b.rho.v (xU L P K U nreg).rho (widths (regionsC U k)) true
        else noD)
    else ((zeroDn, true), rhoMaxU K (xU L P K U nreg) (widths (regionsC U k)))).getD k.val noD

/-- `FcA.getD k none` of `uboxBounds`. -/
def fcU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) (kk : List (ℕ × ℕ))
    (c0 : List (Fin 9 → Ival α)) (k : Fin 5) : Option (List (Fin 9 → Ival α)) :=
  ((List.finRange 5).toArray.map fun k =>
    if k.val = 0 then some c0
    else if k.val < nreg && (xpU L P K U nreg k).2 = St.ok then
      some (centreIntegrandsB (xpU L P K U nreg k).1.b kk).2.2
    else none).getD k.val none

/-- `rowOf` of `uboxBounds` from its parts. -/
def rowO (ns : Nat) (Dk : (α × Bool) × (α × Bool)) (Wk : TSPCheckL2.Gap2.MainCell.T3 (Ival α))
    (o : Option (List (Fin 9 → Ival α))) (FJ : List (Fin 9 → Jet α)) (peano : Bool) : MRow α :=
  let Dp := Dk.2.1
  let bnd : Array (Array ((α × Bool) × (α × Bool))) :=
    match o with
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

theorem rowO_eq (ns : Nat) (Dk : (α × Bool) × (α × Bool)) (Wk : TSPCheckL2.Gap2.MainCell.T3 (Ival α))
    (o : Option (List (Fin 9 → Ival α))) (FJ : List (Fin 9 → Jet α)) (peano : Bool) :
    rowO ns Dk Wk o FJ peano = MainCell.rowCore ns Dk Wk (o.getD []) FJ peano := by
  cases o <;> rfl

/-- The rows of the last branch of `uboxBounds`. -/
def finalU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat)
    (st : List (ℕ × ℕ)) : UOut α :=
  let ns := st.length
  let kk := MainCell.kkOf st
  let sres : Int := if ns = 1 then
    singFreeSplitU L P K U (xU L P K U nreg) (xpU L P K U nreg 0).1.b (hwOf U) else 0
  if sres < 0 then ⟨zeroRowsU (fun _ => noD) nreg, .trivial, false, 2⟩ else
  let order := if sres = 1 then 2 else 1
  let C0 := centreIntegrandsB (xpU L P K U nreg 0).1.b kk
  let J := boxJetsB (xU L P K U nreg) order C0.1 C0.2.1 kk (hwOf U)
  let peano := order = 2 && J.1.hok
  ⟨((List.finRange 5).filter (·.val < nreg)).map fun k => rowO ns (dU L P K U nreg k)
      (widths (regionsC U k)) (fcU L P K U nreg kk C0.2.2 k) (J.2.map (·.f)) peano,
    if ns = 1 then (if peano then .peano else .plain) else .count2, false, 0⟩

theorem uboxBounds_eq (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) :
    uboxBounds L P K U nreg =
      if !checkStructure L P K then ⟨zeroRowsU (fun _ => noD) nreg, .trivial, false, 1⟩ else
      if ((List.finRange 5).filter (·.val < nreg)).any fun k => (xpU L P K U nreg k).2 = St.empty
        then ⟨zeroRowsU (fun _ => noD) nreg, .trivial, false, 2⟩ else
      if (xpU L P K U nreg 0).2 != St.ok then ⟨zeroRowsU (fun _ => noD) nreg, .trivial, false, 1⟩
        else
      if (bxU L P K U nreg).2 = St.empty then ⟨zeroRowsU (fun _ => noD) nreg, .trivial, false, 2⟩
        else
      if (bxU L P K U nreg).2 != St.ok then ⟨zeroRowsU (fun _ => noD) nreg, .trivial, false, 1⟩
        else
      if !((xU L P K U nreg).w2.v.ok && (xU L P K U nreg).w3.v.ok) ||
          le (xU L P K U nreg).w2.v.hi zeroDn || le (xU L P K U nreg).w3.v.hi zeroDn then
        ⟨zeroRowsU (dU L P K U nreg) nreg, .zero, false, 0⟩ else
      if !(isPos (xU L P K U nreg).w2.v.lo && isPos (xU L P K U nreg).w3.v.lo) ||
          !posI (xU L P K U nreg).r2.v ||
          (le (xU L P K U nreg).s.v.lo zeroDn && le (xU L P K U nreg).ph.v.lo zeroDn) then
        ⟨zeroRowsU (dU L P K U nreg) nreg, .trivial,
          le (xU L P K U nreg).s.v.lo zeroDn && le (xU L P K U nreg).ph.v.lo zeroDn, 0⟩ else
      match boxStates P (xU L P K U nreg) (xpU L P K U nreg 0).1.b (hwOf U) with
      | none => ⟨zeroRowsU (fun _ => noD) nreg, .trivial, false, 2⟩
      | some st =>
        if st.length ≥ 3 || st.length = 0 then ⟨zeroRowsU (dU L P K U nreg) nreg, .drop3, false, 0⟩
        else finalU L P K U nreg st := rfl

end Cells

end

end Gap2

end TSPConstantL2
