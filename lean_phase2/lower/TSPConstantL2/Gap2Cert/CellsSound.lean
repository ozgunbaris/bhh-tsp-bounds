/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsMap
import TSPConstantL2.Gap2Cert.Subcell
import TSPCheckL2.Gap2.CellsBox
import TSPConstant.Num.Model

/-!
# G12 (v): aligned cells, the interface for the band checker

* `subLo k`, `subHi k`: the parameter box of row `k` of `Cells.cellBoundsC` (`k = 0` the unit cube,
  `k = 1 + ir + 2 js` the sub-cell `u₁ ∈ [ir/2, (ir+1)/2]`, `u₂ ∈ [js/2, (js+1)/2]`,
  `u₃ ∈ [0, 1]`); `subCellSet κ c t X k` is the image of the open box under the cell map
  `alignedMap κ c t X` (the set of the sub-cell in `GapData2`).
* `CellRel P X`: the checker parameters `P` enclose the real parameters `X` of a cell.
* `mainOfRow`: the columns of a row as `MainC` (the map `Band.mainOf` of `BandSound.lean`).
* `mainValid_of_u` (proved): `MainC.Valid` on a set between the images of the open and the closed
  parameter box follows from the six inequalities for the integrals over the closed parameter box
  of `jac · (ρ h) ∘ x` (change of variables `CMap.integral_cell_eq`). These are the integrals that
  Lemma 3.12 bounds when it is applied to the `u`-jets of `cellBoundsC`.
* `disjoint_image_obox` (proved): images of disjoint open parameter boxes inside a set where the map
  is injective are disjoint (the four sub-cells of one cell).
* `AlignedRowsHyp L κ c t` (named hypothesis, open): the row of sub-cell `k + 1` of `cellBoundsC`
  with flag `ok`, of a cell with `badp = false`, satisfies `MainC.Valid` on `subCellSet`, and the
  sub-cell lies in the hull box of `subcellHulls`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (MRow zeroRow)
open TSPCheckL2.Gap2.Cells (CellP Face cellBoundsC subcellHulls)

/-! ## Parameter boxes and sub-cell sets -/

/-- Lower corner of the parameter box of row `k`. -/
def subLo (k : Fin 5) : Fin 3 → ℝ := fun i =>
  match k.val, i.val with
  | 2, 0 => 1 / 2
  | 4, 0 => 1 / 2
  | 3, 1 => 1 / 2
  | 4, 1 => 1 / 2
  | _, _ => 0

/-- Upper corner of the parameter box of row `k`. -/
def subHi (k : Fin 5) : Fin 3 → ℝ := fun i =>
  match k.val, i.val with
  | 1, 0 => 1 / 2
  | 3, 0 => 1 / 2
  | 1, 1 => 1 / 2
  | 2, 1 => 1 / 2
  | _, _ => 1

/-- The set of row `k` of an aligned cell: the image of the open parameter box. -/
def subCellSet (κ c t : ℝ) (X : CellR) (k : Fin 5) : Set MainCell.P3 :=
  (alignedMap κ c t X).map '' obox (subLo k) (subHi k)

/-! ## Change of variables for the main columns -/

/-- **`MainC.Valid` from the parameter box.** For a set `C` between the images of the open and the
closed parameter box `[a, b]` of a cell map that is differentiable on the closed box and has
positive diagonal factors on the open box, the six inequalities of `MainC.Valid` follow from the
same inequalities for the integrals of `jac · (ρ h) ∘ x` over the closed box. -/
theorem mainValid_of_u {m : CMap} {a b : Fin 3 → ℝ} {C : Set MainCell.P3} (h1 : m.map '' obox a b ⊆ C)
    (h2 : C ⊆ m.map '' cbox a b) (hd : ∀ u ∈ cbox a b, CMap.DiffAt m u) (hh : 0 < m.h)
    (hdf : 0 < m.df) (hw : ∀ u ∈ obox a b, 0 < m.sw (m.R u))
    (hp : ∀ u ∈ obox a b, 0 < m.pw (m.R u, m.S u)) {κ c t : ℝ} (B : MainC)
    (hM : B.M ≤ ∫ u in cbox a b, m.jac u *
      (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * GmQ κ c t (m.map u)))
    (hW : ∀ x y, B.W x y ≤ ∫ u in cbox a b, m.jac u *
      (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * DltQ κ c t (m.map u) x y))
    (hI : ∀ x y, B.I x y ≤ ∫ u in cbox a b, m.jac u *
      (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * DltQ κ c t (m.map u) x y))
    (hV : ∀ x y, ∫ u in cbox a b, m.jac u *
      (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * EvQ κ c t (m.map u) x y) ≤ B.V x y)
    (hDp : ∫ u in cbox a b, m.jac u * rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 ≤ B.Dp)
    (hDm : B.Dm ≤ ∫ u in cbox a b, m.jac u * rho (m.map u).1 (m.map u).2.1 (m.map u).2.2) :
    B.Valid κ c t C := by
  have E := fun g => CMap.integral_cell_eq h1 h2 hd hh hdf hw hp g
  refine ⟨?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, ?_, ?_⟩
  · rw [E]; exact hM
  · rw [E]; exact hW x y
  · rw [E]; exact hI x y
  · rw [E]; exact hV x y
  · rw [E]; exact hDp
  · rw [E]; exact hDm

/-- Images of open parameter boxes that are separated in one coordinate are disjoint when the map
is injective on a set containing both boxes. -/
theorem disjoint_image_obox {m : CMap} {U : Set MainCell.P3} (hinj : InjOn m.map U) {a b a' b' : Fin 3 → ℝ}
    (hs : obox a b ⊆ U) (ht : obox a' b' ⊆ U) (i : Fin 3) (hi : b i ≤ a' i) :
    Disjoint (m.map '' obox a b) (m.map '' obox a' b') := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
  have := hinj (ht hv) (hs hu) e
  subst this
  have h1 := (TSPConstantL2.Gap2.MainCell.mem_obox_iff.1 hu i).2
  have h2 := (TSPConstantL2.Gap2.MainCell.mem_obox_iff.1 hv i).1
  linarith

/-! ## Checker parameters and the named hypothesis -/

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `r₃* = (-c - t)/(2κ - 1)` (`o ∈ B₃` for `r₃ ≤ r₃*`). -/
def rStarR (κ c t : ℝ) : ℝ := (-c - t) / (2 * κ - 1)

/-- A checker face encloses a real face; a constant face is an angle in `[0, π]`, and the `π` face
(rank `3`) is the real `π`. -/
def FaceRel : Face α → FaceR → Prop
  | .const lo hi, .const v =>
    val lo ≤ v ∧ v ≤ val hi ∧ 0 ≤ v ∧ v ≤ Real.pi ∧
      (TSPCheckL2.Gap2.Cells.rankF (Face.const lo hi) = 3 → v = Real.pi)
  | .c2, .c2 => True
  | .c3, .c3 => True
  | _, _ => False

/-- The checker parameters `P` enclose the real parameters `X` of a cell; edges marked `r₃*`
are the real `r₃*`. -/
structure CellRel (κ c t : ℝ) (P : CellP α) (X : CellR) : Prop where
  r3a : val P.r3a.1 ≤ X.r3a ∧ X.r3a ≤ val P.r3a.2
  r3b : val P.r3b.1 ≤ X.r3b ∧ X.r3b ≤ val P.r3b.2
  r3aS : P.r3aStar = true → X.r3a = rStarR κ c t
  r3bS : P.r3bStar = true → X.r3b = rStarR κ c t
  sl : P.sln = X.sln ∧ P.sld = X.sld ∧ val P.slc = X.slc
  sh : P.shn = X.shn ∧ P.shd = X.shd ∧ val P.shc = X.shc
  lo : FaceRel P.tlo X.lo
  hi : FaceRel P.thi X.hi
  f : P.fln = X.fln ∧ P.fld = X.fld ∧ P.fhn = X.fhn ∧ P.fhd = X.fhd

/-- The index of the column `W ab` (`00, 10, 01, 11`). -/
def wIx (a b : Bool) : Fin 4 := match a, b with
  | false, false => 0 | true, false => 1 | false, true => 2 | true, true => 3

/-- The columns of a checker row as `MainC` (the map `Band.mainOf`): `W ab`, `I ab ↦ W (idx ab)`,
`V 10, 01, 11 ↦ V 0, 1, 2`, `V 00 ↦ D⁺`. -/
def mainOfRow (r : MRow α) : MainC where
  M := val r.M
  W a b := val (r.W (wIx a b))
  I a b := val (r.W (wIx a b))
  V a b := match a, b with
    | true, false => val (r.V 0)
    | false, true => val (r.V 1)
    | true, true => val (r.V 2)
    | false, false => val r.Dp
  Dp := val r.Dp
  Dm := val r.Dm

/-- **Named hypothesis** (open; the analogue of `Band.MainRowsHyp` for aligned cells): for a cell
whose checker parameters enclose its real parameters and whose bounds have `badp = false`, the row
of sub-cell `k + 1` with flag `ok` satisfies `MainC.Valid` on `subCellSet`. -/
def AlignedRowsHyp (L : LevelC α) (κ c t : ℝ) : Prop :=
  ∀ (P : CellP α) (X : CellR), CellRel κ c t P X → (cellBoundsC L P).badp = false → ∀ k : Fin 4,
    ((cellBoundsC L P).rows.getD (k.val + 1) zeroRow).ok = true →
    (mainOfRow ((cellBoundsC L P).rows.getD (k.val + 1) zeroRow)).Valid κ c t
      (subCellSet κ c t X k.succ)

/-- **Named hypothesis** (proved as `alignedHullHyp_holds`, `CellsHull.lean`): for a cell whose
bounds have `badp = false` (so the structure check passed), every point of a sub-cell lies in its
hull box from `subcellHulls` (used for the table cells `Z_k`). -/
def AlignedHullHyp (L : LevelC α) (κ c t : ℝ) : Prop :=
  ∀ (P : CellP α) (X : CellR) (H : List (TSPCheckL2.Gap2.MainCell.Box α)), CellRel κ c t P X →
    (cellBoundsC L P).badp = false → subcellHulls L P = some H → ∀ (k : Fin 5),
      ∀ q ∈ subCellSet κ c t X k,
      ∀ B ∈ H[k.val]?, val B.r3lo ≤ q.1 ∧ q.1 ≤ val B.r3hi ∧ val B.slo ≤ q.2.1 ∧
        q.2.1 ≤ val B.shi ∧ val B.phlo ≤ q.2.2 ∧ q.2.2 ≤ val B.phhi

end Cells

end

end Gap2

end TSPConstantL2
