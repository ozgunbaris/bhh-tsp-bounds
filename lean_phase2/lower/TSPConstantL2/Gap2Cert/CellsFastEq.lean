/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheckL2.Gap2.CellsFast
import TSPConstantL2.Gap2Cert.MainFastEq

/-!
# `cellBoundsCF = cellBoundsC`

For every `DirArith` instance and every input, the fast aligned-cell checker
`Cells.Fast.cellBoundsCF` of `TSPCheckL2/Gap2/CellsFast.lean` returns the same rows, type and flags
as `Cells.cellBoundsC` (**`cellBoundsCF_eq`**, function form `cellBoundsCF_fun`). Each fast
function differs from its original only by `geomFromBaseF` in place of `geomFromBase`
(`MainFastEq.geomFromBaseF_fun`) or by fast callees proved equal before it; `refineUF` by induction
on the fuel. `uboxBoundsG` and `refineUG` (speed round 4) read the centre point geometry of a region
from a thunk; they equal `uboxBoundsF`, `refineUF` when the thunk holds
`pointGeoBF (centreBase …).1.b` (`uboxBoundsG_eq`, `refineUG_eq`).
-/

namespace TSPConstantL2

namespace Gap2

namespace CellsFastEq

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPCheckL2.Gap2 TSPCheckL2.Gap2.MainCell
open TSPCheckL2.Gap2.Cells

variable {α : Type} [DirArith α]

theorem pointEvalBF_fun :
    (Fast.pointEvalBF : Base α → List (Nat × Nat) → GeoC α × List (StateC α)) = pointEvalB := by
  funext b ks
  unfold Fast.pointEvalBF pointEvalB
  rw [MainFastEq.geomFromBaseF_fun]

theorem centreIntegrandsBF_fun :
    (Fast.centreIntegrandsBF : Base α → List (Nat × Nat) →
      GeoC α × List (StateC α) × List (Fin 9 → Ival α)) = centreIntegrandsB := by
  funext b ks
  unfold Fast.centreIntegrandsBF centreIntegrandsB
  rw [pointEvalBF_fun]

theorem boxJetsBF_fun :
    (Fast.boxJetsBF : Base α → Nat → GeoC α → List (StateC α) → List (Nat × Nat) → T3 α →
      Geo α × List (HJ α)) = boxJetsB := by
  funext b order C S ks hw
  unfold Fast.boxJetsBF boxJetsB
  rw [MainFastEq.geomFromBaseF_fun]

theorem uboxBoundsF_fun :
    (Fast.uboxBoundsF : LevelC α → CellP α → CK α → Box α → Nat → UOut α) = uboxBounds := by
  funext L P K U nreg
  unfold Fast.uboxBoundsF uboxBounds
  rw [centreIntegrandsBF_fun, boxJetsBF_fun]
  rfl

theorem refineUF_eq (L : LevelC α) (P : CellP α) (K : CK α) (fuel m c : Nat) (U : Box α) :
    Fast.refineUF L P K fuel m c U = refineU L P K fuel m c U := by
  induction fuel generalizing m c U with
  | zero => simp only [Fast.refineUF, refineU, uboxBoundsF_fun]
  | succ n ih => simp only [Fast.refineUF, refineU, uboxBoundsF_fun, ih]

theorem refineUF_fun :
    (Fast.refineUF : LevelC α → CellP α → CK α → Nat → Nat → Nat → Box α → MRow α × Bool) =
      refineU := by
  funext L P K fuel m c U
  exact refineUF_eq L P K fuel m c U

/-- The centre base of region `k` in `uboxBoundsF` (its array `XpA` read at `k`). -/
def XpF (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) (k : Fin 5) :
    BaseU α × St :=
  ((List.finRange 5).toArray.map fun k =>
    if k.val < nreg then centreBase L P K (regionsC U k) else (BaseU.dummy, St.uncert)).getD k.val
    (BaseU.dummy, St.uncert)

theorem XpF_val (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat) (k : Fin 5) :
    XpF L P K U nreg k =
      if k.val < nreg then centreBase L P K (regionsC U k) else (BaseU.dummy, St.uncert) := by
  unfold XpF
  simp [Array.getD, k.isLt]

theorem centreIntegrandsBG_pt (b : Base α) (ks : List (Nat × Nat)) :
    Fast.centreIntegrandsBG (Fast.pointGeoBF b) ks = Fast.centreIntegrandsBF b ks := rfl

/-- `uboxBoundsG = uboxBoundsF` when `GT k` holds the point geometry of the centre base of
region `k`. -/
theorem uboxBoundsG_eq (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (nreg : Nat)
    (GT : Fin 5 → Thunk (Geo α × Tabs α))
    (h : ∀ k, (GT k).get = Fast.pointGeoBF (XpF L P K U nreg k).1.b) :
    Fast.uboxBoundsG L P K U nreg GT = Fast.uboxBoundsF L P K U nreg := by
  unfold Fast.uboxBoundsG Fast.uboxBoundsF
  simp only [h, XpF, centreIntegrandsBG_pt]

theorem refineUG_eq (L : LevelC α) (P : CellP α) (K : CK α) (fuel : Nat) :
    ∀ (m c : Nat) (U : Box α) (g : Thunk (Geo α × Tabs α)),
      g.get = Fast.pointGeoBF (centreBase L P K U).1.b →
      Fast.refineUG L P K fuel m c U g = Fast.refineUF L P K fuel m c U := by
  have hG : ∀ (U : Box α) (g : Thunk (Geo α × Tabs α)),
      g.get = Fast.pointGeoBF (centreBase L P K U).1.b →
      Fast.uboxBoundsG L P K U 1 (fun k => if k.val = 0 then g else Fast.geoDummy) =
        Fast.uboxBoundsF L P K U 1 := by
    intro U g hg
    apply uboxBoundsG_eq
    intro k
    rw [XpF_val]
    by_cases hk : k.val = 0
    · have hk0 : k = 0 := Fin.ext hk
      subst hk0
      exact hg
    · simp only [hk, if_false, show ¬ k.val < 1 by omega]
      rfl
  induction fuel with
  | zero =>
    intro m c U g hg
    simp only [Fast.refineUG, Fast.refineUF, hG U g hg]
  | succ n ih =>
    intro m c U g hg
    simp only [Fast.refineUG, Fast.refineUF, hG U g hg]
    have hh : ∀ (m' c' : Nat) (H : Box α), Fast.refineUG L P K n m' c' H (Fast.geoTC L P K H) =
        Fast.refineUF L P K n m' c' H := fun m' c' H => ih m' c' H _ rfl
    simp only [hh]

theorem geoR5_get (L : LevelC α) (P : CellP α) (K : CK α) (k : Fin 5) :
    ((Fast.geoR5 L P K).getD k.val Fast.geoDummy).get =
      Fast.pointGeoBF (centreBase L P K (regionsC unitBox k)).1.b := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨n + 5, h⟩ => exact absurd h (by omega)

/-- **`cellBoundsCF = cellBoundsC`** for every instance and every input. -/
theorem cellBoundsCF_eq (L : LevelC α) (P : CellP α) :
    Fast.cellBoundsCF L P = cellBoundsC L P := by
  have hu : Fast.uboxBoundsG L P (cellConsts L P) unitBox 5
      (fun k => (Fast.geoR5 L P (cellConsts L P)).getD k.val Fast.geoDummy) =
      Fast.uboxBoundsF L P (cellConsts L P) unitBox 5 :=
    uboxBoundsG_eq _ _ _ _ _ _ fun k => by rw [geoR5_get, XpF_val, if_pos k.isLt]
  have hr : ∀ (k : Fin 5) (fuel m c : Nat),
      Fast.refineUG L P (cellConsts L P) fuel m c (regionsC unitBox k)
        ((Fast.geoR5 L P (cellConsts L P)).getD k.val Fast.geoDummy) =
      Fast.refineUF L P (cellConsts L P) fuel m c (regionsC unitBox k) :=
    fun k fuel m c => refineUG_eq L P _ fuel m c _ _ (geoR5_get L P _ k)
  unfold Fast.cellBoundsCF cellBoundsC
  simp only [hu, hr]
  rw [uboxBoundsF_fun, refineUF_fun]
  rfl

theorem cellBoundsCF_fun :
    (Fast.cellBoundsCF : LevelC α → CellP α → CellOut α) = cellBoundsC :=
  funext fun L => funext fun P => cellBoundsCF_eq L P

end CellsFastEq

end Gap2

end TSPConstantL2
