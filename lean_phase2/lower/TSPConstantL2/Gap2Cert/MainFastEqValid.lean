/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainFastEq
import TSPConstantL2.Gap2Cert.MainRefine

/-!
# `MainCell.cellBounds_valid` for the fast checker

`cellBoundsF_valid` and `cellBoundsF_valid_get` are `MainCell.cellBounds_valid` and
`MainCell.cellBounds_valid_get` (`MainRefine.lean`) with `Fast.cellBoundsF` in place of
`cellBounds`, by `MainFastEq.cellBoundsF_eq`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (Box MRow regions)
open TSPCheckL2.Gap2 (LevelC)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **`cellBounds_valid` for `cellBoundsF`.** -/
theorem cellBoundsF_valid (hz : isFin (zeroDn : α) = true)
    (hzu : isFin (zeroUp : α) = true)
    (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) :
    ∃ g : Fin 5 → MRow α, (TSPCheckL2.Gap2.MainCell.Fast.cellBoundsF L B).1 = (List.finRange 5).map g ∧
      ∀ k : Fin 5, (g k).ok = true → ∀ C : Set P3,
        obox (boxLo (regions B k)) (boxHi (regions B k)) ⊆ C →
        C ⊆ cbox (boxLo (regions B k)) (boxHi (regions B k)) →
        ∀ v00 : ℝ, ∫ q in C, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false ≤ v00 →
          (mainCOf (g k) v00).Valid κ c t C := by
  rw [MainFastEq.cellBoundsF_eq]
  exact cellBounds_valid hz hzu hAG hH hL hκh hκ1 hB

/-- **`cellBounds_valid_get` for `cellBoundsF`.** -/
theorem cellBoundsF_valid_get (hz : isFin (zeroDn : α) = true)
    (hzu : isFin (zeroUp : α) = true)
    (hAG : TriAGHyp α) (hH : TriHessHyp α) {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t)
    (hκh : 1 / 2 ≤ κ) (hκ1 : κ ≤ 1) {B : Box α} (hB : GeomBox B) (k : Fin 5) {r : MRow α}
    (hr : (TSPCheckL2.Gap2.MainCell.Fast.cellBoundsF L B).1[k.val]? = some r) (ho : r.ok = true)
    {C : Set P3}
    (h1 : obox (boxLo (regions B k)) (boxHi (regions B k)) ⊆ C)
    (h2 : C ⊆ cbox (boxLo (regions B k)) (boxHi (regions B k))) {v00 : ℝ}
    (hv : ∫ q in C, rho q.1 q.2.1 q.2.2 * EvQ κ c t q false false ≤ v00) :
    (mainCOf r v00).Valid κ c t C := by
  rw [MainFastEq.cellBoundsF_eq] at hr
  exact cellBounds_valid_get hz hzu hAG hH hL hκh hκ1 hB k hr ho h1 h2 hv

end MainCell

end Gap2

end TSPConstantL2
