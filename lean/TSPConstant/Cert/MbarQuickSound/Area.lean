/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPCheck.Lower.MbarQuick.Area

/-!
# The area copies of WP-N8c equal the originals

Helper module of WP-N8c: every function of `TSPCheck/Lower/MbarQuick/Area.lean` equals the
function of WP-N2a, WP-N3a or WP-N8b that it copies, for every instance of `DirArith`, so
`interIvQ = Union4.interIv` (`interIvQ_eq`), the enclosure of Lemma A.1 (`lem:power`).
-/

namespace TSPConstant

namespace WP_N8c

open TSPCheck TSPCheck.WP_N8c TSPCheck.Union4 DirArith

variable {α : Type} [DirArith α]

/-- An entry of an array of the values of `f` on `0, …, n - 1`. -/
theorem getD_map_range {β : Type} (n : Nat) (f : Nat → β) (j : Nat) (hj : j < n) (d : β) :
    ((List.range n).map f).toArray.getD j d = f j := by
  simp [Array.getD, hj]

theorem invOddLoQ_eq (j : Nat) : invOddLoQ (α := α) j = Elem.invOddLo j := by
  unfold invOddLoQ invOddLoTab
  split
  · next h => exact getD_map_range 13 _ j h _
  · rfl

theorem invOddHiQ_eq (j : Nat) : invOddHiQ (α := α) j = Elem.invOddHi j := by
  unfold invOddHiQ invOddHiTab
  split
  · next h => exact getD_map_range 13 _ j h _
  · rfl

theorem atanHornerQ_eq (wl wh : α × Bool) :
    ∀ (n : Nat) (lower : Bool) (b : α × Bool),
      atanHornerQ wl wh n lower b = Elem.atanHorner wl wh n lower b
  | 0, _, _ => rfl
  | n + 1, lower, b => by
    simp only [atanHornerQ, Elem.atanHorner, invOddLoQ_eq, invOddHiQ_eq, atanHornerQ_eq wl wh n]

theorem atanSerLoQ_fun : @atanSerLoQ α _ = @Elem.atanSerLo α _ := by
  funext q
  simp only [atanSerLoQ, Elem.atanSerLo, atanHornerQ_eq]

theorem atanSerHiQ_fun : @atanSerHiQ α _ = @Elem.atanSerHi α _ := by
  funext q
  simp only [atanSerHiQ, Elem.atanSerHi, atanHornerQ_eq]

theorem atanLoQ_fun : @atanLoQ α _ = @Elem.atanLo α _ := by
  funext z
  simp only [atanLoQ, Elem.atanLo, atanSerLoQ_fun]

theorem atanHiQ_fun : @atanHiQ α _ = @Elem.atanHi α _ := by
  funext z
  simp only [atanHiQ, Elem.atanHi, atanSerHiQ_fun]

theorem acosLoQ_fun : @acosLoQ α _ = @Elem.acosLo α _ := by
  funext x
  simp only [acosLoQ, Elem.acosLo, atanLoQ_fun]

theorem acosHiQ_fun : @acosHiQ α _ = @Elem.acosHi α _ := by
  funext x
  simp only [acosHiQ, Elem.acosHi, atanHiQ_fun]

theorem acosIvQ_fun : @acosIvQ α _ = @Lens.acosIv α _ := by
  funext k c
  unfold acosIvQ Lens.acosIv
  rw [acosLoQ_fun, acosHiQ_fun] <;> rfl

theorem formIvQ_fun : @formIvQ α _ = @Lens.formIv α _ := by
  funext k s t r
  unfold formIvQ Lens.formIv
  rw [acosIvQ_fun] <;> rfl

theorem lensSideQ_fun : @lensSideQ α _ = @Lens.lensSide α _ := by
  funext k s t ρ
  unfold lensSideQ Lens.lensSide
  rw [formIvQ_fun] <;> rfl

theorem lens2Q_fun : @lens2Q α _ = @lens2 α _ := by
  funext d e
  unfold lens2Q lens2 Lens.lensIv
  rw [lensSideQ_fun] <;> rfl

theorem capIvQ_fun : @capIvQ α _ = @Union4.capIv α _ := by
  funext d vx vy wx wy
  unfold capIvQ Union4.capIv
  rw [atanLoQ_fun, atanHiQ_fun] <;> rfl

theorem formulaIvQ_fun : @formulaIvQ α _ = @formulaIv α _ := by
  funext ds p vs
  unfold formulaIvQ formulaIv
  rw [capIvQ_fun] <;> rfl

theorem fallbackIvQ_fun : @fallbackIvQ α _ = @fallbackIv α _ := by
  funext ds
  unfold fallbackIvQ fallbackIv
  rw [lens2Q_fun] <;> rfl

theorem generalIvQ_fun : @generalIvQ α _ = @generalIv α _ := by
  funext ds
  unfold generalIvQ generalIv
  rw [formulaIvQ_fun] <;> rfl

/-- **The area copy equals `Union4.interIv`.** -/
theorem interIvQ_eq (ds : List (Dk α)) : interIvQ ds = interIv ds := by
  unfold interIvQ interIv
  rw [lens2Q_fun, generalIvQ_fun, fallbackIvQ_fun] <;> rfl

end WP_N8c

end TSPConstant
