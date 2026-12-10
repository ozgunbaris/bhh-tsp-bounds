/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Union3.Area

/-!
# The exact area of a triangle

Helper module of WP-N8 (record `lean_work/wp/WP-N8.md`, Option 1 for Lemma A.1 `lem:power`,
item (a)): the triangle `triSet A B C` of WP-N3b with positive orientation has area exactly
`cross2 (B - A) (C - A) / 2`. WP-N3b proved the upper bound `volume_triSet_le`; the lower bound
here is the reverse inclusion of the same linear image of the standard simplex. The exact area is
the polygon part of the lower bound for the intersection of three or four disks.
-/

open MeasureTheory Set
open BHHBounds (Pt)

namespace TSPConstant

namespace WP_N8

open WP_N3b

/-- **The area of a triangle**, exact form: the reverse inclusion of `volume_triSet_le`. -/
theorem volume_triSet_eq {A B C : Pt} (hD : 0 < cross2 (B - A) (C - A)) :
    volume (triSet A B C) = ENNReal.ofReal (cross2 (B - A) (C - A) / 2) := by
  refine le_antisymm (volume_triSet_le hD) ?_
  set D := cross2 (B - A) (C - A)
  set M := linPair (B - A) (C - A)
  set S : Set Pt := {p | 0 ≤ p.2 ∧ 0 ≤ 1 * p.1 - 0 * p.2 ∧ 0 ≤ 1 * (1 - p.1) - (1 - 0) * p.2}
  have hS : volume S = ENNReal.ofReal (1 * 1 / 2) :=
    BHHBounds.Geometry.volume_closedTriangle one_pos one_pos
  have hsub : (fun x => x + (-A)) ⁻¹' (M '' S) ⊆ triSet A B C := by
    rintro x ⟨p, ⟨h1, h2, h3⟩, hx⟩
    have hx1 : x.1 = A.1 + p.1 * (B - A).1 + p.2 * (C - A).1 := by
      have := congrArg Prod.fst hx
      simp only [M, linPair, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.fst_neg] at this
      linarith
    have hx2 : x.2 = A.2 + p.1 * (B - A).2 + p.2 * (C - A).2 := by
      have := congrArg Prod.snd hx
      simp only [M, linPair, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.snd_neg] at this
      linarith
    have e1 : cross2 (C - B) (x - B) = D * (1 - p.1 - p.2) := by
      simp only [D, cross2, Prod.fst_sub, Prod.snd_sub] at hx1 hx2 ⊢
      rw [hx1, hx2]
      ring
    have e2 : cross2 (A - C) (x - C) = D * p.1 := by
      simp only [D, cross2, Prod.fst_sub, Prod.snd_sub] at hx1 hx2 ⊢
      rw [hx1, hx2]
      ring
    have e3 : cross2 (B - A) (x - A) = D * p.2 := by
      simp only [D, cross2, Prod.fst_sub, Prod.snd_sub] at hx1 hx2 ⊢
      rw [hx1, hx2]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]
      exact mul_nonneg hD.le (by linarith)
    · rw [e2]
      exact mul_nonneg hD.le (by linarith)
    · rw [e3]
      exact mul_nonneg hD.le h1
  calc ENNReal.ofReal (D / 2) = ENNReal.ofReal |D| * ENNReal.ofReal (1 * 1 / 2) := by
        rw [abs_of_pos hD, ← ENNReal.ofReal_mul hD.le]
        congr 1
        ring
    _ = volume (M '' S) := by
        rw [Measure.addHaar_image_linearMap, det_linPair, hS]
    _ = volume ((fun x => x + (-A)) ⁻¹' (M '' S)) :=
        (measure_preimage_add_right volume (-A) (M '' S)).symm
    _ ≤ volume (triSet A B C) := measure_mono hsub

/-- The exact area of a positively oriented triangle as a real number. -/
theorem area_triSet_eq {A B C : Pt} (hD : 0 < cross2 (B - A) (C - A)) :
    area (triSet A B C) = cross2 (B - A) (C - A) / 2 := by
  unfold area
  rw [volume_triSet_eq hD, ENNReal.toReal_ofReal (by linarith)]

end WP_N8

end TSPConstant
