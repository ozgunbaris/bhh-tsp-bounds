/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Plane.Polar

/-!
# Areas of the pieces of Sections 8.3 and 8.4 under rotation, scaling and reflection

Helper module of `Prob/Poisson/Open` (package WP-P5b, BLUEPRINT.md Section 4.1). The limits of
`Prob/Poisson/Open` carry areas of plane sets at the vertices of the triangle of size `r`, angle `θ`
and shape `z`, the points `r • rot θ (triV z a)`; the cell data of `T2Data.Admissible` and
`T3Data.Admissible` bound the same areas at `triV z`. Under `q ↦ r R_θ q` every area is `r²` times
the area of the preimage (`area_eq_rotScale`, WP-P7a), and the reflection in the first axis keeps
areas, so

* `area_free_rotScale`, `area_free_reflect`: the free areas `Λ` of Lemmas 8.7, 8.13 and 8.14 (a
  disk outside two others, the form of `Lam2` and `Lam3`);
* `area_union_rotScale`, `area_union_reflect`: the union areas `U` (the form of `U2` and `U3`);
* `area_ringIn_rotScale`, `area_ringIn_reflect`: the ring areas `Λ^ring` of Lemma 8.8 (a ring
  inside a disk and outside another).

The ring areas `Δ` outside two disks are WP-P7a's `area_ring_rotScale` and `area_ring_reflect`.
These are the steps "areas scale with `r²`" of the proofs of Propositions 8.9 and 8.15
(paper:1434, :1721). All declarations are in the namespace `TSPConstant.WP_P5b`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_P5b

/-- The free area `Λ` (a disk outside two others) at the triangle of size `r` and angle `θ`. -/
theorem area_free_rotScale (θ : ℝ) {r : ℝ} (hr : 0 < r) (p q q' : Pt) (ρ xe xf : ℝ) :
    area (cdisk (r • rot θ p) (r * ρ) \
        (cdisk (r • rot θ q) (r * xe) ∪ cdisk (r • rot θ q') (r * xf))) =
      r ^ 2 * area (cdisk p ρ \ (cdisk q xe ∪ cdisk q' xf)) := by
  rw [area_eq_rotScale θ hr.ne', preimage_sdiff, preimage_union, preimage_rotScale_cdisk θ hr,
    preimage_rotScale_cdisk θ hr, preimage_rotScale_cdisk θ hr]

/-- The union area `U` of three disks at the triangle of size `r` and angle `θ`. -/
theorem area_union_rotScale (θ : ℝ) {r : ℝ} (hr : 0 < r) (p q q' : Pt) (xe xf ρ : ℝ) :
    area (cdisk (r • rot θ q) (r * xe) ∪ cdisk (r • rot θ q') (r * xf) ∪
        cdisk (r • rot θ p) (r * ρ)) =
      r ^ 2 * area (cdisk q xe ∪ cdisk q' xf ∪ cdisk p ρ) := by
  rw [area_eq_rotScale θ hr.ne', preimage_union, preimage_union, preimage_rotScale_cdisk θ hr,
    preimage_rotScale_cdisk θ hr, preimage_rotScale_cdisk θ hr]

/-- The ring area `Λ^ring` of Lemma 8.8 at the triangle of size `r` and angle `θ`. -/
theorem area_ringIn_rotScale (θ : ℝ) {r : ℝ} (hr : 0 < r) (p q q' : Pt) (s s' b ρ : ℝ) :
    area ((annulus (r • rot θ q) (r * s) (r * s') ∩ cdisk (r • rot θ p) (r * ρ)) \
        cdisk (r • rot θ q') (r * b)) =
      r ^ 2 * area ((annulus q s s' ∩ cdisk p ρ) \ cdisk q' b) := by
  rw [area_eq_rotScale θ hr.ne', preimage_sdiff, preimage_inter, preimage_rotScale_annulus θ hr,
    preimage_rotScale_cdisk θ hr, preimage_rotScale_cdisk θ hr]

/-- The free area `Λ` under the reflection in the first axis. -/
theorem area_free_reflect (p q q' : Pt) (ρ xe xf : ℝ) :
    area (cdisk (p.1, -p.2) ρ \ (cdisk (q.1, -q.2) xe ∪ cdisk (q'.1, -q'.2) xf)) =
      area (cdisk p ρ \ (cdisk q xe ∪ cdisk q' xf)) := by
  rw [area, ← volume_preimage_reflect, preimage_sdiff, preimage_union, preimage_reflect_cdisk,
    preimage_reflect_cdisk, preimage_reflect_cdisk]
  rfl

/-- The union area `U` under the reflection in the first axis. -/
theorem area_union_reflect (p q q' : Pt) (xe xf ρ : ℝ) :
    area (cdisk (q.1, -q.2) xe ∪ cdisk (q'.1, -q'.2) xf ∪ cdisk (p.1, -p.2) ρ) =
      area (cdisk q xe ∪ cdisk q' xf ∪ cdisk p ρ) := by
  rw [area, ← volume_preimage_reflect, preimage_union, preimage_union, preimage_reflect_cdisk,
    preimage_reflect_cdisk, preimage_reflect_cdisk]
  rfl

/-- The ring area `Λ^ring` under the reflection in the first axis. -/
theorem area_ringIn_reflect (p q q' : Pt) (s s' b ρ : ℝ) :
    area ((annulus (q.1, -q.2) s s' ∩ cdisk (p.1, -p.2) ρ) \ cdisk (q'.1, -q'.2) b) =
      area ((annulus q s s' ∩ cdisk p ρ) \ cdisk q' b) := by
  rw [area, ← volume_preimage_reflect, preimage_sdiff, preimage_inter, preimage_reflect_annulus,
    preimage_reflect_cdisk, preimage_reflect_cdisk]
  rfl

end WP_P5b

end

end TSPConstant
