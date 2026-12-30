/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.LensHess

/-!
# G12, three discs: the reductions of Lemma G1a(ii) (codes 0, 2 and 3)

`tri3 p₁ p₂ p₃ r₁ r₂ r₃ = |B(p₁, r₁) ∩ B(p₂, r₂) ∩ B(p₃, r₃)|`. On the boxes where `tri_hess_iv`
certifies a disc pair apart (`d ≥ rᵢ + rⱼ`, code 0) or a disc inside another (`d + rᵢ ≤ rⱼ`,
code 2, after which code 3 is a lens), the three-disc area is `0` or a lens area:
`tri3_eq_zero_of_far`, `tri3_eq_lens_of_subset`. With `contDiffAt_lens` and `hasDerivAt_lens_comp`
these cases have the smoothness and derivatives of the lens. The general case (code 4: three
crossing pairs and no triple point, Lemma G0 for `n = 3`) is not proved here.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- The area of the intersection of three closed discs. -/
def tri3 (p1 p2 p3 : Pt) (r1 r2 r3 : ℝ) : ℝ := area (cdisk p1 r1 ∩ cdisk p2 r2 ∩ cdisk p3 r3)

theorem cdisk_subset_cdisk {p q : Pt} {r R : ℝ} (h : euclidDist p q + r ≤ R) :
    cdisk p r ⊆ cdisk q R := fun z hz =>
  show euclidDist z q ≤ R from
    (BHHBounds.euclidDist_triangle z p q).trans (by
      have : euclidDist z p ≤ r := hz
      linarith)

theorem tri3_comm12 (p1 p2 p3 : Pt) (r1 r2 r3 : ℝ) :
    tri3 p1 p2 p3 r1 r2 r3 = tri3 p2 p1 p3 r2 r1 r3 := by
  unfold tri3; rw [inter_comm (cdisk p1 r1)]

theorem tri3_comm23 (p1 p2 p3 : Pt) (r1 r2 r3 : ℝ) :
    tri3 p1 p2 p3 r1 r2 r3 = tri3 p1 p3 p2 r1 r3 r2 := by
  unfold tri3; rw [inter_assoc, inter_comm (cdisk p2 r2), ← inter_assoc]

theorem tri3_le_lens (p1 p2 p3 : Pt) (r1 r2 r3 : ℝ) :
    tri3 p1 p2 p3 r1 r2 r3 ≤ lens r1 r2 (euclidDist p1 p2) := by
  rw [← area_cdisk_inter]
  exact area_le_area inter_subset_left
    (ne_top_of_le_ne_top (volume_cdisk_ne_top p1 r1) (measure_mono inter_subset_left))

theorem tri3_nonneg (p1 p2 p3 : Pt) (r1 r2 r3 : ℝ) : 0 ≤ tri3 p1 p2 p3 r1 r2 r3 :=
  area_nonneg _

/-- **Code 0**: a pair of discs apart (`r₁ + r₂ ≤ |p₁ - p₂|`) gives area `0`. -/
theorem tri3_eq_zero_of_far {p1 p2 : Pt} {r1 r2 : ℝ} (h : r1 + r2 ≤ euclidDist p1 p2)
    (p3 : Pt) (r3 : ℝ) : tri3 p1 p2 p3 r1 r2 r3 = 0 := by
  refine le_antisymm ((tri3_le_lens p1 p2 p3 r1 r2 r3).trans (le_of_eq ?_))
    (tri3_nonneg _ _ _ _ _ _)
  exact lens_of_add_le (by rw [abs_of_nonneg (BHHBounds.euclidDist_nonneg _ _)]; exact h)

/-- **Code 2**: if the third disc contains the first (`|p₁ - p₃| + r₁ ≤ r₃`), it can be dropped,
and the area is the lens of the first two. -/
theorem tri3_eq_lens_of_subset {p1 p3 : Pt} {r1 r3 : ℝ} (h : euclidDist p1 p3 + r1 ≤ r3)
    (p2 : Pt) (r2 : ℝ) : tri3 p1 p2 p3 r1 r2 r3 = lens r1 r2 (euclidDist p1 p2) := by
  unfold tri3
  have hsub : cdisk p1 r1 ∩ cdisk p2 r2 ⊆ cdisk p3 r3 := fun z hz => cdisk_subset_cdisk h hz.1
  rw [inter_eq_left.2 hsub, area_cdisk_inter]

end Gap2

end

end TSPConstantL2
