/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.TriDeriv

/-!
# G12: the atom areas `a, b, U` through disc, lens and three-disc areas

With `B₂ = gdisk … p₂`, `B₃ = gdisk … p₃`, `O = Od p₃`:
`areaU = |B₂ ∩ B₃| - |B₂ ∩ B₃ ∩ O|`, `areaA = |B₂| - |B₂ ∩ B₃| - |B₂ ∩ O| + |B₂ ∩ B₃ ∩ O|`,
`areaB = |B₃| - |B₂ ∩ B₃| - |B₃ ∩ O| + |B₂ ∩ B₃ ∩ O|`; the pairwise terms are `lens` values
(`area_cdisk_inter`), the triple term is `tri3`. So the derivatives of `a, b, U` along a curve of
cell parameters are sums of the lens derivatives (`hasDerivAt_lens_comp`, `hasDerivAt_lens_comp_two`)
and the three-disc derivatives (`hasDerivAt_tri3_of_arrangement`, `hasDerivAt_arcSum0`).
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- `|B₂ \ B₃ \ O|`. -/
def areaA (κ c t : ℝ) (p2 p3 : Pt) : ℝ :=
  area {q | q ∉ Od p3 ∧ q ∈ gdisk κ c t (nrm p3) p2 ∧ q ∉ gdisk κ c t (nrm p3) p3}

/-- `|B₃ \ B₂ \ O|`. -/
def areaB (κ c t : ℝ) (p2 p3 : Pt) : ℝ :=
  area {q | q ∉ Od p3 ∧ q ∈ gdisk κ c t (nrm p3) p3 ∧ q ∉ gdisk κ c t (nrm p3) p2}

/-- `|B₂ ∩ B₃ \ O|`. -/
def areaU (κ c t : ℝ) (p2 p3 : Pt) : ℝ :=
  area {q | q ∉ Od p3 ∧ q ∈ gdisk κ c t (nrm p3) p2 ∧ q ∈ gdisk κ c t (nrm p3) p3}

theorem area_nonneg' {S : Set Pt} : 0 ≤ area S := ENNReal.toReal_nonneg

theorem area_sdiff_eq {s t : Set Pt} (hs : volume s ≠ ⊤) (ht : MeasurableSet t) :
    area (s \ t) = area s - area (s ∩ t) := by
  have h := measure_sdiff_add_inter (μ := volume) s ht
  have h1 : volume (s \ t) ≠ ⊤ := ne_top_of_le_ne_top hs (measure_mono sdiff_subset)
  have h2 : volume (s ∩ t) ≠ ⊤ := ne_top_of_le_ne_top hs (measure_mono inter_subset_left)
  have h3 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2] at h3
  unfold area
  linarith

/-- `U = |B₂ ∩ B₃| - |B₂ ∩ B₃ ∩ O|`. -/
theorem areaU_eq (κ c t : ℝ) (p2 p3 : Pt) :
    areaU κ c t p2 p3 = area (gdisk κ c t (nrm p3) p2 ∩ gdisk κ c t (nrm p3) p3) -
      area (gdisk κ c t (nrm p3) p2 ∩ gdisk κ c t (nrm p3) p3 ∩ Od p3) := by
  have hs : {q | q ∉ Od p3 ∧ q ∈ gdisk κ c t (nrm p3) p2 ∧ q ∈ gdisk κ c t (nrm p3) p3} =
      (gdisk κ c t (nrm p3) p2 ∩ gdisk κ c t (nrm p3) p3) \ Od p3 := by
    ext q; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff]; tauto
  unfold areaU
  rw [hs, area_sdiff_eq (ne_top_of_le_ne_top (volume_gdisk_ne_top κ c t _ p2)
    (measure_mono inter_subset_left)) (measurableSet_Od p3)]

/-- `a = |B₂| - |B₂ ∩ B₃| - |B₂ ∩ O| + |B₂ ∩ B₃ ∩ O|`. -/
theorem areaA_eq (κ c t : ℝ) (p2 p3 : Pt) :
    areaA κ c t p2 p3 = area (gdisk κ c t (nrm p3) p2) -
      area (gdisk κ c t (nrm p3) p2 ∩ gdisk κ c t (nrm p3) p3) -
      area (gdisk κ c t (nrm p3) p2 ∩ Od p3) +
      area (gdisk κ c t (nrm p3) p2 ∩ gdisk κ c t (nrm p3) p3 ∩ Od p3) := by
  set B2 := gdisk κ c t (nrm p3) p2
  set B3 := gdisk κ c t (nrm p3) p3
  have hfin := volume_gdisk_ne_top κ c t (nrm p3) p2
  have hs : {q | q ∉ Od p3 ∧ q ∈ B2 ∧ q ∉ B3} = (B2 \ B3) \ Od p3 := by
    ext q; simp only [mem_ofPred_eq, Set.mem_sdiff]; tauto
  have h2 : (B2 \ B3) ∩ Od p3 = (B2 ∩ Od p3) \ B3 := by
    ext q; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  have h3 : B2 ∩ Od p3 ∩ B3 = B2 ∩ B3 ∩ Od p3 := by
    ext q; simp only [mem_inter_iff]; tauto
  unfold areaA
  rw [hs, area_sdiff_eq (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)) (measurableSet_Od p3),
    area_sdiff_eq hfin (measurableSet_gdisk _ _ _ _ _), h2,
    area_sdiff_eq (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
      (measurableSet_gdisk _ _ _ _ _), h3]
  ring

/-- `b = |B₃| - |B₂ ∩ B₃| - |B₃ ∩ O| + |B₂ ∩ B₃ ∩ O|`. -/
theorem areaB_eq (κ c t : ℝ) (p2 p3 : Pt) :
    areaB κ c t p2 p3 = area (gdisk κ c t (nrm p3) p3) -
      area (gdisk κ c t (nrm p3) p2 ∩ gdisk κ c t (nrm p3) p3) -
      area (gdisk κ c t (nrm p3) p3 ∩ Od p3) +
      area (gdisk κ c t (nrm p3) p2 ∩ gdisk κ c t (nrm p3) p3 ∩ Od p3) := by
  set B2 := gdisk κ c t (nrm p3) p2
  set B3 := gdisk κ c t (nrm p3) p3
  have hfin := volume_gdisk_ne_top κ c t (nrm p3) p3
  have hs : {q | q ∉ Od p3 ∧ q ∈ B3 ∧ q ∉ B2} = (B3 \ B2) \ Od p3 := by
    ext q; simp only [mem_ofPred_eq, Set.mem_sdiff]; tauto
  have h2 : (B3 \ B2) ∩ Od p3 = (B3 ∩ Od p3) \ B2 := by
    ext q; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  have h3 : B3 ∩ Od p3 ∩ B2 = B2 ∩ B3 ∩ Od p3 := by
    ext q; simp only [mem_inter_iff]; tauto
  have h4 : B3 ∩ B2 = B2 ∩ B3 := inter_comm _ _
  unfold areaB
  rw [hs, area_sdiff_eq (ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)) (measurableSet_Od p3),
    area_sdiff_eq hfin (measurableSet_gdisk _ _ _ _ _), h2,
    area_sdiff_eq (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
      (measurableSet_gdisk _ _ _ _ _), h3, h4]
  ring

/-- The pairwise terms as lens areas and the triple term as `tri3`. -/
theorem areaU_eq_lens_tri3 (κ c t : ℝ) (p2 p3 : Pt) :
    areaU κ c t p2 p3 =
      lens (wR κ c t (nrm p2) (nrm p3)) (wR κ c t (nrm p3) (nrm p3)) (euclidDist p2 p3) -
      tri3 p2 p3 (0, 0) (wR κ c t (nrm p2) (nrm p3)) (wR κ c t (nrm p3) (nrm p3)) (nrm p3) := by
  rw [areaU_eq]
  unfold gdisk Od tri3
  rw [area_cdisk_inter]

theorem areaA_eq_lens_tri3 (κ c t : ℝ) (p2 p3 : Pt) (h2 : 0 ≤ wR κ c t (nrm p2) (nrm p3)) :
    areaA κ c t p2 p3 = Real.pi * wR κ c t (nrm p2) (nrm p3) ^ 2 -
      lens (wR κ c t (nrm p2) (nrm p3)) (wR κ c t (nrm p3) (nrm p3)) (euclidDist p2 p3) -
      lens (wR κ c t (nrm p2) (nrm p3)) (nrm p3) (euclidDist p2 (0, 0)) +
      tri3 p2 p3 (0, 0) (wR κ c t (nrm p2) (nrm p3)) (wR κ c t (nrm p3) (nrm p3)) (nrm p3) := by
  rw [areaA_eq]
  unfold gdisk Od tri3
  rw [area_cdisk_inter, area_cdisk_inter, WP_N3a.area_cdisk_eq _ h2]

theorem areaB_eq_lens_tri3 (κ c t : ℝ) (p2 p3 : Pt) (h3 : 0 ≤ wR κ c t (nrm p3) (nrm p3)) :
    areaB κ c t p2 p3 = Real.pi * wR κ c t (nrm p3) (nrm p3) ^ 2 -
      lens (wR κ c t (nrm p2) (nrm p3)) (wR κ c t (nrm p3) (nrm p3)) (euclidDist p2 p3) -
      lens (wR κ c t (nrm p3) (nrm p3)) (nrm p3) (euclidDist p3 (0, 0)) +
      tri3 p2 p3 (0, 0) (wR κ c t (nrm p2) (nrm p3)) (wR κ c t (nrm p3) (nrm p3)) (nrm p3) := by
  rw [areaB_eq]
  unfold gdisk Od tri3
  rw [area_cdisk_inter, area_cdisk_inter, WP_N3a.area_cdisk_eq _ h3]

end Gap2

end

end TSPConstantL2
