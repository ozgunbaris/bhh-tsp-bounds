/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Degree

/-!
# Union of the unit disk and up to three disks

Owned by WP-N8 (BLUEPRINT.md Section 4.2): both bounds of Lemma A.1 (`lem:power`) for the areas
`MDisks.alpha` and `MDisks.Ueps`. The skeleton has no frozen declaration here.

Route (record `lean_work/wp/WP-N8.md`, Option 1): inclusion and exclusion with exact areas of the
intersections of two, three and four disks, the intersections computed as a convex polygon plus
circular segments; this replaces the divergence theorem of the paper's proof (paper:4070). The
file contains so far the inclusion and exclusion identities for two, three and four sets and the
two-sided enclosure `area_union4_mem` that the checker's soundness proof uses.
-/

open MeasureTheory Set
open BHHBounds (Pt)

namespace TSPConstant

namespace WP_N8

theorem area_union2 {s t : Set Pt} (ht : MeasurableSet t) (hs' : volume s ≠ ⊤)
    (ht' : volume t ≠ ⊤) : area (s ∪ t) = area s + area t - area (s ∩ t) := by
  have := measureReal_union_add_inter (μ := volume) ht hs' ht'
  simp only [measureReal_def] at this
  unfold area
  linarith

theorem area_union3 {A B C : Set Pt} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hA' : volume A ≠ ⊤) (hB' : volume B ≠ ⊤) (hC' : volume C ≠ ⊤) :
    area (A ∪ B ∪ C) = area A + area B + area C - area (A ∩ B) - area (A ∩ C) - area (B ∩ C) +
      area (A ∩ B ∩ C) := by
  have hAB : volume (A ∪ B) ≠ ⊤ := measure_union_ne_top hA' hB'
  have hAC : volume (A ∩ C) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hA'
  have hBC : volume (B ∩ C) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hB'
  have e1 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := union_inter_distrib_right A B C
  have e2 : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x; simp only [mem_inter_iff]; tauto
  rw [area_union2 hC hAB hC', e1, area_union2 (hB.inter hC) hAC hBC, e2,
    area_union2 hB hA' hB']
  ring

/-- Inclusion and exclusion for four sets of finite area (Lemma A.1, Option 1 of the WP-N8
record): the area of the union of `B(o,1)` and three disks from the areas of the intersections. -/
theorem area_union4 {A B C D : Set Pt} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hD : MeasurableSet D) (hA' : volume A ≠ ⊤) (hB' : volume B ≠ ⊤) (hC' : volume C ≠ ⊤)
    (hD' : volume D ≠ ⊤) :
    area (A ∪ B ∪ C ∪ D) = area A + area B + area C + area D - area (A ∩ B) - area (A ∩ C) -
      area (A ∩ D) - area (B ∩ C) - area (B ∩ D) - area (C ∩ D) + area (A ∩ B ∩ C) +
      area (A ∩ B ∩ D) + area (A ∩ C ∩ D) + area (B ∩ C ∩ D) - area (A ∩ B ∩ C ∩ D) := by
  have hABC : volume (A ∪ B ∪ C) ≠ ⊤ := measure_union_ne_top (measure_union_ne_top hA' hB') hC'
  have hAD : volume (A ∩ D) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hA'
  have hBD : volume (B ∩ D) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hB'
  have hCD : volume (C ∩ D) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hC'
  have e1 : (A ∪ B ∪ C) ∩ D = (A ∩ D) ∪ (B ∩ D) ∪ (C ∩ D) := by
    ext x; simp only [mem_inter_iff, mem_union]; tauto
  have e2 : A ∩ D ∩ (B ∩ D) = A ∩ B ∩ D := by ext x; simp only [mem_inter_iff]; tauto
  have e3 : A ∩ D ∩ (C ∩ D) = A ∩ C ∩ D := by ext x; simp only [mem_inter_iff]; tauto
  have e4 : B ∩ D ∩ (C ∩ D) = B ∩ C ∩ D := by ext x; simp only [mem_inter_iff]; tauto
  have e5 : A ∩ B ∩ D ∩ (C ∩ D) = A ∩ B ∩ C ∩ D := by
    ext x; simp only [mem_inter_iff]; tauto
  rw [area_union2 hD hABC hD', e1, area_union3 (hB.inter hD) (hC.inter hD) hAD hBD hCD, e2, e3,
    e4, e5, area_union3 hB hC hA' hB' hC']
  ring

/-- Two-sided enclosure of the union of four sets of finite area (Lemma A.1, Option 1 of the
WP-N8 record) from enclosures `[lo, hi]` of the single areas and of the intersections; the
signs of inclusion and exclusion decide which end of each enclosure enters which bound. -/
theorem area_union4_mem {A B C D : Set Pt} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hD : MeasurableSet D) (hA' : volume A ≠ ⊤) (hB' : volume B ≠ ⊤) (hC' : volume C ≠ ⊤)
    (hD' : volume D ≠ ⊤) {lo hi : Fin 15 → ℝ}
    (h0 : area A ∈ Icc (lo 0) (hi 0)) (h1 : area B ∈ Icc (lo 1) (hi 1))
    (h2 : area C ∈ Icc (lo 2) (hi 2)) (h3 : area D ∈ Icc (lo 3) (hi 3))
    (h4 : area (A ∩ B) ∈ Icc (lo 4) (hi 4)) (h5 : area (A ∩ C) ∈ Icc (lo 5) (hi 5))
    (h6 : area (A ∩ D) ∈ Icc (lo 6) (hi 6)) (h7 : area (B ∩ C) ∈ Icc (lo 7) (hi 7))
    (h8 : area (B ∩ D) ∈ Icc (lo 8) (hi 8)) (h9 : area (C ∩ D) ∈ Icc (lo 9) (hi 9))
    (h10 : area (A ∩ B ∩ C) ∈ Icc (lo 10) (hi 10)) (h11 : area (A ∩ B ∩ D) ∈ Icc (lo 11) (hi 11))
    (h12 : area (A ∩ C ∩ D) ∈ Icc (lo 12) (hi 12)) (h13 : area (B ∩ C ∩ D) ∈ Icc (lo 13) (hi 13))
    (h14 : area (A ∩ B ∩ C ∩ D) ∈ Icc (lo 14) (hi 14)) :
    area (A ∪ B ∪ C ∪ D) ∈ Icc
      (lo 0 + lo 1 + lo 2 + lo 3 - hi 4 - hi 5 - hi 6 - hi 7 - hi 8 - hi 9 + lo 10 + lo 11 +
        lo 12 + lo 13 - hi 14)
      (hi 0 + hi 1 + hi 2 + hi 3 - lo 4 - lo 5 - lo 6 - lo 7 - lo 8 - lo 9 + hi 10 + hi 11 +
        hi 12 + hi 13 - lo 14) := by
  rw [area_union4 hB hC hD hA' hB' hC' hD']
  obtain ⟨_, _⟩ := h0; obtain ⟨_, _⟩ := h1; obtain ⟨_, _⟩ := h2; obtain ⟨_, _⟩ := h3
  obtain ⟨_, _⟩ := h4; obtain ⟨_, _⟩ := h5; obtain ⟨_, _⟩ := h6; obtain ⟨_, _⟩ := h7
  obtain ⟨_, _⟩ := h8; obtain ⟨_, _⟩ := h9; obtain ⟨_, _⟩ := h10; obtain ⟨_, _⟩ := h11
  obtain ⟨_, _⟩ := h12; obtain ⟨_, _⟩ := h13; obtain ⟨_, _⟩ := h14
  constructor <;> linarith

/-- A set contained in another adds nothing to a union (the code removes disks that lie inside
other disks, paper:4090-4096). -/
theorem area_union_of_subset {s t : Set Pt} (h : t ⊆ s) : area (s ∪ t) = area s := by
  rw [union_eq_left.mpr h]

end WP_N8

namespace WP_N8b

open WP_N8

/-- `|A \ B| = |A| - |A ∩ B|`. -/
theorem area_diff {A B : Set Pt} (hB : MeasurableSet B) (hA : volume A ≠ ⊤) :
    area (A \ B) = area A - area (A ∩ B) := by
  have h := measure_inter_add_sdiff (μ := volume) A hB
  have h1 : volume (A ∩ B) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hA
  have h2 : volume (A \ B) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hA
  unfold area
  rw [← h, ENNReal.toReal_add h1 h2]
  ring

/-- `|A \ (B ∪ C)| = |A| - |A ∩ B| - |A ∩ C| + |A ∩ B ∩ C|`. -/
theorem area_diff_union {A B C : Set Pt} (hA' : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hA : volume A ≠ ⊤) :
    area (A \ (B ∪ C)) = area A - area (A ∩ B) - area (A ∩ C) + area (A ∩ B ∩ C) := by
  have hAB : volume (A ∩ B) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hA
  have hAC : volume (A ∩ C) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hA
  rw [area_diff (hB.union hC) hA, inter_union_distrib_left,
    area_union2 (hA'.inter hC) hAB hAC]
  have e : A ∩ B ∩ (A ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [mem_inter_iff]
    tauto
  rw [e]
  ring

/-- The Venn atoms of three sets by their index sets (Lemma 8.28), as differences. -/
theorem atom_eq (A : Fin 3 → Set Pt) (I : Finset (Fin 3)) :
    {p | ∀ j, p ∈ A j ↔ j ∈ I} =
      {p | (p ∈ A 0 ↔ (0 : Fin 3) ∈ I) ∧ (p ∈ A 1 ↔ (1 : Fin 3) ∈ I) ∧
        (p ∈ A 2 ↔ (2 : Fin 3) ∈ I)} := by
  ext p
  simp only [mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ j
    fin_cases j
    exacts [h0, h1, h2]

end WP_N8b

end TSPConstant
