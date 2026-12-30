/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Integrable
import TSPConstant.Prob.Plane.Polar

/-!
# G15, rotation and reflection: the event probabilities are invariant under isometries

For a measure-preserving distance-preserving bijection `L` of the plane that fixes the origin
(`PlaneIsom`; the rotations `rotIsom θ` and the reflection `reflIsom`), moving all points by `L`
does not change `pE23`, `pE123`, `pBad23`, `farTerm` (`pE23_isom`, `pE123_isom`, `pBad23_isom`,
`farTerm_isom`), nor a `p1` average (`p1Avg_isom`). The reason: `L` maps the discs `B_i`, `X` and
`O` to the discs of the moved points, so it maps the Venn atoms to the moved atoms with the same
areas, and the known points to the moved known points. This is the step "rotation and reflection
removed" of Lemma 3.3 of the proof note (the density `ρ` of `(r₃, s, φ)`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- A measure-preserving, distance-preserving bijection of the plane that fixes the origin. -/
structure PlaneIsom where
  e : Pt ≃ᵐ Pt
  mp : MeasurePreserving e volume volume
  dist : ∀ p q, euclidDist (e p) (e q) = euclidDist p q
  zero : e (0, 0) = (0, 0)

namespace PlaneIsom

variable (L : PlaneIsom)

theorem nrm_eq (p : Pt) : nrm (L.e p) = nrm p := by
  calc nrm (L.e p) = euclidDist (L.e p) (L.e (0, 0)) := by rw [L.zero]; rfl
    _ = nrm p := L.dist p (0, 0)

theorem preimage_cdisk (p : Pt) (r : ℝ) : L.e ⁻¹' cdisk (L.e p) r = cdisk p r := by
  ext q
  simp only [mem_preimage, cdisk, mem_ofPred_eq, L.dist]

theorem preimage_cdisk_zero (r : ℝ) : L.e ⁻¹' cdisk (0, 0) r = cdisk (0, 0) r := by
  have h := L.preimage_cdisk (0, 0) r
  rwa [L.zero] at h

theorem known_map (l : List Pt) (A : Set Pt) : known (l.map L.e) A = known l (L.e ⁻¹' A) := by
  classical
  unfold known
  rw [List.filter_map, List.length_map]
  rfl

theorem preimage_vennAtom {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (I : Finset (Fin m)) :
    L.e ⁻¹' vennAtom S O I = vennAtom (fun j => L.e ⁻¹' S j) (L.e ⁻¹' O) I := by
  ext q
  simp only [vennAtom, mem_preimage, mem_ofPred_eq]

theorem atomProb_eq {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (E : (Fin m → ℕ) → Prop) :
    atomProb S O E = atomProb (fun j => L.e ⁻¹' S j) (L.e ⁻¹' O) E := by
  unfold atomProb atomLaw
  congr 3
  funext I
  rw [← L.preimage_vennAtom, area, area, L.mp.measure_preimage_equiv]

end PlaneIsom

/-- The rotation by `θ`. -/
def rotIsom (θ : ℝ) : PlaneIsom where
  e := WP_P7a.rotE θ
  mp := by rw [WP_P7a.coe_rotE]; exact measurePreserving_rot θ
  dist p q := by rw [WP_P7a.coe_rotE]; exact euclidDist_rot θ p q
  zero := by rw [WP_P7a.coe_rotE]; exact rot_zero θ

/-- The reflection `(ξ, η) ↦ (ξ, -η)`. -/
def reflIsom : PlaneIsom where
  e := WP_P7a.reflE
  mp := measurePreserving_reflect
  dist p q := euclidDist_reflect p q
  zero := by
    change ((0 : ℝ), -(0 : ℝ)) = ((0 : ℝ), (0 : ℝ))
    rw [neg_zero]

variable (L : PlaneIsom)

/-- **`P(E₂ E₃ | F)` is invariant under isometries.** -/
theorem pE23_isom (κ c t : ℝ) (p1 p2 p3 : Pt) :
    pE23 κ c t (L.e p1) (L.e p2) (L.e p3) = pE23 κ c t p1 p2 p3 := by
  simp only [pE23, L.nrm_eq]
  rw [L.atomProb_eq]
  have hS : (fun j => L.e ⁻¹' (![cdisk (L.e p2) (wR κ c t (nrm p2) (nrm p3)),
      cdisk (L.e p3) (wR κ c t (nrm p3) (nrm p3))] : Fin 2 → Set Pt) j) =
      ![cdisk p2 (wR κ c t (nrm p2) (nrm p3)), cdisk p3 (wR κ c t (nrm p3) (nrm p3))] := by
    funext j
    fin_cases j <;> simp [L.preimage_cdisk]
  have hl1 : ([(0, 0), L.e p1, L.e p3] : List Pt) = [(0, 0), p1, p3].map L.e := by
    simp [L.zero]
  have hl2 : ([(0, 0), L.e p1, L.e p2] : List Pt) = [(0, 0), p1, p2].map L.e := by
    simp [L.zero]
  rw [hS, L.preimage_cdisk_zero, hl1, hl2, L.known_map, L.known_map, L.preimage_cdisk,
    L.preimage_cdisk]

/-- **`P(E₁ E₂ E₃ | F)` is invariant under isometries.** -/
theorem pE123_isom (κ c t : ℝ) (p1 p2 p3 : Pt) :
    pE123 κ c t (L.e p1) (L.e p2) (L.e p3) = pE123 κ c t p1 p2 p3 := by
  simp only [pE123, L.nrm_eq]
  rw [L.atomProb_eq]
  have hS : (fun j => L.e ⁻¹' (![cdisk (L.e p1) (wR κ c t (nrm p1) (nrm p3)),
      cdisk (L.e p2) (wR κ c t (nrm p2) (nrm p3)),
      cdisk (L.e p3) (wR κ c t (nrm p3) (nrm p3))] : Fin 3 → Set Pt) j) =
      ![cdisk p1 (wR κ c t (nrm p1) (nrm p3)), cdisk p2 (wR κ c t (nrm p2) (nrm p3)),
        cdisk p3 (wR κ c t (nrm p3) (nrm p3))] := by
    funext j
    fin_cases j <;> simp [L.preimage_cdisk]
  have hl1 : ([(0, 0), L.e p2, L.e p3] : List Pt) = [(0, 0), p2, p3].map L.e := by
    simp [L.zero]
  have hl2 : ([(0, 0), L.e p1, L.e p3] : List Pt) = [(0, 0), p1, p3].map L.e := by
    simp [L.zero]
  have hl3 : ([(0, 0), L.e p1, L.e p2] : List Pt) = [(0, 0), p1, p2].map L.e := by
    simp [L.zero]
  rw [hS, L.preimage_cdisk_zero, hl1, hl2, hl3, L.known_map, L.known_map, L.known_map,
    L.preimage_cdisk, L.preimage_cdisk, L.preimage_cdisk]

/-- **`P(x bad, E₂, E₃ | F, x)` is invariant under isometries.** -/
theorem pBad23_isom (κ c t : ℝ) (p1 p2 p3 x : Pt) :
    pBad23 κ c t (L.e p1) (L.e p2) (L.e p3) (L.e x) = pBad23 κ c t p1 p2 p3 x := by
  simp only [pBad23, L.nrm_eq]
  rw [L.atomProb_eq]
  have hS : (fun j => L.e ⁻¹' (![cdisk (L.e x) (wR κ c t (nrm x) (nrm p3)),
      cdisk (L.e p2) (wR κ c t (nrm p2) (nrm p3)),
      cdisk (L.e p3) (wR κ c t (nrm p3) (nrm p3))] : Fin 3 → Set Pt) j) =
      ![cdisk x (wR κ c t (nrm x) (nrm p3)), cdisk p2 (wR κ c t (nrm p2) (nrm p3)),
        cdisk p3 (wR κ c t (nrm p3) (nrm p3))] := by
    funext j
    fin_cases j <;> simp [L.preimage_cdisk]
  have hl1 : ([(0, 0), L.e p1, L.e p2, L.e p3] : List Pt) = [(0, 0), p1, p2, p3].map L.e := by
    simp [L.zero]
  have hl2 : ([(0, 0), L.e p1, L.e p3, L.e x] : List Pt) = [(0, 0), p1, p3, x].map L.e := by
    simp [L.zero]
  have hl3 : ([(0, 0), L.e p1, L.e p2, L.e x] : List Pt) = [(0, 0), p1, p2, x].map L.e := by
    simp [L.zero]
  rw [hS, L.preimage_cdisk_zero, hl1, hl2, hl3, L.known_map, L.known_map, L.known_map,
    L.preimage_cdisk, L.preimage_cdisk, L.preimage_cdisk]

/-- **The far term is invariant under isometries** (substitute `x = L y`). -/
theorem farTerm_isom (κ c t : ℝ) (p1 p2 p3 : Pt) :
    farTerm κ c t (L.e p1) (L.e p2) (L.e p3) = farTerm κ c t p1 p2 p3 := by
  unfold farTerm
  rw [L.nrm_eq]
  have hset : L.e ⁻¹' {x : Pt | nrm p3 < nrm x} = {x : Pt | nrm p3 < nrm x} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, L.nrm_eq]
  have h := L.mp.setIntegral_preimage_emb L.e.measurableEmbedding
    (fun x => pBad23 κ c t (L.e p1) (L.e p2) (L.e p3) x) {x : Pt | nrm p3 < nrm x}
  rw [hset] at h
  rw [← h]
  refine setIntegral_congr_fun (measurableSet_far p3) fun y _ => ?_
  exact pBad23_isom L κ c t p1 p2 p3 y

/-- **A `p₁` average is invariant under isometries.** -/
theorem p1Avg_isom (r2 : ℝ) (h : Pt → ℝ) : p1Avg r2 (fun p1 => h (L.e p1)) = p1Avg r2 h := by
  unfold p1Avg
  congr 1
  have hset : L.e ⁻¹' {q : Pt | nrm q < r2} = {q : Pt | nrm q < r2} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, L.nrm_eq]
  have hm := L.mp.setIntegral_preimage_emb L.e.measurableEmbedding h {q : Pt | nrm q < r2}
  rw [hset] at hm
  exact hm

end Gap2

end

end TSPConstantL2
