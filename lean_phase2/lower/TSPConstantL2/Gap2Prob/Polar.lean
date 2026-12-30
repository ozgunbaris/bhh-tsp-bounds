/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Invariance
import TSPConstant.Prob.Plane.Four

/-!
# G15, polar coordinates: three plane points to `(r₃, (p₁, p₂))` and `p₂` to `(r₂, φ)`

* `lintegral_three_rot`: for a rotation-invariant function of three plane points,
  `∫ φ(p₁, p₂, p₃) = ∫_{r₃ > 0} 2π r₃ ∫ φ(p₁, p₂, (r₃, 0)) d(p₁, p₂)` (polar coordinates of `p₃`,
  then the rotation that moves `p₃` to the first axis).
* `setLIntegral_two_pi`: a function of the angle with `h(2π - θ) = h(θ)` has
  `∫_{(0, 2π)} h = 2 ∫_{(0, π)} h`.
* `lintegral_pair_refl`: for a function of `(p₁, p₂)` invariant under the reflection in the first
  axis, `∫ ψ = ∫_{r₂ > 0} 2 r₂ ∫_{(0, π)} ∫ ψ(p₁, (r₂ cos φ, r₂ sin φ)) dp₁ dφ`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Polar coordinates of the third point -/

theorem rot_vec3 (θ : ℝ) (a b c : Pt) :
    (fun j => rot θ ((![a, b, c] : Fin 3 → Pt) j)) = ![rot θ a, rot θ b, rot θ c] := by
  funext j
  fin_cases j <;> rfl

/-- **Polar coordinates of `p₃` and rotation** for a rotation-invariant function of three points. -/
theorem lintegral_three_rot (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ)
    (hrot : ∀ θ (v : Fin 3 → Pt), φ (fun j => rot θ (v j)) = φ v) :
    ∫⁻ v, φ v = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.pi * r) *
      ∫⁻ p : Pt × Pt, φ ![p.1, p.2, (r, 0)] := by
  rw [WP_P7b.lintegral_rotScale_three_at (Fin.last 2) φ hφ]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : (0 : ℝ) < r := hr
  have hpt : ∀ θ (p : Pt × Pt), ENNReal.ofReal (r ^ 5) *
      φ ((Fin.insertNthEquiv (fun _ : Fin 3 => Pt) (Fin.last 2))
        (r • rot θ (1, 0), ![r • rot θ p.1, r • rot θ p.2])) =
      ENNReal.ofReal (r ^ 5) * φ ![r • p.1, r • p.2, (r, 0)] := by
    intro θ p
    rw [WP_P7b.insertNth_last_vec, smul_rot_one_zero, ← rot_smul, ← rot_smul, ← rot_vec3, hrot]
  simp only [hpt]
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
  have hg : Measurable fun w : Fin 2 → Pt => φ ![w 0, w 1, (r, 0)] := by
    refine hφ.comp ?_
    refine measurable_pi_iff.mpr fun j => ?_
    fin_cases j
    · exact measurable_pi_apply 0
    · exact measurable_pi_apply 1
    · exact measurable_const
  have hscale := WP_P7a.lintegral_eq_smul 2 hr0 (fun w : Fin 2 → Pt => φ ![w 0, w 1, (r, 0)]) hg
  rw [WP_P7b.lintegral_fin_two_prod, WP_P7b.lintegral_fin_two_prod] at hscale
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply] at hscale
  have hm : Measurable fun p : Pt × Pt => φ ![r • p.1, r • p.2, (r, 0)] := by
    refine hφ.comp ?_
    refine measurable_pi_iff.mpr fun j => ?_
    fin_cases j
    · exact measurable_fst.const_smul r
    · exact measurable_snd.const_smul r
    · exact measurable_const
  rw [lintegral_const_mul _ hm, hscale]
  have h5 : ENNReal.ofReal (r ^ 5) = ENNReal.ofReal r * ENNReal.ofReal (r ^ (2 * 2)) := by
    rw [← ENNReal.ofReal_mul hr0.le]
    ring_nf
  rw [h5, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  ring

/-! ## Reflection: the angle of `p₂` over `(0, π)` -/

/-- A function of the angle that is symmetric about `π` has twice its `(0, π)` integral over
`(0, 2π)`. -/
theorem setLIntegral_two_pi (h : ℝ → ℝ≥0∞) (hsym : ∀ θ, h (2 * Real.pi - θ) = h θ) :
    ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), h θ = 2 * ∫⁻ θ in Ioo (0 : ℝ) Real.pi, h θ := by
  have hsplit : Ioo (0 : ℝ) (2 * Real.pi) =ᵐ[volume]
      (Ioo (0 : ℝ) Real.pi ∪ Ioo Real.pi (2 * Real.pi) : Set ℝ) := by
    rw [Filter.EventuallyEqSet, ae_iff]
    have hsub : {θ : ℝ | ¬ (θ ∈ Ioo (0 : ℝ) (2 * Real.pi) ↔
        θ ∈ Ioo 0 Real.pi ∪ Ioo Real.pi (2 * Real.pi))} ⊆ {Real.pi} := by
      intro θ hθ
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff] at hθ ⊢
      by_contra hne
      apply hθ
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hgt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith [Real.pi_pos]
    exact measure_mono_null (fun θ hθ => hsub hθ) Real.volume_singleton
  have hdisj : Disjoint (Ioo (0 : ℝ) Real.pi) (Ioo Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
  rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj]
  have hpre : (fun θ : ℝ => 2 * Real.pi - θ) ⁻¹' Ioo Real.pi (2 * Real.pi) =
      Ioo (0 : ℝ) Real.pi := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun θ : ℝ => 2 * Real.pi - θ) volume volume :=
    Measure.measurePreserving_sub_left volume (2 * Real.pi)
  have hemb : MeasurableEmbedding (fun θ : ℝ => 2 * Real.pi - θ) :=
    (MeasurableEquiv.subLeft (2 * Real.pi)).measurableEmbedding
  have hshift := hmp.setLIntegral_comp_preimage_emb hemb h (Ioo Real.pi (2 * Real.pi))
  rw [hpre] at hshift
  rw [← hshift]
  simp only [hsym]
  ring

/-- The reflection in the first axis. -/
theorem reflIsom_apply (z : Pt) : reflIsom.e z = (z.1, -z.2) := rfl

/-- **Polar coordinates of `p₂` with the reflection**: for a function of `(p₁, p₂)` invariant under
the reflection in the first axis, the angle of `p₂` runs over `(0, π)` with weight `2`. -/
theorem lintegral_pair_refl (ψ : Pt × Pt → ℝ≥0∞) (hψ : Measurable ψ)
    (hrefl : ∀ p1 p2 : Pt, ψ ((p1.1, -p1.2), (p2.1, -p2.2)) = ψ (p1, p2)) :
    ∫⁻ p : Pt × Pt, ψ p = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * r) *
      ∫⁻ φ in Ioo (0 : ℝ) Real.pi, ∫⁻ p1 : Pt, ψ (p1, (r * Real.cos φ, r * Real.sin φ)) := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hψ.aemeasurable]
  have hg : Measurable fun p2 : Pt => ∫⁻ p1 : Pt, ψ (p1, p2) := hψ.lintegral_prod_left'
  rw [BHHBounds.Geometry.lintegral_polar_eq hg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hsym : ∀ θ, (fun θ => ∫⁻ p1 : Pt, ψ (p1, (r * Real.cos θ, r * Real.sin θ)))
      (2 * Real.pi - θ) = (fun θ => ∫⁻ p1 : Pt, ψ (p1, (r * Real.cos θ, r * Real.sin θ))) θ := by
    intro θ
    simp only [Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_neg]
    have hmp := reflIsom.mp
    have h := hmp.lintegral_comp_emb reflIsom.e.measurableEmbedding
      (fun p1 => ψ (p1, (r * Real.cos θ, -(r * Real.sin θ))))
    rw [← h]
    refine lintegral_congr fun p1 => ?_
    simp only [reflIsom_apply]
    rw [← hrefl p1 (r * Real.cos θ, r * Real.sin θ)]
  rw [setLIntegral_two_pi _ hsym, ← mul_assoc, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (show (0 : ℝ) < r from hr).le, mul_comm r 2]

end Gap2

end

end TSPConstantL2
