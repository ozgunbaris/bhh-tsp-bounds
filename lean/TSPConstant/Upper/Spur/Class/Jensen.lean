/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.EdgeBound


/-!
# Jensen's inequality for a doubled edge

Owned by WP-U6a, helper of `Upper/Spur/Class` (Lemma 9.13(b), `ub:lem:spurclass`): given the
classes and the pieces, the expected length of the doubled edge from a spurred point to its target
is at most half the bound cost `ψ` of the target (paper:3541-3547).

* `integral_add_const_sq`: `E (X + c)² = (E X + c)² + Var X`.
* `lintegral_sqrt_spur_le`: for independent gaps and an independent distance from the common side,
  `E √((∑ G + x)² + (H + y)²) ≤ √((∑ μ + x)² + ∑ σ² + (E H + y)² + Var H)`.
-/

open MeasureTheory ProbabilityTheory Set

namespace TSPConstant.WP_U6a

noncomputable section

/-- The second moment of `X + c`: `E (X + c)² = (E X + c)² + Var X`. -/
theorem integral_add_const_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, (X ω + c) ^ 2 ∂μ = (∫ ω, X ω ∂μ + c) ^ 2 + Var[X; μ] := by
  have h := variance_eq_sub hX
  have hi2 : Integrable (fun ω => X ω ^ 2) μ := hX.integrable_sq
  have hi1 : Integrable X μ := hX.integrable one_le_two
  have hexp : ∀ ω, (X ω + c) ^ 2 = X ω ^ 2 + (2 * c * X ω + c ^ 2) := fun ω => by ring
  simp_rw [hexp]
  have h3 : Integrable (fun ω => 2 * c * X ω) μ := hi1.const_mul (2 * c)
  have h4 : Integrable (fun ω => 2 * c * X ω + c ^ 2) μ := h3.add (integrable_const _)
  rw [integral_add hi2 h4, integral_add h3 (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul]
  have h' : ∫ ω, (X ^ 2) ω ∂μ = ∫ ω, X ω ^ 2 ∂μ := rfl
  rw [h'] at h
  rw [h]
  ring

/-- Jensen's inequality for a doubled edge (Lemma 9.13(b)): for independent gaps with laws `ν l`
and a distance `H` from the common side with law `η`, and a target at the horizontal offset `x`
and the distance `y` from the common side, the expected length is at most
`√((∑ means + x)² + ∑ variances + (mean of H + y)² + variance of H)`. -/
theorem lintegral_sqrt_spur_le {k : ℕ} (ν : Fin k → Measure ℝ) [∀ l, IsProbabilityMeasure (ν l)]
    (η : Measure ℝ) [IsProbabilityMeasure η] (hν : ∀ l, MemLp id 2 (ν l)) (hη : MemLp id 2 η)
    (mν vν : Fin k → ℝ) (mη vη x y : ℝ)
    (hmν : ∀ l, ∫ t, t ∂(ν l) = mν l) (hvν : ∀ l, Var[id; ν l] = vν l)
    (hmη : ∫ t, t ∂η = mη) (hvη : Var[id; η] = vη)
    (hpos : 0 < (∑ l, mν l + x) ^ 2 + ∑ l, vν l + (mη + y) ^ 2 + vη) :
    ∫⁻ z : (Fin k → ℝ) × ℝ,
        ENNReal.ofReal (Real.sqrt ((∑ l, z.1 l + x) ^ 2 + (z.2 + y) ^ 2))
        ∂((Measure.pi ν).prod η) ≤
      ENNReal.ofReal (Real.sqrt ((∑ l, mν l + x) ^ 2 + ∑ l, vν l + (mη + y) ^ 2 + vη)) := by
  set Sf : (Fin k → ℝ) → ℝ := ∑ l, fun ω => id (ω l) with hSf_def
  have hSf : ∀ ω, Sf ω = ∑ l, ω l := fun ω => by simp [Sf]
  have hSmem : MemLp Sf 2 (Measure.pi ν) :=
    memLp_finsetSum' Finset.univ (f := fun l (ω : Fin k → ℝ) => id (ω l))
      (fun l _ => (hν l).comp_measurePreserving (measurePreserving_eval ν l))
  have hcoord : ∀ l, ∫ ω : Fin k → ℝ, ω l ∂(Measure.pi ν) = mν l := by
    intro l
    have hmp := measurePreserving_eval ν l
    have h := integral_map (μ := Measure.pi ν) hmp.measurable.aemeasurable (f := fun t : ℝ => t)
      (by rw [hmp.map_eq]; exact aestronglyMeasurable_id)
    rw [hmp.map_eq, hmν l] at h
    exact h.symm
  have hvarS : Var[Sf; Measure.pi ν] = ∑ l, vν l :=
    (variance_sum_pi (X := fun _ => id) hν).trans (Finset.sum_congr rfl fun l _ => hvν l)
  have hES : ∫ ω, Sf ω ∂(Measure.pi ν) = ∑ l, mν l := by
    have hint : ∀ l, Integrable (fun ω : Fin k → ℝ => ω l) (Measure.pi ν) := fun l =>
      ((hν l).comp_measurePreserving (measurePreserving_eval ν l)).integrable (by norm_num)
    simp_rw [hSf]
    rw [integral_finsetSum _ fun l _ => hint l]
    exact Finset.sum_congr rfl fun l _ => hcoord l
  have hS2 : ∫ ω, (∑ l, ω l + x) ^ 2 ∂(Measure.pi ν) = (∑ l, mν l + x) ^ 2 + ∑ l, vν l := by
    have h := integral_add_const_sq hSmem x
    rw [hES, hvarS] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [hSf])
  have hH2 : ∫ t, (t + y) ^ 2 ∂η = (mη + y) ^ 2 + vη := by
    have h := integral_add_const_sq hη y
    simp only [id] at h
    rw [h, hmη, ← hvη]
  have hX1 : Integrable (fun z : (Fin k → ℝ) × ℝ => (∑ l, z.1 l + x) ^ 2)
      ((Measure.pi ν).prod η) := by
    have h := ((hSmem.add (memLp_const x)).comp_fst η).integrable_sq
    simpa [hSf] using h
  have hX2 : Integrable (fun z : (Fin k → ℝ) × ℝ => (z.2 + y) ^ 2) ((Measure.pi ν).prod η) := by
    have h := ((hη.add (memLp_const y)).comp_snd (Measure.pi ν)).integrable_sq
    simpa using h
  have hXeq : ∫ z, ((∑ l, z.1 l + x) ^ 2 + (z.2 + y) ^ 2) ∂((Measure.pi ν).prod η) =
      (∑ l, mν l + x) ^ 2 + ∑ l, vν l + (mη + y) ^ 2 + vη := by
    rw [integral_add hX1 hX2,
      WP_U1.integral_fst_of_isProb (Measure.pi ν) η (fun ω => (∑ l, ω l + x) ^ 2)
        (((hSmem.add (memLp_const x)).integrable_sq).aestronglyMeasurable.congr
          (ae_of_all _ fun ω => by simp [hSf])),
      WP_U1.integral_snd_of_isProb (Measure.pi ν) η (fun t => (t + y) ^ 2)
        (((hη.add (memLp_const y)).integrable_sq).aestronglyMeasurable.congr
          (ae_of_all _ fun t => by simp)),
      hS2, hH2]
    ring
  exact WP_U1.lintegral_ofReal_sqrt_le _ _ (fun z => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (hX1.add hX2) hpos hXeq.le

end

end TSPConstant.WP_U6a
