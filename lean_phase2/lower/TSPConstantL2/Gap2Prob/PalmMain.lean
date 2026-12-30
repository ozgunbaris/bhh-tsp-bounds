/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Palm

/-!
# G15 for the main and bonus parts

`palm_main`: the Palm integral of the cell `C` with the conditional value
`Hmain = (P(E₂E₃ | F) + P(E₁E₂E₃ | F)) / 2` is `(1/2)(∫_C mainPart + ∫_C bonusPart)`, the left
side of `G3Stmt`. It is `palm_eq` with the invariance of `pE23`, `pE123` (`Invariance.lean`), and
the linearity of the `p₁` average.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

theorem rotIsom_apply (θ : ℝ) (a : Pt) : (rotIsom θ).e a = rot θ a := by
  show WP_P7a.rotE θ a = rot θ a
  rw [WP_P7a.coe_rotE]

theorem p1Avg_nonneg {r2 : ℝ} {h : Pt → ℝ} (hh : ∀ p, 0 ≤ h p) : 0 ≤ p1Avg r2 h := by
  unfold p1Avg
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (setIntegral_nonneg_of_ae_restrict (ae_of_all _ hh))

/-- The conditional value of the main and bonus parts: `(P(E₂E₃ | F) + P(E₁E₂E₃ | F)) / 2`. -/
def Hmain (κ c t : ℝ) (P : P3) : ℝ :=
  (pE23 κ c t P.1 P.2.1 P.2.2 + pE123 κ c t P.1 P.2.1 P.2.2) / 2

variable {κ c t : ℝ}

theorem measurable_Hmain : Measurable (Hmain κ c t) :=
  ((measurable_pE23 κ c t).add (measurable_pE123 κ c t)).div_const 2

theorem Hmain_nonneg (P : P3) : 0 ≤ Hmain κ c t P := by
  unfold Hmain
  have := pE23_nonneg κ c t P.1 P.2.1 P.2.2
  have := pE123_nonneg κ c t P.1 P.2.1 P.2.2
  positivity

theorem Hmain_le_one (P : P3) : Hmain κ c t P ≤ 1 := by
  unfold Hmain
  have := pE23_le_one κ c t P.1 P.2.1 P.2.2
  have := pE123_le_one κ c t P.1 P.2.1 P.2.2
  linarith

theorem Hmain_rot (θ : ℝ) (a b d : Pt) :
    Hmain κ c t (rot θ a, rot θ b, rot θ d) = Hmain κ c t (a, b, d) := by
  unfold Hmain
  simp only
  rw [← rotIsom_apply θ a, ← rotIsom_apply θ b, ← rotIsom_apply θ d, pE23_isom, pE123_isom]

theorem Hmain_refl (a b d : Pt) :
    Hmain κ c t ((a.1, -a.2), (b.1, -b.2), (d.1, -d.2)) = Hmain κ c t (a, b, d) := by
  unfold Hmain
  show (pE23 κ c t (reflIsom.e a) (reflIsom.e b) (reflIsom.e d) +
    pE123 κ c t (reflIsom.e a) (reflIsom.e b) (reflIsom.e d)) / 2 = _
  rw [pE23_isom, pE123_isom]

theorem rho_mul_p1Avg_Hmain (q : ℝ × ℝ × ℝ) :
    rho q.1 q.2.1 q.2.2 * p1Avg (q.1 - q.2.1)
      (fun p1 => Hmain κ c t (p1, pt2 q.1 q.2.1 q.2.2, pt3 q.1)) =
      (mainPart κ c t q + bonusPart κ c t q) / 2 := by
  unfold mainPart bonusPart Hmain p1Avg
  simp only
  have hf : IntegrableOn (fun p1 => pE23 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1))
      {p : Pt | nrm p < q.1 - q.2.1} :=
    integrableOn_odisk_of_bdd (measurable_slice_p1 (measurable_pE23 κ c t)
      (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)) fun p1 _ => by
        rw [abs_of_nonneg (pE23_nonneg κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1))]
        exact pE23_le_one κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)
  have hg : IntegrableOn (fun p1 => pE123 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1))
      {p : Pt | nrm p < q.1 - q.2.1} :=
    integrableOn_odisk_of_bdd (measurable_slice_p1 (measurable_pE123 κ c t)
      (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)) fun p1 _ => by
        rw [abs_of_nonneg (pE123_nonneg κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1))]
        exact pE123_le_one κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)
  rw [integral_div, integral_add hf hg]
  ring

theorem mainPart_nonneg (q : ℝ × ℝ × ℝ) : 0 ≤ mainPart κ c t q :=
  mul_nonneg (rho_nonneg _ _ _) (p1Avg_nonneg fun p1 =>
    pE23_nonneg κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1))

theorem bonusPart_nonneg (q : ℝ × ℝ × ℝ) : 0 ≤ bonusPart κ c t q :=
  mul_nonneg (rho_nonneg _ _ _) (p1Avg_nonneg fun p1 =>
    pE123_nonneg κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1))

/-- **G15 for the main and bonus parts**: the Palm integral of `Hmain` over the cell `C` is the
left side of `G3Stmt`. -/
theorem palm_main {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) :
    ∫⁻ v, palmF C (Hmain κ c t) v = ENNReal.ofReal ((1 / 2) *
      ((∫ q in C, mainPart κ c t q) + ∫ q in C, bonusPart κ c t q)) := by
  rw [palm_eq hC measurable_Hmain Hmain_nonneg (M := 1) Hmain_le_one Hmain_rot Hmain_refl]
  simp only [rho_mul_p1Avg_Hmain]
  have hi : Integrable (fun q => (mainPart κ c t q + bonusPart κ c t q) / 2) :=
    ((integrable_mainPart κ c t).add (integrable_bonusPart κ c t)).div_const 2
  rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun q => div_nonneg (add_nonneg (mainPart_nonneg q) (bonusPart_nonneg q))
      zero_le_two)]
  congr 1
  rw [integral_div, integral_add (integrable_mainPart κ c t).integrableOn
    (integrable_bonusPart κ c t).integrableOn]
  ring

end Gap2

end

end TSPConstantL2
