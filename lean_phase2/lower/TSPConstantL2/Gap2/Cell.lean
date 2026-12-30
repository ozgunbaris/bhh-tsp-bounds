/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.HarrisBounds

/-!
# The `p₁` average of the integrand of `cellVal` (input of Proposition 3.9, label G13)

`p1Avg_cell_ge` combines the main term (`p1Avg_pE23_eq_Gmain`), G10 with G7(c)
(`p1Avg_pE123_ge`) and G8 with G7(b) (`p1Avg_farTerm_le`): for fixed `(p₂, p₃)`,
`E_{p₁}[P(E₂E₃|F) + P(E₁E₂E₃|F) - E[N_far 1{E₂E₃} | F]] ≥
  G + ∑_X Δ_X Ψ_X - ∑_{ab} (Ē v_ab IQ_ab - v_ab(00) K_ab)`.
The left side is the inner function of `cellIntegrand` (`Limit/Gap2.lean`) at `p₂ = pt2 r₃ s φ`,
`p₃ = pt3 r₃`, with `r₂ = r₃ - s = nrm p₂` (`nrm_pt2`). The hypotheses are the Harris bounds in
closed form (`hbad`, `hE`; or the G5 targets in `p1Avg_cell_ge_of_marg`) and two measurability
facts left to G14/G15: `(p₁, x) ↦ P(x bad, E₂, E₃ | F, x)` and `p₁ ↦ P(E₁E₂E₃ | F)` are measurable.
`Ev κ c t p₂ p₃ false false = G` holds by `rfl` (`Ev_ff_eq_Gmain`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

theorem Ev_ff_eq_Gmain (κ c t : ℝ) (p2 p3 : Pt) : Ev κ c t p2 p3 false false = Gmain κ c t p2 p3 :=
  rfl

theorem pBad23_le_one_of_atom (κ c t : ℝ) (p1 p2 p3 x : Pt) : pBad23 κ c t p1 p2 p3 x ≤ 1 := by
  rw [pBad23_eq]; exact atomProb_le_one _ _ _

theorem pE123_nonneg_of_atom (κ c t : ℝ) (p1 p2 p3 : Pt) : 0 ≤ pE123 κ c t p1 p2 p3 := by
  rw [pE123_eq]; exact atomProb_nonneg _ _ _

theorem pE123_le_one_of_atom (κ c t : ℝ) (p1 p2 p3 : Pt) : pE123 κ c t p1 p2 p3 ≤ 1 := by
  rw [pE123_eq]; exact atomProb_le_one _ _ _

theorem mem_cdisk_of_not_mem_regR {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {p x : Pt}
    (hx : x ∉ regR κ p) : x ∈ cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p) := by
  have h := norm_lt_of_not_mem_regR hκ hx
  show nrm x ≤ (1 + κ) / (1 - κ) * nrm p
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

/-- The far integrand vanishes outside a disc: `P(x bad, E₂, E₃ | F, x) ≤ 1{|x| ≤ (1+κ) r₂/(1-κ)}`. -/
theorem pBad23_le_indicator (κ c t : ℝ) (p1 p2 p3 x : Pt) (hκ : 0 < κ) (hκ1 : κ < 1) :
    pBad23 κ c t p1 p2 p3 x ≤ (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)).indicator 1 x := by
  by_cases hx : x ∈ regR κ p2
  · rw [pBad23_eq_zero_of_mem_regR2 κ c t p1 p2 p3 x hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) x
  · rw [indicator_of_mem (mem_cdisk_of_not_mem_regR hκ hκ1 hx), Pi.one_apply]
    exact pBad23_le_one_of_atom κ c t p1 p2 p3 x

/-- With `(p₁, x) ↦ pBad23` measurable, `p₁ ↦ farTerm` is integrable on `D₁`. -/
theorem integrableOn_farTerm (κ c t : ℝ) (p2 p3 : Pt) (hκ : 0 < κ) (hκ1 : κ < 1)
    (hmB : Measurable fun z : Pt × Pt => pBad23 κ c t z.1 p2 p3 z.2) :
    IntegrableOn (fun p1 => farTerm κ c t p1 p2 p3) (D1d p2) := by
  have hsm : StronglyMeasurable fun p1 => farTerm κ c t p1 p2 p3 :=
    hmB.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (farSet p3))
  have hfin : (volume.restrict (farSet p3)) (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)) ≠ ∞ :=
    ne_top_of_le_ne_top (volume_cdisk_ne_top (0, 0) ((1 + κ) / (1 - κ) * nrm p2))
      (Measure.restrict_apply_le (farSet p3) (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)))
  have hind : Integrable ((cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)).indicator (1 : Pt → ℝ))
      (volume.restrict (farSet p3)) := by
    rw [integrable_indicator_iff (measurableSet_cdisk' _ _)]
    exact integrableOn_const hfin
  refine integrableOn_of_bdd (volume_D1d_ne_top p2) hsm.measurable
    (C := (volume.restrict (farSet p3)).real (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)))
    fun p1 => ?_
  have h0 : 0 ≤ farTerm κ c t p1 p2 p3 :=
    integral_nonneg fun x => pBad23_nonneg_of_atom κ c t p2 p3 p1 x
  have h1 : farTerm κ c t p1 p2 p3 ≤
      ∫ x in farSet p3, (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)).indicator 1 x :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => pBad23_nonneg_of_atom κ c t p2 p3 p1 x)
      hind (Filter.Eventually.of_forall fun x => pBad23_le_indicator κ c t p1 p2 p3 x hκ hκ1)
  rw [integral_indicator_one (measurableSet_cdisk' _ _)] at h1
  rw [abs_of_nonneg h0]
  exact h1

/-- **The `p₁` average of the cell integrand** (input of Proposition 3.9). -/
theorem p1Avg_cell_ge (κ c t : ℝ) (p2 p3 : Pt) (hκ : 0 < κ) (hκ1 : κ < 1) (hr2 : 0 < nrm p2)
    (hbad : ∀ p1 x, nrm p1 < nrm p2 → nrm p3 < nrm x → x ∉ regR κ p2 → x ∉ regR κ p3 →
      pBad23 κ c t p1 p2 p3 x ≤
        Qf (k0x κ c t p2 p3 x + bit (gdisk κ c t (nrm p3) x) p1) (Ax κ c t p3 x) *
          Jg κ c t p2 p3
            (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
            (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1))
    (hE : ∀ p1, nrm p1 < nrm p2 → PE1 κ c t p1 p2 p3 *
        Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p1)
          (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1) ≤ pE123 κ c t p1 p2 p3)
    (hmB : Measurable fun z : Pt × Pt => pBad23 κ c t z.1 p2 p3 z.2)
    (hm123 : Measurable fun p1 => pE123 κ c t p1 p2 p3) :
    Gmain κ c t p2 p3 + ∑ a : Bool, ∑ b : Bool, Dlt κ c t p2 p3 a b * Psi κ c t p2 p3 a b -
        ∑ a : Bool, ∑ b : Bool,
          (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) ≤
      p1Avg (nrm p2) (fun p1 =>
        pE23 κ c t p1 p2 p3 + pE123 κ c t p1 p2 p3 - farTerm κ c t p1 p2 p3) := by
  have hf : IntegrableOn (fun p1 => pE23 κ c t p1 p2 p3) (D1d p2) := by
    refine integrableOn_of_bdd (volume_D1d_ne_top p2) ?_ (C := 1) fun p1 => ?_
    · simp_rw [pE23_eq_Jg]; exact measurable_J_bits κ c t p2 p3
    · rw [pE23_eq_Jg]
      exact abs_le.2 ⟨by linarith [Jg_nonneg κ c t p2 p3 (k2c κ c t p2 p3 +
        bit (gdisk κ c t (nrm p3) p2) p1) (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1)],
        Jg_le_one _ _ _ _ _ _ _⟩
  have hg : IntegrableOn (fun p1 => pE123 κ c t p1 p2 p3) (D1d p2) :=
    integrableOn_of_bdd (volume_D1d_ne_top p2) hm123 (C := 1) fun p1 =>
      abs_le.2 ⟨by linarith [pE123_nonneg_of_atom κ c t p1 p2 p3], pE123_le_one_of_atom κ c t p1 p2 p3⟩
  have hh := integrableOn_farTerm κ c t p2 p3 hκ hκ1 hmB
  have hsplit : p1Avg (nrm p2) (fun p1 =>
      pE23 κ c t p1 p2 p3 + pE123 κ c t p1 p2 p3 - farTerm κ c t p1 p2 p3) =
      p1Avg (nrm p2) (fun p1 => pE23 κ c t p1 p2 p3) +
        p1Avg (nrm p2) (fun p1 => pE123 κ c t p1 p2 p3) -
          p1Avg (nrm p2) (fun p1 => farTerm κ c t p1 p2 p3) := by
    unfold p1Avg
    simp only []
    rw [show {q : Pt | nrm q < nrm p2} = D1d p2 from rfl]
    rw [integral_sub (f := fun p1 => pE23 κ c t p1 p2 p3 + pE123 κ c t p1 p2 p3) (hf.add hg) hh,
      integral_add hf hg]
    ring
  rw [hsplit, p1Avg_pE23_eq_Gmain]
  have hB := p1Avg_pE123_ge κ c t p2 p3 hE hg
  have hF := p1Avg_farTerm_le c t p2 p3 hκ hκ1 hr2 hbad
  linarith

/-- `p1Avg_cell_ge` with the Harris bounds taken from the G5 targets. -/
theorem p1Avg_cell_ge_of_marg (κ c t : ℝ) (p2 p3 : Pt) (hκ : 0 < κ) (hκ1 : κ < 1)
    (hr2 : 0 < nrm p2) (hX : ∀ x, MargX κ c t p2 p3 x) (hBx : ∀ x, MargB23x κ c t p2 p3 x)
    (h1 : ∀ p1, MargB1 κ c t p1 p2 p3) (hBp : ∀ p1, MargB23p κ c t p1 p2 p3)
    (hmB : Measurable fun z : Pt × Pt => pBad23 κ c t z.1 p2 p3 z.2)
    (hm123 : Measurable fun p1 => pE123 κ c t p1 p2 p3) :
    Gmain κ c t p2 p3 + ∑ a : Bool, ∑ b : Bool, Dlt κ c t p2 p3 a b * Psi κ c t p2 p3 a b -
        ∑ a : Bool, ∑ b : Bool,
          (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) ≤
      p1Avg (nrm p2) (fun p1 =>
        pE23 κ c t p1 p2 p3 + pE123 κ c t p1 p2 p3 - farTerm κ c t p1 p2 p3) :=
  p1Avg_cell_ge κ c t p2 p3 hκ hκ1 hr2
    (fun p1 x _ _ _ _ => pBad23_le_Qf_mul_Jg κ c t p1 p2 p3 x (hX x) (hBx x))
    (fun p1 _ => PE1_mul_Jg_le_pE123 κ c t p1 p2 p3 (h1 p1) (hBp p1)) hmB hm123

end Gap2

end

end TSPConstantL2
