/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.TriPolar

/-!
# G12, three discs: the area in polar coordinates about an interior point

`area_eq_integral_radial`: a measurable set that meets every ray `ρ ↦ z + ρ e(φ)`, `ρ > 0`, in
`(0, R(φ)]` (`R` continuous and `≥ 0`) has area `∫_{(-π, π)} R(φ)²/2 dφ`.
`area_inter3_eq_integral`: for three closed discs that contain `z` in their interiors,
`|D₁ ∩ D₂ ∩ D₃| = ∫_{(-π, π)} min(R₁, R₂, R₃)²/2 dφ` with `Rᵢ = radR (z - cᵢ) rᵢ`. This holds for every
arrangement of the circles.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

theorem rayPt_eq_add (z : Pt) (ρ φ : ℝ) : rayPt z ρ φ = z + polarCoord.symm (ρ, φ) := by
  rw [polarCoord_symm_apply]; rfl

/-- `∫⁻_{(0, ∞)} ρ 1{ρ ≤ R} dρ = R²/2` for `R ≥ 0`. -/
theorem lintegral_radial_slice {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * (Iic R).indicator 1 ρ = ENNReal.ofReal (R ^ 2 / 2) := by
  have h1 : (fun ρ : ℝ => ENNReal.ofReal ρ * (Iic R).indicator 1 ρ) =
      (Iic R).indicator fun ρ => ENNReal.ofReal ρ := by
    funext ρ
    by_cases h : ρ ∈ Iic R
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]
  rw [h1, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← intervalIntegral.integral_of_le hR, integral_id]
    ring
  · exact (continuous_id.integrableOn_Icc (a := 0) (b := R)).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    exact le_of_lt hρ.1

/-- **The area in polar coordinates about `z`.** -/
theorem area_eq_integral_radial {S : Set Pt} (hS : MeasurableSet S) {z : Pt} {R : ℝ → ℝ}
    (hR : Continuous R) (hR0 : ∀ φ, 0 ≤ R φ)
    (hsec : ∀ φ ρ, 0 < ρ → (rayPt z ρ φ ∈ S ↔ ρ ≤ R φ)) :
    area S = ∫ φ in Ioo (-Real.pi) Real.pi, R φ ^ 2 / 2 := by
  set T : Set Pt := (fun q => z + q) ⁻¹' S with hT
  have hTm : MeasurableSet T := (measurable_const_add z) hS
  have hvol : volume S = volume T := (measure_preimage_add volume z S).symm
  have hlin : volume T = ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 * (Iic (R p.2)).indicator 1 p.1 := by
    rw [← lintegral_indicator_one hTm, ← lintegral_comp_polarCoord_symm]
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1
    have hmem : polarCoord.symm p ∈ T ↔ p.1 ∈ Iic (R p.2) := by
      rw [hT, mem_preimage, mem_Iic, ← hsec p.2 p.1 hp1, rayPt_eq_add]
    simp only [smul_eq_mul]
    by_cases h : p.1 ∈ Iic (R p.2)
    · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h, Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h]
  have hmeas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * (Iic (R p.2)).indicator 1 p.1 := by
    have he : (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * (Iic (R p.2)).indicator 1 p.1) =
        fun p => ENNReal.ofReal p.1 * {p : ℝ × ℝ | p.1 ≤ R p.2}.indicator 1 p := by
      funext p
      by_cases h : p.1 ≤ R p.2
      · rw [indicator_of_mem (show p.1 ∈ Iic (R p.2) from h),
          indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 ≤ R p.2} from h), Pi.one_apply, Pi.one_apply]
      · rw [indicator_of_notMem (show p.1 ∉ Iic (R p.2) from h),
          indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 ≤ R p.2} from h)]
    rw [he]
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (measurable_one.indicator (measurableSet_le measurable_fst (hR.measurable.comp measurable_snd)))
  have hprod : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * (Iic (R p.2)).indicator 1 p.1 =
      ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (R φ ^ 2 / 2) := by
    have hvp : (volume : Measure (ℝ × ℝ)).restrict (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) =
        ((volume : Measure ℝ).restrict (Ioi 0)).prod ((volume : Measure ℝ).restrict
          (Ioo (-Real.pi) Real.pi)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [polarCoord_target, hvp, lintegral_prod_symm _ hmeas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_
    have h := lintegral_radial_slice (hR0 φ)
    dsimp only
    rw [← h]
  have hint : IntegrableOn (fun φ => R φ ^ 2 / 2) (Ioo (-Real.pi) Real.pi) :=
    (((hR.pow 2).div_const 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [area, hvol, hlin, hprod, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun φ => by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun φ => by positivity)]

/-- **The three-disc area as a radial integral**: if `z` lies strictly inside the three discs, then
`|D₁ ∩ D₂ ∩ D₃| = ∫_{(-π, π)} min(R₁, R₂, R₃)²/2 dφ`. -/
theorem area_inter3_eq_integral {c1 c2 c3 z : Pt} {r1 r2 r3 : ℝ} (h1 : 0 < r1) (h2 : 0 < r2)
    (h3 : 0 < r3) (hz1 : (z.1 - c1.1) ^ 2 + (z.2 - c1.2) ^ 2 < r1 ^ 2)
    (hz2 : (z.1 - c2.1) ^ 2 + (z.2 - c2.2) ^ 2 < r2 ^ 2)
    (hz3 : (z.1 - c3.1) ^ 2 + (z.2 - c3.2) ^ 2 < r3 ^ 2) :
    tri3 c1 c2 c3 r1 r2 r3 = ∫ φ in Ioo (-Real.pi) Real.pi,
      min (min (radR (z.1 - c1.1, z.2 - c1.2) r1 φ) (radR (z.1 - c2.1, z.2 - c2.2) r2 φ))
        (radR (z.1 - c3.1, z.2 - c3.2) r3 φ) ^ 2 / 2 := by
  unfold tri3
  refine area_eq_integral_radial (z := z)
    (((measurableSet_cdisk' c1 r1).inter (measurableSet_cdisk' c2 r2)).inter
      (measurableSet_cdisk' c3 r3))
    (((continuous_radR _ _).min (continuous_radR _ _)).min (continuous_radR _ _))
    (fun φ => le_min (le_min (radR_pos hz1 φ).le (radR_pos hz2 φ).le) (radR_pos hz3 φ).le) ?_
  intro φ ρ hρ
  rw [mem_inter_iff, mem_inter_iff, mem_cdisk_ray_iff h1 hz1 hρ.le, mem_cdisk_ray_iff h2 hz2 hρ.le,
    mem_cdisk_ray_iff h3 hz3 hρ.le, le_min_iff, le_min_iff]

/-! ## The area as a sum of arc terms -/

/-- The exit distance of the ray from `z` for the disc `B(c, r)`. -/
def radOf (z c : Pt) (r φ : ℝ) : ℝ := radR (z.1 - c.1, z.2 - c.2) r φ

/-- On an angular interval on which the radial function equals the exit distance of one disc, its
integral is a difference of `secG`. -/
theorem integral_eq_secG_of_eqOn {f : ℝ → ℝ} {w : Pt} {r φ1 φ2 : ℝ} (hle : φ1 ≤ φ2) (hr : 0 < r)
    (hw : w.1 ^ 2 + w.2 ^ 2 < r ^ 2) (heq : ∀ φ ∈ Icc φ1 φ2, f φ = radR w r φ) :
    ∫ φ in φ1..φ2, f φ ^ 2 / 2 = secG w r φ2 - secG w r φ1 := by
  rw [intervalIntegral.integral_congr (g := fun φ => radR w r φ ^ 2 / 2) fun φ hφ => by
    simp only []
    rw [heq φ (by rwa [uIcc_of_le hle] at hφ)]]
  exact integral_radR_sq hr hw φ1 φ2

/-- **The three-disc area as a sum of arc terms**: with `z` strictly inside the three discs,
breakpoints `-π = φ₀ ≤ φ₁ ≤ … ≤ φₙ = π` and, on each `[φₖ, φₖ₊₁]`, a disc `idx k` whose exit
distance is the minimum of the three,
`|D₀ ∩ D₁ ∩ D₂| = Σₖ (secG_{idx k}(φₖ₊₁) - secG_{idx k}(φₖ))`. The breakpoints may include
directions that are not vertices of the intersection. -/
theorem tri3_eq_sum_secG {z : Pt} {cs : Fin 3 → Pt} {rs : Fin 3 → ℝ} (hr : ∀ i, 0 < rs i)
    (hz : ∀ i, (z.1 - (cs i).1) ^ 2 + (z.2 - (cs i).2) ^ 2 < rs i ^ 2) {n : ℕ} {φ : ℕ → ℝ}
    (h0 : φ 0 = -Real.pi) (hn : φ n = Real.pi) (hmono : ∀ k < n, φ k ≤ φ (k + 1))
    (idx : ℕ → Fin 3)
    (hidx : ∀ k < n, ∀ ψ ∈ Icc (φ k) (φ (k + 1)),
      min (min (radOf z (cs 0) (rs 0) ψ) (radOf z (cs 1) (rs 1) ψ)) (radOf z (cs 2) (rs 2) ψ) =
        radOf z (cs (idx k)) (rs (idx k)) ψ) :
    tri3 (cs 0) (cs 1) (cs 2) (rs 0) (rs 1) (rs 2) =
      ∑ k ∈ Finset.range n,
        (secG ((z.1 - (cs (idx k)).1, z.2 - (cs (idx k)).2)) (rs (idx k)) (φ (k + 1)) -
          secG ((z.1 - (cs (idx k)).1, z.2 - (cs (idx k)).2)) (rs (idx k)) (φ k)) := by
  set m : ℝ → ℝ := fun ψ =>
    min (min (radOf z (cs 0) (rs 0) ψ) (radOf z (cs 1) (rs 1) ψ)) (radOf z (cs 2) (rs 2) ψ) with hm
  have hmc : Continuous m :=
    ((continuous_radR _ _).min (continuous_radR _ _)).min (continuous_radR _ _)
  rw [area_inter3_eq_integral (hr 0) (hr 1) (hr 2) (hz 0) (hz 1) (hz 2)]
  have hI : ∫ ψ in Ioo (-Real.pi) Real.pi, m ψ ^ 2 / 2 = ∫ ψ in (-Real.pi)..Real.pi, m ψ ^ 2 / 2 := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  have hI' := hI
  simp only [hm, radOf] at hI'
  rw [hI', ← h0, ← hn, ← intervalIntegral.sum_integral_adjacent_intervals]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    exact integral_eq_secG_of_eqOn (hmono k hk') (hr _) (hz _) (hidx k hk')
  · intro k _
    exact (((((continuous_radR _ _).min (continuous_radR _ _)).min (continuous_radR _ _)).pow 2).div_const
      2).intervalIntegrable _ _

end Gap2

end

end TSPConstantL2
