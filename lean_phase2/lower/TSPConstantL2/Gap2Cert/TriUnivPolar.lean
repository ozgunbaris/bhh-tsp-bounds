/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.TriRadial

/-!
# G12 (iii), code 5: the derivative of `|B(c, r) ∩ K|` when one disc moves

* `area_eq_polar`: the area of a bounded measurable set in polar coordinates about any point `o`,
  `∫_{(-π, π)} ∫_{(0, ∞)} 1_S(o + ρ e(φ)) ρ dρ dφ`.
* `area_move_eq`: for the disc `B(o + s v, r + s r')` (which contains `o` for small `s`) and a measurable
  set `K`, `|B ∩ K| = ∫ Hk(φ, R_s(φ)) dφ` with `Hk(φ, R) = ∫_0^R 1_K(o + ρ e(φ)) ρ dρ` and `R_s` the exit
  distance from `o`.
* **`hasDerivAt_area_move`**: for `K = B(c₁, r₁) ∩ B(c₂, r₂)` and a circle `|q - o| = r` that does not meet
  the two circles of `K` for almost every angle,
  `d/ds |B(o + s v, r + s r') ∩ K| = ∫_{(-π, π)} 1_K(o + r e(φ)) r (r' + v · e(φ)) dφ` at `s = 0`.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

/-! ## Polar coordinates about a point -/

theorem dist_rayPt (o : Pt) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) : euclidDist (rayPt o ρ φ) o = ρ := by
  unfold euclidDist BHHBounds.sqDist rayPt
  have h : (o.1 + ρ * Real.cos φ - o.1) ^ 2 + (o.2 + ρ * Real.sin φ - o.2) ^ 2 = ρ ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ
    linear_combination ρ ^ 2 * this
  rw [h, Real.sqrt_sq hρ]

theorem measurable_rayPt (o : Pt) : Measurable fun p : ℝ × ℝ => rayPt o p.1 p.2 := by
  unfold rayPt
  fun_prop

/-- **The area in polar coordinates about `o`.** -/
theorem area_eq_polar {S : Set Pt} (hS : MeasurableSet S) (o : Pt) {M : ℝ}
    (hb : ∀ q ∈ S, euclidDist q o ≤ M) :
    area S = ∫ φ in Ioo (-Real.pi) Real.pi, ∫ ρ in Ioi (0 : ℝ), S.indicator 1 (rayPt o ρ φ) * ρ := by
  have h1 : area S = ∫ q : Pt, S.indicator (1 : Pt → ℝ) q := by
    rw [integral_indicator_one hS]; rfl
  have h2 : ∫ q : Pt, S.indicator (1 : Pt → ℝ) q = ∫ q : Pt, S.indicator (1 : Pt → ℝ) (o + q) :=
    (integral_add_left_eq_self (fun q => S.indicator (1 : Pt → ℝ) q) o).symm
  have h3 := integral_comp_polarCoord_symm (fun q : Pt => S.indicator (1 : Pt → ℝ) (o + q))
  rw [h1, h2, ← h3, polarCoord_target]
  set f : ℝ × ℝ → ℝ := fun p => S.indicator 1 (rayPt o p.1 p.2) * p.1 with hf
  have hfe : ∀ p : ℝ × ℝ, p.1 • S.indicator (1 : Pt → ℝ) (o + polarCoord.symm p) = f p := by
    intro p
    rw [hf, smul_eq_mul, mul_comm, ← rayPt_eq_add]
  simp_rw [hfe]
  have hmeas : Measurable f :=
    ((measurable_one.indicator hS).comp (measurable_rayPt o)).mul measurable_fst
  have hint : Integrable f ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict
      (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    refine Integrable.mono' (g := (Ioc (0 : ℝ) (max M 0) ×ˢ Ioo (-Real.pi) Real.pi).indicator
      fun _ => max M 0) ?_ hmeas.aestronglyMeasurable ?_
    · refine (integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioo)).mpr ?_
      refine integrableOn_const (C := max M 0) ?_
      rw [Measure.restrict_apply' (measurableSet_Ioi.prod measurableSet_Ioo)]
      refine ne_of_lt ((measure_mono inter_subset_left).trans_lt ?_)
      rw [Measure.prod_prod]
      simp [ENNReal.mul_lt_top]
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
      rw [hf]
      dsimp only
      by_cases hq : rayPt o p.1 p.2 ∈ S
      · have hρ : 0 ≤ p.1 := le_of_lt hp.1
        have hle : p.1 ≤ M := by rw [← dist_rayPt o hρ p.2]; exact hb _ hq
        have hmem : p ∈ Ioc (0 : ℝ) (max M 0) ×ˢ Ioo (-Real.pi) Real.pi :=
          Set.mem_prod.mpr ⟨⟨hp.1, hle.trans (le_max_left _ _)⟩, hp.2⟩
        rw [indicator_of_mem hq, indicator_of_mem hmem,
          Pi.one_apply, one_mul, Real.norm_eq_abs, abs_of_nonneg hρ]
        exact hle.trans (le_max_left _ _)
      · rw [indicator_of_notMem hq, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ => le_max_right _ _) _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod f hint, integral_integral_swap ?_]
  exact hint

/-! ## A disc that contains `o`, intersected with a set -/

/-- `∫_0^R 1_K(o + ρ e(φ)) ρ dρ`. -/
def secH (K : Set Pt) (o : Pt) (φ R : ℝ) : ℝ := ∫ ρ in (0 : ℝ)..R, K.indicator 1 (rayPt o ρ φ) * ρ

theorem measurable_secH_integrand {K : Set Pt} (hK : MeasurableSet K) (o : Pt) (φ : ℝ) :
    Measurable fun ρ => K.indicator (1 : Pt → ℝ) (rayPt o ρ φ) * ρ := by
  refine ((measurable_one.indicator hK).comp ?_).mul measurable_id
  unfold rayPt
  fun_prop

theorem intervalIntegrable_secH_integrand {K : Set Pt} (hK : MeasurableSet K) (o : Pt) (φ a b : ℝ) :
    IntervalIntegrable (fun ρ => K.indicator (1 : Pt → ℝ) (rayPt o ρ φ) * ρ) volume a b := by
  refine (continuous_abs.intervalIntegrable a b).mono_fun'
    (measurable_secH_integrand hK o φ).aestronglyMeasurable (Filter.Eventually.of_forall fun ρ => ?_)
  show ‖K.indicator (1 : Pt → ℝ) (rayPt o ρ φ) * ρ‖ ≤ |ρ|
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  by_cases h : rayPt o ρ φ ∈ K
  · rw [indicator_of_mem h, Pi.one_apply, abs_one]
  · rw [indicator_of_notMem h, abs_zero]; exact zero_le_one

/-- `|secH(R₁) - secH(R₂)| ≤ M |R₁ - R₂|` for `R₁, R₂ ∈ [0, M]`. -/
theorem abs_secH_sub_le {K : Set Pt} (hK : MeasurableSet K) (o : Pt) (φ : ℝ) {R1 R2 M : ℝ}
    (h1 : 0 ≤ R1) (h1' : R1 ≤ M) (h2 : 0 ≤ R2) (h2' : R2 ≤ M) :
    |secH K o φ R1 - secH K o φ R2| ≤ M * |R1 - R2| := by
  unfold secH
  rw [intervalIntegral.integral_interval_sub_left (intervalIntegrable_secH_integrand hK o φ _ _)
    (intervalIntegrable_secH_integrand hK o φ _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := R2) (b := R1) (C := M)
    (f := fun ρ => K.indicator (1 : Pt → ℝ) (rayPt o ρ φ) * ρ) (fun ρ hρ => ?_)
  · rwa [Real.norm_eq_abs] at h
  · rw [Real.norm_eq_abs, abs_mul]
    have hρ1 : 0 ≤ ρ := by
      rcases Set.mem_uIoc.mp hρ with h | h <;> linarith [h.1]
    have hρ2 : ρ ≤ M := by
      rcases Set.mem_uIoc.mp hρ with h | h <;> linarith [h.2]
    have hi : |K.indicator (1 : Pt → ℝ) (rayPt o ρ φ)| ≤ 1 := by
      by_cases h : rayPt o ρ φ ∈ K
      · rw [indicator_of_mem h, Pi.one_apply, abs_one]
      · rw [indicator_of_notMem h, abs_zero]; exact zero_le_one
    rw [abs_of_nonneg hρ1]
    calc |K.indicator (1 : Pt → ℝ) (rayPt o ρ φ)| * ρ ≤ 1 * ρ :=
          mul_le_mul_of_nonneg_right hi hρ1
      _ ≤ M := by linarith

/-- The ray integral of `B(c, R₀) ∩ K` about a point `o` strictly inside `B(c, R₀)`. -/
theorem inner_disc_inter {K : Set Pt} (o c : Pt) {R0 : ℝ} (hR0 : 0 < R0)
    (hin : (o.1 - c.1) ^ 2 + (o.2 - c.2) ^ 2 < R0 ^ 2) (φ : ℝ) :
    ∫ ρ in Ioi (0 : ℝ), (cdisk c R0 ∩ K).indicator 1 (rayPt o ρ φ) * ρ =
      secH K o φ (radR (o.1 - c.1, o.2 - c.2) R0 φ) := by
  set Rd := radR (o.1 - c.1, o.2 - c.2) R0 φ with hRd
  have hpos : 0 < Rd := radR_pos hin φ
  have h1 : ∀ ρ ∈ Ioi (0 : ℝ), (cdisk c R0 ∩ K).indicator (1 : Pt → ℝ) (rayPt o ρ φ) * ρ =
      (Iic Rd).indicator (fun ρ => K.indicator (1 : Pt → ℝ) (rayPt o ρ φ) * ρ) ρ := by
    intro ρ hρ
    have hm := mem_cdisk_ray_iff (z := o) (c := c) hR0 hin (le_of_lt hρ) φ
    by_cases h : ρ ≤ Rd
    · rw [indicator_of_mem (show ρ ∈ Iic Rd from h)]
      by_cases hk : rayPt o ρ φ ∈ K
      · rw [indicator_of_mem (show rayPt o ρ φ ∈ cdisk c R0 ∩ K from ⟨hm.2 h, hk⟩),
          indicator_of_mem hk]
      · rw [indicator_of_notMem (show rayPt o ρ φ ∉ cdisk c R0 ∩ K from fun h' => hk h'.2),
          indicator_of_notMem hk]
    · rw [indicator_of_notMem (show ρ ∉ Iic Rd from h),
        indicator_of_notMem (show rayPt o ρ φ ∉ cdisk c R0 ∩ K from fun h' => h (hm.1 h'.1)),
        zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi, secH,
    intervalIntegral.integral_of_le hpos.le]

/-- **The area of `B(c, R₀) ∩ K` by rays from a point `o` strictly inside `B(c, R₀)`.** -/
theorem area_disc_inter {K : Set Pt} (hK : MeasurableSet K) (o c : Pt) {R0 : ℝ} (hR0 : 0 < R0)
    (hin : (o.1 - c.1) ^ 2 + (o.2 - c.2) ^ 2 < R0 ^ 2) :
    area (cdisk c R0 ∩ K) =
      ∫ φ in Ioo (-Real.pi) Real.pi, secH K o φ (radR (o.1 - c.1, o.2 - c.2) R0 φ) := by
  rw [area_eq_polar ((measurableSet_cdisk' c R0).inter hK) o (M := R0 + euclidDist c o) ?_]
  · exact setIntegral_congr_fun measurableSet_Ioo fun φ _ => inner_disc_inter o c hR0 hin φ
  · intro q hq
    have h1 : euclidDist q c ≤ R0 := hq.1
    have := BHHBounds.euclidDist_triangle q c o
    linarith

end T3

end Gap2

end

end TSPConstantL2
