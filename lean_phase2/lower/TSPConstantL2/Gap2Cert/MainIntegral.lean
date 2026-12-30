/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainBox

/-!
# G12 (iv): the integral rules of Lemma 3.12 on a box of cell coordinates

Stage S2 of `lean_lower2/PLAN.md`, G12 (iv), the real-analysis part of `l12_bounds` of
`gap2/verified_proto/vp_main.py`. The measure is `volume` on `P3 = ℝ × ℝ × ℝ`, the product of
three Lebesgue measures. With `hᵢ = bᵢ - aᵢ`, `V = vol a b = h₀ h₁ h₂` and `m = ctr a b`:

* the boundary of a box is a null set (`volume_cbox_sdiff_obox`), so the integral over any `C`
  between the open and the closed box is the integral over the closed box
  (`setIntegral_eq_cbox`, `setIntegral_obox_eq_cbox`);
* constants and moments: `∫ c = V c`, `∫ (qᵢ - mᵢ) = 0`, `∫ |qᵢ - mᵢ| = V hᵢ / 4`;
* **gradient rule** (`grad_rule_lo`, `grad_rule_hi`): a pointwise bound
  `F q ≥ c + Σᵢ (gᵢ (qᵢ - mᵢ) - rᵢ |qᵢ - mᵢ|)` integrates to `∫ F ≥ V (c - Σᵢ rᵢ hᵢ / 4)`;
  with slopes `θᵢ ∈ [Lᵢ, Uᵢ]` along each coordinate (`Slopes`, `slope_path`) and
  `cl ≤ F(m) ≤ ch` this is `V (cl - Σᵢ (Uᵢ - Lᵢ) hᵢ / 8) ≤ ∫ F ≤ V (ch + Σᵢ (Uᵢ - Lᵢ) hᵢ / 8)`
  (`grad_rule_of_slopes_lo`, `grad_rule_of_slopes_hi`); slopes make `F` Lipschitz, hence
  continuous and integrable on the box (`continuousOn_of_slopes`, `integrableOn_of_slopes`);
* **Peano rule** (`peano_lo`, `peano_hi`): if `F` is continuous on the closed box and, along every
  line parallel to coordinate `i`, twice differentiable inside the box with second derivative in
  `[loᵢ, hiᵢ]` (`Line2`), then `V (F(m) + Σᵢ hᵢ² loᵢ / 24) ≤ ∫ F ≤ V (F(m) + Σᵢ hᵢ² hiᵢ / 24)`
  (one-dimensional midpoint rule `mid1_lo`, `mid1_hi` by convexity of `g - lo x²/2`, then Fubini
  three times, `prod_step_lo`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

/-! ## Helpers on coordinates -/

theorem continuous_crd (i : Fin 3) : Continuous fun q : P3 => crd q i := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd.fst
  · exact continuous_snd.snd

theorem abs_crd_sub_le (x y : P3) (i : Fin 3) : |crd x i - crd y i| ≤ dist x y := by
  fin_cases i
  · show |x.1 - y.1| ≤ dist x y
    rw [Prod.dist_eq, ← Real.dist_eq]
    exact le_max_left _ _
  · show |x.2.1 - y.2.1| ≤ dist x y
    rw [Prod.dist_eq, Prod.dist_eq, ← Real.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · show |x.2.2 - y.2.2| ≤ dist x y
    rw [Prod.dist_eq, Prod.dist_eq, ← Real.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)

theorem isCompact_cbox (a b : Fin 3 → ℝ) : IsCompact (cbox a b) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem mem_cbox_mk {a b : Fin 3 → ℝ} {x0 x1 x2 : ℝ} (h0 : x0 ∈ Icc (a 0) (b 0))
    (h1 : x1 ∈ Icc (a 1) (b 1)) (h2 : x2 ∈ Icc (a 2) (b 2)) : ((x0, x1, x2) : P3) ∈ cbox a b :=
  ⟨h0, h1, h2⟩

theorem integrableOn_cbox_of_continuous {a b : Fin 3 → ℝ} {f : P3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (cbox a b) :=
  hf.continuousOn.integrableOn_compact (isCompact_cbox a b)

/-! ## 1. The boundary of a box is null -/

theorem volume_cbox_sdiff_obox (a b : Fin 3 → ℝ) : volume (cbox a b \ obox a b) = 0 := by
  have hv : volume (cbox a b) = volume (obox a b) := by
    simp only [cbox, obox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Ioo]
  have hfin : volume (obox a b) ≠ ⊤ := by
    simp only [obox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [measure_sdiff (obox_subset_cbox a b) (measurableSet_obox a b).nullMeasurableSet hfin, hv,
    tsub_self]

theorem setIntegral_eq_cbox {a b : Fin 3 → ℝ} {C : Set P3} (h1 : obox a b ⊆ C)
    (h2 : C ⊆ cbox a b) (f : P3 → ℝ) : ∫ q in C, f q = ∫ q in cbox a b, f q := by
  refine setIntegral_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · have : C \ cbox a b = ∅ := by
      ext q; simp only [mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hq => h2 hq
    rw [this, measure_empty]
  · exact measure_mono_null (show cbox a b \ C ⊆ cbox a b \ obox a b from
      fun q hq => ⟨hq.1, fun h => hq.2 (h1 h)⟩) (volume_cbox_sdiff_obox a b)

theorem setIntegral_obox_eq_cbox (a b : Fin 3 → ℝ) (f : P3 → ℝ) :
    ∫ q in obox a b, f q = ∫ q in cbox a b, f q :=
  setIntegral_eq_cbox subset_rfl (obox_subset_cbox a b) f

/-! ## 2. Constants and moments -/

theorem int2_one (t u : Set ℝ) : ∫ y in t ×ˢ u, (1 : ℝ) = volume.real t * volume.real u := by
  have h2 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun _ : ℝ => (1 : ℝ)) (fun _ : ℝ => (1 : ℝ)) t u
  simp only [mul_one] at h2
  rw [Measure.volume_eq_prod, h2]
  simp only [setIntegral_const, smul_eq_mul, mul_one]

theorem int3_fst (f : ℝ → ℝ) (s t u : Set ℝ) :
    ∫ q in s ×ˢ (t ×ˢ u), f q.1 = (∫ x in s, f x) * (volume.real t * volume.real u) := by
  have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
    f (fun _ : ℝ × ℝ => (1 : ℝ)) s (t ×ˢ u)
  simp only [mul_one] at h1
  rw [Measure.volume_eq_prod, h1, int2_one]

theorem int3_snd (f : ℝ → ℝ) (s t u : Set ℝ) :
    ∫ q in s ×ˢ (t ×ˢ u), f q.2.1 = volume.real s * ((∫ x in t, f x) * volume.real u) := by
  have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
    (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ × ℝ => f y.1) s (t ×ˢ u)
  have h2 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    f (fun _ : ℝ => (1 : ℝ)) t u
  simp only [one_mul, mul_one] at h1 h2
  rw [Measure.volume_eq_prod, h1, Measure.volume_eq_prod, h2]
  simp only [setIntegral_const, smul_eq_mul, mul_one]

theorem int3_thd (f : ℝ → ℝ) (s t u : Set ℝ) :
    ∫ q in s ×ˢ (t ×ˢ u), f q.2.2 = volume.real s * (volume.real t * ∫ x in u, f x) := by
  have h1 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ)))
    (fun _ : ℝ => (1 : ℝ)) (fun y : ℝ × ℝ => f y.2) s (t ×ˢ u)
  have h2 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun _ : ℝ => (1 : ℝ)) f t u
  simp only [one_mul] at h1 h2
  rw [Measure.volume_eq_prod, h1, Measure.volume_eq_prod, h2]
  simp only [setIntegral_const, smul_eq_mul, mul_one]

theorem int1_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) : ∫ _ in Icc a b, c = (b - a) * c := by
  rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]

theorem int1_lin {a b : ℝ} (hab : a ≤ b) : ∫ x in Icc a b, (x - (a + b) / 2) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) ((a + b) / 2) (a := a) (b := b)
  rw [h, integral_id]
  ring

theorem int1_abs0 {c : ℝ} (hc : 0 ≤ c) : ∫ x in -c..c, |x| = c ^ 2 := by
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun x : ℝ => |x|) volume u v :=
    fun u v => continuous_abs.intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-c) 0) (hi 0 c)]
  have e1 : ∫ x in -c..0, |x| = ∫ x in -c..0, -x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    exact abs_of_nonpos hx.2
  have e2 : ∫ x in (0 : ℝ)..c, |x| = ∫ x in (0 : ℝ)..c, x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hc] at hx
    exact abs_of_nonneg hx.1
  rw [e1, e2, intervalIntegral.integral_neg, integral_id, integral_id]
  ring

theorem int1_abs {a b : ℝ} (hab : a ≤ b) : ∫ x in Icc a b, |x - (a + b) / 2| = (b - a) ^ 2 / 4 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => |x|) ((a + b) / 2) (a := a)
    (b := b)
  rw [h]
  have e1 : a - (a + b) / 2 = -((b - a) / 2) := by ring
  have e2 : b - (a + b) / 2 = (b - a) / 2 := by ring
  rw [e1, e2, int1_abs0 (by linarith)]
  ring

theorem integral_cbox_const {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) (c : ℝ) :
    ∫ _ in cbox a b, c = vol a b * c := by
  have h := int3_fst (fun _ => c) (Icc (a 0) (b 0)) (Icc (a 1) (b 1)) (Icc (a 2) (b 2))
  unfold cbox
  rw [h, int1_const (hab 0), Real.volume_real_Icc_of_le (hab 1), Real.volume_real_Icc_of_le (hab 2)]
  unfold vol; ring

theorem integral_cbox_lin {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) (i : Fin 3) :
    ∫ q in cbox a b, (crd q i - crd (ctr a b) i) = 0 := by
  fin_cases i
  · have h := int3_fst (fun x => x - (a 0 + b 0) / 2) (Icc (a 0) (b 0)) (Icc (a 1) (b 1))
      (Icc (a 2) (b 2))
    show ∫ q in Icc (a 0) (b 0) ×ˢ (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2)), (q.1 - (a 0 + b 0) / 2) = 0
    rw [h, int1_lin (hab 0), zero_mul]
  · have h := int3_snd (fun x => x - (a 1 + b 1) / 2) (Icc (a 0) (b 0)) (Icc (a 1) (b 1))
      (Icc (a 2) (b 2))
    show ∫ q in Icc (a 0) (b 0) ×ˢ (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2)), (q.2.1 - (a 1 + b 1) / 2) = 0
    rw [h, int1_lin (hab 1), zero_mul, mul_zero]
  · have h := int3_thd (fun x => x - (a 2 + b 2) / 2) (Icc (a 0) (b 0)) (Icc (a 1) (b 1))
      (Icc (a 2) (b 2))
    show ∫ q in Icc (a 0) (b 0) ×ˢ (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2)), (q.2.2 - (a 2 + b 2) / 2) = 0
    rw [h, int1_lin (hab 2), mul_zero, mul_zero]

theorem integral_cbox_abs {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) (i : Fin 3) :
    ∫ q in cbox a b, |crd q i - crd (ctr a b) i| = vol a b * (b i - a i) / 4 := by
  fin_cases i
  · have h := int3_fst (fun x => |x - (a 0 + b 0) / 2|) (Icc (a 0) (b 0)) (Icc (a 1) (b 1))
      (Icc (a 2) (b 2))
    show ∫ q in Icc (a 0) (b 0) ×ˢ (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2)), |q.1 - (a 0 + b 0) / 2| =
      vol a b * (b 0 - a 0) / 4
    rw [h, int1_abs (hab 0), Real.volume_real_Icc_of_le (hab 1), Real.volume_real_Icc_of_le (hab 2)]
    unfold vol; ring
  · have h := int3_snd (fun x => |x - (a 1 + b 1) / 2|) (Icc (a 0) (b 0)) (Icc (a 1) (b 1))
      (Icc (a 2) (b 2))
    show ∫ q in Icc (a 0) (b 0) ×ˢ (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2)), |q.2.1 - (a 1 + b 1) / 2| =
      vol a b * (b 1 - a 1) / 4
    rw [h, int1_abs (hab 1), Real.volume_real_Icc_of_le (hab 0), Real.volume_real_Icc_of_le (hab 2)]
    unfold vol; ring
  · have h := int3_thd (fun x => |x - (a 2 + b 2) / 2|) (Icc (a 0) (b 0)) (Icc (a 1) (b 1))
      (Icc (a 2) (b 2))
    show ∫ q in Icc (a 0) (b 0) ×ˢ (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2)), |q.2.2 - (a 2 + b 2) / 2| =
      vol a b * (b 2 - a 2) / 4
    rw [h, int1_abs (hab 2), Real.volume_real_Icc_of_le (hab 0), Real.volume_real_Icc_of_le (hab 1)]
    unfold vol; ring

theorem integrableOn_cbox_lin (a b : Fin 3 → ℝ) (i : Fin 3) :
    IntegrableOn (fun q => crd q i - crd (ctr a b) i) (cbox a b) :=
  integrableOn_cbox_of_continuous ((continuous_crd i).sub continuous_const)

theorem integrableOn_cbox_abs (a b : Fin 3 → ℝ) (i : Fin 3) :
    IntegrableOn (fun q => |crd q i - crd (ctr a b) i|) (cbox a b) :=
  integrableOn_cbox_of_continuous ((continuous_crd i).sub continuous_const).abs

/-- The integral of the affine-plus-absolute-value function of the gradient rule. -/
theorem integral_cbox_linabs {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) (c : ℝ) (g s : Fin 3 → ℝ) :
    ∫ q in cbox a b, (c + ∑ i, (g i * (crd q i - crd (ctr a b) i) +
      s i * |crd q i - crd (ctr a b) i|)) = vol a b * (c + ∑ i, s i * (b i - a i) / 4) := by
  have hT : ∀ i, IntegrableOn (fun q => g i * (crd q i - crd (ctr a b) i) +
      s i * |crd q i - crd (ctr a b) i|) (cbox a b) := fun i =>
    ((integrableOn_cbox_lin a b i).const_mul (g i)).add ((integrableOn_cbox_abs a b i).const_mul (s i))
  have hterm : ∀ i, ∫ q in cbox a b, (g i * (crd q i - crd (ctr a b) i) +
      s i * |crd q i - crd (ctr a b) i|) = s i * (vol a b * (b i - a i) / 4) := by
    intro i
    rw [integral_add ((integrableOn_cbox_lin a b i).const_mul (g i))
      ((integrableOn_cbox_abs a b i).const_mul (s i)), integral_const_mul, integral_const_mul,
      integral_cbox_lin hab i, integral_cbox_abs hab i]
    ring
  rw [integral_add (integrableOn_cbox_of_continuous continuous_const)
    (integrable_finsetSum _ fun i _ => hT i), integral_finsetSum _ fun i _ => hT i,
    integral_cbox_const hab, Finset.sum_congr rfl fun i _ => hterm i, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## 3. The gradient rule -/

theorem continuous_linabs (a b : Fin 3 → ℝ) (c : ℝ) (g s : Fin 3 → ℝ) :
    Continuous fun q : P3 => c + ∑ i, (g i * (crd q i - crd (ctr a b) i) +
      s i * |crd q i - crd (ctr a b) i|) := by
  have hs : Continuous fun q : P3 => ∑ i, (g i * (crd q i - crd (ctr a b) i) +
      s i * |crd q i - crd (ctr a b) i|) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (continuous_const.mul ((continuous_crd i).sub continuous_const)).add
        (continuous_const.mul ((continuous_crd i).sub continuous_const).abs)
  exact continuous_const.add hs

/-- **Gradient rule, lower bound.** -/
theorem grad_rule_lo {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ}
    (hF : IntegrableOn F (cbox a b)) {c : ℝ} {g r : Fin 3 → ℝ}
    (h : ∀ q ∈ cbox a b, c + ∑ i, (g i * (crd q i - crd (ctr a b) i) -
      r i * |crd q i - crd (ctr a b) i|) ≤ F q) :
    vol a b * (c - ∑ i, r i * (b i - a i) / 4) ≤ ∫ q in cbox a b, F q := by
  have e : ∀ q : P3, c + ∑ i, (g i * (crd q i - crd (ctr a b) i) -
      r i * |crd q i - crd (ctr a b) i|) = c + ∑ i, (g i * (crd q i - crd (ctr a b) i) +
      (fun j => -r j) i * |crd q i - crd (ctr a b) i|) := fun q => by
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hlin := integral_cbox_linabs hab c g (fun j => -r j)
  have hmono := setIntegral_mono_on (integrableOn_cbox_of_continuous
    (continuous_linabs a b c g (fun j => -r j))) hF (measurableSet_cbox a b)
    (fun q hq => (e q).symm.le.trans (h q hq))
  rw [hlin] at hmono
  have hs : ∑ i, (fun j => -r j) i * (b i - a i) / 4 = -∑ i, r i * (b i - a i) / 4 := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs] at hmono
  linarith

/-- **Gradient rule, upper bound.** -/
theorem grad_rule_hi {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ}
    (hF : IntegrableOn F (cbox a b)) {c : ℝ} {g r : Fin 3 → ℝ}
    (h : ∀ q ∈ cbox a b, F q ≤ c + ∑ i, (g i * (crd q i - crd (ctr a b) i) +
      r i * |crd q i - crd (ctr a b) i|)) :
    ∫ q in cbox a b, F q ≤ vol a b * (c + ∑ i, r i * (b i - a i) / 4) := by
  have hmono := setIntegral_mono_on hF (integrableOn_cbox_of_continuous
    (continuous_linabs a b c g r)) (measurableSet_cbox a b) h
  rwa [integral_cbox_linabs hab c g r] at hmono

/-! ## 4. Slopes -/

/-- Slopes of `F` along the coordinates on the closed box: moving coordinate `i` from `q` to `v`
inside the box changes `F` by `θ (v - qᵢ)` with `θ ∈ [Lᵢ, Uᵢ]`. -/
def Slopes (F : P3 → ℝ) (a b L U : Fin 3 → ℝ) : Prop :=
  ∀ q ∈ cbox a b, ∀ i v, upd q i v ∈ cbox a b →
    ∃ θ ∈ Icc (L i) (U i), F (upd q i v) - F q = θ * (v - crd q i)

/-- The coordinate path `m → (q₀, m₁, m₂) → (q₀, q₁, m₂) → q`. -/
theorem slope_path {F : P3 → ℝ} {a b L U : Fin 3 → ℝ} (hS : Slopes F a b L U) {q m : P3}
    (hq : q ∈ cbox a b) (hm : m ∈ cbox a b) :
    ∃ θ : Fin 3 → ℝ, (∀ i, θ i ∈ Icc (L i) (U i)) ∧
      F q - F m = ∑ i, θ i * (crd q i - crd m i) := by
  have hq' := mem_cbox_iff.1 hq
  have h1 : upd m 0 (crd q 0) ∈ cbox a b := upd_mem_cbox hm (hq' 0)
  have h2 : upd (upd m 0 (crd q 0)) 1 (crd q 1) ∈ cbox a b := upd_mem_cbox h1 (hq' 1)
  have h3 : upd (upd (upd m 0 (crd q 0)) 1 (crd q 1)) 2 (crd q 2) ∈ cbox a b :=
    upd_mem_cbox h2 (hq' 2)
  obtain ⟨θ0, hθ0, e0⟩ := hS m hm 0 _ h1
  obtain ⟨θ1, hθ1, e1⟩ := hS _ h1 1 _ h2
  obtain ⟨θ2, hθ2, e2⟩ := hS _ h2 2 _ h3
  have eq3 : upd (upd (upd m 0 (crd q 0)) 1 (crd q 1)) 2 (crd q 2) = q := rfl
  have c1 : crd (upd m 0 (crd q 0)) 1 = crd m 1 := rfl
  have c2 : crd (upd (upd m 0 (crd q 0)) 1 (crd q 1)) 2 = crd m 2 := rfl
  rw [eq3, c2] at e2
  rw [c1] at e1
  refine ⟨![θ0, θ1, θ2], fun i => ?_, ?_⟩
  · fin_cases i
    · exact hθ0
    · exact hθ1
    · exact hθ2
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith

theorem abs_le_of_mem_Icc' {θ L U : ℝ} (h : θ ∈ Icc L U) : |θ| ≤ |L| + |U| := by
  have h1 := neg_abs_le L
  have h2 := le_abs_self U
  have h3 := abs_nonneg L
  have h4 := abs_nonneg U
  exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Slopes make `F` Lipschitz on the box. -/
theorem continuousOn_of_slopes {F : P3 → ℝ} {a b L U : Fin 3 → ℝ} (hS : Slopes F a b L U) :
    ContinuousOn F (cbox a b) := by
  have hl : LipschitzOnWith (Real.toNNReal (∑ i, (|L i| + |U i|))) F (cbox a b) := by
    refine LipschitzOnWith.of_dist_le' fun x hx y hy => ?_
    obtain ⟨θ, hθ, he⟩ := slope_path hS hx hy
    rw [Real.dist_eq, he]
    calc |∑ i, θ i * (crd x i - crd y i)| ≤ ∑ i, |θ i * (crd x i - crd y i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (|L i| + |U i|) * dist x y := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_le_of_mem_Icc' (hθ i)) (abs_crd_sub_le x y i) (abs_nonneg _)
            (by positivity)
      _ = (∑ i, (|L i| + |U i|)) * dist x y := by rw [Finset.sum_mul]
  exact hl.continuousOn

theorem integrableOn_of_slopes {F : P3 → ℝ} {a b L U : Fin 3 → ℝ} (hS : Slopes F a b L U) :
    IntegrableOn F (cbox a b) :=
  (continuousOn_of_slopes hS).integrableOn_compact (isCompact_cbox a b)

theorem slope_term_lo {θ L U : ℝ} (h : θ ∈ Icc L U) (d : ℝ) :
    (L + U) / 2 * d - (U - L) / 2 * |d| ≤ θ * d := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd]; nlinarith [h.1]
  · rw [abs_of_nonpos hd]; nlinarith [h.2]

theorem slope_term_hi {θ L U : ℝ} (h : θ ∈ Icc L U) (d : ℝ) :
    θ * d ≤ (L + U) / 2 * d + (U - L) / 2 * |d| := by
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd]; nlinarith [h.2]
  · rw [abs_of_nonpos hd]; nlinarith [h.1]

/-- **Gradient rule from slopes, lower bound** (`l12_bounds`, first part). -/
theorem grad_rule_of_slopes_lo {a b L U : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ}
    (hS : Slopes F a b L U) {cl : ℝ} (hcl : cl ≤ F (ctr a b)) :
    vol a b * (cl - ∑ i, (U i - L i) * (b i - a i) / 8) ≤ ∫ q in cbox a b, F q := by
  have h := grad_rule_lo hab (integrableOn_of_slopes hS) (c := cl)
    (g := fun i => (L i + U i) / 2) (r := fun i => (U i - L i) / 2) fun q hq => by
      obtain ⟨θ, hθ, he⟩ := slope_path hS hq (ctr_mem_cbox hab)
      have : ∑ i, ((L i + U i) / 2 * (crd q i - crd (ctr a b) i) -
          (U i - L i) / 2 * |crd q i - crd (ctr a b) i|) ≤
          ∑ i, θ i * (crd q i - crd (ctr a b) i) :=
        Finset.sum_le_sum fun i _ => slope_term_lo (hθ i) _
      linarith
  have e : ∑ i, (U i - L i) / 2 * (b i - a i) / 4 = ∑ i, (U i - L i) * (b i - a i) / 8 :=
    Finset.sum_congr rfl fun i _ => by ring
  rwa [e] at h

/-- **Gradient rule from slopes, upper bound.** -/
theorem grad_rule_of_slopes_hi {a b L U : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i) {F : P3 → ℝ}
    (hS : Slopes F a b L U) {ch : ℝ} (hch : F (ctr a b) ≤ ch) :
    ∫ q in cbox a b, F q ≤ vol a b * (ch + ∑ i, (U i - L i) * (b i - a i) / 8) := by
  have h := grad_rule_hi hab (integrableOn_of_slopes hS) (c := ch)
    (g := fun i => (L i + U i) / 2) (r := fun i => (U i - L i) / 2) fun q hq => by
      obtain ⟨θ, hθ, he⟩ := slope_path hS hq (ctr_mem_cbox hab)
      have : ∑ i, θ i * (crd q i - crd (ctr a b) i) ≤
          ∑ i, ((L i + U i) / 2 * (crd q i - crd (ctr a b) i) +
          (U i - L i) / 2 * |crd q i - crd (ctr a b) i|) :=
        Finset.sum_le_sum fun i _ => slope_term_hi (hθ i) _
      linarith
  have e : ∑ i, (U i - L i) / 2 * (b i - a i) / 4 = ∑ i, (U i - L i) * (b i - a i) / 8 :=
    Finset.sum_congr rfl fun i _ => by ring
  rwa [e] at h

/-! ## 5. The Peano (midpoint) rule -/

/-- Along every line parallel to coordinate `i` through a point of the closed box, `F` is twice
differentiable at the interior points, with second derivative in `[lo, hi]`. -/
def Line2 (F : P3 → ℝ) (a b : Fin 3 → ℝ) (i : Fin 3) (lo hi : ℝ) : Prop :=
  ∀ q ∈ cbox a b, ∃ D1 D2 : ℝ → ℝ, ∀ t ∈ Ioo (a i) (b i),
    HasDerivAt (fun x => F (upd q i x)) (D1 t) t ∧ HasDerivAt D1 (D2 t) t ∧ D2 t ∈ Icc lo hi

theorem Line2.neg {F : P3 → ℝ} {a b : Fin 3 → ℝ} {i : Fin 3} {lo hi : ℝ}
    (h : Line2 F a b i lo hi) : Line2 (fun q => -F q) a b i (-hi) (-lo) := by
  intro q hq
  obtain ⟨D1, D2, hD⟩ := h q hq
  refine ⟨fun t => -D1 t, fun t => -D2 t, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hD t ht
  exact ⟨h1.neg, h2.neg, ⟨by linarith [h3.2], by linarith [h3.1]⟩⟩

/-- **One-dimensional midpoint rule, lower bound.** -/
theorem mid1_lo {g D1 D2 : ℝ → ℝ} {a b lo hi : ℝ} (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (D1 t) t ∧ HasDerivAt D1 (D2 t) t ∧ D2 t ∈ Icc lo hi) :
    (b - a) * g ((a + b) / 2) + lo * (b - a) ^ 3 / 24 ≤ ∫ x in Icc a b, g x := by
  set m := (a + b) / 2 with hm
  have hq : ∀ x, HasDerivAt (fun x => lo * ((x - m) * (x - m)) / 2) (lo * (x - m)) x := by
    intro x
    have h0 : HasDerivAt (fun y => y - m) 1 x := (hasDerivAt_id' x).sub_const m
    exact (((h0.mul h0).const_mul lo).div_const 2).congr_deriv (by ring)
  have hq' : ∀ x, HasDerivAt (fun x => lo * (x - m)) lo x := fun x =>
    (((hasDerivAt_id' x).sub_const m).const_mul lo).congr_deriv (by ring)
  have hpc : Continuous fun x : ℝ => lo * ((x - m) * (x - m)) / 2 := by fun_prop
  have hkc : ContinuousOn (fun x => g x - lo * ((x - m) * (x - m)) / 2) (Icc a b) :=
    hc.sub hpc.continuousOn
  have hconv : ConvexOn ℝ (Icc a b) (fun x => g x - lo * ((x - m) * (x - m)) / 2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hkc
      (f' := fun x => D1 x - lo * (x - m)) (f'' := fun x => D2 x - lo) ?_ ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hd x hx).1.sub (hq x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hd x hx).2.1.sub (hq' x)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      linarith [(hd x hx).2.2.1]
  set k : ℝ → ℝ := fun x => g x - lo * ((x - m) * (x - m)) / 2 with hk
  have hrefl : ∀ x ∈ Icc a b, 2 * k m ≤ k x + k (a + b - x) := by
    intro x hx
    have hx' : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have := hconv.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at this
    have e : 1 / 2 * x + 1 / 2 * (a + b - x) = m := by rw [hm]; ring
    rw [e] at this
    linarith
  have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hIk : IntervalIntegrable k volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [hu]; exact hkc
  have hIk2 : IntervalIntegrable (fun x => k (a + b - x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [hu]
    refine hkc.comp (by fun_prop : Continuous fun x : ℝ => a + b - x).continuousOn
      fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hsym : ∫ x in a..b, k (a + b - x) = ∫ x in a..b, k x := by
    rw [intervalIntegral.integral_comp_sub_left k (a + b)]
    congr 1 <;> ring
  have hmain : (b - a) * k m ≤ ∫ x in a..b, k x := by
    have h1 : ∫ x in a..b, 2 * k m ≤ ∫ x in a..b, (k x + k (a + b - x)) :=
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (hIk.add hIk2) hrefl
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hIk hIk2,
      hsym] at h1
    linarith
  have hg : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [hu]; exact hc
  have hpoly : ∫ x in a..b, lo * ((x - m) * (x - m)) / 2 = lo * (b - a) ^ 3 / 24 := by
    have h := intervalIntegral.integral_comp_sub_right (a := a) (b := b)
      (fun x : ℝ => lo * (x * x) / 2) m
    rw [h]
    simp only [← sq]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow, hm]
    ring
  have hkint : ∫ x in a..b, k x = (∫ x in a..b, g x) - lo * (b - a) ^ 3 / 24 := by
    rw [← hpoly, hk]
    exact intervalIntegral.integral_sub hg (hpc.intervalIntegrable a b)
  have hkm : k m = g m := by rw [hk]; simp
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  rw [hkint, hkm] at hmain
  linarith

/-- **One-dimensional midpoint rule, upper bound.** -/
theorem mid1_hi {g D1 D2 : ℝ → ℝ} {a b lo hi : ℝ} (hab : a < b) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (D1 t) t ∧ HasDerivAt D1 (D2 t) t ∧ D2 t ∈ Icc lo hi) :
    ∫ x in Icc a b, g x ≤ (b - a) * g ((a + b) / 2) + hi * (b - a) ^ 3 / 24 := by
  have h := mid1_lo (g := fun x => -g x) (D1 := fun t => -D1 t) (D2 := fun t => -D2 t)
    (lo := -hi) (hi := -lo) hab hc.neg fun t ht => by
      obtain ⟨h1, h2, h3⟩ := hd t ht
      exact ⟨h1.neg, h2.neg, ⟨by linarith [h3.2], by linarith [h3.1]⟩⟩
  rw [integral_neg] at h
  linarith

/-- One Fubini step: a lower bound of each inner integral integrates to a lower bound of the
integral over the product. -/
theorem prod_step_lo {β : Type*} [MeasureSpace β] [SFinite (volume : Measure β)] {s : Set ℝ}
    {t : Set β} (hs : MeasurableSet s) {G : ℝ × β → ℝ} (hG : IntegrableOn G (s ×ˢ t))
    {φ : ℝ → ℝ} (hφ : IntegrableOn φ s) (h : ∀ x ∈ s, φ x ≤ ∫ y in t, G (x, y)) :
    ∫ x in s, φ x ≤ ∫ z in s ×ˢ t, G z := by
  rw [Measure.volume_eq_prod] at hG ⊢
  rw [setIntegral_prod G hG]
  have hG' : Integrable G (((volume : Measure ℝ).restrict s).prod ((volume : Measure β).restrict t)) := by
    rw [Measure.prod_restrict]; exact hG
  exact setIntegral_mono_on hφ hG'.integral_prod_left hs h

/-- **Peano (midpoint) rule in three variables, lower bound** (`l12_bounds`, second part). -/
theorem peano_lo {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i) {F : P3 → ℝ}
    (hc : ContinuousOn F (cbox a b)) {lo hi : Fin 3 → ℝ} (hL : ∀ i, Line2 F a b i (lo i) (hi i)) :
    vol a b * (F (ctr a b) + ∑ i, (b i - a i) ^ 2 / 24 * lo i) ≤ ∫ q in cbox a b, F q := by
  have hle : ∀ i, a i ≤ b i := fun i => (hab i).le
  have mI : ∀ i, (a i + b i) / 2 ∈ Icc (a i) (b i) := fun i =>
    ⟨by linarith [hab i], by linarith [hab i]⟩
  -- slices are continuous
  have c2 : ∀ x0 ∈ Icc (a 0) (b 0), ∀ x1 ∈ Icc (a 1) (b 1),
      ContinuousOn (fun x2 => F (x0, x1, x2)) (Icc (a 2) (b 2)) := fun x0 h0 x1 h1 =>
    hc.comp (by fun_prop : Continuous fun x2 : ℝ => ((x0, x1, x2) : P3)).continuousOn
      fun x2 h2 => mem_cbox_mk h0 h1 h2
  have c1 : ∀ x0 ∈ Icc (a 0) (b 0), ∀ x2 ∈ Icc (a 2) (b 2),
      ContinuousOn (fun x1 => F (x0, x1, x2)) (Icc (a 1) (b 1)) := fun x0 h0 x2 h2 =>
    hc.comp (by fun_prop : Continuous fun x1 : ℝ => ((x0, x1, x2) : P3)).continuousOn
      fun x1 h1 => mem_cbox_mk h0 h1 h2
  have c0 : ∀ x1 ∈ Icc (a 1) (b 1), ∀ x2 ∈ Icc (a 2) (b 2),
      ContinuousOn (fun x0 => F (x0, x1, x2)) (Icc (a 0) (b 0)) := fun x1 h1 x2 h2 =>
    hc.comp (by fun_prop : Continuous fun x0 : ℝ => ((x0, x1, x2) : P3)).continuousOn
      fun x0 h0 => mem_cbox_mk h0 h1 h2
  -- innermost: coordinate 2
  have s1 : ∀ x0 ∈ Icc (a 0) (b 0), ∀ x1 ∈ Icc (a 1) (b 1),
      (b 2 - a 2) * F (x0, x1, (a 2 + b 2) / 2) + lo 2 * (b 2 - a 2) ^ 3 / 24 ≤
        ∫ x2 in Icc (a 2) (b 2), F (x0, x1, x2) := by
    intro x0 h0 x1 h1
    obtain ⟨D1, D2, hD⟩ := hL 2 (x0, x1, (a 2 + b 2) / 2) (mem_cbox_mk h0 h1 (mI 2))
    exact mid1_lo (hab 2) (c2 x0 h0 x1 h1) hD
  -- coordinates 1 and 2
  have s2 : ∀ x0 ∈ Icc (a 0) (b 0),
      (b 1 - a 1) * (b 2 - a 2) * F (x0, (a 1 + b 1) / 2, (a 2 + b 2) / 2) +
        (b 1 - a 1) * (b 2 - a 2) * ((b 1 - a 1) ^ 2 * lo 1 + (b 2 - a 2) ^ 2 * lo 2) / 24 ≤
        ∫ y in Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2), F (x0, y) := by
    intro x0 h0
    have hG : IntegrableOn (fun y : ℝ × ℝ => F (x0, y)) (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2)) :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        (hc.comp (by fun_prop : Continuous fun y : ℝ × ℝ => ((x0, y) : P3)).continuousOn
          fun y hy => mem_cbox_mk h0 hy.1 hy.2)
    have hF1 : IntegrableOn (fun x1 => F (x0, x1, (a 2 + b 2) / 2)) (Icc (a 1) (b 1)) :=
      (c1 x0 h0 _ (mI 2)).integrableOn_compact isCompact_Icc
    have hψ : IntegrableOn (fun x1 => (b 2 - a 2) * F (x0, x1, (a 2 + b 2) / 2) +
        lo 2 * (b 2 - a 2) ^ 3 / 24) (Icc (a 1) (b 1)) :=
      (hF1.const_mul _).add (continuousOn_const.integrableOn_compact isCompact_Icc)
    have step := prod_step_lo (G := fun y : ℝ × ℝ => F (x0, y)) measurableSet_Icc hG hψ
      fun x1 h1 => s1 x0 h0 x1 h1
    rw [integral_add (hF1.const_mul _) (continuousOn_const.integrableOn_compact isCompact_Icc),
      integral_const_mul, int1_const (hle 1)] at step
    obtain ⟨D1, D2, hD⟩ := hL 1 (x0, (a 1 + b 1) / 2, (a 2 + b 2) / 2) (mem_cbox_mk h0 (mI 1) (mI 2))
    have r1 := mid1_lo (hab 1) (c1 x0 h0 _ (mI 2)) hD
    have r1' := mul_le_mul_of_nonneg_left r1 (by linarith [hab 2] : (0 : ℝ) ≤ b 2 - a 2)
    have e : (b 2 - a 2) * ((b 1 - a 1) * F (x0, (a 1 + b 1) / 2, (a 2 + b 2) / 2) +
        lo 1 * (b 1 - a 1) ^ 3 / 24) + (b 1 - a 1) * (lo 2 * (b 2 - a 2) ^ 3 / 24) =
        (b 1 - a 1) * (b 2 - a 2) * F (x0, (a 1 + b 1) / 2, (a 2 + b 2) / 2) +
        (b 1 - a 1) * (b 2 - a 2) * ((b 1 - a 1) ^ 2 * lo 1 + (b 2 - a 2) ^ 2 * lo 2) / 24 := by
      ring
    linarith
  -- coordinate 0
  have hF3 : IntegrableOn F (cbox a b) := hc.integrableOn_compact (isCompact_cbox a b)
  have hF0 : IntegrableOn (fun x0 => F (x0, (a 1 + b 1) / 2, (a 2 + b 2) / 2)) (Icc (a 0) (b 0)) :=
    (c0 _ (mI 1) _ (mI 2)).integrableOn_compact isCompact_Icc
  have hφ : IntegrableOn (fun x0 => (b 1 - a 1) * (b 2 - a 2) *
      F (x0, (a 1 + b 1) / 2, (a 2 + b 2) / 2) +
      (b 1 - a 1) * (b 2 - a 2) * ((b 1 - a 1) ^ 2 * lo 1 + (b 2 - a 2) ^ 2 * lo 2) / 24)
      (Icc (a 0) (b 0)) :=
    (hF0.const_mul _).add (continuousOn_const.integrableOn_compact isCompact_Icc)
  have step := prod_step_lo (G := F) measurableSet_Icc hF3 hφ s2
  rw [integral_add (hF0.const_mul _) (continuousOn_const.integrableOn_compact isCompact_Icc),
    integral_const_mul, int1_const (hle 0)] at step
  obtain ⟨D1, D2, hD⟩ := hL 0 (ctr a b) (ctr_mem_cbox hle)
  have r0 := mid1_lo (hab 0) (c0 _ (mI 1) _ (mI 2)) hD
  have r0' := mul_le_mul_of_nonneg_left r0
    (mul_nonneg (by linarith [hab 1]) (by linarith [hab 2]) : (0 : ℝ) ≤ (b 1 - a 1) * (b 2 - a 2))
  have e : vol a b * (F (ctr a b) + ∑ i, (b i - a i) ^ 2 / 24 * lo i) =
      (b 1 - a 1) * (b 2 - a 2) * ((b 0 - a 0) * F ((a 0 + b 0) / 2, (a 1 + b 1) / 2,
        (a 2 + b 2) / 2) + lo 0 * (b 0 - a 0) ^ 3 / 24) + (b 0 - a 0) * ((b 1 - a 1) *
        (b 2 - a 2) * ((b 1 - a 1) ^ 2 * lo 1 + (b 2 - a 2) ^ 2 * lo 2) / 24) := by
    simp only [vol, ctr, Fin.sum_univ_three]
    ring
  have hcb : ∫ q in cbox a b, F q =
      ∫ z in Icc (a 0) (b 0) ×ˢ (Icc (a 1) (b 1) ×ˢ Icc (a 2) (b 2)), F z := rfl
  rw [e, hcb]
  linarith

/-- **Peano (midpoint) rule in three variables, upper bound.** -/
theorem peano_hi {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i) {F : P3 → ℝ}
    (hc : ContinuousOn F (cbox a b)) {lo hi : Fin 3 → ℝ} (hL : ∀ i, Line2 F a b i (lo i) (hi i)) :
    ∫ q in cbox a b, F q ≤ vol a b * (F (ctr a b) + ∑ i, (b i - a i) ^ 2 / 24 * hi i) := by
  have h := peano_lo (F := fun q => -F q) hab hc.neg (lo := fun i => -hi i)
    (hi := fun i => -lo i) fun i => (hL i).neg
  rw [integral_neg] at h
  have e : ∑ i, (b i - a i) ^ 2 / 24 * (fun i => -hi i) i = -∑ i, (b i - a i) ^ 2 / 24 * hi i := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e] at h
  linarith

/-- The Peano rule with a lower enclosure of the centre value. -/
theorem peano_lo' {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i) {F : P3 → ℝ}
    (hc : ContinuousOn F (cbox a b)) {lo hi : Fin 3 → ℝ} (hL : ∀ i, Line2 F a b i (lo i) (hi i))
    {cl : ℝ} (hcl : cl ≤ F (ctr a b)) :
    vol a b * (cl + ∑ i, (b i - a i) ^ 2 / 24 * lo i) ≤ ∫ q in cbox a b, F q := by
  have hv : 0 ≤ vol a b := by
    unfold vol
    exact mul_nonneg (mul_nonneg (by linarith [hab 0]) (by linarith [hab 1])) (by linarith [hab 2])
  refine le_trans ?_ (peano_lo hab hc hL)
  exact mul_le_mul_of_nonneg_left (by linarith) hv

/-- The Peano rule with an upper enclosure of the centre value. -/
theorem peano_hi' {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i) {F : P3 → ℝ}
    (hc : ContinuousOn F (cbox a b)) {lo hi : Fin 3 → ℝ} (hL : ∀ i, Line2 F a b i (lo i) (hi i))
    {ch : ℝ} (hch : F (ctr a b) ≤ ch) :
    ∫ q in cbox a b, F q ≤ vol a b * (ch + ∑ i, (b i - a i) ^ 2 / 24 * hi i) := by
  have hv : 0 ≤ vol a b := by
    unfold vol
    exact mul_nonneg (mul_nonneg (by linarith [hab 0]) (by linarith [hab 1])) (by linarith [hab 2])
  refine le_trans (peano_hi hab hc hL) ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hv

end MainCell

end

end Gap2

end TSPConstantL2
