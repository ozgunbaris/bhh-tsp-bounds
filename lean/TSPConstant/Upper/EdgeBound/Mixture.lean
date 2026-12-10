/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# Mixtures of product measures and the square-root bound of one cell

Helper module of `TSPConstant/Upper/EdgeBound.lean` (WP-U1). BLUEPRINT.md Section 4.3 replaces
Lemma 9.4 (`ub:lem:U1`, conditional independence given the classes) by mixtures of product
measures; this file holds the measure-theoretic part of that replacement and of Lemma 9.6
(`ub:lem:U2`).

* `cond_eq_sum_smul_cond`: a conditional law on `s` is the mixture of its conditional laws on the
  pieces of a finite measurable partition of `s`.
* `pi_eq_sum_smul_pi`, `prod_sum_smul_left`, `prod_sum_smul_right`, `lintegral_prod_mixture`:
  a product of mixtures is the mixture of the products, for `Measure.pi` and `Measure.prod`.
* `lintegral_ofReal_sqrt_le`: `E √X ≤ √M` when `E X ≤ M` (Jensen's inequality for the concave
  square root, through its tangent line at `M`).
* `lintegral_sqrt_edge_le`: Lemma 9.6 on one cell of sub-classes; the expected length of an edge
  over independent gaps and heights is at most the square root of
  `(∑ means)² + ∑ variances + (difference of the height means)² + both height variances`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstant

namespace WP_U1

/-! ## Mixtures of measures -/

/-- A conditional law on `s` is the mixture of the conditional laws on the pieces of a finite
measurable partition of `s`, weighted by the conditional probabilities of the pieces. -/
theorem cond_eq_sum_smul_cond {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {s : Set Ω}
    (hs : μ s ≠ ∞) {n : ℕ} (p : Fin n → Set Ω) (hp : ∀ i, MeasurableSet (p i))
    (hdisj : Pairwise fun i j => Disjoint (p i) (p j)) (hU : (⋃ i, p i) = s) :
    μ[|s] = ∑ i, μ[|s] (p i) • μ[|p i] := by
  have hms : MeasurableSet s := hU ▸ MeasurableSet.iUnion hp
  have hsub : ∀ i, p i ⊆ s := fun i => hU ▸ Set.subset_iUnion p i
  ext A hA
  have hpiece : ∀ i, μ[|s] (p i) * μ[|p i] A = (μ s)⁻¹ * μ (p i ∩ A) := by
    intro i
    rw [cond_apply hms, cond_apply (hp i), Set.inter_eq_right.mpr (hsub i)]
    by_cases h0 : μ (p i) = 0
    · have h0' : μ (p i ∩ A) = 0 := measure_mono_null Set.inter_subset_left h0
      simp [h0, h0']
    · have hne : μ (p i) ≠ ∞ := ne_top_of_le_ne_top hs (measure_mono (hsub i))
      rw [mul_assoc, ← mul_assoc (μ (p i)), ENNReal.mul_inv_cancel h0 hne, one_mul]
  have hsum : (∑ i, μ[|s] (p i) • μ[|p i]) A = ∑ i, μ[|s] (p i) * μ[|p i] A := by simp
  rw [hsum, Finset.sum_congr rfl fun i _ => hpiece i, ← Finset.mul_sum, cond_apply hms]
  congr 1
  conv_lhs => rw [← hU, Set.iUnion_inter]
  rw [measure_iUnion (fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
    (fun i => (hp i).inter hA), tsum_fintype]

/-- The product of mixtures is the mixture of the products (`Measure.pi` of finitely many
factors). -/
theorem pi_eq_sum_smul_pi {k : ℕ} {n : Fin k → ℕ} (μ : Fin k → Measure ℝ)
    [∀ l, SigmaFinite (μ l)] (w : (l : Fin k) → Fin (n l) → ℝ≥0∞)
    (ν : (l : Fin k) → Fin (n l) → Measure ℝ) [∀ l i, SigmaFinite (ν l i)]
    (h : ∀ l, μ l = ∑ i, w l i • ν l i) :
    Measure.pi μ =
      ∑ J : (l : Fin k) → Fin (n l), (∏ l, w l (J l)) • Measure.pi fun l => ν l (J l) := by
  refine Measure.pi_eq fun s _ => ?_
  have hsum : (∑ J : (l : Fin k) → Fin (n l), (∏ l, w l (J l)) • Measure.pi fun l => ν l (J l))
      (univ.pi s) = ∑ J : (l : Fin k) → Fin (n l), ∏ l, (w l (J l) * ν l (J l) (s l)) := by
    simp [Measure.pi_pi, Finset.prod_mul_distrib]
  rw [hsum]
  symm
  calc ∏ l, μ l (s l) = ∏ l, ∑ i, w l i * ν l i (s l) := by
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [h l]
        simp
    _ = ∑ J : (l : Fin k) → Fin (n l), ∏ l, (w l (J l) * ν l (J l) (s l)) := Fintype.prod_sum _

/-- A mixture in the first factor of a product measure. -/
theorem prod_sum_smul_left {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (c : ι → ℝ≥0∞) (P : ι → Measure α) (H : Measure β) [SFinite H] :
    (∑ i ∈ s, c i • P i).prod H = ∑ i ∈ s, c i • (P i).prod H := by
  ext A hA
  simp [Measure.prod_apply hA, lintegral_finsetSum_measure, lintegral_smul_measure]

/-- A mixture in the second factor of a product measure. -/
theorem prod_sum_smul_right {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (c : ι → ℝ≥0∞) (P : Measure α) (H : Measure β) [SFinite H]
    (Hs : ι → Measure β) [∀ i, SFinite (Hs i)] (hH : H = ∑ i ∈ s, c i • Hs i) :
    P.prod H = ∑ i ∈ s, c i • P.prod (Hs i) := by
  ext A hA
  have hslice : ∀ x, H (Prod.mk x ⁻¹' A) = ∑ i ∈ s, c i * Hs i (Prod.mk x ⁻¹' A) := by
    intro x
    rw [hH]
    simp
  rw [Measure.prod_apply hA]
  simp_rw [hslice]
  rw [lintegral_finsetSum s fun i _ => (measurable_measure_prodMk_left hA).const_mul (c i)]
  have hR : (∑ i ∈ s, c i • P.prod (Hs i)) A = ∑ i ∈ s, c i * (P.prod (Hs i)) A := by simp
  rw [hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hA), Measure.prod_apply hA]

/-- The lower integral over `P × (H₁ × H₂)` when `H₁` and `H₂` are finite mixtures. -/
theorem lintegral_prod_mixture {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (P : Measure α) (H₁ : Measure β) (H₂ : Measure γ) [SFinite H₁]
    [SFinite H₂] {m₁ m₂ : ℕ} (e₁ : Fin m₁ → ℝ≥0∞) (e₂ : Fin m₂ → ℝ≥0∞)
    (η₁ : Fin m₁ → Measure β) (η₂ : Fin m₂ → Measure γ) [∀ u, SFinite (η₁ u)]
    [∀ v, SFinite (η₂ v)] (h₁ : H₁ = ∑ u, e₁ u • η₁ u) (h₂ : H₂ = ∑ v, e₂ v • η₂ v)
    (F : α × (β × γ) → ℝ≥0∞) :
    ∫⁻ p, F p ∂(P.prod (H₁.prod H₂)) =
      ∑ u, ∑ v, e₁ u * e₂ v * ∫⁻ p, F p ∂(P.prod ((η₁ u).prod (η₂ v))) := by
  have hH : H₁.prod H₂ = ∑ u, e₁ u • (η₁ u).prod H₂ := by
    rw [h₁]
    exact prod_sum_smul_left _ _ _ _
  have hP : P.prod (H₁.prod H₂) = ∑ u, e₁ u • P.prod ((η₁ u).prod H₂) :=
    prod_sum_smul_right _ _ P (H₁.prod H₂) (fun u => (η₁ u).prod H₂) hH
  have hP' : ∀ u, P.prod ((η₁ u).prod H₂) = ∑ v, e₂ v • P.prod ((η₁ u).prod (η₂ v)) := by
    intro u
    refine prod_sum_smul_right _ _ P ((η₁ u).prod H₂) (fun v => (η₁ u).prod (η₂ v)) ?_
    exact prod_sum_smul_right _ _ (η₁ u) H₂ η₂ h₂
  rw [hP, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [lintegral_smul_measure, hP' u, lintegral_finsetSum_measure, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, mul_assoc]

/-! ## Jensen's inequality for the square root -/

/-- `E √X ≤ √M` when `E X ≤ M` (tangent line of the square root at `M`). -/
theorem lintegral_ofReal_sqrt_le {Ω : Type*} [MeasurableSpace Ω] (R : Measure Ω)
    [IsProbabilityMeasure R] (X : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω) (hXi : Integrable X R) {M : ℝ}
    (hM : 0 < M) (hle : ∫ ω, X ω ∂R ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (Real.sqrt (X ω)) ∂R ≤ ENNReal.ofReal (Real.sqrt M) := by
  have hc : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hc2 : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
  have hpt : ∀ ω, Real.sqrt (X ω) ≤ (X ω + M) / (2 * Real.sqrt M) := by
    intro ω
    rw [le_div_iff₀ (by positivity)]
    have h1 := sq_nonneg (Real.sqrt (X ω) - Real.sqrt M)
    have h2 : Real.sqrt (X ω) ^ 2 = X ω := Real.sq_sqrt (hX0 ω)
    nlinarith
  have hint : Integrable (fun ω => (X ω + M) / (2 * Real.sqrt M)) R :=
    (hXi.add (integrable_const M)).div_const _
  calc ∫⁻ ω, ENNReal.ofReal (Real.sqrt (X ω)) ∂R
      ≤ ∫⁻ ω, ENNReal.ofReal ((X ω + M) / (2 * Real.sqrt M)) ∂R :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (∫ ω, (X ω + M) / (2 * Real.sqrt M) ∂R) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun ω => div_nonneg (add_nonneg (hX0 ω) hM.le) (by positivity))).symm
    _ ≤ ENNReal.ofReal (Real.sqrt M) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_div, integral_add hXi (integrable_const M), integral_const, probReal_univ,
          one_smul, div_le_iff₀ (by positivity)]
        nlinarith

/-- `∫ f(p.1) d(μ × ν) = ∫ f dμ` for a probability measure `ν`. -/
theorem integral_fst_of_isProb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] (f : α → ℝ)
    (hf : AEStronglyMeasurable f μ) : ∫ p, f p.1 ∂(μ.prod ν) = ∫ x, f x ∂μ := by
  have hmp : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have h := integral_map (μ := μ.prod ν) measurable_fst.aemeasurable (f := f)
    (by rw [hmp.map_eq]; exact hf)
  rw [hmp.map_eq] at h
  exact h.symm

/-- `∫ f(p.2) d(μ × ν) = ∫ f dν` for a probability measure `μ`. -/
theorem integral_snd_of_isProb {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] (f : β → ℝ)
    (hf : AEStronglyMeasurable f ν) : ∫ p, f p.2 ∂(μ.prod ν) = ∫ y, f y ∂ν := by
  have hmp : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  have h := integral_map (μ := μ.prod ν) measurable_snd.aemeasurable (f := f)
    (by rw [hmp.map_eq]; exact hf)
  rw [hmp.map_eq] at h
  exact h.symm

/-- Lemma 9.6 on one cell of sub-classes: for independent gaps with laws `ν l` and heights with
laws `η₁`, `η₂`, the expected length of the edge is at most the square root of
`(∑ means)² + ∑ variances + (m₁ - m₂)² + v₁ + v₂`. -/
theorem lintegral_sqrt_edge_le {k : ℕ} (ν : Fin k → Measure ℝ) [∀ l, IsProbabilityMeasure (ν l)]
    (η₁ η₂ : Measure ℝ) [IsProbabilityMeasure η₁] [IsProbabilityMeasure η₂]
    (hν : ∀ l, MemLp id 2 (ν l)) (h₁ : MemLp id 2 η₁) (h₂ : MemLp id 2 η₂)
    (mν vν : Fin k → ℝ) (m₁ m₂ v₁ v₂ : ℝ)
    (hmν : ∀ l, ∫ x, x ∂(ν l) = mν l) (hvν : ∀ l, Var[id; ν l] = vν l)
    (hm₁ : ∫ y, y ∂η₁ = m₁) (hm₂ : ∫ y, y ∂η₂ = m₂) (hv₁ : Var[id; η₁] = v₁)
    (hv₂ : Var[id; η₂] = v₂)
    (hpos : 0 < (∑ l, mν l) ^ 2 + ∑ l, vν l + (m₁ - m₂) ^ 2 + v₁ + v₂) :
    ∫⁻ p : (Fin k → ℝ) × (ℝ × ℝ),
        ENNReal.ofReal (Real.sqrt ((∑ l, p.1 l) ^ 2 + (p.2.1 - p.2.2) ^ 2))
        ∂((Measure.pi ν).prod (η₁.prod η₂)) ≤
      ENNReal.ofReal (Real.sqrt ((∑ l, mν l) ^ 2 + ∑ l, vν l + (m₁ - m₂) ^ 2 + v₁ + v₂)) := by
  -- the sum of the gaps
  set Sf : (Fin k → ℝ) → ℝ := ∑ l, fun ω => id (ω l) with hSf_def
  have hSf : ∀ ω, Sf ω = ∑ l, ω l := fun ω => by simp [Sf]
  have hSmem : MemLp Sf 2 (Measure.pi ν) :=
    memLp_finsetSum' Finset.univ (f := fun l (ω : Fin k → ℝ) => id (ω l))
      (fun l _ => (hν l).comp_measurePreserving (measurePreserving_eval ν l))
  have hcoord : ∀ l, ∫ ω : Fin k → ℝ, ω l ∂(Measure.pi ν) = mν l := by
    intro l
    have hmp := measurePreserving_eval ν l
    have h := integral_map (μ := Measure.pi ν) hmp.measurable.aemeasurable (f := fun x : ℝ => x)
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
  have hES2 : ∫ ω, (∑ l, ω l) ^ 2 ∂(Measure.pi ν) = (∑ l, mν l) ^ 2 + ∑ l, vν l := by
    have h := variance_eq_sub hSmem
    rw [hvarS, hES] at h
    have h' : ∫ ω, (Sf ^ 2) ω ∂(Measure.pi ν) = ∫ ω, (∑ l, ω l) ^ 2 ∂(Measure.pi ν) :=
      integral_congr_ae (ae_of_all _ fun ω => by simp [hSf])
    linarith
  -- the difference of the heights
  set D : ℝ × ℝ → ℝ := fun y => id y.1 + (-id : ℝ → ℝ) y.2 with hD_def
  have hDfun : ∀ y, D y = y.1 - y.2 := fun y => by simp [D, sub_eq_add_neg]
  have hDmem : MemLp D 2 (η₁.prod η₂) := (h₁.comp_fst η₂).add (h₂.neg.comp_snd η₁)
  have hvarD : Var[D; η₁.prod η₂] = v₁ + v₂ := by
    have h := variance_add_prod h₁ h₂.neg
    rw [variance_neg] at h
    rw [← hv₁, ← hv₂]
    exact h
  have hED : ∫ y, D y ∂(η₁.prod η₂) = m₁ - m₂ := by
    have hi1 : Integrable (fun y : ℝ × ℝ => y.1) (η₁.prod η₂) :=
      (h₁.comp_fst η₂).integrable (by norm_num)
    have hi2 : Integrable (fun y : ℝ × ℝ => y.2) (η₁.prod η₂) :=
      (h₂.comp_snd η₁).integrable (by norm_num)
    simp_rw [hDfun]
    rw [integral_sub hi1 hi2,
      integral_fst_of_isProb η₁ η₂ (fun y => y) aestronglyMeasurable_id,
      integral_snd_of_isProb η₁ η₂ (fun y => y) aestronglyMeasurable_id, hm₁, hm₂]
  have hED2 : ∫ y, (y.1 - y.2) ^ 2 ∂(η₁.prod η₂) = (m₁ - m₂) ^ 2 + v₁ + v₂ := by
    have h := variance_eq_sub hDmem
    rw [hvarD, hED] at h
    have h' : ∫ y, (D ^ 2) y ∂(η₁.prod η₂) = ∫ y, (y.1 - y.2) ^ 2 ∂(η₁.prod η₂) :=
      integral_congr_ae (ae_of_all _ fun y => by simp [hDfun])
    linarith
  -- the squared length
  have hX1 : Integrable (fun p : (Fin k → ℝ) × (ℝ × ℝ) => (∑ l, p.1 l) ^ 2)
      ((Measure.pi ν).prod (η₁.prod η₂)) := by
    have h := (hSmem.comp_fst (η₁.prod η₂)).integrable_sq
    simpa [hSf] using h
  have hX2 : Integrable (fun p : (Fin k → ℝ) × (ℝ × ℝ) => (p.2.1 - p.2.2) ^ 2)
      ((Measure.pi ν).prod (η₁.prod η₂)) := by
    have h := (hDmem.comp_snd (Measure.pi ν)).integrable_sq
    simpa [hDfun] using h
  have hXeq : ∫ p, ((∑ l, p.1 l) ^ 2 + (p.2.1 - p.2.2) ^ 2) ∂((Measure.pi ν).prod (η₁.prod η₂)) =
      (∑ l, mν l) ^ 2 + ∑ l, vν l + (m₁ - m₂) ^ 2 + v₁ + v₂ := by
    rw [integral_add hX1 hX2,
      integral_fst_of_isProb (Measure.pi ν) (η₁.prod η₂) (fun ω => (∑ l, ω l) ^ 2)
        (hSmem.integrable_sq.aestronglyMeasurable.congr (ae_of_all _ fun ω => by simp [hSf])),
      integral_snd_of_isProb (Measure.pi ν) (η₁.prod η₂) (fun y => (y.1 - y.2) ^ 2)
        (hDmem.integrable_sq.aestronglyMeasurable.congr (ae_of_all _ fun y => by simp [hDfun])),
      hES2, hED2]
    ring
  exact lintegral_ofReal_sqrt_le _ _ (fun p => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (hX1.add hX2) hpos hXeq.le

end WP_U1

end TSPConstant
