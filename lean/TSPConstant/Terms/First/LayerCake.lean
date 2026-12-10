/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# The layer-cake step and the limits in the level variable

Helper module of WP-T1 (BLUEPRINT.md Section 5.4; `arch_probability.md` Section 3.4, step (iii)),
for the first term and for the term packages that integrate tail probabilities over a level:

* `lintegral_posPart_eq_tail`: `∫ (f - a)₊ dμ = ∫_a^∞ μ(f > s) ds`, the layer-cake formula for a
  positive part (for `E(V - a)₊` in (5.3) of Proposition 5.1, paper:608-610), with the special
  case `lintegral_ofReal_eq_tail` for `a = 0` and `f ≥ 0` (`E d₃ = ∫_0^∞ P(d₃ > s) ds` in
  Theorem 4.1, Step 2, paper:535-540);
* `le_liminf_lintegral_posPart`, `le_liminf_lintegral_ofReal`: Fatou's lemma in the level variable,
  which reduces a lower limit of means to pointwise lower limits of tail probabilities;
* `tendsto_lintegral_posPart`, `tendsto_lintegral_ofReal`: dominated convergence in the level
  variable, with a bound on the tail probabilities whose integral over the levels is finite.

The sequences are indexed by `m : ℕ` and may live on spaces `X m` that depend on `m`, as the
samples `Fin m → Tor` of the marked-sample tools of `Prob/Marked`. The module imports only Mathlib,
so torus-free modules can use it. All declarations are in the namespace `TSPConstant.WP_T1`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant.WP_T1

/-- For a positive level `t`, `t < max (x - a) 0` holds exactly when `t + a < x`. -/
theorem lt_max_sub_zero_iff {t x a : ℝ} (ht : 0 < t) : t < max (x - a) 0 ↔ t + a < x := by
  rw [lt_max_iff]
  constructor
  · rintro (h | h)
    · linarith
    · linarith
  · intro h
    left
    linarith

/-- The substitution `s = t + a` of the level: `∫_0^∞ h(t + a) dt = ∫_a^∞ h(s) ds`. No
measurability is needed. -/
theorem lintegral_Ioi_zero_add (a : ℝ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), h (t + a) = ∫⁻ s in Ioi a, h s := by
  have hpre : (fun t : ℝ => t + a) ⁻¹' Ioi a = Ioi 0 := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro ht <;> linarith
  rw [← hpre]
  exact (measurePreserving_add_right volume a).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addRight a) h (Ioi a)

/-- **Layer cake for a positive part**: `∫ (f - a)₊ dμ = ∫_a^∞ μ(f > s) ds` for every real `a`;
`f` need not be nonnegative. -/
theorem lintegral_posPart_eq_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : AEMeasurable f μ) (a : ℝ) :
    ∫⁻ z, ENNReal.ofReal (max (f z - a) 0) ∂μ = ∫⁻ s in Ioi a, μ {z | s < f z} := by
  have hg : AEMeasurable (fun z => max (f z - a) 0) μ := (hf.sub_const a).max aemeasurable_const
  have hnn : 0 ≤ᵐ[μ] fun z => max (f z - a) 0 := Eventually.of_forall fun z => le_max_right _ _
  rw [lintegral_eq_lintegral_meas_lt μ hnn hg, ← lintegral_Ioi_zero_add a]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hset : {z | t < max (f z - a) 0} = {z | t + a < f z} := by
    ext z
    exact lt_max_sub_zero_iff ht
  rw [hset]

/-- **Layer cake** for a nonnegative function: `∫ f dμ = ∫_0^∞ μ(f > s) ds` (Mathlib's
`lintegral_eq_lintegral_meas_lt` with a pointwise sign condition). -/
theorem lintegral_ofReal_eq_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hf : AEMeasurable f μ) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂μ = ∫⁻ s in Ioi (0 : ℝ), μ {z | s < f z} :=
  lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hf0) hf

/-- The tail probability `s ↦ μ {f > s}` is antitone in the level, hence measurable. -/
theorem measurable_tail {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    Measurable fun s : ℝ => μ {z | s < f z} :=
  Antitone.measurable fun _ _ hss' => measure_mono fun _ hz => lt_of_le_of_lt hss' hz

/-- **Fatou's lemma in the level variable**: if `G s` is at most the lower limit of the tail
probabilities `μ_m {f_m > s}` for every level `s > a`, then `∫_a^∞ G` is at most the lower limit
of the means `∫ (f_m - a)₊ dμ_m`. -/
theorem le_liminf_lintegral_posPart {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)]
    (μ : ∀ m, Measure (X m)) {f : ∀ m, X m → ℝ} (hf : ∀ m, AEMeasurable (f m) (μ m)) (a : ℝ)
    (G : ℝ → ℝ≥0∞) (hG : ∀ s, a < s → G s ≤ liminf (fun m => μ m {z | s < f m z}) atTop) :
    ∫⁻ s in Ioi a, G s ≤
      liminf (fun m => ∫⁻ z, ENNReal.ofReal (max (f m z - a) 0) ∂μ m) atTop := by
  have h : ∀ m, ∫⁻ z, ENNReal.ofReal (max (f m z - a) 0) ∂μ m =
      ∫⁻ s in Ioi a, μ m {z | s < f m z} := fun m => lintegral_posPart_eq_tail (μ m) (hf m) a
  simp_rw [h]
  calc ∫⁻ s in Ioi a, G s
      ≤ ∫⁻ s in Ioi a, liminf (fun m => μ m {z | s < f m z}) atTop :=
        setLIntegral_mono' measurableSet_Ioi fun s hs => hG s hs
    _ ≤ liminf (fun m => ∫⁻ s in Ioi a, μ m {z | s < f m z}) atTop :=
        lintegral_liminf_le fun m => measurable_tail (μ m) (f m)

/-- Fatou's lemma in the level variable for nonnegative functions (`a = 0`): if `G s` is at most
the lower limit of `μ_m {f_m > s}` for every `s > 0`, then `∫_0^∞ G` is at most the lower limit of
the means `∫ f_m dμ_m`. -/
theorem le_liminf_lintegral_ofReal {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)]
    (μ : ∀ m, Measure (X m)) {f : ∀ m, X m → ℝ} (hf0 : ∀ m z, 0 ≤ f m z)
    (hf : ∀ m, AEMeasurable (f m) (μ m)) (G : ℝ → ℝ≥0∞)
    (hG : ∀ s, 0 < s → G s ≤ liminf (fun m => μ m {z | s < f m z}) atTop) :
    ∫⁻ s in Ioi (0 : ℝ), G s ≤ liminf (fun m => ∫⁻ z, ENNReal.ofReal (f m z) ∂μ m) atTop := by
  have h := le_liminf_lintegral_posPart μ hf 0 G hG
  have hfun : ∀ m z, max (f m z - 0) 0 = f m z := fun m z => by
    rw [sub_zero, max_eq_left (hf0 m z)]
  simp only [hfun] at h
  exact h

/-- **Dominated convergence in the level variable**: if the tail probabilities `μ_m {f_m > s}`
tend to `G s` for every level `s > a` and are eventually at most `H s`, with `∫_a^∞ H < ∞`, then
the means `∫ (f_m - a)₊ dμ_m` tend to `∫_a^∞ G`. -/
theorem tendsto_lintegral_posPart {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)]
    (μ : ∀ m, Measure (X m)) {f : ∀ m, X m → ℝ} (hf : ∀ m, AEMeasurable (f m) (μ m)) (a : ℝ)
    (G H : ℝ → ℝ≥0∞) (hH : ∫⁻ s in Ioi a, H s ≠ ∞)
    (hdom : ∀ᶠ m in atTop, ∀ s, a < s → μ m {z | s < f m z} ≤ H s)
    (hG : ∀ s, a < s → Tendsto (fun m => μ m {z | s < f m z}) atTop (𝓝 (G s))) :
    Tendsto (fun m => ∫⁻ z, ENNReal.ofReal (max (f m z - a) 0) ∂μ m) atTop
      (𝓝 (∫⁻ s in Ioi a, G s)) := by
  have h : ∀ m, ∫⁻ z, ENNReal.ofReal (max (f m z - a) 0) ∂μ m =
      ∫⁻ s in Ioi a, μ m {z | s < f m z} := fun m => lintegral_posPart_eq_tail (μ m) (hf m) a
  simp_rw [h]
  refine tendsto_lintegral_filter_of_dominated_convergence H
    (Eventually.of_forall fun m => measurable_tail (μ m) (f m)) ?_ hH ?_
  · filter_upwards [hdom] with m hm
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hm)
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hG)

/-- Dominated convergence in the level variable for nonnegative functions (`a = 0`). -/
theorem tendsto_lintegral_ofReal {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)]
    (μ : ∀ m, Measure (X m)) {f : ∀ m, X m → ℝ} (hf0 : ∀ m z, 0 ≤ f m z)
    (hf : ∀ m, AEMeasurable (f m) (μ m)) (G H : ℝ → ℝ≥0∞) (hH : ∫⁻ s in Ioi (0 : ℝ), H s ≠ ∞)
    (hdom : ∀ᶠ m in atTop, ∀ s, 0 < s → μ m {z | s < f m z} ≤ H s)
    (hG : ∀ s, 0 < s → Tendsto (fun m => μ m {z | s < f m z}) atTop (𝓝 (G s))) :
    Tendsto (fun m => ∫⁻ z, ENNReal.ofReal (f m z) ∂μ m) atTop
      (𝓝 (∫⁻ s in Ioi (0 : ℝ), G s)) := by
  have h := tendsto_lintegral_posPart μ hf 0 G H hH hdom hG
  have hfun : ∀ m z, max (f m z - 0) 0 = f m z := fun m z => by
    rw [sub_zero, max_eq_left (hf0 m z)]
  simp only [hfun] at h
  exact h

end TSPConstant.WP_T1
