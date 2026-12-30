import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Harris inequality for independent coordinates (statement H1 of `lean_lower2/PLAN.md`)

For a finite product of probability measures on a linear order `α` (for the gap scheme, `α = ℕ`
and the factors are Poisson laws), two bounded measurable functions that are nondecreasing in the
coordinatewise order are positively correlated, and one nonincreasing and one nondecreasing
function are negatively correlated. For sets (upper set = increasing event, lower set =
decreasing event): `P(I ∩ J) ≥ P(I) P(J)` for upper sets `I, J`, `P(D ∩ E) ≥ P(D) P(E)` for lower
sets `D, E`, and `P(D ∩ I) ≤ P(D) P(I)` for a lower set `D` and an upper set `I`.

Use in the gap scheme: DESIGN Lemma 5 of `gap2/design/DESIGN.md`, that is the far part with the
decreasing event `{x bad} = {N_X ≤ K}` and the increasing event `E2 E3`, and the bonus part with
the increasing events `E1` and `E2 E3`. Lemma O1 of `gap2/overlap/DESIGN_OVERLAP.md` (one shared
atom with its exact remainder) is a separate statement and is not proved here. Harris fails for a
fixed number of uniform points, so these statements hold only for product measures (independent
counts), that is after the Poisson limit.

Proof: induction over the coordinates. One coordinate is Chebyshev's sum inequality
(`harrisProp_of_linearOrder`: `∫∫ (f x - f y)(g x - g y) ≥ 0`); the product step integrates out the
second factor with Fubini (`HarrisProp.prod`); `measurePreserving_piFinSuccAbove` and
`measurePreserving_piCongrLeft` identify the product measure on `ι → α` with iterated binary
products (`harrisProp_pi`).

Main results:
* `harrisProp_pi`: the function form on `Measure.pi μ` for any finite index type.
* `pi_mul_le_inter`, `pi_mul_le_inter_of_lower`, `pi_inter_le_mul`, `pi_integral_mul_le`: the set
  forms and the opposite-direction function form, with measurability hypotheses.
* `count_integral_mul_ge`, `count_integral_mul_le`, `count_mul_le_inter`,
  `count_mul_le_inter_of_lower`, `count_inter_le_mul` (and `_ennreal` versions of two of them):
  the same on a countable `α` (for `ℕ`) without measurability hypotheses.
* `poisson_mul_le_inter`, `poisson_mul_le_inter_of_lower`, `poisson_inter_le_mul`: the law of
  independent Poisson counts `Measure.pi fun i => poissonMeasure (a i)` (phase-1
  `TSPConstant.poiVec a` for `ι = Fin q`).
* `indep_mul_le_inter`, `indep_inter_le_mul`, `poissonCounts_mul_le_inter`,
  `poissonCounts_inter_le_mul`: the same for independent random counts `N i : Ω → ℕ` on a
  probability space, with events given through the count vector.
-/

open MeasureTheory Set
open scoped NNReal

namespace TSPConstantL2.Harris

/-- `μ` has the Harris property: bounded measurable nondecreasing functions are positively
correlated under `μ`. -/
def HarrisProp {X : Type*} [MeasurableSpace X] [Preorder X] (μ : Measure X) : Prop :=
  ∀ f g : X → ℝ, Measurable f → Measurable g → Monotone f → Monotone g →
    (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |g x| ≤ C) →
      (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ

section Aux

variable {X : Type*} [MeasurableSpace X]

theorem integrable_of_abs_le {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

omit [MeasurableSpace X] in
theorem abs_mul_le_of {f g : X → ℝ} {C D : ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |g x| ≤ D) :
    ∀ x, |f x * g x| ≤ C * D := by
  intro x
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem abs_integral_le_of {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem integral_const_prob {μ : Measure X} [IsProbabilityMeasure μ] (c : ℝ) :
    ∫ _x, c ∂μ = c := by
  rw [integral_const, probReal_univ, one_smul]

end Aux

/-! ### One coordinate: Chebyshev's sum inequality -/

/-- Chebyshev's sum inequality: every probability measure on a linear order has the Harris
property. -/
theorem harrisProp_of_linearOrder {X : Type*} [MeasurableSpace X] [LinearOrder X]
    (μ : Measure X) [IsProbabilityMeasure μ] : HarrisProp μ := by
  intro f g hf hg hfm hgm hfb hgb
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  have iF : Integrable f μ := integrable_of_abs_le hf hC
  have iG : Integrable g μ := integrable_of_abs_le hg hD
  have iFG : Integrable (fun x => f x * g x) μ :=
    integrable_of_abs_le (hf.mul hg) (abs_mul_le_of hC hD)
  set Ef := ∫ x, f x ∂μ with hEf
  set Eg := ∫ x, g x ∂μ with hEg
  set Efg := ∫ x, f x * g x ∂μ with hEfg
  have hpos : ∀ x y, 0 ≤ (f x - f y) * (g x - g y) := by
    intro x y
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hfm h)) (sub_nonpos.2 (hgm h))
    · exact mul_nonneg (sub_nonneg.2 (hfm h)) (sub_nonneg.2 (hgm h))
  -- the inner integral over `y`
  have hin : ∀ x, ∫ y, (f x - f y) * (g x - g y) ∂μ = f x * g x - f x * Eg - g x * Ef + Efg := by
    intro x
    have h1 : (fun y => (f x - f y) * (g x - g y)) =
        fun y => (f x * g x - f x * g y - g x * f y) + f y * g y := by
      funext y; ring
    have i2 : Integrable (fun y => f x * g x - f x * g y) μ :=
      (integrable_const _).sub (iG.const_mul (f x))
    have i3 : Integrable (fun y => f x * g x - f x * g y - g x * f y) μ :=
      i2.sub (iF.const_mul (g x))
    rw [h1, integral_add i3 iFG, integral_sub i2 (iF.const_mul (g x)),
      integral_sub (integrable_const _) (iG.const_mul (f x)), integral_const_prob,
      integral_const_mul, integral_const_mul]
  -- the outer integral over `x`
  have hout : ∫ x, (f x * g x - f x * Eg - g x * Ef + Efg) ∂μ = 2 * (Efg - Ef * Eg) := by
    have i2 : Integrable (fun x => f x * g x - f x * Eg) μ := iFG.sub (iF.mul_const Eg)
    have i3 : Integrable (fun x => f x * g x - f x * Eg - g x * Ef) μ := i2.sub (iG.mul_const Ef)
    rw [integral_add i3 (integrable_const _), integral_sub i2 (iG.mul_const Ef),
      integral_sub iFG (iF.mul_const Eg), integral_const_prob, integral_mul_const,
      integral_mul_const]
    ring
  have h0 : 0 ≤ ∫ x, ∫ y, (f x - f y) * (g x - g y) ∂μ ∂μ :=
    integral_nonneg fun x => integral_nonneg fun y => hpos x y
  simp_rw [hin] at h0
  rw [hout] at h0
  linarith

/-! ### Product step and transport -/

/-- The Harris property passes to a product of two probability measures with the coordinatewise
order. -/
theorem HarrisProp.prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Preorder X]
    [Preorder Y] {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HarrisProp μ) (hν : HarrisProp ν) : HarrisProp (μ.prod ν) := by
  intro f g hf hg hfm hgm hfb hgb
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  have hfg : Measurable fun z => f z * g z := hf.mul hg
  have hCD := abs_mul_le_of hC hD
  -- sections in `y` for fixed `x`
  have sf : ∀ x, Measurable fun y => f (x, y) := fun x => hf.comp measurable_prodMk_left
  have sg : ∀ x, Measurable fun y => g (x, y) := fun x => hg.comp measurable_prodMk_left
  have sfg : ∀ x, Measurable fun y => f (x, y) * g (x, y) := fun x => (sf x).mul (sg x)
  set F : X → ℝ := fun x => ∫ y, f (x, y) ∂ν with hF
  set G : X → ℝ := fun x => ∫ y, g (x, y) ∂ν with hG
  set H : X → ℝ := fun x => ∫ y, f (x, y) * g (x, y) ∂ν with hH
  have hFm : Measurable F := (hf.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hGm : Measurable G := (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hHm : Measurable H := (hfg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hFb : ∀ x, |F x| ≤ C := fun x => abs_integral_le_of fun y => hC (x, y)
  have hGb : ∀ x, |G x| ≤ D := fun x => abs_integral_le_of fun y => hD (x, y)
  have hHb : ∀ x, |H x| ≤ C * D := fun x => abs_integral_le_of fun y => hCD (x, y)
  have hFmono : Monotone F := fun x x' hxx' =>
    integral_mono (integrable_of_abs_le (sf x) fun y => hC (x, y))
      (integrable_of_abs_le (sf x') fun y => hC (x', y))
      fun y => hfm (Prod.mk_le_mk.2 ⟨hxx', le_rfl⟩)
  have hGmono : Monotone G := fun x x' hxx' =>
    integral_mono (integrable_of_abs_le (sg x) fun y => hD (x, y))
      (integrable_of_abs_le (sg x') fun y => hD (x', y))
      fun y => hgm (Prod.mk_le_mk.2 ⟨hxx', le_rfl⟩)
  have hFGH : ∀ x, F x * G x ≤ H x := fun x =>
    hν (fun y => f (x, y)) (fun y => g (x, y)) (sf x) (sg x)
      (fun y y' hyy' => hfm (Prod.mk_le_mk.2 ⟨le_rfl, hyy'⟩))
      (fun y y' hyy' => hgm (Prod.mk_le_mk.2 ⟨le_rfl, hyy'⟩))
      ⟨C, fun y => hC (x, y)⟩ ⟨D, fun y => hD (x, y)⟩
  have e1 : ∫ z, f z ∂μ.prod ν = ∫ x, F x ∂μ := integral_prod f (integrable_of_abs_le hf hC)
  have e2 : ∫ z, g z ∂μ.prod ν = ∫ x, G x ∂μ := integral_prod g (integrable_of_abs_le hg hD)
  have e3 : ∫ z, f z * g z ∂μ.prod ν = ∫ x, H x ∂μ :=
    integral_prod (fun z => f z * g z) (integrable_of_abs_le hfg hCD)
  rw [e1, e2, e3]
  calc (∫ x, F x ∂μ) * (∫ x, G x ∂μ) ≤ ∫ x, F x * G x ∂μ :=
        hμ F G hFm hGm hFmono hGmono ⟨C, hFb⟩ ⟨D, hGb⟩
    _ ≤ ∫ x, H x ∂μ :=
        integral_mono (integrable_of_abs_le (hFm.mul hGm) (abs_mul_le_of hFb hGb))
          (integrable_of_abs_le hHm hHb) hFGH

/-- The Harris property passes to the image under a measurable nondecreasing map. -/
theorem HarrisProp.map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Preorder X]
    [Preorder Y] {μ : Measure X} (hμ : HarrisProp μ) {e : X → Y} (he : Measurable e)
    (hmono : Monotone e) : HarrisProp (μ.map e) := by
  intro f g hf hg hfm hgm hfb hgb
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  rw [integral_map he.aemeasurable hf.aestronglyMeasurable,
    integral_map he.aemeasurable hg.aestronglyMeasurable,
    integral_map he.aemeasurable (f := fun y => f y * g y) (hf.mul hg).aestronglyMeasurable]
  exact hμ (f ∘ e) (g ∘ e) (hf.comp he) (hg.comp he) (hfm.comp hmono) (hgm.comp hmono)
    ⟨C, fun x => hC (e x)⟩ ⟨D, fun x => hD (e x)⟩

/-- On a subsingleton every probability measure has the Harris property. -/
theorem harrisProp_of_subsingleton {X : Type*} [MeasurableSpace X] [Preorder X] [Subsingleton X]
    (μ : Measure X) [IsProbabilityMeasure μ] : HarrisProp μ := by
  intro f g _ _ _ _ _ _
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hf : f = fun _ => f x₀ := funext fun x => congrArg f (Subsingleton.elim x x₀)
  have hg : g = fun _ => g x₀ := funext fun x => congrArg g (Subsingleton.elim x x₀)
  rw [hf, hg]
  simp only [integral_const_prob, le_refl]

/-! ### Finite products -/

/-- Harris property of a product of `m` probability measures on a linear order (index `Fin m`). -/
theorem harrisProp_pi_fin {α : Type*} [MeasurableSpace α] [LinearOrder α] (m : ℕ) :
    ∀ (μ : Fin m → Measure α), (∀ i, IsProbabilityMeasure (μ i)) →
      HarrisProp (Measure.pi μ) := by
  induction m with
  | zero =>
    intro μ _
    exact harrisProp_of_subsingleton _
  | succ m ih =>
    intro μ hμ
    have hrest := ih (fun j => μ ((0 : Fin (m + 1)).succAbove j)) fun j => hμ _
    have hprod := (harrisProp_of_linearOrder (μ 0)).prod hrest
    have e := (measurePreserving_piFinSuccAbove μ (0 : Fin (m + 1))).symm
    rw [← e.map_eq]
    refine hprod.map e.measurable ?_
    intro p q hpq i
    obtain ⟨h1, h2⟩ := Prod.le_def.1 hpq
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    revert i
    refine (Fin.forall_iff_succAbove (0 : Fin (m + 1))).2 ⟨?_, ?_⟩
    · simpa only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same] using h1
    · intro j
      simpa only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove] using h2 j

/-- **Harris inequality, function form.** For a product of probability measures on a linear order
`α`, indexed by a finite type, bounded measurable functions that are nondecreasing in the
coordinatewise order satisfy `E[f] E[g] ≤ E[f g]`. -/
theorem harrisProp_pi {α ι : Type*} [MeasurableSpace α] [LinearOrder α] [Fintype ι]
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] : HarrisProp (Measure.pi μ) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (α := fun _ => α) μ e
  rw [← hmp.map_eq]
  refine (harrisProp_pi_fin _ (fun i' => μ (e i')) fun _ => inferInstance).map hmp.measurable ?_
  intro p q hpq i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    Equiv.piCongrLeft_apply_apply]
  exact hpq j

/-! ### Consequences of the Harris property -/

section Consequences

variable {X : Type*} [MeasurableSpace X] [Preorder X] {μ : Measure X}

/-- Opposite directions: a nonincreasing and a nondecreasing function are negatively correlated. -/
theorem HarrisProp.integral_mul_le (h : HarrisProp μ) {f g : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hfa : Antitone f) (hgm : Monotone g) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ x, f x * g x ∂μ ≤ (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  obtain ⟨C, hC⟩ := hfb
  have h' := h (fun x => -f x) g hf.neg hg (fun x y hxy => neg_le_neg (hfa hxy)) hgm
    ⟨C, fun x => by rw [abs_neg]; exact hC x⟩ hgb
  simp only [integral_neg, neg_mul] at h'
  linarith

/-- Two nonincreasing functions are positively correlated. -/
theorem HarrisProp.integral_mul_ge_of_antitone (h : HarrisProp μ) {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfa : Antitone f) (hga : Antitone g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  obtain ⟨C, hC⟩ := hfb
  obtain ⟨D, hD⟩ := hgb
  have h' := h (fun x => -f x) (fun x => -g x) hf.neg hg.neg
    (fun x y hxy => neg_le_neg (hfa hxy)) (fun x y hxy => neg_le_neg (hga hxy))
    ⟨C, fun x => by rw [abs_neg]; exact hC x⟩ ⟨D, fun x => by rw [abs_neg]; exact hD x⟩
  simpa only [integral_neg, neg_mul_neg] using h'

omit [MeasurableSpace X] in
theorem monotone_indicator_one {I : Set X} (hI : IsUpperSet I) :
    Monotone (I.indicator (1 : X → ℝ)) := by
  intro x y hxy
  by_cases hx : x ∈ I
  · rw [indicator_of_mem hx, indicator_of_mem (hI hxy hx)]
    exact le_rfl
  · rw [indicator_of_notMem hx]
    exact indicator_nonneg (fun _ _ => zero_le_one) y

omit [MeasurableSpace X] in
theorem antitone_indicator_one {D : Set X} (hD : IsLowerSet D) :
    Antitone (D.indicator (1 : X → ℝ)) := by
  intro x y hxy
  by_cases hy : y ∈ D
  · rw [indicator_of_mem hy, indicator_of_mem (hD hxy hy)]
    exact le_rfl
  · rw [indicator_of_notMem hy]
    exact indicator_nonneg (fun _ _ => zero_le_one) x

omit [MeasurableSpace X] [Preorder X] in
theorem abs_indicator_one_le (s : Set X) : ∀ x, |s.indicator (1 : X → ℝ) x| ≤ 1 := by
  intro x
  by_cases hx : x ∈ s
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

omit [Preorder X] in
theorem integral_indicator_one_mul {s t : Set X} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ∫ x, s.indicator (1 : X → ℝ) x * t.indicator 1 x ∂μ = μ.real (s ∩ t) := by
  rw [← integral_indicator_one (hs.inter ht), inter_indicator_one]
  rfl

/-- Two upper sets are positively correlated. -/
theorem HarrisProp.mul_le_inter (h : HarrisProp μ) {I J : Set X} (hI : IsUpperSet I)
    (hJ : IsUpperSet J) (hIm : MeasurableSet I) (hJm : MeasurableSet J) :
    μ.real I * μ.real J ≤ μ.real (I ∩ J) := by
  have h' := h (I.indicator 1) (J.indicator 1) (measurable_one.indicator hIm)
    (measurable_one.indicator hJm) (monotone_indicator_one hI) (monotone_indicator_one hJ)
    ⟨1, abs_indicator_one_le I⟩ ⟨1, abs_indicator_one_le J⟩
  rwa [integral_indicator_one hIm, integral_indicator_one hJm,
    integral_indicator_one_mul hIm hJm] at h'

/-- A lower set and an upper set are negatively correlated. -/
theorem HarrisProp.inter_le_mul (h : HarrisProp μ) {D I : Set X} (hD : IsLowerSet D)
    (hI : IsUpperSet I) (hDm : MeasurableSet D) (hIm : MeasurableSet I) :
    μ.real (D ∩ I) ≤ μ.real D * μ.real I := by
  have h' := h.integral_mul_le (measurable_one.indicator hDm) (measurable_one.indicator hIm)
    (antitone_indicator_one hD) (monotone_indicator_one hI)
    ⟨1, abs_indicator_one_le D⟩ ⟨1, abs_indicator_one_le I⟩
  rwa [integral_indicator_one hDm, integral_indicator_one hIm,
    integral_indicator_one_mul hDm hIm] at h'

/-- Two lower sets are positively correlated. -/
theorem HarrisProp.mul_le_inter_of_lower (h : HarrisProp μ) {D E : Set X} (hD : IsLowerSet D)
    (hE : IsLowerSet E) (hDm : MeasurableSet D) (hEm : MeasurableSet E) :
    μ.real D * μ.real E ≤ μ.real (D ∩ E) := by
  have h' := h.integral_mul_ge_of_antitone (measurable_one.indicator hDm)
    (measurable_one.indicator hEm) (antitone_indicator_one hD) (antitone_indicator_one hE)
    ⟨1, abs_indicator_one_le D⟩ ⟨1, abs_indicator_one_le E⟩
  rwa [integral_indicator_one hDm, integral_indicator_one hEm,
    integral_indicator_one_mul hDm hEm] at h'

end Consequences

/-! ### Product measures: set forms -/

section Pi

variable {α ι : Type*} [MeasurableSpace α] [LinearOrder α] [Fintype ι]
  (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Harris inequality (H1), two increasing events.** -/
theorem pi_mul_le_inter {I J : Set (ι → α)} (hI : IsUpperSet I) (hJ : IsUpperSet J)
    (hIm : MeasurableSet I) (hJm : MeasurableSet J) :
    (Measure.pi μ).real I * (Measure.pi μ).real J ≤ (Measure.pi μ).real (I ∩ J) :=
  (harrisProp_pi μ).mul_le_inter hI hJ hIm hJm

/-- **Harris inequality (H1), a decreasing and an increasing event.** -/
theorem pi_inter_le_mul {D I : Set (ι → α)} (hD : IsLowerSet D) (hI : IsUpperSet I)
    (hDm : MeasurableSet D) (hIm : MeasurableSet I) :
    (Measure.pi μ).real (D ∩ I) ≤ (Measure.pi μ).real D * (Measure.pi μ).real I :=
  (harrisProp_pi μ).inter_le_mul hD hI hDm hIm

/-- Function form with opposite directions on a product measure. -/
theorem pi_integral_mul_le {f g : (ι → α) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfa : Antitone f) (hgm : Monotone g) (hfb : ∃ C, ∀ x, |f x| ≤ C)
    (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ x, f x * g x ∂Measure.pi μ ≤ (∫ x, f x ∂Measure.pi μ) * (∫ x, g x ∂Measure.pi μ) :=
  (harrisProp_pi μ).integral_mul_le hf hg hfa hgm hfb hgb

/-- Two decreasing events are positively correlated. -/
theorem pi_mul_le_inter_of_lower {D E : Set (ι → α)} (hD : IsLowerSet D) (hE : IsLowerSet E)
    (hDm : MeasurableSet D) (hEm : MeasurableSet E) :
    (Measure.pi μ).real D * (Measure.pi μ).real E ≤ (Measure.pi μ).real (D ∩ E) :=
  (harrisProp_pi μ).mul_le_inter_of_lower hD hE hDm hEm

end Pi

/-! ### Countable coordinate spaces (counts in `ℕ`): no measurability hypotheses -/

section Countable

variable {α ι : Type*} [MeasurableSpace α] [LinearOrder α] [Countable α]
  [MeasurableSingletonClass α] [Fintype ι] (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]

/-- Function form on a countable coordinate space (every function is measurable). -/
theorem count_integral_mul_ge {f g : (ι → α) → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    (∫ x, f x ∂Measure.pi μ) * (∫ x, g x ∂Measure.pi μ) ≤ ∫ x, f x * g x ∂Measure.pi μ :=
  harrisProp_pi μ f g Measurable.of_discrete Measurable.of_discrete hf hg hfb hgb

/-- Function form with opposite directions on a countable coordinate space. -/
theorem count_integral_mul_le {f g : (ι → α) → ℝ} (hf : Antitone f) (hg : Monotone g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ x, f x * g x ∂Measure.pi μ ≤ (∫ x, f x ∂Measure.pi μ) * (∫ x, g x ∂Measure.pi μ) :=
  (harrisProp_pi μ).integral_mul_le Measurable.of_discrete Measurable.of_discrete hf hg hfb hgb

/-- Two increasing events of the coordinates are positively correlated. -/
theorem count_mul_le_inter {I J : Set (ι → α)} (hI : IsUpperSet I) (hJ : IsUpperSet J) :
    (Measure.pi μ).real I * (Measure.pi μ).real J ≤ (Measure.pi μ).real (I ∩ J) :=
  pi_mul_le_inter μ hI hJ (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)

/-- A decreasing and an increasing event of the coordinates are negatively correlated. -/
theorem count_inter_le_mul {D I : Set (ι → α)} (hD : IsLowerSet D) (hI : IsUpperSet I) :
    (Measure.pi μ).real (D ∩ I) ≤ (Measure.pi μ).real D * (Measure.pi μ).real I :=
  pi_inter_le_mul μ hD hI (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)

/-- Two decreasing events of the coordinates are positively correlated. -/
theorem count_mul_le_inter_of_lower {D E : Set (ι → α)} (hD : IsLowerSet D)
    (hE : IsLowerSet E) :
    (Measure.pi μ).real D * (Measure.pi μ).real E ≤ (Measure.pi μ).real (D ∩ E) :=
  pi_mul_le_inter_of_lower μ hD hE (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)

/-- `count_mul_le_inter` with values in `ℝ≥0∞`. -/
theorem count_mul_le_inter_ennreal {I J : Set (ι → α)} (hI : IsUpperSet I)
    (hJ : IsUpperSet J) :
    Measure.pi μ I * Measure.pi μ J ≤ Measure.pi μ (I ∩ J) := by
  have h := count_mul_le_inter μ hI hJ
  simp only [measureReal_def] at h
  rwa [← ENNReal.toReal_mul, ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _)] at h

/-- `count_inter_le_mul` with values in `ℝ≥0∞`. -/
theorem count_inter_le_mul_ennreal {D I : Set (ι → α)} (hD : IsLowerSet D)
    (hI : IsUpperSet I) :
    Measure.pi μ (D ∩ I) ≤ Measure.pi μ D * Measure.pi μ I := by
  have h := count_inter_le_mul μ hD hI
  simp only [measureReal_def] at h
  rwa [← ENNReal.toReal_mul, ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at h

end Countable

/-! ### Independent Poisson counts -/

section Poisson

open ProbabilityTheory

variable {ι : Type*} [Fintype ι] (a : ι → ℝ≥0)

/-- **H1 for independent Poisson counts, two increasing events.** The law of independent Poisson
counts with means `a i` is `Measure.pi fun i => poissonMeasure (a i)` (phase-1
`TSPConstant.poiVec a` for `ι = Fin q`). -/
theorem poisson_mul_le_inter {I J : Set (ι → ℕ)} (hI : IsUpperSet I) (hJ : IsUpperSet J) :
    (Measure.pi fun i => poissonMeasure (a i)).real I *
        (Measure.pi fun i => poissonMeasure (a i)).real J ≤
      (Measure.pi fun i => poissonMeasure (a i)).real (I ∩ J) :=
  count_mul_le_inter _ hI hJ

/-- **H1 for independent Poisson counts, a decreasing and an increasing event.** -/
theorem poisson_inter_le_mul {D I : Set (ι → ℕ)} (hD : IsLowerSet D) (hI : IsUpperSet I) :
    (Measure.pi fun i => poissonMeasure (a i)).real (D ∩ I) ≤
      (Measure.pi fun i => poissonMeasure (a i)).real D *
        (Measure.pi fun i => poissonMeasure (a i)).real I :=
  count_inter_le_mul _ hD hI

/-- H1 for independent Poisson counts, two decreasing events. -/
theorem poisson_mul_le_inter_of_lower {D E : Set (ι → ℕ)} (hD : IsLowerSet D)
    (hE : IsLowerSet E) :
    (Measure.pi fun i => poissonMeasure (a i)).real D *
        (Measure.pi fun i => poissonMeasure (a i)).real E ≤
      (Measure.pi fun i => poissonMeasure (a i)).real (D ∩ E) :=
  count_mul_le_inter_of_lower _ hD hE

end Poisson

/-! ### Independent random counts on a probability space -/

section RandomCounts

open ProbabilityTheory

variable {Ω α ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace α] [LinearOrder α] [Countable α] [MeasurableSingletonClass α] [Fintype ι]
  {N : ι → Ω → α}

omit [IsProbabilityMeasure P] [LinearOrder α] in
theorem real_preimage_eq_pi (hN : ∀ i, AEMeasurable (N i) P) (hind : iIndepFun N P)
    (S : Set (ι → α)) :
    P.real {ω | (fun i => N i ω) ∈ S} = (Measure.pi fun i => P.map (N i)).real S := by
  rw [← hind.map_fun_eq_pi_map hN,
    map_measureReal_apply_of_aemeasurable (AEMeasurable.of_eval hN) MeasurableSet.of_discrete]
  rfl

/-- **H1 for independent random counts, two increasing events of the count vector.** -/
theorem indep_mul_le_inter (hN : ∀ i, AEMeasurable (N i) P) (hind : iIndepFun N P)
    {I J : Set (ι → α)} (hI : IsUpperSet I) (hJ : IsUpperSet J) :
    P.real {ω | (fun i => N i ω) ∈ I} * P.real {ω | (fun i => N i ω) ∈ J} ≤
      P.real {ω | (fun i => N i ω) ∈ I ∩ J} := by
  rw [real_preimage_eq_pi hN hind, real_preimage_eq_pi hN hind, real_preimage_eq_pi hN hind]
  exact count_mul_le_inter _ hI hJ

/-- **H1 for independent random counts, a decreasing and an increasing event of the count
vector.** -/
theorem indep_inter_le_mul (hN : ∀ i, AEMeasurable (N i) P) (hind : iIndepFun N P)
    {D I : Set (ι → α)} (hD : IsLowerSet D) (hI : IsUpperSet I) :
    P.real {ω | (fun i => N i ω) ∈ D ∩ I} ≤
      P.real {ω | (fun i => N i ω) ∈ D} * P.real {ω | (fun i => N i ω) ∈ I} := by
  rw [real_preimage_eq_pi hN hind, real_preimage_eq_pi hN hind, real_preimage_eq_pi hN hind]
  exact count_inter_le_mul _ hD hI

/-- **H1 for independent Poisson counts `N i` with means `a i` (random-variable form), two
increasing events.** The Poisson laws are not used beyond measurability. -/
theorem poissonCounts_mul_le_inter {N : ι → Ω → ℕ} (a : ι → ℝ≥0)
    (hlaw : ∀ i, HasLaw (N i) (poissonMeasure (a i)) P) (hind : iIndepFun N P)
    {I J : Set (ι → ℕ)} (hI : IsUpperSet I) (hJ : IsUpperSet J) :
    P.real {ω | (fun i => N i ω) ∈ I} * P.real {ω | (fun i => N i ω) ∈ J} ≤
      P.real {ω | (fun i => N i ω) ∈ I ∩ J} :=
  indep_mul_le_inter (fun i => (hlaw i).aemeasurable) hind hI hJ

/-- **H1 for independent Poisson counts `N i` with means `a i` (random-variable form), a
decreasing and an increasing event.** -/
theorem poissonCounts_inter_le_mul {N : ι → Ω → ℕ} (a : ι → ℝ≥0)
    (hlaw : ∀ i, HasLaw (N i) (poissonMeasure (a i)) P) (hind : iIndepFun N P)
    {D I : Set (ι → ℕ)} (hD : IsLowerSet D) (hI : IsUpperSet I) :
    P.real {ω | (fun i => N i ω) ∈ D ∩ I} ≤
      P.real {ω | (fun i => N i ω) ∈ D} * P.real {ω | (fun i => N i ω) ∈ I} :=
  indep_inter_le_mul (fun i => (hlaw i).aemeasurable) hind hD hI

end RandomCounts

end TSPConstantL2.Harris

/-
Output of `#print axioms` (Lean 4.36.0, Mathlib v4.36.0 of the phase-1 build, 16 December 2026),
run on a copy of this file with the commands appended:

'TSPConstantL2.Harris.harrisProp_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.pi_mul_le_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.pi_inter_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.pi_mul_le_inter_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.pi_integral_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.count_integral_mul_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.count_integral_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.count_mul_le_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.count_inter_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.count_mul_le_inter_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.count_mul_le_inter_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.count_inter_le_mul_ennreal' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.poisson_mul_le_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.poisson_inter_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.poisson_mul_le_inter_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.indep_mul_le_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.indep_inter_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.poissonCounts_mul_le_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'TSPConstantL2.Harris.poissonCounts_inter_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
