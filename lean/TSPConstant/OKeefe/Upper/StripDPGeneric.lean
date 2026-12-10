/-
Copied from D. O'Keefe, BHHBounds version 2.0.0 (repository
https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d),
file BHHBounds/Upper/StripDPBound.lean. Copyright (c) 2026 Devin O'Keefe. Released under the MIT
license; the license text is in the file LICENSE-OKeefe at the root of this Lean project. Changes:
only Section 2 (source lines 253-320) is copied, with the namespace and the `open` lines of the
file; the import of `BHHBounds.Upper.CostTableSound` is replaced by the copied files and the Mathlib
files that it imports (comment marked port); the module docstring is new; `measurable_pi_lambda _`,
a deprecated alias of `Measurable.of_eval` whose function argument is implicit in Mathlib v4.36.0,
is replaced by `Measurable.of_eval` (comments marked port); the deprecated lemma names `dif_pos`,
`dif_neg`, `Measure.smul_apply` and `Measure.finsetSum_apply` were replaced throughout by their new
names `dite_eq_left`, `dite_eq_right`, `smul_apply` and `_root_.sum_apply`, which have the same
statements; the lints `linter.style.longLine`, `linter.style.multiGoal` and `linter.style.haveILetI`
of the Mathlib standard set are off.
-/
-- port: `BHHBounds.Upper.CostTableSound` is not copied; these are the generic files and the
-- Mathlib files that it and the files it imports import
import TSPConstant.OKeefe.Upper.ExpBins
import TSPConstant.OKeefe.Upper.DP
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import TSPConstant.OKeefe.Upper.TourHelpers

-- port: lints of the Mathlib standard set that are off for this copied file
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.haveILetI false

/-!
# Products of uniform mixtures and coordinate projections

Section 2 of O'Keefe's `Upper/StripDPBound.lean`:

* `pi_avg_eq_sum`: the product of `k` copies of the uniform mixture `M⁻¹ • ∑ j, ν j` of probability
  measures equals `(M ^ k)⁻¹ • ∑ c, Measure.pi (fun i => ν (c i))`, the sum over all
  `c : Fin k → Fin M`;
* `measurePreserving_pi_emb`: for probability measures `μ j`, the projection of `Measure.pi μ` onto
  the coordinates of an embedding `emb : Fin k ↪ Fin n` preserves the measure.

In O'Keefe's proof `pi_avg_eq_sum` writes the law of a strip as the uniform mixture of its class
laws, which takes the place of the conditional independence (U1) of the paper (Lemma 9.4,
`ub:lem:U1`), and `measurePreserving_pi_emb` reduces the cost of an edge to the coordinates that
the edge reads, as in the edge bound (U2) (Lemma 9.6, `ub:lem:U2`).

Sections 1, 3 and 4 of `StripDPBound.lean` are not copied. Most of their declarations fix the strip
height `11 / 5`, four gap classes, six height classes and `automaton4`, or use the bin measures of
`CostTableSound.lean`. The following parts are generic and are not copied either, because they lie
outside the list of `okeefe_upper.md` Section 5.6 that this port follows: from Section 1, the
measure `exp1Measure` with its density, integrability and first two moments (source lines 20-90);
from Section 4, `stepState_chosen_active` (source line 648) and `walk_chosen_active` (:678), which
hold for every window `d` and walk length `N`, and the private `walkTableCost_eq_sum` (:833), which
holds for every `d₁`, `G` and `B`.
-/

namespace BHHBounds.Upper

open MeasureTheory Set Real Filter Finset
open scoped ENNReal NNReal BigOperators

/-! ## Section 2: General Product-of-Mixtures Decomposition & Sub-Coordinate Projection -/

/-- A product of uniform finite mixtures of measures equals the uniform mixture of product measures. -/
lemma pi_avg_eq_sum {k M : ℕ} (hM : 0 < M) (ν : Fin M → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] :
    Measure.pi (fun _ : Fin k => ((M : ℝ≥0∞)⁻¹) • ∑ j : Fin M, ν j) =
      (((M ^ k : ℕ) : ℝ≥0∞)⁻¹) • ∑ c : Fin k → Fin M, Measure.pi (fun i => ν (c i)) := by
  haveI : IsProbabilityMeasure (((M : ℝ≥0∞)⁻¹) • ∑ j : Fin M, ν j) := by
    constructor
    simp only [smul_apply, _root_.sum_apply, measure_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast (by omega : M ≠ 0)) (ENNReal.natCast_ne_top M)
  haveI : ∀ c : Fin k → Fin M, IsProbabilityMeasure (Measure.pi fun i => ν (c i)) :=
    fun _ => inferInstance
  refine Measure.pi_eq fun s hs => ?_
  simp only [smul_apply, _root_.sum_apply, smul_eq_mul, Measure.pi_pi]
  have hrhs : ∏ i : Fin k, (((M : ℝ≥0∞)⁻¹) * ∑ j : Fin M, ν j (s i)) =
      (((M ^ k : ℕ) : ℝ≥0∞)⁻¹) * ∏ i : Fin k, ∑ j : Fin M, ν j (s i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.inv_pow, Nat.cast_pow]
  rw [hrhs, Fintype.prod_sum]

/-- Projecting `Measure.pi μ` onto an injective subset of coordinates `emb : Fin k ↪ Fin n`
is measure-preserving whenever all coordinates are probability measures. -/
lemma measurePreserving_pi_emb {k n : ℕ} (μ : Fin n → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (emb : Fin k ↪ Fin n) :
    MeasurePreserving (fun x : Fin n → ℝ => fun i : Fin k => x (emb i))
      (Measure.pi μ) (Measure.pi fun i : Fin k => μ (emb i)) := by
  have hmeas : Measurable (fun x : Fin n → ℝ => fun i : Fin k => x (emb i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (emb i)  -- port: was `measurable_pi_lambda _`
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  classical
  let t : Fin n → Set ℝ := fun j =>
    if h : ∃ i : Fin k, emb i = j then s h.choose else Set.univ
  have hpre : (fun x : Fin n → ℝ => fun i : Fin k => x (emb i)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx j
      dsimp only [t]
      split_ifs with h
      · have h1 := hx h.choose
        rwa [h.choose_spec] at h1
      · trivial
    · intro hx i
      have hj := hx (emb i)
      dsimp only [t] at hj
      have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
      rw [dite_eq_left hex] at hj
      rwa [emb.injective hex.choose_spec] at hj
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ j : Fin n, μ j (t j) = ∏ j ∈ Finset.univ.image emb, μ j (t j) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hnot
    dsimp only [t]
    have hnot' : ¬∃ i : Fin k, emb i = j := fun ⟨i, hi⟩ =>
      hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    rw [dite_eq_right hnot', measure_univ]
  rw [hprod, Finset.prod_image (fun a _ b _ h => emb.injective h)]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [t]
  have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
  rw [dite_eq_left hex, emb.injective hex.choose_spec]

end BHHBounds.Upper
