/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Strip
import TSPConstant.OKeefe.Asymptotics

/-!
# The infinite renewal strip

Owned by WP-U6a, helper of `Upper/Spur/Pieces` (item 1 of the route of Theorem 9.11 in
`lean_work/wp/WP-U6a.md`; Lemma 9.2 `ub:lem:strip` and Lemma 9.12 `ub:lem:pieces`): a strip
with infinitely many i.i.d. exponential gaps and i.i.d. uniform heights. The spur pieces of
strip `s` need the whole Poisson process of a neighbour strip, so the neighbours are infinite
strips; their first `K` gaps and `K + 1` heights have WP-U3's law `stripMeasure G K`.

* `iStrip G`: the law `(⊗ gapLaw) ⊗ (⊗ heightLaw)` on `(ℕ → ℝ) × (ℕ → ℝ)`.
* `truncStrip K`: the first `K` gaps and the first `K + 1` heights.
* `measurePreserving_truncStrip`: `truncStrip K` carries `iStrip G` to `stripMeasure G K`.
-/

open MeasureTheory ProbabilityTheory

namespace TSPConstant.WP_U6a

noncomputable section

/-- The infinite renewal strip (Lemma 9.2): independent gaps with the exponential law of rate
`h` and independent heights with the uniform law on `[0, h)`, indexed by `ℕ`. -/
def iStrip (G : StripGrid) : Measure ((ℕ → ℝ) × (ℕ → ℝ)) :=
  (Measure.infinitePi fun _ : ℕ => G.gapLaw).prod (Measure.infinitePi fun _ : ℕ => G.heightLaw)

instance isProbabilityMeasure_iStrip (G : StripGrid) : IsProbabilityMeasure (iStrip G) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  unfold iStrip
  infer_instance

/-- The first `K` gaps and the first `K + 1` heights of an infinite strip. -/
def truncStrip (K : ℕ) (ω : (ℕ → ℝ) × (ℕ → ℝ)) : (Fin K → ℝ) × (Fin (K + 1) → ℝ) :=
  (fun i => ω.1 i.val, fun i => ω.2 i.val)

theorem measurable_truncStrip (K : ℕ) : Measurable (truncStrip K) := by
  unfold truncStrip
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun i : Fin K => (measurable_pi_apply i.val).comp measurable_fst
  · exact Measurable.of_eval fun i : Fin (K + 1) =>
      (measurable_pi_apply i.val).comp measurable_snd

/-- The first `K` gaps and `K + 1` heights of the infinite strip have WP-U3's law
`stripMeasure G K` of the renewal strip with `K` gaps (Lemma 9.2). -/
theorem measurePreserving_truncStrip (G : StripGrid) (K : ℕ) :
    MeasurePreserving (truncStrip K) (iStrip G) (WP_U3.stripMeasure G K) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have h1 := BHHBounds.measurePreserving_infinitePi_take G.gapLaw K
  have h2 := BHHBounds.measurePreserving_infinitePi_take G.heightLaw (K + 1)
  exact h1.prod h2

end

end TSPConstant.WP_U6a
