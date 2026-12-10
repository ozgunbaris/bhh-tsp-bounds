/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Sample
import TSPConstant.Limit.Triangle
import TSPConstant.Terms.Closed.Cells

/-!
# The closed triples: `T`

Frozen statements (BLUEPRINT.md Section 5.4, AP:909-922), owned by WP-T3: Lemma 6.1
(`lem:pieces`), Lemma 6.3 (`lem:shape`) and Proposition 6.5 (`prop:scale`).
`le_liminf_closedSum_fun` holds for any lower bound function `ψ` of the values of admissible data;
the cell form `le_liminf_closedSum` is the case of a step function.

Proof (`arch_probability.md` Sections 3.4 and 5.4, `paper_prob.md` Section 2.4), in the helper
modules below `Terms/Closed/`:

1. `Closed/Basic`: the closed term is at least a sum over ordered triples of the triple term on the
   event `C` with the sorted labelling (Theorem 4.1, Step 1, with Lemma 2.3 through
   `closed_of_strict`); `le_liminf_tuples` with `k = 2` replaces the Mecke formula and Fatou's
   lemma of Theorem 4.1, Step 4; the layer cake in the level `x` (paper:729) and Fatou's lemma in
   `x` give `closedPhi`, the integral over the levels of the lower limit `closedLam` of the
   conditional probabilities.
2. `Closed/Planar` and `Closed/Pieces`: for a triangle of size `r`, angle `θ` and shape `z` and
   admissible data at `(z, ζ)`, the box and the strips of Lemma 6.1 scaled by `r` are disjoint
   void events of torus images of unions of disks inside the event at the level `2κrζ + c`, whose
   probabilities tend to `e^{-U}` and `e^{-U}(1 - e^{-Δ})` (paper:749, :886-895).
3. `Closed/Plane`: the sorted region in polar coordinates and the reflection (Lemma 6.3), the
   substitution `x = 2κrζ + c` and the size integrals `I(U, r̄)` (Proposition 6.5).
4. `Closed/Cells`: the step function of a family of cells (Proposition 6.7, paper:999).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

variable {κ c : ℝ}

-- The frozen statement keeps the hypothesis `hκ1 : κ < 1`, which the proof does not use.
set_option linter.unusedVariables false in
/-- `T` in the form of Proposition 6.5: any lower bound `ψ(z, ζ)` of the values of admissible data
gives `T ≥ 4πκ ∫_{D × (0,∞)} ψ`. The bound holds without `κ < 1`. -/
theorem le_liminf_closedSum_fun (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0)
    (ψ : BHHBounds.Pt × ℝ → ℝ≥0∞)
    (hψ : ∀ z ∈ shapeD, ∀ ζ > 0, ψ (z, ζ) ≠ 0 →
      ∃ D : TData, D.Admissible κ c z ζ ∧ ψ (z, ζ) ≤ ENNReal.ofReal D.value) :
    ENNReal.ofReal (4 * Real.pi * κ) * ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), ψ p ≤
      liminf (fun n => perPoint n fun x => closedSum κ c (Dn x)) atTop := by
  refine (WP_T3.le_lintegral_closedPhi hκ hc ψ hψ).trans ?_
  refine (le_liminf_tuples 2 (WP_T3.closedF κ c) (WP_T3.closedF_perm κ c)
    (WP_T3.closedF_trans κ c) (WP_T3.measurable_closedF κ c) (WP_T3.closedPhi κ c)
    (WP_T3.closedPhi_le_liminf κ c)).trans ?_
  refine liminf_le_liminf ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  unfold perPoint
  gcongr with x
  exact WP_T3.sum_closedF_le hn κ c x

/-- Milestone M1: `T` alone, with the closed triples (Propositions 6.5 and 6.7). -/
theorem le_liminf_closedSum (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (cT : TCells κ c) :
    ENNReal.ofReal cT.value ≤
      liminf (fun n => perPoint n fun x => closedSum κ c (Dn x)) atTop :=
  (WP_T3.ofReal_value_le cT hκ).trans
    (le_liminf_closedSum_fun hκ hκ1 hc (WP_T3.cellFun cT) (WP_T3.cellFun_adm cT))

end TSPConstant
