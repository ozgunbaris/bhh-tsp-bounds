/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt
import TSPConstant.Limit.Degree
import TSPConstant.Terms.Degree.Cells

/-!
# The degree terms

Frozen statement (BLUEPRINT.md Section 5.4, AP:930-933 for the cells of FX:116, FX:125), owned by
WP-T7: Proposition 8.32 (`prop:Mcells`) with Lemmas 8.27 to 8.29 and Proposition 8.30. A site with
`kUp j = -1` has no upper count condition (BLUEPRINT.md Section 1.4, item 1).

Proof (`arch_probability.md` Section 5.8, `paper_prob.md` Section 2.8), in the helper modules
below `Terms/Degree/`:

1. `Degree/Basic`: the degree sum is at least the sum over ordered quadruples `(u, a, b, c)` of
   half the degree term of `u` on the event `E(a, b, c)` (the factor `1/2` of (8.18));
   `le_liminf_tuples` with `k = 3` replaces the Mecke formula; the layer cake in the level `s`
   and Fatou's lemma give the integral over the levels of the lower limit `degLam` of the
   conditional probabilities of `{2M(o) ≥ s} ∩ E`.
2. `Degree/Event`: at a point of a cell the event `E'` lies in that event for large samples
   (Lemmas 8.27(b) and 8.28), so `P(E')` of (8.22) is at most `degLam`.
3. `Degree/Cells`: the minorant built from the cells, WP-P7b's change of variables
   `le_lintegral_farLast3_level` (the factor `πκ/2` of (8.21)) and WP-P5c's size integral
   `lintegral_bin_probE` give (8.23).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

variable {κ c : ℝ}

-- The frozen statement keeps the hypotheses `hκ1 : κ < 1` and `hc : c < 0`, which the proof
-- does not use.
set_option linter.unusedVariables false in
/-- Proposition 8.32: the cells of `Limit/Degree` bound the degree terms per point. -/
theorem le_liminf_degSum (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (cM : MCells κ c) :
    ENNReal.ofReal cM.value ≤
      liminf (fun n => perPoint n fun x => degSum κ c (Dn x)) atTop := by
  calc ENNReal.ofReal cM.value
      ≤ ENNReal.ofReal (Real.pi * κ / 2) *
          ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ), ∫⁻ D in Ioi (0 : ℝ),
            ENNReal.ofReal (2 * D ^ 6) * WP_T7.gFun cM ξ η D :=
        WP_T7.value_le_integral hκ cM
    _ ≤ ENNReal.ofReal (1 / 4) * ∫⁻ v in farLast3, ∫⁻ s in Ioi (0 : ℝ), WP_T7.degLam κ c v s :=
        le_lintegral_farLast3_level hκ (WP_T7.degLam κ c) (WP_T7.measurable_degLam κ c)
          (WP_T7.gFun cM) fun ξ h1 h2 η hη D hD ω => WP_T7.gFun_le hκ cM ξ h1 h2 η hη D hD ω
    _ ≤ ∫⁻ v, WP_T7.degPhi κ c v := by
        unfold WP_T7.degPhi
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ liminf (fun n : ℕ => (∫⁻ x, ∑ t : Tuple 3 n, WP_T7.degF κ c n x t ∂torPi n) / n) atTop :=
        le_liminf_tuples 3 (WP_T7.degF κ c) (WP_T7.degF_perm κ c) (WP_T7.degF_trans κ c)
          (WP_T7.measurable_degF κ c) (WP_T7.degPhi κ c) (WP_T7.degPhi_le_liminf κ c)
    _ ≤ liminf (fun n => perPoint n fun x => degSum κ c (Dn x)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        unfold perPoint
        gcongr with x
        exact WP_T7.sum_degF_le κ c x

end TSPConstant
