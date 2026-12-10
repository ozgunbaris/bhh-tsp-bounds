/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt
import TSPConstant.Prob.Marked
import TSPConstant.Limit.GroupFacts
import TSPConstant.Terms.Group.Basic

/-!
# The closed groups

Frozen statement (BLUEPRINT.md Section 5.4, AP:935-938), owned by WP-T8: Lemma 8.41 (`lem:shape4`)
and (8.29). The proof multiplies the integrand by the indicator of `Distinct6`, so that `hperm` of
`le_liminf_tuples` holds for every configuration (BLUEPRINT.md Section 1.4, item 2); the facts
`volume_not_distinct6` and `chi4_comp_perm` of the same package are in `Limit/GroupFacts`.

Proof (`arch_probability.md` Section 5.9, `paper_prob.md` Section 2.9), with the helpers of
`Terms/Group/Basic`: the pathwise bound `WP_T8.sum_groupF_le` by ordered quadruples with the
longest pair first, `le_liminf_tuples` with `k = 3` (Mecke formula and Fatou's lemma), the
pointwise limit `WP_T8.groupPhi_le_liminf` through the void probability `e^{-U₄}`, and the change
of variables `WP_T8.ofReal_W_def_le` with the Jacobian `r⁵` and the factor `1/4 · 2π = π/2`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

variable {κ c : ℝ}

/-- Lemma 8.41 and (8.29): `W` bounds the group terms per point. -/
theorem le_liminf_groupSum (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    ENNReal.ofReal (W_def κ c) ≤
      liminf (fun n => perPoint n fun x => groupSum κ c (Dn x)) atTop := by
  refine (WP_T8.ofReal_W_def_le hκ hκ1 hc).trans ?_
  refine (le_liminf_tuples 3 (WP_T8.groupF κ c) (WP_T8.groupF_perm κ c)
    (WP_T8.groupF_trans κ c) (WP_T8.measurable_groupF κ c) (WP_T8.groupPhi κ c)
    (WP_T8.groupPhi_le_liminf hκ hκ1 hc)).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  unfold perPoint
  gcongr with x
  exact WP_T8.sum_groupF_le κ c n x

end TSPConstant
