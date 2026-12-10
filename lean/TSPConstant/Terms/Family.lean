/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Open2

/-!
# The triples of `𝓕⁺`: `T + T₂ + T₃`

Frozen statement (BLUEPRINT.md Section 5.4, AP:902-907), owned by WP-T5 (package WP-T45): `T`,
`T₂` and `T₃` together (Propositions 6.5, 8.9 `prop:scale2` and 8.15 `prop:scale3`), from the
disjoint events `C`, `O_k` and `Q_k`.

Proof: the functional `famF` of ordered triples (the closed term and the terms of `O_k` and `Q_k`,
`Terms/Open1/Basic`) has sum at most `famSum` for every sample (Lemma 8.48); `le_liminf_tuples`
with `φ = famPhi` reduces the lower limit to the integral of `famPhi` over the plane positions of
the two marked points, which splits into the three terms; WP-T3's `le_lintegral_closedPhi` bounds
the closed part by `T`, and `le_lintegral_open2`, `le_lintegral_open3` bound the open parts by
`T₂` and `T₃`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

variable {κ c : ℝ}

-- The frozen statement keeps the hypothesis `hκ1 : κ < 1`, which the proof does not use.
set_option linter.unusedVariables false in
/-- Propositions 6.5, 8.9 and 8.15: `T + T₂ + T₃` bounds the triple terms of `𝓕⁺` per point. -/
theorem le_liminf_famSum (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0)
    (cT : TCells κ c) (cT2 : T2Cells κ c) (cT3 : T3Cells κ c) :
    ENNReal.ofReal (cT.value + cT2.value + cT3.value) ≤
      liminf (fun n => perPoint n fun x => famSum κ c (Dn x)) atTop := by
  have hT : ENNReal.ofReal cT.value ≤ ∫⁻ v, WP_T3.closedPhi κ c v :=
    (WP_T3.ofReal_value_le cT hκ).trans
      (WP_T3.le_lintegral_closedPhi hκ hc (WP_T3.cellFun cT) (WP_T3.cellFun_adm cT))
  calc ENNReal.ofReal (cT.value + cT2.value + cT3.value)
      ≤ ENNReal.ofReal cT.value + ENNReal.ofReal cT2.value + ENNReal.ofReal cT3.value :=
        ENNReal.ofReal_add_le.trans (by gcongr; exact ENNReal.ofReal_add_le)
    _ ≤ (∫⁻ v, WP_T3.closedPhi κ c v) +
          (∑ k, ∫⁻ v, WP_T45.evPhi (WP_T45.openSet2 k) κ c v) +
          ∑ k, ∫⁻ v, WP_T45.evPhi (WP_T45.openSet3 k) κ c v := by
        gcongr
        · exact WP_T45.le_lintegral_open2 hκ hc cT2
        · exact WP_T45.le_lintegral_open3 hκ hc cT3
    _ = ∫⁻ v, WP_T45.famPhi κ c v := (WP_T45.lintegral_famPhi κ c).symm
    _ ≤ liminf (fun n : ℕ =>
          (∫⁻ x, ∑ t : Tuple 2 n, WP_T45.famF κ c n x t ∂torPi n) / n) atTop :=
        le_liminf_tuples 2 (WP_T45.famF κ c) (WP_T45.famF_perm κ c) (WP_T45.famF_trans κ c)
          (WP_T45.measurable_famF κ c) (WP_T45.famPhi κ c) (WP_T45.famPhi_le_liminf κ c)
    _ ≤ liminf (fun n => perPoint n fun x => famSum κ c (Dn x)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        unfold perPoint
        gcongr with x
        exact WP_T45.sum_famF_le κ c x

end TSPConstant
