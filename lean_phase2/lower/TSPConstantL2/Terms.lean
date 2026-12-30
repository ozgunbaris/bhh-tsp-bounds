/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Sample
import TSPConstantL2.Limit.Sample
import TSPConstantL2.Limit.GroupC
import TSPConstantL2.Limit.Gap2
import TSPConstantL2.Limit.Claim
import TSPConstantL2.Gap2Prob.FarMain
import TSPConstantL2.Claim.Limit
import TSPConstantL2.GroupC.Basic

/-!
# The term theorems of phase 2 (statements fixed in stage S0)

The three new per-term limits of `lean_lower2/PLAN.md` Section 2.2, in the form of the phase-1
term theorems `le_liminf_gapSum` (`Terms/Gap.lean`), `le_liminf_degSum` (`Terms/Degree.lean`) and
`le_liminf_groupSum` (`Terms/Group.lean`): a lower bound of the lower limit of the mean per point
`perPoint n F = (∫⁻ ofReal (F x) d torPi n) / n` of a sample sum on `n` uniform points of the torus.

* `le_liminf_gapSum2` (labels G1 to G15 and O1 to O9; Theorem 3.10 with Theorem O9 of the proof
  note): the verified sum `GapData2.value` bounds the phase-1 gap functional `(1/2) gapSum` from
  below in the limit; the functional is the one of phase 1, so the pathwise inequality of the gap
  term is unchanged.
* `le_liminf_claimSum` (labels C3 to C8; Lemma 5.8 and Proposition 5.12): the cell sum
  `ClaimCells.value` bounds the claim sum.
* `le_liminf_groupSumC` (labels W1 to W4; Lemma 5.13 and Step 4 of Theorem 5.7): `W_C` bounds the
  group sum of the claims.

Stage S0 left their proofs as `sorry`. Stage S1 proved the gap term (`Gap2Prob/FarMain.lean`)
and stage S4 the claim term (`Claim/Limit.lean`) and the group term `W_C` (`GroupC/Basic.lean`)
(`RECORD_S4_claim.md`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

variable {κ c : ℝ}

/-- **Term theorem of the gap term of phase 2** (G1 to G15, O1 to O9). -/
theorem le_liminf_gapSum2 (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (cA : GapData2 κ c) :
    ENNReal.ofReal cA.value ≤
      liminf (fun n => perPoint n fun x => (1 / 2) * gapSum κ c (Dn x)) atTop :=
  Gap2.le_liminf_gapSum2_proved hκ hκ1 cA

/-- **Term theorem of the claim term** (C3 to C8). -/
theorem le_liminf_claimSum (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (cC : ClaimCells κ c) :
    ENNReal.ofReal cC.value ≤
      liminf (fun n => perPoint n fun x => claimSum κ c (Dn x)) atTop :=
  ClaimS4.le_liminf_claimSum_proved hκ cC

/-- **Term theorem of the group term of the claims** (W1 to W4). -/
theorem le_liminf_groupSumC (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    ENNReal.ofReal (WC_def κ c) ≤
      liminf (fun n => perPoint n fun x => groupSumC κ c (Dn x)) atTop :=
  GroupCS4.le_liminf_groupSumC_proved hκ hc

end TSPConstantL2
