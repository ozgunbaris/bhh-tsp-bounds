/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Claim.Cells

/-!
# The claim term: Proposition 5.12 (labels C5 to C8 of `PLAN.md` Section 3.4)

`le_liminf_claimSum_proved`: the cells of `ClaimCells` bound the claim sum per point. The chain
is that of the phase-1 degree term (`TSPConstant.le_liminf_degSum`):

1. `Claim/Basic`: the claim sum is at least the sum over ordered quadruples of `claimF` (half the
   claim of `u` on `ClaimE`); `le_liminf_tuples` with `k = 3` replaces the Mecke formula; the layer
   cake in the level `s` and Fatou's lemma give the integral of the lower limit `claimLam`.
2. `Claim/Level`, `Claim/Event`, `Claim/Prob`: at a point of a cell the events of the boxes lie in
   the level event for large samples, on `QNT`, and are disjoint there; so the sum over the boxes
   of `P(E')` is at most `claimLam`.
3. `Claim/Cells`: the minorant built from the cells, `le_lintegral_farLast3_level` (the factor
   `πκ/2` of Lemma 5.8) and the size integral `lintegral_bin_probE` give (5.7).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

namespace ClaimS4

variable {κ c : ℝ}

/-- **Proposition 5.12**: the cells of `ClaimCells` bound the claim terms per point. -/
theorem le_liminf_claimSum_proved (hκ : 0 < κ) (cC : ClaimCells κ c) :
    ENNReal.ofReal cC.value ≤
      liminf (fun n => perPoint n fun x => claimSum κ c (Dn x)) atTop := by
  calc ENNReal.ofReal cC.value
      ≤ ENNReal.ofReal (Real.pi * κ / 2) *
          ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ), ∫⁻ D in Ioi (0 : ℝ),
            ENNReal.ofReal (2 * D ^ 6) * gFun cC ξ η D :=
        value_le_integral hκ cC
    _ ≤ ENNReal.ofReal (1 / 4) * ∫⁻ v in farLast3, ∫⁻ s in Ioi (0 : ℝ), claimLam κ c v s :=
        le_lintegral_farLast3_level hκ (claimLam κ c) (measurable_claimLam κ c)
          (gFun cC) fun ξ h1 h2 η hη D hD ω => gFun_le hκ cC ξ h1 h2 η hη D hD ω
    _ ≤ ∫⁻ v, claimPhi κ c v := by
        unfold claimPhi
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ liminf (fun n : ℕ => (∫⁻ x, ∑ t : Tuple 3 n, claimF κ c n x t ∂torPi n) / n) atTop :=
        le_liminf_tuples 3 (claimF κ c) (claimF_perm κ c) (claimF_trans κ c)
          (measurable_claimF κ c) (claimPhi κ c) (claimPhi_le_liminf κ c)
    _ ≤ liminf (fun n => perPoint n fun x => claimSum κ c (Dn x)) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
        unfold perPoint
        gcongr with x
        exact sum_claimF_le κ c x

end ClaimS4

end TSPConstantL2
