/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt
import TSPConstant.Limit.GroupFacts
import TSPConstantL2.Claim.Joint
import TSPConstantL2.Claim.Group
import TSPConstantL2.Limit.Sample
import TSPConstantL2.Limit.GroupC

/-!
# The pathwise inequality of phase 2 and the signs of its new sums

* `pathwise_B5C`: the phase-1 `pathwise_B5` (`TSPConstant.Prob.SampleExt`) with the claim sum
  `claimSum` and its group sum `groupSumC` in place of `degSum` and `groupSum`, from
  `tourLen_ge_B5C_sample` (label C1; Lemma 5.6 of the proof note) by the same proof;
* `groupSumC_nonneg`, `groupSumC_Dn_nonneg`, `claimSum_Dn_nonneg`: the signs that the split of the
  mean per point in `eventually_lower_B5C` uses (labels C2, C3);
* `chi4C_nonneg`, `WC_def_nonneg`: the group term of four points and `W_C` are nonnegative (C2 on
  the four points, which form a closed group of their own distance matrix by the phase-1
  `WP_T8.univ_mem_groups`).
-/

open MeasureTheory Set

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

variable {n : ℕ}

/-- **Pathwise inequality of phase 2** (Lemma 5.6 of the proof note in nonnegative form), the
phase-1 `pathwise_B5` with `groupSumC` and `claimSum`. -/
theorem pathwise_B5C (hn : 5 ≤ n) {κ c : ℝ} (x : Fin n → Tor) :
    2 * κ * ∑ i, third (Dn x) i + famSum κ c (Dn x) + groupSumC κ c (Dn x) +
        claimSum κ c (Dn x) + (1 / 2) * gapSum κ c (Dn x)
      ≤ Real.sqrt n * torTourLength x + pairSum (wPair κ c (Dn x)) + (-c) * n := by
  have hpath := WP_P2a.pathwise_of_tourLen (κ := κ) (c := c)
    (F := famSum κ c (Dn x) + groupSumC κ c (Dn x) + claimSum κ c (Dn x)
      + (1 / 2) * gapSum κ c (Dn x)) (by omega) x fun σ => by
      have h := tourLen_ge_B5C_sample hn (Dn x) (Dn_symm x) σ (pot κ c (Dn x))
      unfold famSum groupSumC groupTermC claimSum gapSum wPair
      linarith
  linarith

/-- The group sum of the claims is nonnegative, for a symmetric matrix (Lemma 5.3(c)). -/
theorem groupSumC_nonneg (κ c : ℝ) {d : Fin n → Fin n → ℝ} (hd : ∀ u v, d u v = d v u) :
    0 ≤ groupSumC κ c d :=
  Finset.sum_nonneg fun _ hG =>
    NearData.groupTermC_nonneg hG (excess_nonneg d (pot κ c d)) (excess_symm d hd (pot κ c d))

theorem groupSumC_Dn_nonneg (κ c : ℝ) (x : Fin n → Tor) : 0 ≤ groupSumC κ c (Dn x) :=
  groupSumC_nonneg κ c (Dn_symm x)

theorem claimSum_Dn_nonneg (κ c : ℝ) (x : Fin n → Tor) : 0 ≤ claimSum κ c (Dn x) :=
  claimSum_nonneg κ c (Dn x)

/-- The group term `Δ'(G) - C(G)` of four plane points is nonnegative (Lemma 5.3(c)). -/
theorem chi4C_nonneg (κ c : ℝ) (x : Fin 4 → Pt) : 0 ≤ chi4C κ c x := by
  have hd : ∀ i j, euclidDist (x i) (x j) = euclidDist (x j) (x i) := fun i j =>
    BHHBounds.euclidDist_symm _ _
  exact NearData.groupTermC_nonneg (WP_T8.univ_mem_groups x)
    (excess_nonneg _ (pot κ c fun i j => euclidDist (x i) (x j))) (excess_symm _ hd _)

/-- `W_C ≥ 0`. -/
theorem WC_def_nonneg (κ c : ℝ) : 0 ≤ WC_def κ c := by
  unfold WC_def
  refine mul_nonneg (by positivity) (integral_nonneg fun p => ?_)
  refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 ≤ r := le_of_lt hr
  exact mul_nonneg (mul_nonneg (pow_nonneg hr0 5) (chi4C_nonneg κ c _)) (Real.exp_pos _).le

end

end TSPConstantL2
