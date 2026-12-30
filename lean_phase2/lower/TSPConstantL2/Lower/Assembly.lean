/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Lower.Assembly
import TSPConstantL2.Prob.SampleExt
import TSPConstantL2.Terms

/-!
# Assembly of the phase-2 lower bounds (`lean_lower2/PLAN.md` Sections 2.2 and 2.3)

Copies of the phase-1 `TSPConstant.eventually_lower_B5` (`Lower/Assembly.lean`) with the term
theorems of phase 2:

* `eventually_lower_B5G` (milestone 0.6682 or 0.6681): the phase-1 pathwise inequality
  `pathwise_B5` and the phase-1 terms `T`, `T₂`, `T₃`, `M`, `W`, with `le_liminf_gapSum2` for the gap
  data `GapData2` in place of `le_liminf_gapSum`; the gap functional `(1/2) gapSum` is the same in
  both phases (Theorem 5.7 of the proof note).
* `eventually_lower_B5C` (0.6690 or 0.6689): `pathwise_B5C`, whose remainder has `groupSumC` and
  `claimSum` in place of `groupSum` and `degSum`, with `le_liminf_groupSumC`, `le_liminf_claimSum`
  and `le_liminf_gapSum2`.

Proofs: the remainder of the pathwise inequality is split into four nonnegative means
(`WP_T9b.perPoint_add_le`, `WP_T9b.eventually_add`), each bounded below by its term theorem, and
`WP_T9.eventually_lower_of_perPoint` adds the first term `15/16` and the pair term `J/2`, as in
phase 1. The term theorems of phase 2 are stated in `TSPConstantL2.Terms`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

variable {κ c : ℝ}

/-- **Milestone 0.6682 or 0.6681**: the phase-1 `eventually_lower_B5` with the gap data of
phase 2. -/
theorem eventually_lower_B5G (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0)
    (cT : TCells κ c) (cT2 : T2Cells κ c) (cT3 : T3Cells κ c) (cA : GapData2 κ c)
    (cM : MCells κ c) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      15 / 8 * κ + c - J_def κ c / 2 + cT.value + cT2.value + cT3.value + cA.value + cM.value +
          W_def κ c - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  have hfg := WP_T9b.eventually_add
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_famSum hκ hκ1 hc cT cT2 cT3) hδ)
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_groupSum hκ hκ1 hc) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _ (fun x => famSum_nonneg κ c (Dn x))
      (groupSum_Dn_nonneg κ c))
  have hfgd := WP_T9b.eventually_add hfg
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_degSum hκ hκ1 hc cM) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _
      (fun x => add_nonneg (famSum_nonneg κ c (Dn x)) (groupSum_Dn_nonneg κ c x))
      (fun x => degSum_nonneg κ c (Dn x)))
  have hQ := WP_T9b.eventually_add hfgd
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_gapSum2 hκ hκ1 hc cA) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _
      (fun x => add_nonneg (add_nonneg (famSum_nonneg κ c (Dn x)) (groupSum_Dn_nonneg κ c x))
        (degSum_nonneg κ c (Dn x)))
      (WP_T9b.half_gapSum_nonneg κ c))
  have h := WP_T9.eventually_lower_of_perPoint hκ hκ1 hc hQ
    ((eventually_ge_atTop 5).mono fun _ hn => WP_T9.perPoint_pathwise (by omega) hκ
      (fun x => add_nonneg (add_nonneg (add_nonneg (famSum_nonneg κ c (Dn x))
        (groupSum_Dn_nonneg κ c x)) (degSum_nonneg κ c (Dn x))) (WP_T9b.half_gapSum_nonneg κ c x))
      fun x => by have := pathwise_B5 hn (κ := κ) (c := c) x; linarith)
  intro ε hε
  filter_upwards [h ε hε] with n hn
  linarith

/-- **The phase-2 bound (5.5) of the proof note** in eventual form: `B₃` of phase 1, the gap data of
phase 2, the claim cells and `W_C`. -/
theorem eventually_lower_B5C (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0)
    (cT : TCells κ c) (cT2 : T2Cells κ c) (cT3 : T3Cells κ c) (cA : GapData2 κ c)
    (cC : ClaimCells κ c) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      15 / 8 * κ + c - J_def κ c / 2 + cT.value + cT2.value + cT3.value + cA.value + cC.value +
          WC_def κ c - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  have hfg := WP_T9b.eventually_add
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_famSum hκ hκ1 hc cT cT2 cT3) hδ)
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_groupSumC hκ hκ1 hc) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _ (fun x => famSum_nonneg κ c (Dn x))
      (groupSumC_Dn_nonneg κ c))
  have hfgd := WP_T9b.eventually_add hfg
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_claimSum hκ hκ1 hc cC) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _
      (fun x => add_nonneg (famSum_nonneg κ c (Dn x)) (groupSumC_Dn_nonneg κ c x))
      (fun x => claimSum_Dn_nonneg κ c x))
  have hQ := WP_T9b.eventually_add hfgd
    (fun _ hδ => WP_T9.eventually_ofReal_sub_le (le_liminf_gapSum2 hκ hκ1 hc cA) hδ)
    (fun n => WP_T9b.perPoint_add_le (n := n) _ _
      (fun x => add_nonneg (add_nonneg (famSum_nonneg κ c (Dn x)) (groupSumC_Dn_nonneg κ c x))
        (claimSum_Dn_nonneg κ c x))
      (WP_T9b.half_gapSum_nonneg κ c))
  have h := WP_T9.eventually_lower_of_perPoint hκ hκ1 hc hQ
    ((eventually_ge_atTop 5).mono fun _ hn => WP_T9.perPoint_pathwise (by omega) hκ
      (fun x => add_nonneg (add_nonneg (add_nonneg (famSum_nonneg κ c (Dn x))
        (groupSumC_Dn_nonneg κ c x)) (claimSum_Dn_nonneg κ c x)) (WP_T9b.half_gapSum_nonneg κ c x))
      fun x => by have := pathwise_B5C hn (κ := κ) (c := c) x; linarith)
  intro ε hε
  filter_upwards [h ε hε] with n hn
  linarith

end TSPConstantL2
