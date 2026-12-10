/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt
import TSPConstant.Prob.Marked
import TSPConstant.Limit.Gap
import TSPConstant.Terms.Gap.Upper

/-!
# The gap term

Frozen statement (BLUEPRINT.md Section 5.4, AP:924-928), owned by WP-T6: Lemma 8.21 (`lem:levels`),
Proposition 8.24 (`prop:gapcells`) and (8.15), with the upper limit of `E_n[N_ξ; C]` from
`limsup_tuples_le_of_dominated`.

Proof (helper modules below `TSPConstant/Terms/Gap/`, namespace `TSPConstant.WP_T6`): the
pathwise inequality of Lemma 8.21(b), (c) with one fixed set of cells per level (`Combine`), its
mean per point and the lower limit of `P_n(C)` (`Mean`), the ray coupling of Proposition 8.24
(`Ring`), the ring areas and the tail term of (8.14) (`Radial`), the upper limit
`limsup E_n[N_ξ; C] ≤ N̄_ξ(C)` (`Upper`, `WP_T6.limsup_Qn_le`), and the limit step
`WP_T6.le_liminf_of_parts`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

variable {κ c : ℝ}

namespace WP_T6

/-- The weight of a level and a cell in (8.15): `ξ_j - ξ_{j-1}` on the cells with
`P̲(C) - N̄_{ξ_j}(C)/2 > 0`, and `0` on the others. -/
noncomputable def gapW (A : GapData κ c) (j : Fin A.nlev) (e : Fin A.cells.length) : ℝ :=
  if 0 < (A.cells.get e).Plow - ((A.cells.get e).nb j).value / 2 then dξ A.ξ j else 0

theorem gapW_nonneg (A : GapData κ c) (j : Fin A.nlev) (e : Fin A.cells.length) :
    0 ≤ gapW A j e := by
  unfold gapW
  split_ifs
  · exact (dξ_pos A.ξ_pos A.ξ_mono j).le
  · exact le_rfl

theorem gapW_le (A : GapData κ c) (j : Fin A.nlev) (e : Fin A.cells.length) :
    gapW A j e ≤ dξ A.ξ j := by
  unfold gapW
  split_ifs
  · exact le_rfl
  · exact (dξ_pos A.ξ_pos A.ξ_mono j).le

theorem gapW_mul (A : GapData κ c) (j : Fin A.nlev) (e : Fin A.cells.length) :
    gapW A j e * ((A.cells.get e).Plow - ((A.cells.get e).nb j).value / 2) =
      dξ A.ξ j * max ((A.cells.get e).Plow - ((A.cells.get e).nb j).value / 2) 0 := by
  unfold gapW
  split_ifs with h
  · rw [max_eq_left h.le]
  · rw [max_eq_right (not_lt.mp h), zero_mul, mul_zero]

/-- The right side of (8.15) as a sum over levels and cells with the weights `gapW`. -/
theorem value_eq (A : GapData κ c) :
    A.value = ∑ i : Fin A.nlev × Fin A.cells.length, gapW A i.1 i.2 *
      ((A.cells.get i.2).Plow - ((A.cells.get i.2).nb i.1).value / 2) := by
  rw [Fintype.sum_prod_type]
  unfold GapData.value
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.sum_univ_fun_getElem, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [gapW_mul]
  rfl

end WP_T6

/-- Lemma 8.21 and Proposition 8.24: the data of (8.15) bound half the gap term per point. -/
theorem le_liminf_gapSum (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (cA : GapData κ c) :
    ENNReal.ofReal cA.value ≤
      liminf (fun n => perPoint n fun x => (1 / 2) * gapSum κ c (Dn x)) atTop := by
  have _ := hc
  rw [WP_T6.value_eq]
  refine WP_T6.le_liminf_of_parts (ι := Fin cA.nlev × Fin cA.cells.length)
    (fun n => perPoint n fun x => (1 / 2) * gapSum κ c (Dn x)) (fun i => WP_T6.gapW cA i.1 i.2)
    (fun i => (cA.cells.get i.2).Plow) (fun i => ((cA.cells.get i.2).nb i.1).value)
    (fun i => WP_T6.gapW_nonneg cA i.1 i.2)
    (fun i => WP_T6.Nbar_value_nonneg hκ _ (cA.cells.get i.2).cell_ok)
    (fun i => WP_T6.Pn (cA.cells.get i.2).C)
    (fun i => WP_T6.Qn κ c (cA.ξ i.1) (cA.cells.get i.2).C)
    (fun i => ?_) (fun i => ?_) ?_
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (cA.cells.get i.2).cell_ok
    exact (ENNReal.ofReal_le_ofReal (cA.cells.get i.2).Plow_le).trans
      (WP_T6.le_liminf_Pn _ ⟨h1, h2.le, h3, h4.le, h5, h6.le⟩)
  · exact WP_T6.limsup_Qn_le hκ hκ1.le ((cA.cells.get i.2).nb i.1) (cA.cells.get i.2).cell_ok
  · filter_upwards [eventually_ge_atTop 3] with n hn
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact WP_T6.perPoint_ineq hn cA (WP_T6.gapW cA) (WP_T6.gapW_nonneg cA) (WP_T6.gapW_le cA)

end TSPConstant
