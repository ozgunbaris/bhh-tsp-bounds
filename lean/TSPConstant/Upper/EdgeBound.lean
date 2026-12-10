/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Statements
import TSPConstant.Upper.EdgeBound.Classes
import TSPConstant.Upper.EdgeBound.Moments

/-!
# The cost bound of an edge

Frozen statements (BLUEPRINT.md Section 5.7, PU:189-197), owned by WP-U1: Lemma 9.6
(`ub:lem:U2`) for all sub-classes (`kappaBar_isEdgeBound`), with Lemma 9.4 replaced by product
mixtures (BLUEPRINT.md Section 4.3), and `IsEdgeBound.mono`.

Proof of `kappaBar_isEdgeBound` (Lemma 9.6). The law of a gap given its class is the mixture of
its laws given the sub-classes with the weights `ω_{a,i}` (`WP_U1.gapClassLaw_eq_sum`), and the
law of a height given its class is the uniform mixture of the `m` uniform laws on its sub-classes
(`WP_U1.heightClassLaw_eq_sum`). A product of mixtures is the mixture of the products
(`WP_U1.pi_eq_sum_smul_pi`, `WP_U1.lintegral_prod_mixture`), so the expected length of an edge is
the weighted sum, over the cells of sub-classes, of its expected lengths under products of
sub-class laws; this replaces the conditional independence of Lemma 9.4. On one cell the squared
length has the expectation `Q` of Definition 9.5 (independent gaps: the variance of a sum is the
sum of the variances), and Jensen's inequality for the square root bounds the expected length by
`√Q` (`WP_U1.lintegral_sqrt_edge_le`). A cell whose weight is `0` contributes `0` on both sides.
The helper modules are `Upper/EdgeBound/Mixture` and `Upper/EdgeBound/Classes`.

Lemma 9.3 and the class laws, which the tables of the certificate need, are in the helper module
`Upper/EdgeBound/Moments` (namespace `TSPConstant.WP_U1`), which this file imports for the users
of `Upper/EdgeBound`: `moments_Ico`, `moments_Ici` (Lemma 9.3), `pGap_eq`, `pHeight_eq`,
`omega_eq`, `classMean_eq`, `classVar_eq`, `sum_pGap`, `sum_pHeight`, `sum_omega`, the partition
of `[0, ∞)` by the gap classes (`iUnion_gapSet`, `gapSet_disjoint`) and the description of
sub-classes by survival levels (`survSet_eq_Ico`, `survSet_eq_Ici`). These are helper statements,
not frozen ones. The same module holds the class-law facts of Section 9.3 (paper:3215-3217) that
the strip model needs: `isProbabilityMeasure_heightLaw`, `isProbabilityMeasure_gapClassLaw`,
`isProbabilityMeasure_heightClassLaw`, `gapLaw_Ici_zero`, `gapLaw_eq_sum`, `heightSet_disjoint`,
`iUnion_heightSet`, `heightLaw_eq_sum`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstant

open WP_U1 in
/-- Lemma 9.6 (U2), `paper:3246-3274`. -/
theorem kappaBar_isEdgeBound {G : StripGrid} (S : SubGrid G) : IsEdgeBound G (kappaBar S) := by
  intro k gs b b'
  have hGP : IsProbabilityMeasure G.gapLaw := isProbabilityMeasure_gapLaw G
  have hcl : ∀ a, IsFiniteMeasure (G.gapClassLaw a) := fun a => by
    unfold StripGrid.gapClassLaw
    infer_instance
  have hhl : ∀ c, IsFiniteMeasure (G.heightClassLaw c) := fun c => by
    unfold StripGrid.heightClassLaw
    infer_instance
  have hm : (0 : ℝ) < S.m := Nat.cast_pos.mpr S.m_pos
  have homega : ∀ a i, 0 ≤ S.omega a i := fun a i => ENNReal.toReal_nonneg
  have hsubVar : ∀ a i, 0 ≤ S.subVar a i := fun a i => integral_nonneg fun x => sq_nonneg _
  have hhv : ∀ c, 0 < S.hSubVar c := fun c => by
    have := heightClass_width_pos G c
    unfold SubGrid.hSubVar
    positivity
  -- the gaps: a mixture over the sub-classes `J`
  have hpi : (Measure.pi fun l => G.gapClassLaw (gs l)) =
      ∑ J : (l : Fin k) → Fin (S.nSub (gs l)),
        (∏ l, G.gapClassLaw (gs l) (S.subSet (gs l) (J l))) •
          Measure.pi fun l => cond G.gapLaw (S.subSet (gs l) (J l)) :=
    pi_eq_sum_smul_pi _ (fun l i => G.gapClassLaw (gs l) (S.subSet (gs l) i))
      (fun l i => cond G.gapLaw (S.subSet (gs l) i)) fun l => gapClassLaw_eq_sum S (gs l)
  rw [hpi, prod_sum_smul_left _ _ _ _, lintegral_finsetSum_measure]
  simp only [kappaBar]
  rw [ENNReal.ofReal_sum_of_nonneg fun J _ => Finset.sum_nonneg fun u _ =>
    Finset.sum_nonneg fun v _ => mul_nonneg (div_nonneg (Finset.prod_nonneg fun l _ =>
      homega _ _) (by positivity)) (Real.sqrt_nonneg _)]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod_mixture _ _ _ _ _
    (fun u => cond volume (hSubSet S b u)) (fun v => cond volume (hSubSet S b' v))
    (heightClassLaw_eq_sum S b) (heightClassLaw_eq_sum S b')]
  by_cases hJ : ∀ l, G.gapLaw (S.subSet (gs l) (J l)) ≠ 0
  · have : ∀ l, IsProbabilityMeasure (cond G.gapLaw (S.subSet (gs l) (J l))) := fun l =>
      cond_isProbabilityMeasure (hJ l)
    have hcell : ∀ u v,
        ∫⁻ x : (Fin k → ℝ) × (ℝ × ℝ),
            ENNReal.ofReal (Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2))
            ∂((Measure.pi fun l => cond G.gapLaw (S.subSet (gs l) (J l))).prod
              ((cond volume (hSubSet S b u)).prod (cond volume (hSubSet S b' v)))) ≤
          ENNReal.ofReal (Real.sqrt ((∑ l, S.subMean (gs l) (J l)) ^ 2 +
            ∑ l, S.subVar (gs l) (J l) + (S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b +
              S.hSubVar b')) := by
      intro u v
      obtain ⟨hP₁, hM₁, hm₁, hv₁⟩ := hSubSet_moments S b u
      obtain ⟨hP₂, hM₂, hm₂, hv₂⟩ := hSubSet_moments S b' v
      have hpos : 0 < (∑ l, S.subMean (gs l) (J l)) ^ 2 + ∑ l, S.subVar (gs l) (J l) +
          (S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b + S.hSubVar b' := by
        have h1 := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hsubVar (gs l) (J l)
        have h2 := hhv b
        have h3 := hhv b'
        positivity
      exact lintegral_sqrt_edge_le (fun l => cond G.gapLaw (S.subSet (gs l) (J l)))
        (cond volume (hSubSet S b u)) (cond volume (hSubSet S b' v))
        (fun l => memLp_id_cond_gapLaw G (hJ l)) hM₁ hM₂ _ _ _ _ _ _ (fun l => rfl)
        (fun l => variance_cond_gapLaw S (gs l) (J l)) hm₁ hm₂ hv₁ hv₂ hpos
    have hw : ∏ l, G.gapClassLaw (gs l) (S.subSet (gs l) (J l)) =
        ENNReal.ofReal (∏ l, S.omega (gs l) (J l)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun l _ => homega _ _]
      exact Finset.prod_congr rfl fun l _ => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    calc (∏ l, G.gapClassLaw (gs l) (S.subSet (gs l) (J l))) *
          ∑ u, ∑ v, ENNReal.ofReal (1 / S.m) * ENNReal.ofReal (1 / S.m) *
            ∫⁻ x : (Fin k → ℝ) × (ℝ × ℝ),
              ENNReal.ofReal (Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2))
              ∂((Measure.pi fun l => cond G.gapLaw (S.subSet (gs l) (J l))).prod
                ((cond volume (hSubSet S b u)).prod (cond volume (hSubSet S b' v))))
        ≤ (∏ l, G.gapClassLaw (gs l) (S.subSet (gs l) (J l))) *
          ∑ u, ∑ v, ENNReal.ofReal (1 / S.m) * ENNReal.ofReal (1 / S.m) *
            ENNReal.ofReal (Real.sqrt ((∑ l, S.subMean (gs l) (J l)) ^ 2 +
              ∑ l, S.subVar (gs l) (J l) + (S.hSubMid b u - S.hSubMid b' v) ^ 2 +
                S.hSubVar b + S.hSubVar b')) := by
          gcongr with u _ v _
          exact hcell u v
      _ = ENNReal.ofReal (∑ u, ∑ v, (∏ l, S.omega (gs l) (J l)) / (S.m : ℝ) ^ 2 *
            Real.sqrt ((∑ l, S.subMean (gs l) (J l)) ^ 2 + ∑ l, S.subVar (gs l) (J l) +
              (S.hSubMid b u - S.hSubMid b' v) ^ 2 + S.hSubVar b + S.hSubVar b')) := by
          have hprod : 0 ≤ ∏ l, S.omega (gs l) (J l) := Finset.prod_nonneg fun l _ => homega _ _
          rw [hw, ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
            mul_nonneg (div_nonneg hprod (by positivity)) (Real.sqrt_nonneg _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun v _ =>
            mul_nonneg (div_nonneg hprod (by positivity)) (Real.sqrt_nonneg _), Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / S.m),
            ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / S.m * (1 / S.m)),
            ← ENNReal.ofReal_mul hprod]
          congr 1
          ring
  · push Not at hJ
    obtain ⟨l, hl⟩ := hJ
    have h0 : G.gapClassLaw (gs l) (S.subSet (gs l) (J l)) = 0 := cond_absolutelyContinuous hl
    rw [Finset.prod_eq_zero (Finset.mem_univ l) h0, zero_mul]
    exact zero_le

/-- A cost that dominates an edge bound is an edge bound; the numerical layer uses this with an
upward-rounded table in place of `kappaBar`. -/
theorem IsEdgeBound.mono {G : StripGrid} {c c' : EdgeCost G} (hc : IsEdgeBound G c)
    (hle : ∀ k gs b b', c k gs b b' ≤ c' k gs b b') : IsEdgeBound G c' :=
  fun k gs b b' => (hc k gs b b').trans (ENNReal.ofReal_le_ofReal (hle k gs b b'))

end TSPConstant
