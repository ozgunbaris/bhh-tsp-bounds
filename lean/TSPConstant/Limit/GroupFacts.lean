/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Group
import TSPConstant.Prob.SampleExt.Group
import TSPConstant.Prob.Plane.Four

/-!
# Facts about `W` that Stage 3 needs

Frozen statements (BLUEPRINT.md Sections 3, 4.1 and 5.3, FX:161-175), owned by WP-T8. The module
is free of the torus model, so that `Cert/WSound` can import it (BLUEPRINT.md Section 1.4,
item 9).

* `chi4_nonneg`, `W_def_nonneg`: the group term and `W` are nonnegative.
* `measurable_chi4`, `integrableOn_W_size`, `integrableOn_W_shape`: the integrands of `W_def` are
  integrable, so that `Wb ≤ W_def κ₀ c₀` has its intended meaning (BLUEPRINT.md Section 5.3).
* `volume_not_distinct6`, `chi4_comp_perm`: shapes with two equal distances form a null set, and
  off this set `chi4` does not depend on the order of the four points (BLUEPRINT.md Section 1.4,
  item 2); Lemma 8.46 (`lem:sym4`) then holds for `W_def` almost everywhere.

Proofs: `chi4_nonneg` from Lemma 8.37 (the four points are a closed group of their own distance
matrix); `measurable_chi4` from `measurable_groupTerm` (WP-P2b); `chi4_comp_perm` from
`groupTerm_comp_perm`; `volume_not_distinct6` from `ae_distinct6_shape` (WP-P7b). The integrability
rests on the bound `χ₄ ≤ 6κR` for four points with distances at most `R` (`WP_T8.chi4_le`, from
the second inequality of Lemma 8.40(a)) and on `U₄ ≥ π` on `𝒟₄` (`pi_le_U4`). The imports
`Prob/SampleExt/Group` and `Prob/Plane/Four` contain no torus module.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

open BHHBounds (Pt euclidDist)

namespace WP_T8

/-- `d₃` is at most a common bound `R ≥ 0` of the entries of the matrix. -/
theorem third_le_of_le {n : ℕ} {d : Fin n → Fin n → ℝ} {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i j, d i j ≤ R) (x : Fin n) : third d x ≤ R := by
  by_cases hne : (nearest d 3 x).Nonempty
  · exact WP_P2a.third_le_of_forall hne fun p _ => hR x p
  · rw [WP_P2a.third_of_not_nonempty hne]
    exact hR0

/-- The excess of a pair is at most `2κR` when the entries of the matrix lie in `[0, R]`. -/
theorem wPair_le {n : ℕ} {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≤ 0) {d : Fin n → Fin n → ℝ} {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ i j, d i j ≤ R) (hd0 : ∀ i j, 0 ≤ d i j) (u v : Fin n) :
    wPair κ c d u v ≤ 2 * κ * R := by
  unfold wPair excess pot
  have h1 := mul_le_mul_of_nonneg_left (third_le_of_le hR0 hR u) hκ
  have h2 := mul_le_mul_of_nonneg_left (third_le_of_le hR0 hR v) hκ
  have h3 := hd0 u v
  have h4 : 0 ≤ 2 * κ * R := by positivity
  refine max_le ?_ h4
  linarith

/-- The four points form a closed group of their own distance matrix. -/
theorem univ_mem_groups (x : Fin 4 → Pt) :
    (Finset.univ : Finset (Fin 4)) ∈
      (sampleNear fun i j => euclidDist (x i) (x j)).groups :=
  mem_groups_of_strictC (by decide) fun _ _ _ _ _ q hq => absurd (Finset.mem_univ q) hq

/-- `χ₄ ≤ 6κR` when the six distances are at most `R` (Lemma 8.40(a): `4 χ₄` is at most the
sum of the excesses over the twelve ordered pairs). -/
theorem chi4_le {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≤ 0) {x : Fin 4 → Pt} {R : ℝ}
    (hR : ∀ i j, euclidDist (x i) (x j) ≤ R) : chi4 κ c x ≤ 6 * κ * R := by
  have hR0 : 0 ≤ R := (BHHBounds.euclidDist_self (x 0)).symm.le.trans (hR 0 0)
  set d : Fin 4 → Fin 4 → ℝ := fun i j => euclidDist (x i) (x j) with hd
  have hsym : ∀ u v, d u v = d v u := fun u v => BHHBounds.euclidDist_symm (x u) (x v)
  have h4 := NearData.four_mul_groupTerm_le (univ_mem_groups x) (excess_nonneg d (pot κ c d))
    (excess_symm d hsym (pot κ c d))
  have hsum : ∑ p ∈ (Finset.univ : Finset (Fin 4)).offDiag, excess d (pot κ c d) p.1 p.2 ≤
      (Finset.univ : Finset (Fin 4)).offDiag.card • (2 * κ * R) :=
    Finset.sum_le_card_nsmul _ _ _ fun p _ =>
      wPair_le hκ hc hR0 hR (fun i j => BHHBounds.euclidDist_nonneg _ _) p.1 p.2
  have hcard : (Finset.univ : Finset (Fin 4)).offDiag.card = 12 := by decide
  rw [hcard, nsmul_eq_mul] at hsum
  have he : chi4 κ c x = pathMin (wPair κ c d) Finset.univ -
      ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ Finset.univ), minExcess d (pot κ c d) S -
      ∑ i, (sampleNear d).degTerm (wPair κ c d) i := rfl
  rw [he]
  have h4' : 4 * (pathMin (wPair κ c d) Finset.univ -
      ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ Finset.univ), minExcess d (pot κ c d) S -
      ∑ i, (sampleNear d).degTerm (wPair κ c d) i) ≤
      ∑ p ∈ (Finset.univ : Finset (Fin 4)).offDiag, excess d (pot κ c d) p.1 p.2 := h4
  push_cast at hsum
  linarith

/-- The four points of a shape scaled by `r`. -/
theorem config4_eq_smul (r : ℝ) (p : Pt × Pt) :
    (![(0, 0), (r, 0), r • p.1, r • p.2] : Fin 4 → Pt) =
      fun i => r • (![(0, 0), (1, 0), p.1, p.2] : Fin 4 → Pt) i := by
  funext i
  fin_cases i <;> simp [Prod.smul_mk]

/-- The six distances of a shape of `𝒟₄` are at most `1`. -/
theorem dist_shape_le_one {p : Pt × Pt} (hp : p ∈ shapeD4) (i j : Fin 4) :
    euclidDist ((![(0, 0), (1, 0), p.1, p.2] : Fin 4 → Pt) i)
      ((![(0, 0), (1, 0), p.1, p.2] : Fin 4 → Pt) j) ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  have h01 : euclidDist ((0, 0) : Pt) (1, 0) = 1 := by
    rw [BHHBounds.euclidDist_symm]
    exact euclidDist_one_zero
  have hs := fun a b : Pt => BHHBounds.euclidDist_symm a b
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, BHHBounds.euclidDist_self,
      zero_le_one, h01, euclidDist_one_zero, le_refl] <;>
    first
    | assumption
    | rwa [hs]

/-- The six distances of the configuration `(o, r e₁, r p.1, r p.2)` are at most `r`. -/
theorem dist_config4_le {r : ℝ} (hr : 0 ≤ r) {p : Pt × Pt} (hp : p ∈ shapeD4) (i j : Fin 4) :
    euclidDist ((![(0, 0), (r, 0), r • p.1, r • p.2] : Fin 4 → Pt) i)
      ((![(0, 0), (r, 0), r • p.1, r • p.2] : Fin 4 → Pt) j) ≤ r := by
  rw [config4_eq_smul]
  dsimp only
  rw [euclidDist_smul hr]
  exact mul_le_of_le_one_right hr (dist_shape_le_one hp i j)

/-- `χ₄` of the configuration of size `r` is at most `6κr`. -/
theorem chi4_config4_le {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≤ 0) {r : ℝ} (hr : 0 ≤ r)
    {p : Pt × Pt} (hp : p ∈ shapeD4) :
    chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] ≤ 6 * κ * r :=
  chi4_le hκ hc (dist_config4_le hr hp)

/-- The four points of a shape depend measurably on the shape. -/
theorem measurable_shape4 :
    Measurable fun p : Pt × Pt => (![(0, 0), (1, 0), p.1, p.2] : Fin 4 → Pt) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact measurable_const
  · exact measurable_const
  · exact measurable_fst
  · exact measurable_snd

end WP_T8

variable {κ c : ℝ}

-- The frozen statement keeps the hypotheses `hκ`, `hκ1`, `hc`; the proof does not use them.
set_option linter.unusedVariables false in
/-- The group term of four plane points is nonnegative (Lemma 8.37 through
`NearData.groupTerm_nonneg`). -/
theorem chi4_nonneg (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (x : Fin 4 → Pt) :
    0 ≤ chi4 κ c x := by
  rw [chi4_eq_groupTerm]
  exact groupTerm_nonneg_of_mem κ c (fun u v => BHHBounds.euclidDist_symm (x u) (x v))
    (WP_T8.univ_mem_groups x)

/-- `W` is nonnegative. -/
theorem W_def_nonneg (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) : 0 ≤ W_def κ c := by
  unfold W_def
  refine mul_nonneg (by positivity) (integral_nonneg fun p => ?_)
  refine setIntegral_nonneg measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  exact mul_nonneg (mul_nonneg (pow_nonneg hr0.le 5) (chi4_nonneg hκ hκ1 hc _))
    (Real.exp_pos _).le

/-- The group term is a measurable function of the four points. -/
theorem measurable_chi4 (κ c : ℝ) : Measurable (chi4 κ c) := by
  have hd : Measurable fun x : Fin 4 → Pt => fun i j : Fin 4 => euclidDist (x i) (x j) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have hc : Continuous fun x : Fin 4 → Pt => euclidDist (x i) (x j) := by
      unfold BHHBounds.euclidDist BHHBounds.sqDist
      fun_prop
    exact hc.measurable
  exact (measurable_groupTerm κ c (Finset.univ : Finset (Fin 4))).comp hd

namespace WP_T8

/-- The size integrand of `W_def`, jointly measurable in the shape and the size. -/
theorem measurable_W_integrand (κ c : ℝ) :
    Measurable fun q : (Pt × Pt) × ℝ => q.2 ^ 5 *
      chi4 κ c ![(0, 0), (q.2, 0), q.2 • q.1.1, q.2 • q.1.2] *
        Real.exp (-(q.2 ^ 2 * U4 ![(0, 0), (1, 0), q.1.1, q.1.2])) := by
  have h1 : Measurable fun q : (Pt × Pt) × ℝ =>
      chi4 κ c ![(0, 0), (q.2, 0), q.2 • q.1.1, q.2 • q.1.2] :=
    (measurable_chi4 κ c).comp (measurable_config4.comp measurable_swap)
  have h2 : Measurable fun q : (Pt × Pt) × ℝ => U4 ![(0, 0), (1, 0), q.1.1, q.1.2] :=
    measurable_U4.comp (measurable_shape4.comp measurable_fst)
  exact ((measurable_snd.pow_const 5).mul h1).mul
    (Real.measurable_exp.comp ((measurable_snd.pow_const 2).mul h2).neg)

/-- The bound `r⁵ χ₄ e^{-r²U₄} ≤ 6κ r⁶ e^{-r²U}` for `r > 0`, a shape of `𝒟₄` and `U ≤ U₄`. -/
theorem norm_W_integrand_le (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {p : Pt × Pt}
    (hp : p ∈ shapeD4) {U : ℝ} (hU : U ≤ U4 ![(0, 0), (1, 0), p.1, p.2]) {r : ℝ} (hr : 0 < r) :
    ‖r ^ 5 * chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))‖ ≤
      6 * κ * (r ^ 6 * Real.exp (-(r ^ 2 * U))) := by
  have h0 := chi4_nonneg hκ hκ1 hc ![(0, 0), (r, 0), r • p.1, r • p.2]
  have h1 := chi4_config4_le hκ.le hc.le hr.le hp
  have he : Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) ≤ Real.exp (-(r ^ 2 * U)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])
  have hpos : 0 ≤ r ^ 5 * chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
      Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  have hr5 : 0 ≤ r ^ 5 := by positivity
  have hE : 0 ≤ Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := by positivity
  calc r ^ 5 * chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))
      ≤ r ^ 5 * (6 * κ * r) * Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := by
        gcongr
    _ ≤ r ^ 5 * (6 * κ * r) * Real.exp (-(r ^ 2 * U)) := by
        have : 0 ≤ r ^ 5 * (6 * κ * r) := by positivity
        gcongr
    _ = 6 * κ * (r ^ 6 * Real.exp (-(r ^ 2 * U))) := by ring

end WP_T8

/-- For every shape of `𝒟₄` the size integrand of `W_def` is integrable on `(0, ∞)`. -/
theorem integrableOn_W_size (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {p : Pt × Pt}
    (hp : p ∈ shapeD4) :
    IntegrableOn (fun r : ℝ => r ^ 5 * chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
      Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))) (Ioi 0) := by
  have hU : 0 < U4 ![(0, 0), (1, 0), p.1, p.2] := lt_of_lt_of_le Real.pi_pos (pi_le_U4 p)
  have hg := ((integrable_pow_mul_exp_neg_sq 6 hU).const_mul (6 * κ)).integrableOn
    (s := Ioi (0 : ℝ))
  refine hg.mono' ?_ ?_
  · exact ((WP_T8.measurable_W_integrand κ c).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact WP_T8.norm_W_integrand_le hκ hκ1 hc hp le_rfl hr

/-- The shape integrand of `W_def` is integrable on `𝒟₄`. -/
theorem integrableOn_W_shape (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    IntegrableOn (fun p : Pt × Pt => ∫ r in Ioi (0 : ℝ),
      r ^ 5 * chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))) shapeD4 := by
  have hfin : volume shapeD4 ≠ ∞ := by
    have hsub : shapeD4 ⊆ cdisk ((0, 0) : Pt) 1 ×ˢ cdisk ((0, 0) : Pt) 1 :=
      fun p hp => ⟨hp.1, hp.2.2.1⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volume_eq_prod Pt Pt, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_cdisk_ne_top _ _) (volume_cdisk_ne_top _ _)
  have hmeas : StronglyMeasurable fun p : Pt × Pt => ∫ r in Ioi (0 : ℝ),
      r ^ 5 * chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) :=
    (WP_T8.measurable_W_integrand κ c).stronglyMeasurable.integral_prod_right'
  refine Measure.integrableOn_of_bounded hfin hmeas.aestronglyMeasurable
    (M := ∫ r in Ioi (0 : ℝ), 6 * κ * (r ^ 6 * Real.exp (-(r ^ 2 * Real.pi)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_shapeD4] with p hp
  refine norm_integral_le_of_norm_le
    ((integrable_pow_mul_exp_neg_sq 6 Real.pi_pos).const_mul (6 * κ)).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact WP_T8.norm_W_integrand_le hκ hκ1 hc hp (pi_le_U4 p) hr

/-- Shapes with two equal distances form a null set (verify_math.md Section 5.2: circles and
lines in one point for the other fixed, then Fubini). -/
theorem volume_not_distinct6 :
    volume {p : Pt × Pt | ¬ Distinct6 ![(0, 0), (1, 0), p.1, p.2]} = 0 :=
  ae_iff.mp ae_distinct6_shape

/-- Off the null set, `chi4` does not depend on the order of the four points; Lemma 8.46
(`lem:sym4`) for `W_def` holds in this almost-everywhere form. -/
theorem chi4_comp_perm (x : Fin 4 → Pt) (hx : Distinct6 x) (σ : Equiv.Perm (Fin 4)) :
    chi4 κ c (x ∘ σ) = chi4 κ c x := by
  rw [chi4_eq_groupTerm, chi4_eq_groupTerm]
  have h := groupTerm_comp_perm κ c (d := fun i j => euclidDist (x i) (x j)) σ
    (G := Finset.univ) fun y _ a b ha hb hab => ties_of_Distinct6 hx (σ y) a b ha hb hab
  rw [Finset.map_univ_equiv] at h
  exact h

end TSPConstant
