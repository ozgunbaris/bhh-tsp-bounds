/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Statements
import TSPConstant.Upper.EdgeBound.Mixture

/-!
# The laws of gaps and heights given their classes and sub-classes

Helper module of `TSPConstant/Upper/EdgeBound.lean` (WP-U1), Section 9.2 of the paper
(`paper:3103-3155`).

* `integrable_sq_gapLaw`, `memLp_id_cond_gapLaw`: the exponential law of a gap and its
  conditional laws have finite second moments.
* `gapClassLaw_eq_sum`: the law of a gap given its class is the mixture of its laws given the
  sub-classes, with the weights `ω_{a,i}`.
* `hSubSet`: the `m` height sub-classes of a height class, intervals of equal length;
  `iUnion_hSubSet`, `hSubSet_disjoint`: they partition the class.
* `heightClassLaw_eq_cond`, `heightClassLaw_eq_sum`: the law of a height given its class is
  uniform on the class and the uniform mixture of the laws given its sub-classes.
* `cond_Ico_moments`, `hSubSet_moments`: mean and variance of a uniform law on an interval, in
  particular the midpoint `c_{b,u}` and the variance `τ_b²` of a height sub-class.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstant

namespace WP_U1

/-! ## The law of a gap -/

theorem isProbabilityMeasure_gapLaw (G : StripGrid) : IsProbabilityMeasure G.gapLaw :=
  isProbabilityMeasure_expMeasure G.h_pos

/-- The exponential law of a gap has a finite second moment. -/
theorem integrable_sq_gapLaw (G : StripGrid) : Integrable (fun x : ℝ => x ^ 2) G.gapLaw := by
  have hh := G.h_pos
  unfold StripGrid.gapLaw expMeasure gammaMeasure
  rw [integrable_withDensity_iff
    (show Measurable (gammaPDF 1 G.h) from (measurable_gammaPDFReal 1 G.h).ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  have hfun : (fun x : ℝ => x ^ 2 * (gammaPDF 1 G.h x).toReal) =
      (Ici 0).indicator (fun x => G.h * (x ^ 2 * Real.exp (-(G.h * x)))) := by
    funext x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hh x)]
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), gammaPDFReal, ite_eq_left hx, Real.rpow_one,
        Real.Gamma_one, sub_self, Real.rpow_zero, div_one, mul_one]
      ring
    · rw [Set.indicator_of_notMem (fun h => hx (Set.mem_Ici.mp h)), gammaPDFReal, ite_eq_right hx,
        mul_zero]
  rw [hfun, integrable_indicator_iff measurableSet_Ici]
  refine Integrable.const_mul ?_ G.h
  change IntegrableOn (fun x => x ^ 2 * Real.exp (-(G.h * x))) (Ici 0) volume
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := G.h) (by norm_num)
    one_pos hh).congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_two, Real.rpow_one, neg_mul]

theorem memLp_id_gapLaw (G : StripGrid) : MemLp id 2 G.gapLaw :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_sq_gapLaw G)

theorem memLp_id_cond_gapLaw (G : StripGrid) {A : Set ℝ} (hA0 : G.gapLaw A ≠ 0) :
    MemLp id 2 (cond G.gapLaw A) :=
  ((memLp_id_gapLaw G).restrict A).smul_measure (ENNReal.inv_ne_top.mpr hA0)

theorem variance_cond_gapLaw {G : StripGrid} (S : SubGrid G) (a : Fin G.Ng)
    (i : Fin (S.nSub a)) : Var[id; cond G.gapLaw (S.subSet a i)] = S.subVar a i :=
  variance_eq_integral measurable_id.aemeasurable

/-- The law of a gap given its class is the mixture of its laws given the sub-classes, with the
weights `ω_{a,i}`. -/
theorem gapClassLaw_eq_sum {G : StripGrid} (S : SubGrid G) (a : Fin G.Ng) :
    G.gapClassLaw a = ∑ i, G.gapClassLaw a (S.subSet a i) • cond G.gapLaw (S.subSet a i) := by
  have := isProbabilityMeasure_gapLaw G
  exact cond_eq_sum_smul_cond G.gapLaw (measure_ne_top _ _) (S.subSet a) (S.subSet_measurable a)
    (S.subSet_disjoint a) (S.subSet_union a)

/-! ## The law of a height -/

/-- The height sub-class `(b, u)`: the `u`-th of the `m` intervals of equal length into which the
height class `b` is cut. -/
noncomputable def hSubSet {G : StripGrid} (S : SubGrid G) (b : Fin G.Ny) (u : Fin S.m) : Set ℝ :=
  Ico (G.t b.castSucc + (u : ℝ) * (G.t b.succ - G.t b.castSucc) / S.m)
    (G.t b.castSucc + ((u : ℝ) + 1) * (G.t b.succ - G.t b.castSucc) / S.m)

theorem heightClass_width_pos (G : StripGrid) (b : Fin G.Ny) :
    0 < G.t b.succ - G.t b.castSucc :=
  sub_pos.mpr (G.t_strictMono Fin.castSucc_lt_succ)

theorem hSubSet_lt {G : StripGrid} (S : SubGrid G) (b : Fin G.Ny) (u : Fin S.m) :
    G.t b.castSucc + (u : ℝ) * (G.t b.succ - G.t b.castSucc) / S.m <
      G.t b.castSucc + ((u : ℝ) + 1) * (G.t b.succ - G.t b.castSucc) / S.m := by
  have hℓ := heightClass_width_pos G b
  have hm : (0 : ℝ) < S.m := Nat.cast_pos.mpr S.m_pos
  have h1 : ((u : ℝ) + 1) * (G.t b.succ - G.t b.castSucc) / S.m -
      (u : ℝ) * (G.t b.succ - G.t b.castSucc) / S.m = (G.t b.succ - G.t b.castSucc) / S.m := by
    ring
  have h2 : 0 < (G.t b.succ - G.t b.castSucc) / S.m := div_pos hℓ hm
  linarith

theorem iUnion_hSubSet {G : StripGrid} (S : SubGrid G) (b : Fin G.Ny) :
    (⋃ u, hSubSet S b u) = G.heightSet b := by
  have hℓ := heightClass_width_pos G b
  have hm : (0 : ℝ) < S.m := Nat.cast_pos.mpr S.m_pos
  ext y
  simp only [Set.mem_iUnion, hSubSet, StripGrid.heightSet, Set.mem_Ico]
  constructor
  · rintro ⟨u, h1, h2⟩
    have hu : (u : ℝ) + 1 ≤ S.m := by exact_mod_cast u.isLt
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    have e1 : 0 ≤ (u : ℝ) * (G.t b.succ - G.t b.castSucc) / S.m :=
      div_nonneg (mul_nonneg hu0 hℓ.le) hm.le
    have e2 : ((u : ℝ) + 1) * (G.t b.succ - G.t b.castSucc) / S.m ≤
        G.t b.succ - G.t b.castSucc := by
      rw [div_le_iff₀ hm]
      nlinarith
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    set ℓ := G.t b.succ - G.t b.castSucc with hℓ_def
    set z := (y - G.t b.castSucc) * S.m / ℓ with hz_def
    have hz0 : 0 ≤ z := div_nonneg (mul_nonneg (by linarith) hm.le) hℓ.le
    have hzm : z < S.m := by
      rw [hz_def, div_lt_iff₀ hℓ]
      nlinarith
    have hzl : z * ℓ / S.m = y - G.t b.castSucc := by
      rw [hz_def]
      field_simp
    have hlo : G.t b.castSucc + (⌊z⌋₊ : ℝ) * ℓ / S.m ≤ y := by
      have : (⌊z⌋₊ : ℝ) * ℓ / S.m ≤ z * ℓ / S.m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.floor_le hz0) hℓ.le) hm.le
      linarith
    have hhi : y < G.t b.castSucc + ((⌊z⌋₊ : ℝ) + 1) * ℓ / S.m := by
      have : z * ℓ / S.m < ((⌊z⌋₊ : ℝ) + 1) * ℓ / S.m :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one z) hℓ) hm
      linarith
    exact ⟨⟨⌊z⌋₊, (Nat.floor_lt hz0).mpr hzm⟩, hlo, hhi⟩

theorem hSubSet_disjoint {G : StripGrid} (S : SubGrid G) (b : Fin G.Ny) :
    Pairwise fun u v => Disjoint (hSubSet S b u) (hSubSet S b v) := by
  have hℓ := heightClass_width_pos G b
  have hm : (0 : ℝ) < S.m := Nat.cast_pos.mpr S.m_pos
  have hordered : ∀ u v : Fin S.m, u < v → Disjoint (hSubSet S b u) (hSubSet S b v) := by
    intro u v huv
    have huv' : (u : ℕ) + 1 ≤ (v : ℕ) := huv
    have huv'' : (u : ℝ) + 1 ≤ v := by exact_mod_cast huv'
    rw [hSubSet, hSubSet, Set.Ico_disjoint_Ico]
    refine (min_le_left _ _).trans (le_trans ?_ (le_max_right _ _))
    have : ((u : ℝ) + 1) * (G.t b.succ - G.t b.castSucc) / S.m ≤
        (v : ℝ) * (G.t b.succ - G.t b.castSucc) / S.m :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right huv'' hℓ.le) hm.le
    linarith
  intro u v huv
  rcases lt_or_gt_of_ne huv with h | h
  · exact hordered u v h
  · exact (hordered v u h).symm

/-- The law of a height given its class is uniform on the class. -/
theorem heightClassLaw_eq_cond (G : StripGrid) (b : Fin G.Ny) :
    G.heightClassLaw b = cond volume (G.heightSet b) := by
  have hsub : G.heightSet b ⊆ Ico 0 G.h := by
    intro y hy
    simp only [StripGrid.heightSet, Set.mem_Ico] at hy ⊢
    have h0 : G.t 0 ≤ G.t b.castSucc := G.t_strictMono.monotone (Fin.zero_le _)
    have h1 : G.t b.succ ≤ G.t (Fin.last G.Ny) := G.t_strictMono.monotone (Fin.le_last _)
    rw [G.t_first] at h0
    rw [G.t_last] at h1
    constructor <;> linarith [hy.1, hy.2]
  unfold StripGrid.heightClassLaw StripGrid.heightLaw
  rw [cond_cond_eq_cond_inter' measurableSet_Ico
    (by unfold StripGrid.heightSet; exact measurableSet_Ico)
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top), Set.inter_eq_right.mpr hsub]

theorem heightClassLaw_hSubSet {G : StripGrid} (S : SubGrid G) (b : Fin G.Ny) (u : Fin S.m) :
    G.heightClassLaw b (hSubSet S b u) = ENNReal.ofReal (1 / S.m) := by
  have hℓ := heightClass_width_pos G b
  have hm : (0 : ℝ) < S.m := Nat.cast_pos.mpr S.m_pos
  have hsub : hSubSet S b u ⊆ G.heightSet b := by
    rw [← iUnion_hSubSet S b]
    exact Set.subset_iUnion (hSubSet S b) u
  rw [heightClassLaw_eq_cond, cond_apply (by unfold StripGrid.heightSet; exact measurableSet_Ico),
    Set.inter_eq_right.mpr hsub, StripGrid.heightSet, hSubSet, Real.volume_Ico, Real.volume_Ico,
    ← ENNReal.ofReal_inv_of_pos hℓ, ← ENNReal.ofReal_mul (inv_nonneg.mpr hℓ.le)]
  congr 1
  field_simp
  ring

/-- The law of a height given its class is the uniform mixture of the laws given the `m`
sub-classes. -/
theorem heightClassLaw_eq_sum {G : StripGrid} (S : SubGrid G) (b : Fin G.Ny) :
    G.heightClassLaw b = ∑ u, ENNReal.ofReal (1 / S.m) • cond volume (hSubSet S b u) := by
  have h := cond_eq_sum_smul_cond volume (s := G.heightSet b)
    (by unfold StripGrid.heightSet; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    (hSubSet S b) (fun u => measurableSet_Ico) (hSubSet_disjoint S b) (iUnion_hSubSet S b)
  rw [← heightClassLaw_eq_cond] at h
  exact h.trans (Finset.sum_congr rfl fun u _ => by rw [heightClassLaw_hSubSet])

/-- Mean `(α + β) / 2` and variance `(β - α)² / 12` of the uniform law on `[α, β)`. -/
theorem cond_Ico_moments {α β : ℝ} (h : α < β) :
    IsProbabilityMeasure (cond volume (Ico α β)) ∧ MemLp id 2 (cond volume (Ico α β)) ∧
      ∫ y, y ∂(cond volume (Ico α β)) = (α + β) / 2 ∧
      Var[id; cond volume (Ico α β)] = (β - α) ^ 2 / 12 := by
  have hpos : 0 < β - α := sub_pos.mpr h
  have hne : β - α ≠ 0 := hpos.ne'
  have hvol : volume (Ico α β) = ENNReal.ofReal (β - α) := Real.volume_Ico
  have hne0 : volume (Ico α β) ≠ 0 := by
    rw [hvol]
    exact ENNReal.ofReal_ne_zero_iff.mpr hpos
  have hnetop : volume (Ico α β) ≠ ∞ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  have hP : IsProbabilityMeasure (cond volume (Ico α β)) :=
    cond_isProbabilityMeasure_of_finite hne0 hnetop
  have hint : ∀ f : ℝ → ℝ,
      ∫ y, f y ∂(cond volume (Ico α β)) = (β - α)⁻¹ * ∫ y in α..β, f y := by
    intro f
    rw [ProbabilityTheory.cond, integral_smul_measure, hvol, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hpos.le, smul_eq_mul, intervalIntegral.integral_of_le h.le,
      integral_Ico_eq_integral_Ioc]
  have hmean : ∫ y, y ∂(cond volume (Ico α β)) = (α + β) / 2 := by
    rw [hint, integral_id]
    field_simp
    ring
  refine ⟨hP, ?_, hmean, ?_⟩
  · refine memLp_of_bounded (a := α) (b := β) ?_ aestronglyMeasurable_id 2
    filter_upwards [ae_cond_mem measurableSet_Ico] with y hy
    exact ⟨hy.1, hy.2.le⟩
  · rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq]
    rw [hmean, hint]
    have hc := intervalIntegral.integral_comp_sub_right (a := α) (b := β) (fun y : ℝ => y ^ 2)
      ((α + β) / 2)
    rw [hc, integral_pow]
    field_simp
    ring

/-- Mean `c_{b,u}` and variance `τ_b²` of the law of a height given its sub-class. -/
theorem hSubSet_moments {G : StripGrid} (S : SubGrid G) (c : Fin G.Ny) (u : Fin S.m) :
    IsProbabilityMeasure (cond volume (hSubSet S c u)) ∧
      MemLp id 2 (cond volume (hSubSet S c u)) ∧
      ∫ y, y ∂(cond volume (hSubSet S c u)) = S.hSubMid c u ∧
      Var[id; cond volume (hSubSet S c u)] = S.hSubVar c := by
  obtain ⟨h1, h2, h3, h4⟩ := cond_Ico_moments (hSubSet_lt S c u)
  have hm : (S.m : ℝ) ≠ 0 := (Nat.cast_pos.mpr S.m_pos).ne'
  refine ⟨h1, h2, h3.trans ?_, h4.trans ?_⟩
  · unfold SubGrid.hSubMid
    field_simp
    ring
  · unfold SubGrid.hSubVar
    field_simp
    ring

end WP_U1

end TSPConstant
