/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.EdgeBound.Classes

/-!
# Moments of truncated exponential laws and the class laws

Helper module of `TSPConstant/Upper/EdgeBound.lean` (WP-U1): Lemma 9.3 (`ub:lem:moments`,
`paper:3157-3175`) and the class probabilities of Section 9.2 (`paper:3126-3147`), for the tables
of the certificate (`Upper/TablesSound`, WP-U5).

* `moments_Ico`, `moments_Ici`: Lemma 9.3. The exponential law of rate `h` restricted to
  `[q, q')` has mass `s_q - s_{q'}`, mean `q + 1/h - d s_{q'}/(s_q - s_{q'})` and variance
  `1/h² - d² s_q s_{q'}/(s_q - s_{q'})²`, where `d = q' - q`, `s_q = e^{-hq}`; restricted to
  `[q, ∞)` it has mass `s_q`, mean `q + 1/h` and variance `1/h²`.
* `pGap_eq`, `pHeight_eq`, `omega_eq`, `classMean_eq`, `classVar_eq`: the class laws
  `p_a = e^{-h q_a} - e^{-h q_{a+1}}`, `π_b = (t_{b+1} - t_b)/h`, `ω_{a,i} = P(G ∈ (a,i))/p_a`
  and the class moments.
* `iUnion_gapSet`, `gapSet_disjoint`: the gap classes partition `[0, ∞)`; `sum_pGap`,
  `sum_pHeight`, `sum_omega`: the class probabilities and the sub-class weights sum to `1`;
  `pGap_pos`: every gap class has positive probability.
* `survSet_eq_Ico`, `survSet_eq_Ici`: a sub-class described by survival levels
  `s' < e^{-hx} ≤ s` (the form of `Represents`, `Upper/CertSound`) is the interval
  `[-log s / h, -log s' / h)`, or `[-log s / h, ∞)` when `s' = 0`; `moments_surv`,
  `moments_surv_zero`: Lemma 9.3 for such sub-classes.
* The part of Lemma 9.4 (`ub:lem:U1`) that Section 9.3 applies to the classes
  (paper:3215-3217), for the strip model of WP-U3 and the tables of WP-U5 (added by FIX2b,
  review of WP-U1, finding 2): the law of a height and the class laws are probability measures
  (`isProbabilityMeasure_heightLaw`, `isProbabilityMeasure_gapClassLaw`,
  `isProbabilityMeasure_heightClassLaw`; theorems, because instances on frozen objects belong to
  WP0), `gapLaw_Ici_zero`, the height classes partition `[0, h)` (`heightSet_disjoint`,
  `iUnion_heightSet`), and the law of a gap and the law of a height are the mixtures
  `∑_a p_a · (class law)` and `∑_b π_b · (class law)` (`gapLaw_eq_sum`, `heightLaw_eq_sum`), the
  forms that O'Keefe's strip bound uses as `exp1Measure_eq_avg_bins` and
  `unifHMeasure_eq_avg_bins`. With `pi_eq_sum_smul_pi` they write `k` independent gaps or heights
  as a mixture of products of class laws (the two examples at the end of the file).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TSPConstant

namespace WP_U1

/-! ## Antiderivatives of `x ^ j h e^{-hx}` -/

theorem hasDerivAt_exp_neg_mul (h x : ℝ) :
    HasDerivAt (fun y => Real.exp (-(h * y))) (-(h * Real.exp (-(h * x)))) x :=
  ((hasDerivAt_id' x).const_mul h).fun_neg.exp.congr_deriv (by ring)

theorem hasDerivAt_mom0 (h x : ℝ) :
    HasDerivAt (fun y => -Real.exp (-(h * y))) (h * Real.exp (-(h * x))) x :=
  (hasDerivAt_exp_neg_mul h x).fun_neg.congr_deriv (neg_neg _)

theorem hasDerivAt_mom1 {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => -((y + 1 / h) * Real.exp (-(h * y))))
      (x * (h * Real.exp (-(h * x)))) x := by
  have h1 : HasDerivAt (fun y => y + 1 / h) 1 x := (hasDerivAt_id' x).add_const _
  refine (h1.fun_mul (hasDerivAt_exp_neg_mul h x)).fun_neg.congr_deriv ?_
  field_simp
  ring

theorem hasDerivAt_mom2 {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => -((y ^ 2 + 2 * y / h + 2 / h ^ 2) * Real.exp (-(h * y))))
      (x ^ 2 * (h * Real.exp (-(h * x)))) x := by
  have hd : ((2 : ℕ) : ℝ) * x ^ (2 - 1) + 2 * 1 / h = 2 * x + 2 / h := by norm_num
  have h1 : HasDerivAt (fun y => y ^ 2 + 2 * y / h + 2 / h ^ 2) (2 * x + 2 / h) x :=
    (((hasDerivAt_pow 2 x).fun_add (((hasDerivAt_id' x).const_mul 2).div_const h)).add_const
      (2 / h ^ 2)).congr_deriv hd
  refine (h1.fun_mul (hasDerivAt_exp_neg_mul h x)).fun_neg.congr_deriv ?_
  field_simp
  ring

theorem tendsto_pow_mul_exp_neg_mul {h : ℝ} (hh : 0 < h) (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-(h * x))) atTop (𝓝 0) := by
  have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) h hh
  simpa [Real.rpow_natCast, neg_mul] using this

theorem integrableOn_pow_mul_exp {h : ℝ} (hh : 0 < h) (n : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn (fun x : ℝ => x ^ n * (h * Real.exp (-(h * x)))) (Ioi q) := by
  have hn : (-1 : ℝ) < n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := h) hn one_pos hh
  have h1 : IntegrableOn (fun x : ℝ => h * (x ^ (n : ℝ) * Real.exp (-h * x ^ (1 : ℝ)))) (Ioi q) :=
    (h0.mono_set (Ioi_subset_Ioi hq)).const_mul h
  refine IntegrableOn.congr_fun h1 (fun x _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast, Real.rpow_one, neg_mul]
  ring

/-- `∫_{[q, q')} x ^ j h e^{-hx} dx` for `j = 0, 1, 2`. -/
theorem setIntegral_Ico_mom {h : ℝ} (hh : h ≠ 0) {q q' : ℝ} (hqq : q ≤ q') :
    ∫ x in Ico q q', h * Real.exp (-(h * x)) = Real.exp (-(h * q)) - Real.exp (-(h * q')) ∧
    ∫ x in Ico q q', x * (h * Real.exp (-(h * x))) =
      (q + 1 / h) * Real.exp (-(h * q)) - (q' + 1 / h) * Real.exp (-(h * q')) ∧
    ∫ x in Ico q q', x ^ 2 * (h * Real.exp (-(h * x))) =
      (q ^ 2 + 2 * q / h + 2 / h ^ 2) * Real.exp (-(h * q)) -
        (q' ^ 2 + 2 * q' / h + 2 / h ^ 2) * Real.exp (-(h * q')) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hqq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_mom0 h x)
        ((by fun_prop : Continuous fun x => h * Real.exp (-(h * x))).intervalIntegrable _ _)]
    ring
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hqq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_mom1 hh x)
        ((by fun_prop : Continuous fun x => x * (h * Real.exp (-(h * x)))).intervalIntegrable
          _ _)]
    ring
  · rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hqq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_mom2 hh x)
        ((by fun_prop : Continuous fun x => x ^ 2 * (h * Real.exp (-(h * x)))).intervalIntegrable
          _ _)]
    ring

/-- `∫_{(q, ∞)} x ^ j h e^{-hx} dx` for `j = 0, 1, 2`. -/
theorem setIntegral_Ioi_mom {h : ℝ} (hh : 0 < h) {q : ℝ} (hq : 0 ≤ q) :
    ∫ x in Ioi q, h * Real.exp (-(h * x)) = Real.exp (-(h * q)) ∧
    ∫ x in Ioi q, x * (h * Real.exp (-(h * x))) = (q + 1 / h) * Real.exp (-(h * q)) ∧
    ∫ x in Ioi q, x ^ 2 * (h * Real.exp (-(h * x))) =
      (q ^ 2 + 2 * q / h + 2 / h ^ 2) * Real.exp (-(h * q)) := by
  have t0 := tendsto_pow_mul_exp_neg_mul hh 0
  have t1 := tendsto_pow_mul_exp_neg_mul hh 1
  have t2 := tendsto_pow_mul_exp_neg_mul hh 2
  have i0 := integrableOn_pow_mul_exp hh 0 hq
  have i1 := integrableOn_pow_mul_exp hh 1 hq
  have i2 := integrableOn_pow_mul_exp hh 2 hq
  simp only [pow_zero, one_mul, pow_one] at t0 t1 i0 i1
  refine ⟨?_, ?_, ?_⟩
  · have hlim : Tendsto (fun y : ℝ => -Real.exp (-(h * y))) atTop (𝓝 0) := by
      simpa using t0.neg
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous _).continuousWithinAt
      (fun x _ => hasDerivAt_mom0 h x) i0 hlim]
    ring
  · have hlim : Tendsto (fun y : ℝ => -((y + 1 / h) * Real.exp (-(h * y)))) atTop (𝓝 0) := by
      have := (t1.add (t0.const_mul (1 / h))).neg
      simp only [mul_zero, add_zero, neg_zero] at this
      exact this.congr fun y => by ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous _).continuousWithinAt
      (fun x _ => hasDerivAt_mom1 hh.ne' x) i1 hlim]
    ring
  · have hlim : Tendsto (fun y : ℝ => -((y ^ 2 + 2 * y / h + 2 / h ^ 2) * Real.exp (-(h * y))))
        atTop (𝓝 0) := by
      have := ((t2.add (t1.const_mul (2 / h))).add (t0.const_mul (2 / h ^ 2))).neg
      simp only [mul_zero, add_zero, neg_zero] at this
      exact this.congr fun y => by ring
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop : Continuous _).continuousWithinAt
      (fun x _ => hasDerivAt_mom2 hh.ne' x) i2 hlim]
    ring

/-! ## Integrals under the law of a gap -/

theorem setIntegral_gapLaw (G : StripGrid) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ici 0)
    (g : ℝ → ℝ) : ∫ x in A, g x ∂G.gapLaw = ∫ x in A, g x * (G.h * Real.exp (-(G.h * x))) := by
  unfold StripGrid.gapLaw expMeasure gammaMeasure
  rw [restrict_withDensity hA, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (gammaPDF 1 G.h) from (measurable_gammaPDFReal 1 G.h).ennreal_ofReal)
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun hA fun x hx => ?_
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos G.h_pos x), gammaPDFReal,
    ite_eq_left (Set.mem_Ici.mp (hA0 hx)), Real.rpow_one, Real.Gamma_one, sub_self,
    Real.rpow_zero, div_one, mul_one, smul_eq_mul]
  ring

theorem measureReal_gapLaw (G : StripGrid) {A : Set ℝ} (hA : MeasurableSet A)
    (hA0 : A ⊆ Ici 0) : G.gapLaw.real A = ∫ x in A, G.h * Real.exp (-(G.h * x)) := by
  have h := setIntegral_gapLaw G hA hA0 (fun _ => 1)
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  exact setIntegral_congr_fun hA fun x _ => one_mul _

theorem integral_cond_gapLaw (G : StripGrid) {A : Set ℝ} (hA : MeasurableSet A)
    (hA0 : A ⊆ Ici 0) (g : ℝ → ℝ) :
    ∫ x, g x ∂(cond G.gapLaw A) =
      (G.gapLaw.real A)⁻¹ * ∫ x in A, g x * (G.h * Real.exp (-(G.h * x))) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    smul_eq_mul, setIntegral_gapLaw G hA hA0]

/-- `∫ (x - E x)² = E x² - (E x)²` for a law with a finite second moment. -/
theorem integral_sq_sub_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    ∫ x, (x - ∫ y, y ∂μ) ^ 2 ∂μ = ∫ x, x ^ 2 ∂μ - (∫ y, y ∂μ) ^ 2 :=
  (variance_eq_integral measurable_id.aemeasurable).symm.trans (variance_eq_sub hμ)

/-! ## Lemma 9.3 -/

/-- Lemma 9.3 (`ub:lem:moments`) for `q' < ∞`: mass, mean and variance of the exponential law of
rate `h` on `[q, q')`, with `d = q' - q`, `s_q = e^{-hq}` and `s_{q'} = e^{-hq'}`. -/
theorem moments_Ico (G : StripGrid) {q q' : ℝ} (hq : 0 ≤ q) (hqq : q < q') :
    G.gapLaw.real (Ico q q') = Real.exp (-(G.h * q)) - Real.exp (-(G.h * q')) ∧
    ∫ x, x ∂(cond G.gapLaw (Ico q q')) =
      q + 1 / G.h - (q' - q) * Real.exp (-(G.h * q')) /
        (Real.exp (-(G.h * q)) - Real.exp (-(G.h * q'))) ∧
    ∫ x, (x - ∫ y, y ∂(cond G.gapLaw (Ico q q'))) ^ 2 ∂(cond G.gapLaw (Ico q q')) =
      1 / G.h ^ 2 - (q' - q) ^ 2 * Real.exp (-(G.h * q)) * Real.exp (-(G.h * q')) /
        (Real.exp (-(G.h * q)) - Real.exp (-(G.h * q'))) ^ 2 := by
  have hh : 0 < G.h := G.h_pos
  have hsub : Ico q q' ⊆ Ici 0 := fun x hx => le_trans hq hx.1
  obtain ⟨M0, M1, M2⟩ := setIntegral_Ico_mom hh.ne' hqq.le
  have hss : Real.exp (-(G.h * q')) < Real.exp (-(G.h * q)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hD : Real.exp (-(G.h * q)) - Real.exp (-(G.h * q')) ≠ 0 := (sub_pos.mpr hss).ne'
  have hmass : G.gapLaw.real (Ico q q') = Real.exp (-(G.h * q)) - Real.exp (-(G.h * q')) := by
    rw [measureReal_gapLaw G measurableSet_Ico hsub, M0]
  have hne : G.gapLaw (Ico q q') ≠ 0 := by
    intro h0
    have : G.gapLaw.real (Ico q q') = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    exact hD (hmass.symm.trans this)
  have := isProbabilityMeasure_gapLaw G
  have hP : IsProbabilityMeasure (cond G.gapLaw (Ico q q')) := cond_isProbabilityMeasure hne
  have hm1 : ∫ x, x ∂(cond G.gapLaw (Ico q q')) =
      (Real.exp (-(G.h * q)) - Real.exp (-(G.h * q')))⁻¹ *
        ((q + 1 / G.h) * Real.exp (-(G.h * q)) - (q' + 1 / G.h) * Real.exp (-(G.h * q'))) := by
    rw [integral_cond_gapLaw G measurableSet_Ico hsub, hmass, M1]
  have hm2 : ∫ x, x ^ 2 ∂(cond G.gapLaw (Ico q q')) =
      (Real.exp (-(G.h * q)) - Real.exp (-(G.h * q')))⁻¹ *
        ((q ^ 2 + 2 * q / G.h + 2 / G.h ^ 2) * Real.exp (-(G.h * q)) -
          (q' ^ 2 + 2 * q' / G.h + 2 / G.h ^ 2) * Real.exp (-(G.h * q'))) := by
    rw [integral_cond_gapLaw G measurableSet_Ico hsub, hmass, M2]
  refine ⟨hmass, ?_, ?_⟩
  · rw [hm1]
    field_simp
    ring
  · rw [integral_sq_sub_mean (memLp_id_cond_gapLaw G hne), hm2, hm1]
    field_simp
    ring

/-- Lemma 9.3 (`ub:lem:moments`) for `q' = ∞`: the exponential law of rate `h` on `[q, ∞)` has
mass `e^{-hq}`, mean `q + 1/h` and variance `1/h²`. -/
theorem moments_Ici (G : StripGrid) {q : ℝ} (hq : 0 ≤ q) :
    G.gapLaw.real (Ici q) = Real.exp (-(G.h * q)) ∧
    ∫ x, x ∂(cond G.gapLaw (Ici q)) = q + 1 / G.h ∧
    ∫ x, (x - ∫ y, y ∂(cond G.gapLaw (Ici q))) ^ 2 ∂(cond G.gapLaw (Ici q)) = 1 / G.h ^ 2 := by
  have hh : 0 < G.h := G.h_pos
  have hsub : Ici q ⊆ Ici 0 := fun x hx => le_trans hq hx
  obtain ⟨M0, M1, M2⟩ := setIntegral_Ioi_mom hh hq
  have hs : 0 < Real.exp (-(G.h * q)) := Real.exp_pos _
  have hIci : ∀ g : ℝ → ℝ, ∫ x in Ici q, g x = ∫ x in Ioi q, g x := fun g =>
    integral_Ici_eq_integral_Ioi
  have hmass : G.gapLaw.real (Ici q) = Real.exp (-(G.h * q)) := by
    rw [measureReal_gapLaw G measurableSet_Ici hsub, hIci, M0]
  have hne : G.gapLaw (Ici q) ≠ 0 := by
    intro h0
    have : G.gapLaw.real (Ici q) = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    exact hs.ne' (hmass.symm.trans this)
  have := isProbabilityMeasure_gapLaw G
  have hP : IsProbabilityMeasure (cond G.gapLaw (Ici q)) := cond_isProbabilityMeasure hne
  have hm1 : ∫ x, x ∂(cond G.gapLaw (Ici q)) =
      (Real.exp (-(G.h * q)))⁻¹ * ((q + 1 / G.h) * Real.exp (-(G.h * q))) := by
    rw [integral_cond_gapLaw G measurableSet_Ici hsub, hmass, hIci, M1]
  have hm2 : ∫ x, x ^ 2 ∂(cond G.gapLaw (Ici q)) =
      (Real.exp (-(G.h * q)))⁻¹ * ((q ^ 2 + 2 * q / G.h + 2 / G.h ^ 2) *
        Real.exp (-(G.h * q))) := by
    rw [integral_cond_gapLaw G measurableSet_Ici hsub, hmass, hIci, M2]
  refine ⟨hmass, ?_, ?_⟩
  · rw [hm1]
    field_simp
  · rw [integral_sq_sub_mean (memLp_id_cond_gapLaw G hne), hm2, hm1]
    field_simp
    ring

/-! ## The class laws -/

theorem q_nonneg (G : StripGrid) (a : Fin G.Ng) : 0 ≤ G.q a := by
  have h0 : (⟨0, G.Ng_pos⟩ : Fin G.Ng) ≤ a := Nat.zero_le a.val
  have := G.q_strictMono.monotone h0
  rwa [G.q_first] at this

theorem gapSet_of_lt (G : StripGrid) {a : Fin G.Ng} (ha : a.val + 1 < G.Ng) :
    G.gapSet a = Ico (G.q a) (G.q ⟨a.val + 1, ha⟩) := by
  rw [StripGrid.gapSet, dite_eq_left ha]

theorem gapSet_of_not_lt (G : StripGrid) {a : Fin G.Ng} (ha : ¬a.val + 1 < G.Ng) :
    G.gapSet a = Ici (G.q a) := by
  rw [StripGrid.gapSet, dite_eq_right ha]

theorem q_lt_q_succ (G : StripGrid) {a : Fin G.Ng} (ha : a.val + 1 < G.Ng) :
    G.q a < G.q ⟨a.val + 1, ha⟩ :=
  G.q_strictMono (show a.val < a.val + 1 from Nat.lt_succ_self _)

theorem measurableSet_gapSet (G : StripGrid) (a : Fin G.Ng) : MeasurableSet (G.gapSet a) := by
  by_cases ha : a.val + 1 < G.Ng
  · rw [gapSet_of_lt G ha]
    exact measurableSet_Ico
  · rw [gapSet_of_not_lt G ha]
    exact measurableSet_Ici

/-- The class law `p_a = e^{-h q_a} - e^{-h q_{a+1}}` of `paper:3132-3134`, with
`e^{-h q_{N_g}} = 0`. -/
theorem pGap_eq (G : StripGrid) (a : Fin G.Ng) :
    G.pGap a = if ha : a.val + 1 < G.Ng then
        Real.exp (-(G.h * G.q a)) - Real.exp (-(G.h * G.q ⟨a.val + 1, ha⟩))
      else Real.exp (-(G.h * G.q a)) := by
  rw [StripGrid.pGap, ← measureReal_def]
  split_ifs with ha
  · rw [gapSet_of_lt G ha]
    exact (moments_Ico G (q_nonneg G a) (q_lt_q_succ G ha)).1
  · rw [gapSet_of_not_lt G ha]
    exact (moments_Ici G (q_nonneg G a)).1

/-- The mean `μ̄_a` of a gap given its class (Lemma 9.3). -/
theorem classMean_eq (G : StripGrid) (a : Fin G.Ng) :
    G.classMean a = if ha : a.val + 1 < G.Ng then
        G.q a + 1 / G.h - (G.q ⟨a.val + 1, ha⟩ - G.q a) *
          Real.exp (-(G.h * G.q ⟨a.val + 1, ha⟩)) /
            (Real.exp (-(G.h * G.q a)) - Real.exp (-(G.h * G.q ⟨a.val + 1, ha⟩)))
      else G.q a + 1 / G.h := by
  rw [StripGrid.classMean, StripGrid.gapClassLaw]
  split_ifs with ha
  · rw [gapSet_of_lt G ha]
    exact (moments_Ico G (q_nonneg G a) (q_lt_q_succ G ha)).2.1
  · rw [gapSet_of_not_lt G ha]
    exact (moments_Ici G (q_nonneg G a)).2.1

/-- The variance `σ̄²_a` of a gap given its class (Lemma 9.3). -/
theorem classVar_eq (G : StripGrid) (a : Fin G.Ng) :
    G.classVar a = if ha : a.val + 1 < G.Ng then
        1 / G.h ^ 2 - (G.q ⟨a.val + 1, ha⟩ - G.q a) ^ 2 * Real.exp (-(G.h * G.q a)) *
          Real.exp (-(G.h * G.q ⟨a.val + 1, ha⟩)) /
            (Real.exp (-(G.h * G.q a)) - Real.exp (-(G.h * G.q ⟨a.val + 1, ha⟩))) ^ 2
      else 1 / G.h ^ 2 := by
  rw [StripGrid.classVar, StripGrid.classMean, StripGrid.gapClassLaw]
  split_ifs with ha
  · rw [gapSet_of_lt G ha]
    exact (moments_Ico G (q_nonneg G a) (q_lt_q_succ G ha)).2.2
  · rw [gapSet_of_not_lt G ha]
    exact (moments_Ici G (q_nonneg G a)).2.2

/-- The conditional probability `ω_{a,i}` of the gap sub-class `(a, i)` given the class `a`
(`paper:3141-3144`). -/
theorem omega_eq {G : StripGrid} (S : SubGrid G) (a : Fin G.Ng) (i : Fin (S.nSub a)) :
    S.omega a i = G.gapLaw.real (S.subSet a i) / G.pGap a := by
  have hsub : S.subSet a i ⊆ G.gapSet a := (S.subSet_union a) ▸ Set.subset_iUnion (S.subSet a) i
  rw [SubGrid.omega, StripGrid.gapClassLaw, StripGrid.pGap,
    cond_apply (measurableSet_gapSet G a), Set.inter_eq_right.mpr hsub, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  ring

theorem heightSet_subset (G : StripGrid) (b : Fin G.Ny) : G.heightSet b ⊆ Ico 0 G.h := by
  intro y hy
  simp only [StripGrid.heightSet, Set.mem_Ico] at hy ⊢
  have h0 : G.t 0 ≤ G.t b.castSucc := G.t_strictMono.monotone (Fin.zero_le _)
  have h1 : G.t b.succ ≤ G.t (Fin.last G.Ny) := G.t_strictMono.monotone (Fin.le_last _)
  rw [G.t_first] at h0
  rw [G.t_last] at h1
  constructor <;> linarith [hy.1, hy.2]

/-- The class law `π_b = (t_{b+1} - t_b)/h` of `paper:3132-3134`. -/
theorem pHeight_eq (G : StripGrid) (b : Fin G.Ny) :
    G.pHeight b = (G.t b.succ - G.t b.castSucc) / G.h := by
  have hh : 0 < G.h := G.h_pos
  have hℓ := heightClass_width_pos G b
  rw [StripGrid.pHeight, StripGrid.heightLaw, cond_apply measurableSet_Ico,
    Set.inter_eq_right.mpr (heightSet_subset G b), StripGrid.heightSet, Real.volume_Ico,
    Real.volume_Ico, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hℓ.le]
  field_simp
  ring

theorem sum_succ_sub_castSucc {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ b : Fin n, (f b.succ - f b.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc]
    have h := (ih fun i => f i.castSucc : ∑ b : Fin n, (f b.succ.castSucc - f b.castSucc.castSucc) =
      f (Fin.last n).castSucc - f (0 : Fin (n + 1)).castSucc)
    rw [h, Fin.succ_last, Fin.castSucc_zero]
    ring

/-- The height classes have total probability `1`. -/
theorem sum_pHeight (G : StripGrid) : ∑ b, G.pHeight b = 1 := by
  simp_rw [pHeight_eq, ← Finset.sum_div]
  rw [sum_succ_sub_castSucc G.t, G.t_last, G.t_first, sub_zero, div_self G.h_pos.ne']

/-! ## Sub-classes given by survival levels -/

/-- For `0 < s' < s ≤ 1`, the gaps with `s' < e^{-hx} ≤ s` form `[-log s / h, -log s' / h)`. -/
theorem survSet_eq_Ico {h s s' : ℝ} (hh : 0 < h) (hs' : 0 < s') (hss : s' < s) (hs1 : s ≤ 1) :
    {x : ℝ | 0 ≤ x ∧ s' < Real.exp (-(h * x)) ∧ Real.exp (-(h * x)) ≤ s} =
      Ico (-Real.log s / h) (-Real.log s' / h) := by
  have hs : 0 < s := hs'.trans hss
  have hlog : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  rw [← Real.le_log_iff_exp_le hs, ← Real.log_lt_iff_lt_exp hs', div_le_iff₀ hh,
    lt_div_iff₀ hh]
  constructor
  · rintro ⟨_, h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith, by linarith⟩
    nlinarith

/-- For `0 < s ≤ 1`, the gaps with `0 < e^{-hx} ≤ s` form `[-log s / h, ∞)`. -/
theorem survSet_eq_Ici {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (hs1 : s ≤ 1) :
    {x : ℝ | 0 ≤ x ∧ 0 < Real.exp (-(h * x)) ∧ Real.exp (-(h * x)) ≤ s} =
      Ici (-Real.log s / h) := by
  have hlog : Real.log s ≤ 0 := Real.log_nonpos hs.le hs1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  rw [← Real.le_log_iff_exp_le hs, div_le_iff₀ hh]
  constructor
  · rintro ⟨_, _, h2⟩
    linarith
  · intro h1
    refine ⟨?_, Real.exp_pos _, by linarith⟩
    nlinarith

/-! ## The gap classes partition `[0, ∞)` -/

theorem gapSet_subset_Ici (G : StripGrid) (a : Fin G.Ng) : G.gapSet a ⊆ Ici (G.q a) := by
  by_cases ha : a.val + 1 < G.Ng
  · rw [gapSet_of_lt G ha]
    exact Ico_subset_Ici_self
  · rw [gapSet_of_not_lt G ha]

theorem gapSet_subset_Iio (G : StripGrid) {a : Fin G.Ng} (ha : a.val + 1 < G.Ng) :
    G.gapSet a ⊆ Iio (G.q ⟨a.val + 1, ha⟩) := by
  rw [gapSet_of_lt G ha]
  exact Ico_subset_Iio_self

/-- The gap classes are pairwise disjoint. -/
theorem gapSet_disjoint (G : StripGrid) :
    Pairwise fun a b => Disjoint (G.gapSet a) (G.gapSet b) := by
  have hordered : ∀ a b : Fin G.Ng, a < b → Disjoint (G.gapSet a) (G.gapSet b) := by
    intro a b hab
    have hab' : a.val + 1 ≤ b.val := hab
    have ha : a.val + 1 < G.Ng := lt_of_le_of_lt hab' b.isLt
    have hle : G.q ⟨a.val + 1, ha⟩ ≤ G.q b :=
      G.q_strictMono.monotone (show (⟨a.val + 1, ha⟩ : Fin G.Ng) ≤ b from hab')
    refine Set.disjoint_left.mpr fun x hxa hxb => ?_
    have h1 : x < G.q ⟨a.val + 1, ha⟩ := gapSet_subset_Iio G ha hxa
    have h2 : G.q b ≤ x := gapSet_subset_Ici G b hxb
    linarith
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact hordered a b h
  · exact (hordered b a h).symm

/-- The gap classes cover `[0, ∞)`. -/
theorem iUnion_gapSet (G : StripGrid) : (⋃ a, G.gapSet a) = Ici 0 := by
  classical
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ici]
  constructor
  · rintro ⟨a, hx⟩
    exact le_trans (q_nonneg G a) (gapSet_subset_Ici G a hx)
  · intro hx
    let T := Finset.univ.filter fun a : Fin G.Ng => G.q a ≤ x
    have hT : T.Nonempty := ⟨⟨0, G.Ng_pos⟩, by simp [T, G.q_first, hx]⟩
    have haT : T.max' hT ∈ T := Finset.max'_mem T hT
    have hqa : G.q (T.max' hT) ≤ x := (Finset.mem_filter.mp haT).2
    refine ⟨T.max' hT, ?_⟩
    by_cases ha : (T.max' hT).val + 1 < G.Ng
    · rw [gapSet_of_lt G ha]
      refine ⟨hqa, ?_⟩
      by_contra hcon
      have hmem : (⟨(T.max' hT).val + 1, ha⟩ : Fin G.Ng) ∈ T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hcon⟩
      have h1 : (⟨(T.max' hT).val + 1, ha⟩ : Fin G.Ng) ≤ T.max' hT := Finset.le_max' T _ hmem
      have h2 : (T.max' hT).val + 1 ≤ (T.max' hT).val := h1
      omega
    · rw [gapSet_of_not_lt G ha]
      exact hqa

/-- Every gap class has positive probability. -/
theorem pGap_pos (G : StripGrid) (a : Fin G.Ng) : 0 < G.pGap a := by
  rw [pGap_eq]
  split_ifs with ha
  · have h1 := q_lt_q_succ G ha
    have h2 := G.h_pos
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  · exact Real.exp_pos _

theorem gapLaw_gapSet_ne_zero (G : StripGrid) (a : Fin G.Ng) : G.gapLaw (G.gapSet a) ≠ 0 := by
  intro h0
  have h := pGap_pos G a
  rw [StripGrid.pGap, h0, ENNReal.toReal_zero] at h
  exact lt_irrefl _ h

/-- The gap classes have total probability `1`. -/
theorem sum_pGap (G : StripGrid) : ∑ a, G.pGap a = 1 := by
  have := isProbabilityMeasure_gapLaw G
  have h : ∑ a, G.gapLaw (G.gapSet a) = G.gapLaw (Ici 0) := by
    rw [← iUnion_gapSet G, measure_iUnion (gapSet_disjoint G) (measurableSet_gapSet G),
      tsum_fintype]
  have h0 : G.gapLaw.real (Ici 0) = 1 := by
    rw [(moments_Ici G le_rfl).1, mul_zero, neg_zero, Real.exp_zero]
  unfold StripGrid.pGap
  rw [← ENNReal.toReal_sum fun a _ => measure_ne_top _ _, h, ← measureReal_def, h0]

/-- The weights `ω_{a,i}` of the sub-classes of a gap class sum to `1`. -/
theorem sum_omega {G : StripGrid} (S : SubGrid G) (a : Fin G.Ng) : ∑ i, S.omega a i = 1 := by
  have := isProbabilityMeasure_gapLaw G
  have hfin : IsFiniteMeasure (G.gapClassLaw a) := by
    unfold StripGrid.gapClassLaw
    infer_instance
  have h : ∑ i, G.gapClassLaw a (S.subSet a i) = G.gapClassLaw a (G.gapSet a) := by
    rw [← S.subSet_union a, measure_iUnion (S.subSet_disjoint a) (S.subSet_measurable a),
      tsum_fintype]
  unfold SubGrid.omega
  rw [← ENNReal.toReal_sum fun i _ => measure_ne_top _ _, h, StripGrid.gapClassLaw,
    cond_apply_self (gapLaw_gapSet_ne_zero G a) (measure_ne_top _ _), ENNReal.toReal_one]

/-- Lemma 9.3 for a sub-class given by survival levels `0 < s' < s ≤ 1` (the form of the
sub-classes in `Represents`): it is `[q, q')` with `q = -log s / h`, `q' = -log s' / h`, so its
mass is `s - s'` and its mean and variance are those of `moments_Ico`. -/
theorem moments_surv (G : StripGrid) {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (hs1 : s ≤ 1)
    {A : Set ℝ}
    (hA : A = {x : ℝ | 0 ≤ x ∧ s' < Real.exp (-(G.h * x)) ∧ Real.exp (-(G.h * x)) ≤ s}) :
    G.gapLaw.real A = s - s' ∧
    ∫ x, x ∂(cond G.gapLaw A) =
      -Real.log s / G.h + 1 / G.h - (-Real.log s' / G.h - -Real.log s / G.h) * s' / (s - s') ∧
    ∫ x, (x - ∫ y, y ∂(cond G.gapLaw A)) ^ 2 ∂(cond G.gapLaw A) =
      1 / G.h ^ 2 - (-Real.log s' / G.h - -Real.log s / G.h) ^ 2 * s * s' / (s - s') ^ 2 := by
  have hh := G.h_pos
  have hh0 : G.h ≠ 0 := hh.ne'
  have hs : 0 < s := hs'.trans hss
  have hq : 0 ≤ -Real.log s / G.h :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hs.le hs1)) hh.le
  have hqq : -Real.log s / G.h < -Real.log s' / G.h :=
    div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hs' hss)) hh
  have e : ∀ r : ℝ, 0 < r → Real.exp (-(G.h * (-Real.log r / G.h))) = r := fun r hr => by
    rw [show -(G.h * (-Real.log r / G.h)) = Real.log r by field_simp, Real.exp_log hr]
  subst hA
  rw [survSet_eq_Ico hh hs' hss hs1]
  have h := moments_Ico G hq hqq
  rw [e s hs, e s' hs'] at h
  exact h

/-- Lemma 9.3 for a sub-class given by the survival levels `0 < e^{-hx} ≤ s` with `0 < s ≤ 1`:
it is `[-log s / h, ∞)`, with mass `s`, mean `-log s / h + 1/h` and variance `1/h²`. -/
theorem moments_surv_zero (G : StripGrid) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {A : Set ℝ}
    (hA : A = {x : ℝ | 0 ≤ x ∧ 0 < Real.exp (-(G.h * x)) ∧ Real.exp (-(G.h * x)) ≤ s}) :
    G.gapLaw.real A = s ∧ ∫ x, x ∂(cond G.gapLaw A) = -Real.log s / G.h + 1 / G.h ∧
    ∫ x, (x - ∫ y, y ∂(cond G.gapLaw A)) ^ 2 ∂(cond G.gapLaw A) = 1 / G.h ^ 2 := by
  have hh := G.h_pos
  have hh0 : G.h ≠ 0 := hh.ne'
  have hq : 0 ≤ -Real.log s / G.h :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hs.le hs1)) hh.le
  have e : Real.exp (-(G.h * (-Real.log s / G.h))) = s := by
    rw [show -(G.h * (-Real.log s / G.h)) = Real.log s by field_simp, Real.exp_log hs]
  subst hA
  rw [survSet_eq_Ici hh hs hs1]
  have h := moments_Ici G hq
  rw [e] at h
  exact h

/-! ## The class laws as mixtures (the part of Lemma 9.4 that Section 9.3 applies to classes) -/

/-- The law of a gap given its class `a` (Section 9.2, paragraph "Classes") is a probability
measure. -/
theorem isProbabilityMeasure_gapClassLaw (G : StripGrid) (a : Fin G.Ng) :
    IsProbabilityMeasure (G.gapClassLaw a) := by
  have := isProbabilityMeasure_gapLaw G
  exact cond_isProbabilityMeasure (gapLaw_gapSet_ne_zero G a)

/-- The law of a height, the uniform law on `[0, h)` (Lemma 9.2), is a probability measure; the
companion of `isProbabilityMeasure_gapLaw` (`Upper/EdgeBound/Classes`), which `heightLaw_eq_sum`
needs together with `pi_eq_sum_smul_pi`. -/
theorem isProbabilityMeasure_heightLaw (G : StripGrid) : IsProbabilityMeasure G.heightLaw := by
  unfold StripGrid.heightLaw
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [Real.volume_Ico, sub_zero]
    exact ENNReal.ofReal_ne_zero_iff.mpr G.h_pos
  · rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top

/-- The law of a height given its class `b` (Section 9.2, paragraph "Classes"), the uniform law
on `[t_b, t_{b+1})`, is a probability measure. -/
theorem isProbabilityMeasure_heightClassLaw (G : StripGrid) (b : Fin G.Ny) :
    IsProbabilityMeasure (G.heightClassLaw b) := by
  rw [heightClassLaw_eq_cond]
  have hℓ := heightClass_width_pos G b
  refine cond_isProbabilityMeasure_of_finite ?_ ?_
  · rw [StripGrid.heightSet, Real.volume_Ico]
    exact ENNReal.ofReal_ne_zero_iff.mpr hℓ
  · rw [StripGrid.heightSet, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top

/-- The exponential law of a gap is concentrated on `[0, ∞)`. -/
theorem gapLaw_Ici_zero (G : StripGrid) : G.gapLaw (Ici 0) = 1 := by
  have := isProbabilityMeasure_gapLaw G
  have h := (moments_Ici G le_rfl).1
  rw [mul_zero, neg_zero, Real.exp_zero, measureReal_def] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h, ENNReal.ofReal_one]

/-- The law of a gap is the mixture of its class laws with the weights `p_a` (Section 9.2, the
class probabilities `p_a = P(A_n = a)`, paper:3131-3135; Section 9.3, paper:3215-3217). -/
theorem gapLaw_eq_sum (G : StripGrid) :
    G.gapLaw = ∑ a, G.gapLaw (G.gapSet a) • G.gapClassLaw a := by
  have := isProbabilityMeasure_gapLaw G
  have h1 := gapLaw_Ici_zero G
  have hc : cond G.gapLaw (Ici 0) = G.gapLaw := by
    rw [ProbabilityTheory.cond, h1, inv_one, one_smul]
    exact Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ici).mpr h1))
  have h := cond_eq_sum_smul_cond G.gapLaw (s := Ici 0) (measure_ne_top _ _) G.gapSet
    (measurableSet_gapSet G) (gapSet_disjoint G) (iUnion_gapSet G)
  rw [hc] at h
  exact h

/-- The height classes `[t_b, t_{b+1})` are pairwise disjoint. -/
theorem heightSet_disjoint (G : StripGrid) :
    Pairwise fun b b' => Disjoint (G.heightSet b) (G.heightSet b') := by
  have hordered : ∀ b b' : Fin G.Ny, b < b' → Disjoint (G.heightSet b) (G.heightSet b') := by
    intro b b' hbb
    rw [StripGrid.heightSet, StripGrid.heightSet, Set.Ico_disjoint_Ico]
    have : G.t b.succ ≤ G.t b'.castSucc :=
      G.t_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hbb)
    exact (min_le_left _ _).trans (this.trans (le_max_right _ _))
  intro b b' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hordered b b' h
  · exact (hordered b' b h).symm

/-- The height classes partition `[0, h)` (Section 9.2, paragraph "Classes", paper:3127-3129). -/
theorem iUnion_heightSet (G : StripGrid) : (⋃ b, G.heightSet b) = Ico 0 G.h := by
  classical
  ext y
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨b, hy⟩
    exact heightSet_subset G b hy
  · rintro ⟨hy0, hyh⟩
    let T := Finset.univ.filter fun c : Fin (G.Ny + 1) => G.t c ≤ y
    have hT : T.Nonempty := ⟨0, by simp [T, G.t_first, hy0]⟩
    have hcT : G.t (T.max' hT) ≤ y := (Finset.mem_filter.mp (Finset.max'_mem T hT)).2
    have hclast : T.max' hT ≠ Fin.last G.Ny := by
      intro h
      rw [h, G.t_last] at hcT
      linarith
    obtain ⟨b, hb⟩ := Fin.exists_castSucc_eq.mpr hclast
    refine ⟨b, ?_⟩
    rw [StripGrid.heightSet, Set.mem_Ico, hb]
    refine ⟨hcT, ?_⟩
    by_contra hcon
    have hle : G.t b.succ ≤ y := not_lt.mp hcon
    have hmem : b.succ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have h2 : b.succ ≤ T.max' hT := Finset.le_max' T _ hmem
    rw [← hb] at h2
    exact absurd h2 (not_le.mpr Fin.castSucc_lt_succ)

/-- The law of a height is the mixture of its class laws with the weights `π_b` (Section 9.2,
the class probabilities `π_b = P(B_n = b)`, paper:3131-3135; Section 9.3, paper:3215-3217). -/
theorem heightLaw_eq_sum (G : StripGrid) :
    G.heightLaw = ∑ b, G.heightLaw (G.heightSet b) • G.heightClassLaw b := by
  have hfin : volume (Ico 0 G.h) ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have h := cond_eq_sum_smul_cond volume (s := Ico 0 G.h) hfin G.heightSet
    (fun b => by rw [StripGrid.heightSet]; exact measurableSet_Ico) (heightSet_disjoint G)
    (iUnion_heightSet G)
  unfold StripGrid.heightLaw
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [heightClassLaw_eq_cond]

/-- Test of the facts above with `pi_eq_sum_smul_pi`: `k` independent gaps are the mixture, over
the class vectors, of products of class laws with the weights `∏ p_{a_l}`. -/
example (G : StripGrid) (k : ℕ) :
    Measure.pi (fun _ : Fin k => G.gapLaw) =
      ∑ J : Fin k → Fin G.Ng, (∏ l, G.gapLaw (G.gapSet (J l))) •
        Measure.pi fun l => G.gapClassLaw (J l) := by
  have := isProbabilityMeasure_gapLaw G
  have := isProbabilityMeasure_gapClassLaw G
  exact pi_eq_sum_smul_pi (n := fun _ => G.Ng) (fun _ => G.gapLaw)
    (fun _ a => G.gapLaw (G.gapSet a)) (fun _ a => G.gapClassLaw a) fun _ => gapLaw_eq_sum G

/-- The same test for heights: `k` independent heights are the mixture of products of class laws
with the weights `∏ π_{b_l}`. -/
example (G : StripGrid) (k : ℕ) :
    Measure.pi (fun _ : Fin k => G.heightLaw) =
      ∑ J : Fin k → Fin G.Ny, (∏ l, G.heightLaw (G.heightSet (J l))) •
        Measure.pi fun l => G.heightClassLaw (J l) := by
  have := isProbabilityMeasure_heightLaw G
  have := isProbabilityMeasure_heightClassLaw G
  exact pi_eq_sum_smul_pi (n := fun _ => G.Ny) (fun _ => G.heightLaw)
    (fun _ b => G.heightLaw (G.heightSet b)) (fun _ b => G.heightClassLaw b)
    fun _ => heightLaw_eq_sum G

end WP_U1

end TSPConstant
