/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Polar

/-!
# G15: the Palm density of the three nearest points in the coordinates `(r₃, s, φ)`

For plane positions `p₁, p₂, p₃` of the three nearest points, the limit form of the mean per point
of a cell functional is `∫ 1{|p₁| < |p₂| < |p₃|} e^{-π |p₃|²} 1_C(coords) H(p₁, p₂, p₃)` over
`(ℝ²)³` (`palmF`). `palm_eq` writes it as `∫_C ρ(r₃, s, φ) p1Avg (r₃ - s) H(·, p₂, p₃)` with
`p₂ = pt2 r₃ s φ`, `p₃ = pt3 r₃`, for `H` invariant under rotations and the reflection, bounded,
nonnegative and measurable (Lemma 3.3 of the proof note; DESIGN Section 2):

* polar coordinates of `p₃` and rotation (`lintegral_three_rot`, weight `2π r₃`);
* polar coordinates of `p₂` and reflection (`lintegral_pair_refl`, weight `2 r₂`, `φ ∈ (0, π)`);
* `p₁` over the disc of radius `r₂` gives `π r₂² p1Avg`;
* `r₂ = r₃ - s`; the weights multiply to `ρ = 4π² r₃ r₂³ e^{-π r₃²}`.

`coordP p₂ p₃` are the coordinates `(|p₃|, |p₃| - |p₂|, angle at o)`, the plane form of `sCoord`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- The cell coordinates `(r₃, s, φ)` of plane positions `p₂`, `p₃` seen from the origin. -/
def coordP (p2 p3 : Pt) : ℝ × ℝ × ℝ :=
  (nrm p3, nrm p3 - nrm p2,
    Real.arccos ((nrm p2 ^ 2 + nrm p3 ^ 2 - euclidDist p2 p3 ^ 2) / (2 * nrm p2 * nrm p3)))

open Classical in
/-- The Palm integrand of a cell `C` with the conditional value `H`. -/
def palmF (C : Set (ℝ × ℝ × ℝ)) (H : P3 → ℝ) (v : Fin 3 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (if nrm (v 0) < nrm (v 1) ∧ nrm (v 1) < nrm (v 2) ∧ coordP (v 1) (v 2) ∈ C then
    Real.exp (-(Real.pi * nrm (v 2) ^ 2)) * H (v 0, v 1, v 2) else 0)

/-! ## Invariance of the coordinates -/

theorem nrm_rot (θ : ℝ) (a : Pt) : nrm (rot θ a) = nrm a :=
  calc nrm (rot θ a) = euclidDist (rot θ a) (rot θ (0, 0)) := by rw [rot_zero]; rfl
    _ = nrm a := euclidDist_rot θ a (0, 0)

theorem nrm_refl (a : Pt) : nrm (a.1, -a.2) = nrm a := reflIsom.nrm_eq a

theorem coordP_rot (θ : ℝ) (b c : Pt) : coordP (rot θ b) (rot θ c) = coordP b c := by
  unfold coordP
  rw [nrm_rot, nrm_rot, euclidDist_rot]

theorem coordP_refl (b c : Pt) : coordP (b.1, -b.2) (c.1, -c.2) = coordP b c := by
  unfold coordP
  rw [nrm_refl, nrm_refl, euclidDist_reflect]

theorem measurable_coordP : Measurable fun z : Pt × Pt => coordP z.1 z.2 := by
  have hn1 : Measurable fun z : Pt × Pt => nrm z.1 := continuous_nrm.measurable.comp measurable_fst
  have hn2 : Measurable fun z : Pt × Pt => nrm z.2 := continuous_nrm.measurable.comp measurable_snd
  have hd : Measurable fun z : Pt × Pt => euclidDist z.1 z.2 := continuous_euclidDist.measurable
  refine hn2.prodMk ((hn2.sub hn1).prodMk (Real.continuous_arccos.measurable.comp ?_))
  exact (((hn1.pow_const 2).add (hn2.pow_const 2)).sub (hd.pow_const 2)).div
    ((hn1.const_mul 2).mul hn2)

theorem measurable_palmF {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) {H : P3 → ℝ}
    (hH : Measurable H) : Measurable (palmF C H) := by
  have e : ∀ j : Fin 3, Measurable fun v : Fin 3 → Pt => v j := fun j => measurable_pi_apply j
  have hn : ∀ j : Fin 3, Measurable fun v : Fin 3 → Pt => nrm (v j) := fun j =>
    continuous_nrm.measurable.comp (e j)
  refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ ?_ measurable_const)
  · exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 (measurableSet_lt (hn 0) (hn 1))).and
      ((measurableSet_setOfPred.1 (measurableSet_lt (hn 1) (hn 2))).and
        ((measurable_mem.2 hC).comp (measurable_coordP.comp ((e 1).prodMk (e 2))))))
  · exact (Real.continuous_exp.measurable.comp (((hn 2).pow_const 2).const_mul _).neg).mul
      (hH.comp ((e 0).prodMk ((e 1).prodMk (e 2))))

/-! ## The coordinates at `p₂ = (r₂ cos φ, r₂ sin φ)`, `p₃ = (r₃, 0)` -/

theorem polar_eq_pt2 (r3 r2 φ : ℝ) :
    ((r2 * Real.cos φ, r2 * Real.sin φ) : Pt) = pt2 r3 (r3 - r2) φ := by
  unfold pt2
  rw [sub_sub_cancel]

theorem r3_zero_eq_pt3 (r3 : ℝ) : ((r3, 0) : Pt) = pt3 r3 := rfl

theorem coordP_polar {r3 r2 φ : ℝ} (hr2 : 0 < r2) (hr3 : 0 < r3) (hφ0 : 0 ≤ φ)
    (hφπ : φ ≤ Real.pi) :
    coordP (pt2 r3 (r3 - r2) φ) (pt3 r3) = (r3, r3 - r2, φ) := by
  have hn2 : nrm (pt2 r3 (r3 - r2) φ) = r2 := by
    rw [nrm_pt2 (by linarith) φ, sub_sub_cancel]
  have hn3 : nrm (pt3 r3) = r3 := nrm_pt3 hr3.le
  have hd : euclidDist (pt2 r3 (r3 - r2) φ) (pt3 r3) ^ 2 =
      r2 ^ 2 + r3 ^ 2 - 2 * r2 * r3 * Real.cos φ := by
    unfold BHHBounds.euclidDist BHHBounds.sqDist pt2 pt3
    rw [Real.sq_sqrt (by positivity), sub_sub_cancel]
    have hs := Real.sin_sq_add_cos_sq φ
    simp only
    linear_combination r2 ^ 2 * hs
  unfold coordP
  rw [hn2, hn3, hd]
  have hq : (r2 ^ 2 + r3 ^ 2 - (r2 ^ 2 + r3 ^ 2 - 2 * r2 * r3 * Real.cos φ)) / (2 * r2 * r3) =
      Real.cos φ := by
    field_simp
    ring
  rw [hq, Real.arccos_cos hφ0 hφπ]

/-! ## The Palm identity -/

section Palm

variable {C : Set (ℝ × ℝ × ℝ)} {H : P3 → ℝ}

open Classical in
/-- The value of the `p₁` integral at `(r₃, r₂, φ)`. -/
def Kf (C : Set (ℝ × ℝ × ℝ)) (H : P3 → ℝ) (r3 r2 φ : ℝ) : ℝ :=
  if r2 < r3 ∧ (r3, r3 - r2, φ) ∈ C then
    Real.exp (-(Real.pi * r3 ^ 2)) *
      (Real.pi * r2 ^ 2 * p1Avg r2 fun p1 => H (p1, pt2 r3 (r3 - r2) φ, pt3 r3))
  else 0

theorem integral_odisk_eq {r2 : ℝ} (hr2 : 0 < r2) (h : Pt → ℝ) :
    ∫ p1 in {q : Pt | nrm q < r2}, h p1 = Real.pi * r2 ^ 2 * p1Avg r2 h := by
  unfold p1Avg
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- **The `p₁` integral.** -/
theorem lintegral_p1 (hH : Measurable H) (hH0 : ∀ P, 0 ≤ H P) {M : ℝ} (hHM : ∀ P, H P ≤ M)
    {r3 r2 φ : ℝ} (hr3 : 0 < r3) (hr2 : 0 < r2) (hφ : φ ∈ Ioo 0 Real.pi) :
    ∫⁻ p1, palmF C H ![p1, (r2 * Real.cos φ, r2 * Real.sin φ), (r3, 0)] =
      ENNReal.ofReal (Kf C H r3 r2 φ) := by
  classical
  rw [polar_eq_pt2 r3 r2 φ, r3_zero_eq_pt3]
  have hn2 : nrm (pt2 r3 (r3 - r2) φ) = r2 := by
    rw [nrm_pt2 (by linarith) φ, sub_sub_cancel]
  have hn3 : nrm (pt3 r3) = r3 := nrm_pt3 hr3.le
  have hc := coordP_polar hr2 hr3 hφ.1.le hφ.2.le
  set h : Pt → ℝ := fun p1 => H (p1, pt2 r3 (r3 - r2) φ, pt3 r3) with hhdef
  have hhm : Measurable h := hH.comp (measurable_id.prodMk measurable_const)
  have hint : IntegrableOn h {q : Pt | nrm q < r2} :=
    integrableOn_odisk_of_bdd hhm fun p1 _ => by
      rw [abs_of_nonneg (hH0 _)]; exact hHM _
  unfold palmF Kf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hn2, hn3, hc]
  by_cases hK : r2 < r3 ∧ (r3, r3 - r2, φ) ∈ C
  · simp only [hK, and_self, and_true, true_and, ↓reduceIte]
    have hind : (fun p1 : Pt => ENNReal.ofReal (if nrm p1 < r2 then
        Real.exp (-(Real.pi * r3 ^ 2)) * h p1 else 0)) =
        {q : Pt | nrm q < r2}.indicator fun p1 =>
          ENNReal.ofReal (Real.exp (-(Real.pi * r3 ^ 2)) * h p1) := by
      funext p1
      by_cases hp : nrm p1 < r2
      · simp [hp]
      · simp [hp]
    rw [hind, lintegral_indicator (measurableSet_odisk r2), ← integral_odisk_eq hr2,
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
    exact (ae_restrict_iff' (measurableSet_odisk r2)).mpr (ae_of_all _ fun p1 _ =>
      mul_nonneg (Real.exp_pos _).le (hH0 _))
  · have hz : ∀ p1 : Pt, ¬ (nrm p1 < r2 ∧ r2 < r3 ∧ (r3, r3 - r2, φ) ∈ C) := fun p1 hp =>
      hK ⟨hp.2.1, hp.2.2⟩
    rw [if_neg hK, ENNReal.ofReal_zero]
    refine (lintegral_congr fun p1 => ?_).trans lintegral_zero
    rw [if_neg (hz p1), ENNReal.ofReal_zero]

theorem palmF_rot (hrot : ∀ θ a b c, H (rot θ a, rot θ b, rot θ c) = H (a, b, c)) (θ : ℝ)
    (v : Fin 3 → Pt) : palmF C H (fun j => rot θ (v j)) = palmF C H v := by
  classical
  unfold palmF
  congr 1
  refine if_congr ?_ ?_ rfl
  · simp only [nrm_rot, coordP_rot]
  · simp only [nrm_rot, hrot]

theorem palmF_refl (hrefl : ∀ a b c : Pt, H ((a.1, -a.2), (b.1, -b.2), (c.1, -c.2)) = H (a, b, c))
    (a b c : Pt) :
    palmF C H ![(a.1, -a.2), (b.1, -b.2), (c.1, -c.2)] = palmF C H ![a, b, c] := by
  classical
  unfold palmF
  congr 1
  refine if_congr ?_ ?_ rfl
  · simp [nrm_refl, coordP_refl]
  · simp [nrm_refl, hrefl]

theorem measurable_vec3 (r : ℝ) : Measurable fun p : Pt × Pt => (![p.1, p.2, (r, 0)] : Fin 3 → Pt) := by
  refine measurable_pi_iff.mpr fun j => ?_
  fin_cases j
  · exact measurable_fst
  · exact measurable_snd
  · exact measurable_const

/-- The `p₂` and `p₁` integrals at `p₃ = (r₃, 0)`. -/
theorem lintegral_pair_palm (hC : MeasurableSet C) (hH : Measurable H) (hH0 : ∀ P, 0 ≤ H P)
    {M : ℝ} (hHM : ∀ P, H P ≤ M)
    (hrefl : ∀ a b c : Pt, H ((a.1, -a.2), (b.1, -b.2), (c.1, -c.2)) = H (a, b, c))
    {r3 : ℝ} (hr3 : 0 < r3) :
    ∫⁻ p : Pt × Pt, palmF C H ![p.1, p.2, (r3, 0)] = ∫⁻ r2 in Ioi (0 : ℝ),
      ENNReal.ofReal (2 * r2) * ∫⁻ φ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Kf C H r3 r2 φ) := by
  have hψ : Measurable fun p : Pt × Pt => palmF C H ![p.1, p.2, (r3, 0)] :=
    (measurable_palmF hC hH).comp (measurable_vec3 r3)
  have hr : ∀ p1 p2 : Pt, (fun p : Pt × Pt => palmF C H ![p.1, p.2, (r3, 0)])
      ((p1.1, -p1.2), (p2.1, -p2.2)) = (fun p : Pt × Pt => palmF C H ![p.1, p.2, (r3, 0)])
      (p1, p2) := by
    intro p1 p2
    have h := palmF_refl (C := C) hrefl p1 p2 ((r3, 0) : Pt)
    simp only [neg_zero] at h
    exact h
  rw [lintegral_pair_refl _ hψ hr]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r2 hr2 => ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  exact lintegral_p1 hH hH0 hHM hr3 hr2 hφ

theorem Kf_eq_zero {r3 r2 φ : ℝ} (h : r3 ≤ r2) : Kf C H r3 r2 φ = 0 := by
  unfold Kf
  rw [if_neg fun h' => absurd h'.1 (not_lt.mpr h)]

/-- `r₂ = r₃ - s`. -/
theorem lintegral_r2_sub (g : ℝ → ℝ≥0∞) {r3 : ℝ} (hr3 : 0 < r3) (hg : ∀ r2, r3 ≤ r2 → g r2 = 0) :
    ∫⁻ r2 in Ioi (0 : ℝ), g r2 = ∫⁻ s in Ioo (0 : ℝ) r3, g (r3 - s) := by
  have hdisj : Disjoint (Ioo (0 : ℝ) r3) (Ici r3) :=
    Set.disjoint_left.mpr fun x hx hx' => absurd hx.2 (not_lt.mpr hx')
  rw [← Ioo_union_Ici_eq_Ioi hr3, lintegral_union measurableSet_Ici hdisj]
  have hz : ∫⁻ r2 in Ici r3, g r2 = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ici fun r2 hr2 => hg r2 hr2]
    exact lintegral_zero
  rw [hz, add_zero]
  have hpre : (fun s : ℝ => r3 - s) ⁻¹' Ioo (0 : ℝ) r3 = Ioo (0 : ℝ) r3 := by
    ext s
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun s : ℝ => r3 - s) volume volume :=
    Measure.measurePreserving_sub_left volume r3
  have h := hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft r3).measurableEmbedding g
    (Ioo (0 : ℝ) r3)
  rw [hpre] at h
  exact h.symm

/-- The integrand of the right side of `palm_eq`. -/
def palmR (C : Set (ℝ × ℝ × ℝ)) (H : P3 → ℝ) (q : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  C.indicator (fun q => ENNReal.ofReal (rho q.1 q.2.1 q.2.2 *
    p1Avg (q.1 - q.2.1) fun p1 => H (p1, pt2 q.1 q.2.1 q.2.2, pt3 q.1))) q

theorem measurable_palmR (hC : MeasurableSet C) (hH : Measurable H) : Measurable (palmR C H) :=
  (ENNReal.measurable_ofReal.comp (measurable_rho.mul (measurable_p1Avg_cell hH))).indicator hC

theorem palmR_eq_zero {r3 s φ : ℝ} (h : ¬ (0 < s ∧ s < r3 ∧ 0 < φ ∧ φ < Real.pi)) :
    palmR C H (r3, s, φ) = 0 := by
  unfold palmR
  by_cases hq : (r3, s, φ) ∈ C
  · rw [indicator_of_mem hq]
    simp only
    rw [rho_eq_zero_of_not h, zero_mul, ENNReal.ofReal_zero]
  · rw [indicator_of_notMem hq]

/-- The right side as iterated integrals over `r₃ > 0`, `0 < s < r₃`, `0 < φ < π`. -/
theorem lintegral_palmR (hC : MeasurableSet C) (hH : Measurable H) :
    ∫⁻ q, palmR C H q = ∫⁻ r3 in Ioi (0 : ℝ), ∫⁻ s in Ioo (0 : ℝ) r3,
      ∫⁻ φ in Ioo (0 : ℝ) Real.pi, palmR C H (r3, s, φ) := by
  have hm := measurable_palmR (C := C) hC hH
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have h1 : ∀ r3 : ℝ, ∫⁻ y : ℝ × ℝ, palmR C H (r3, y) = ∫⁻ s, ∫⁻ φ, palmR C H (r3, s, φ) := by
    intro r3
    rw [Measure.volume_eq_prod]
    exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  simp only [h1]
  have hφ : ∀ r3 s : ℝ, ∫⁻ φ, palmR C H (r3, s, φ) =
      ∫⁻ φ in Ioo (0 : ℝ) Real.pi, palmR C H (r3, s, φ) := by
    intro r3 s
    refine (setLIntegral_eq_of_support_subset fun φ hφ => ?_).symm
    by_contra hn
    exact hφ (palmR_eq_zero fun h => hn ⟨h.2.2.1, h.2.2.2⟩)
  simp only [hφ]
  have hs : ∀ r3 : ℝ, ∫⁻ s, ∫⁻ φ in Ioo (0 : ℝ) Real.pi, palmR C H (r3, s, φ) =
      ∫⁻ s in Ioo (0 : ℝ) r3, ∫⁻ φ in Ioo (0 : ℝ) Real.pi, palmR C H (r3, s, φ) := by
    intro r3
    refine (setLIntegral_eq_of_support_subset fun s hs => ?_).symm
    by_contra hn
    refine hs ?_
    refine (setLIntegral_congr_fun measurableSet_Ioo fun φ _ => ?_).trans lintegral_zero
    exact palmR_eq_zero fun h => hn ⟨h.1, h.2.1⟩
  simp only [hs]
  refine (setLIntegral_eq_of_support_subset fun r3 hr3 => ?_).symm
  by_contra hn
  refine hr3 ?_
  have he : Ioo (0 : ℝ) r3 = ∅ := Ioo_eq_empty hn
  simp only [he, Measure.restrict_empty, lintegral_zero_measure]

/-- **G15: the Palm identity.** For a cell `C` and a bounded nonnegative measurable `H` invariant
under rotations and the reflection,
`∫ 1{|p₁| < |p₂| < |p₃|} e^{-π|p₃|²} 1_C H = ∫_C ρ p1Avg (r₃ - s) H(·, p₂, p₃)`. -/
theorem palm_eq (hC : MeasurableSet C) (hH : Measurable H) (hH0 : ∀ P, 0 ≤ H P) {M : ℝ}
    (hHM : ∀ P, H P ≤ M) (hrot : ∀ θ a b c, H (rot θ a, rot θ b, rot θ c) = H (a, b, c))
    (hrefl : ∀ a b c : Pt, H ((a.1, -a.2), (b.1, -b.2), (c.1, -c.2)) = H (a, b, c)) :
    ∫⁻ v, palmF C H v = ∫⁻ q in C, ENNReal.ofReal (rho q.1 q.2.1 q.2.2 *
      p1Avg (q.1 - q.2.1) fun p1 => H (p1, pt2 q.1 q.2.1 q.2.2, pt3 q.1)) := by
  rw [← lintegral_indicator hC]
  change _ = ∫⁻ q, palmR C H q
  rw [lintegral_palmR hC hH, lintegral_three_rot _ (measurable_palmF hC hH) (palmF_rot hrot)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r3 hr3 => ?_
  have hr3' : (0 : ℝ) < r3 := hr3
  rw [lintegral_pair_palm hC hH hH0 hHM hrefl hr3', lintegral_r2_sub _ hr3' fun r2 hr2 => by
    simp only [Kf_eq_zero hr2, ENNReal.ofReal_zero, lintegral_zero, mul_zero]]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have hs' : 0 < s ∧ s < r3 := hs
  have hφ' : 0 < φ ∧ φ < Real.pi := hφ
  have hrs : 0 < r3 - s := by linarith
  unfold Kf palmR
  rw [sub_sub_cancel]
  by_cases hq : (r3, s, φ) ∈ C
  · have hK : r3 - s < r3 ∧ (r3, s, φ) ∈ C := ⟨by linarith, hq⟩
    rw [if_pos hK, indicator_of_mem hq]
    simp only
    unfold rho
    rw [if_pos ⟨hs'.1, hs'.2, hφ'.1, hφ'.2⟩, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · have hK : ¬ (r3 - s < r3 ∧ (r3, s, φ) ∈ C) := fun h => hq h.2
    rw [if_neg hK, indicator_of_notMem hq, ENNReal.ofReal_zero, mul_zero, mul_zero]

end Palm

end Gap2

end

end TSPConstantL2
