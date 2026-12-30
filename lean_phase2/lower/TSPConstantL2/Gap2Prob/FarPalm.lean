/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.PalmMain
import TSPConstantL2.Gap2Prob.Assembly

/-!
# G15 for the far part: the Palm integral over four marked points

The limit of the far part of G4 is an integral over the plane positions `v = (p₁, p₂, p₃, x)` of
four marked points of
`farF v = 1{|p₁| < |p₂| < |p₃|} 1_C(coordP p₂ p₃) e^{-π |p₃|²} 1{|p₃| < |x|} P(x bad, E₂, E₃ | F, x)`.

* `lintegral_farF_snoc`: the integral over `x` is `palmF C Hfar` with `Hfar = farTerm`, the far
  term of `cellVal` (`∫_{|x| > r₃} pBad23 dx`, integrable by `integrableOn_pBad23`).
* `palm_eq_loc`: the Palm identity `palm_eq` with a bound of `H` that depends on `|p₃|` on the
  configurations `|p₁|, |p₂| ≤ |p₃|`; `farTerm ≤ π Rfar(|p₃|)²` there (`farTerm_le`), whereas
  `palm_eq` asks for a uniform bound.
* `lintegral_farF`: `∫ farF = ∫_C farPart`, the right side of `G4Stmt`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## The Palm identity with a bound depending on `|p₃|` -/

section PalmLoc

variable {C : Set (ℝ × ℝ × ℝ)} {H : P3 → ℝ}

/-- `lintegral_p1` with a bound of `H` on `|p₁|, |p₂| ≤ |p₃|` depending on `|p₃|`. -/
theorem lintegral_p1_loc (hH : Measurable H) (hH0 : ∀ P, 0 ≤ H P) {M : ℝ → ℝ}
    (hHM : ∀ p1 p2 p3 : Pt, nrm p1 ≤ nrm p3 → nrm p2 ≤ nrm p3 → H (p1, p2, p3) ≤ M (nrm p3))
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
  unfold palmF Kf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hn2, hn3, hc]
  by_cases hK : r2 < r3 ∧ (r3, r3 - r2, φ) ∈ C
  · simp only [hK, and_self, and_true, ↓reduceIte]
    have hint : IntegrableOn h {q : Pt | nrm q < r2} :=
      integrableOn_odisk_of_bdd (M := M r3) hhm fun p1 hp1 => by
        rw [abs_of_nonneg (hH0 _)]
        have h1 : nrm p1 ≤ nrm (pt3 r3) := by
          rw [hn3]
          linarith [hK.1]
        have h2 : nrm (pt2 r3 (r3 - r2) φ) ≤ nrm (pt3 r3) := by
          rw [hn2, hn3]
          exact hK.1.le
        have h3 := hHM p1 _ _ h1 h2
        rw [hn3] at h3
        exact h3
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

/-- `lintegral_pair_palm` with the bound of `lintegral_p1_loc`. -/
theorem lintegral_pair_palm_loc (hC : MeasurableSet C) (hH : Measurable H) (hH0 : ∀ P, 0 ≤ H P)
    {M : ℝ → ℝ}
    (hHM : ∀ p1 p2 p3 : Pt, nrm p1 ≤ nrm p3 → nrm p2 ≤ nrm p3 → H (p1, p2, p3) ≤ M (nrm p3))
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
  exact lintegral_p1_loc hH hH0 hHM hr3 hr2 hφ

/-- **The Palm identity with a bound depending on `|p₃|`** on the configurations
`|p₁|, |p₂| ≤ |p₃|` (`palm_eq` asks for a uniform bound). -/
theorem palm_eq_loc (hC : MeasurableSet C) (hH : Measurable H) (hH0 : ∀ P, 0 ≤ H P)
    {M : ℝ → ℝ}
    (hHM : ∀ p1 p2 p3 : Pt, nrm p1 ≤ nrm p3 → nrm p2 ≤ nrm p3 → H (p1, p2, p3) ≤ M (nrm p3))
    (hrot : ∀ θ a b c, H (rot θ a, rot θ b, rot θ c) = H (a, b, c))
    (hrefl : ∀ a b c : Pt, H ((a.1, -a.2), (b.1, -b.2), (c.1, -c.2)) = H (a, b, c)) :
    ∫⁻ v, palmF C H v = ∫⁻ q in C, ENNReal.ofReal (rho q.1 q.2.1 q.2.2 *
      p1Avg (q.1 - q.2.1) fun p1 => H (p1, pt2 q.1 q.2.1 q.2.2, pt3 q.1)) := by
  rw [← lintegral_indicator hC]
  change _ = ∫⁻ q, palmR C H q
  rw [lintegral_palmR hC hH, lintegral_three_rot _ (measurable_palmF hC hH) (palmF_rot hrot)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r3 hr3 => ?_
  have hr3' : (0 : ℝ) < r3 := hr3
  rw [lintegral_pair_palm_loc hC hH hH0 hHM hrefl hr3', lintegral_r2_sub _ hr3' fun r2 hr2 => by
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

end PalmLoc

/-! ## The far term as the conditional value -/

/-- The conditional value of the far part: `farTerm = E[N_far 1{E₂E₃} | F]`. -/
def Hfar (κ c t : ℝ) (P : P3) : ℝ := farTerm κ c t P.1 P.2.1 P.2.2

variable {κ c t : ℝ}

theorem Hfar_rot (θ : ℝ) (a b d : Pt) :
    Hfar κ c t (rot θ a, rot θ b, rot θ d) = Hfar κ c t (a, b, d) := by
  unfold Hfar
  simp only
  rw [← rotIsom_apply θ a, ← rotIsom_apply θ b, ← rotIsom_apply θ d, farTerm_isom]

theorem Hfar_refl (a b d : Pt) :
    Hfar κ c t ((a.1, -a.2), (b.1, -b.2), (d.1, -d.2)) = Hfar κ c t (a, b, d) := by
  unfold Hfar
  show farTerm κ c t (reflIsom.e a) (reflIsom.e b) (reflIsom.e d) = _
  rw [farTerm_isom]

/-- **G15 for the far part**: the Palm integral of `Hfar` over the cell `C` is `∫_C farPart`. -/
theorem palm_far (hκ : 0 < κ) (hκ1 : κ < 1) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) :
    ∫⁻ v, palmF C (Hfar κ c t) v = ENNReal.ofReal (∫ q in C, farPart κ c t q) := by
  rw [palm_eq_loc (H := Hfar κ c t) hC (measurable_farTerm κ c t)
    (fun P => farTerm_nonneg κ c t _ _ _)
    (M := fun r => Real.pi * Rfar κ c t r ^ 2) (fun p1 p2 p3 h1 h2 => farTerm_le hκ hκ1 h1 h2)
    Hfar_rot Hfar_refl,
    ofReal_integral_eq_lintegral_ofReal (integrable_farPart hκ hκ1).integrableOn
      (ae_of_all _ (farPart_nonneg κ c t))]
  rfl

/-! ## The integrand over four marked points -/

open Classical in
/-- The limit integrand of the far part over the plane positions `(p₁, p₂, p₃, x)`. -/
def farF (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (v : Fin 4 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (if nrm (v 0) < nrm (v 1) ∧ nrm (v 1) < nrm (v 2) ∧ coordP (v 1) (v 2) ∈ C then
    Real.exp (-(Real.pi * nrm (v 2) ^ 2)) *
      (if nrm (v 2) < nrm (v 3) then pBad23 κ c t (v 0) (v 1) (v 2) (v 3) else 0) else 0)

theorem measurable_farF {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) :
    Measurable (farF κ c t C) := by
  classical
  have e : ∀ j : Fin 4, Measurable fun v : Fin 4 → Pt => v j := fun j => measurable_pi_apply j
  have hn : ∀ j : Fin 4, Measurable fun v : Fin 4 → Pt => nrm (v j) := fun j =>
    continuous_nrm.measurable.comp (e j)
  refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ ?_ measurable_const)
  · exact measurableSet_setOfPred.2 ((measurableSet_setOfPred.1 (measurableSet_lt (hn 0) (hn 1))).and
      ((measurableSet_setOfPred.1 (measurableSet_lt (hn 1) (hn 2))).and
        ((measurable_mem.2 hC).comp (measurable_coordP.comp ((e 1).prodMk (e 2))))))
  · refine (Real.continuous_exp.measurable.comp (((hn 2).pow_const 2).const_mul _).neg).mul
      (Measurable.ite (measurableSet_lt (hn 2) (hn 3)) ?_ measurable_const)
    have hP : Measurable fun v : Fin 4 → Pt => (((v 0, v 1, v 2), v 3) : P4) :=
      ((e 0).prodMk ((e 1).prodMk (e 2))).prodMk (e 3)
    have hB := (measurable_pBad23 κ c t).comp hP
    exact hB

theorem snoc_apply_zero (w : Fin 3 → Pt) (x : Pt) : (Fin.snoc w x : Fin 4 → Pt) 0 = w 0 := rfl
theorem snoc_apply_one (w : Fin 3 → Pt) (x : Pt) : (Fin.snoc w x : Fin 4 → Pt) 1 = w 1 := rfl
theorem snoc_apply_two (w : Fin 3 → Pt) (x : Pt) : (Fin.snoc w x : Fin 4 → Pt) 2 = w 2 := rfl
theorem snoc_apply_three (w : Fin 3 → Pt) (x : Pt) : (Fin.snoc w x : Fin 4 → Pt) 3 = x := rfl

/-- **The integral over the far point** is the far term. -/
theorem lintegral_farF_snoc (hκ : 0 < κ) (hκ1 : κ < 1) (C : Set (ℝ × ℝ × ℝ)) (w : Fin 3 → Pt) :
    ∫⁻ x, farF κ c t C (Fin.snoc w x) = palmF C (Hfar κ c t) w := by
  classical
  have hF : (fun x => farF κ c t C (Fin.snoc w x)) = fun x => ENNReal.ofReal
      (if nrm (w 0) < nrm (w 1) ∧ nrm (w 1) < nrm (w 2) ∧ coordP (w 1) (w 2) ∈ C then
        Real.exp (-(Real.pi * nrm (w 2) ^ 2)) *
          (if nrm (w 2) < nrm x then pBad23 κ c t (w 0) (w 1) (w 2) x else 0) else 0) := by
    funext x
    rfl
  rw [hF]
  unfold palmF
  by_cases hw : nrm (w 0) < nrm (w 1) ∧ nrm (w 1) < nrm (w 2) ∧ coordP (w 1) (w 2) ∈ C
  · simp only [hw, and_self, ↓reduceIte]
    have h1 : nrm (w 0) ≤ nrm (w 2) := (hw.1.trans hw.2.1).le
    have h2 : nrm (w 1) ≤ nrm (w 2) := hw.2.1.le
    have hint := integrableOn_pBad23 (c := c) (t := t) hκ hκ1 h1 h2
    have hfun : (fun x : Pt => ENNReal.ofReal (Real.exp (-(Real.pi * nrm (w 2) ^ 2)) *
        (if nrm (w 2) < nrm x then pBad23 κ c t (w 0) (w 1) (w 2) x else 0))) =
        fun x => ENNReal.ofReal (Real.exp (-(Real.pi * nrm (w 2) ^ 2))) *
          {x : Pt | nrm (w 2) < nrm x}.indicator
            (fun x => ENNReal.ofReal (pBad23 κ c t (w 0) (w 1) (w 2) x)) x := by
      funext x
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      by_cases hx : nrm (w 2) < nrm x
      · rw [if_pos hx, indicator_of_mem (show x ∈ {x : Pt | nrm (w 2) < nrm x} from hx)]
      · rw [if_neg hx, indicator_of_notMem (show x ∉ {x : Pt | nrm (w 2) < nrm x} from hx),
          ENNReal.ofReal_zero]
    rw [hfun, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator (measurableSet_far (w 2)),
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x => pBad23_nonneg κ c t _ _ _ x),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  · simp only [hw, ↓reduceIte, ENNReal.ofReal_zero, lintegral_zero]

/-- **The limit of the far part as `∫_C farPart`**. -/
theorem lintegral_farF (hκ : 0 < κ) (hκ1 : κ < 1) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) :
    ∫⁻ v, farF κ c t C v = ENNReal.ofReal (∫ q in C, farPart κ c t q) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => Pt) (Fin.last 3) with he
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => Pt) (Fin.last 3)).symm
  have hsymm : ∀ (x : Pt) (w : Fin 3 → Pt), e.symm (x, w) = Fin.snoc w x := by
    intro x w
    rw [he, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_last' x w
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding,
    lintegral_prod_symm (fun p => farF κ c t C (e.symm p))
      ((measurable_farF hC).comp e.symm.measurable).aemeasurable]
  simp only [hsymm]
  simp only [lintegral_farF_snoc hκ hκ1 C]
  exact palm_far hκ hκ1 hC

end Gap2

end

end TSPConstantL2
