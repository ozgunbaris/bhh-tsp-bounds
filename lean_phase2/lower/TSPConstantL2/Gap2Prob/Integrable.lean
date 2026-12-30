/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Measurable

/-!
# Integrability of the terms of `cellVal` (stage S1, REVIEW_S0 finding 1, items (b) to (d))

With `0 < κ < 1` every integral in `cellVal` (`Limit/Gap2.lean`) is the integral of an integrable
function, so `cellVal` is the exact value of Lemma 3.2 of the proof note and not Lean's default `0`
for a non-integrable integrand.

* Far points (item (b)). With `x` added and `|p₁|, |p₂| ≤ r₃`, the four known points `o, p₁, p₂, p₃`
  lie in `X = B(x, g)` as soon as `g ≥ |x| + r₃`, that is for `|x| ≥ Rfar = (2κr₃ + |c + t|)/(1 - κ)`
  (proof of Lemma 3.1 of the note); then `x` is good and `pBad23 = 0` (`pBad23_eq_zero_of_far`).
  So `pBad23` is integrable over the far region (`integrableOn_pBad23`) and
  `0 ≤ farTerm ≤ π Rfar²` (`farTerm_nonneg`, `farTerm_le`). No exponential bound is needed.
* The `p₁` average of a function bounded by `M` on the disc is bounded by `M` (`abs_p1Avg_le`),
  and it is linear on functions integrable on the disc (`p1Avg_add_sub`).
* The density (item (c)). `ρ r₃^k` is integrable on `ℝ³` for every `k` (`integrable_rho_mul_pow`):
  on `0 < s < r₃` it is at most `C r₃^{k+4} e^{-(π-1) r₃²} · e^{-s}`, a product of integrable
  functions of `r₃`, `s` and `φ`.
* The parts. `mainPart`, `bonusPart` are bounded by `ρ`, `farPart` by `π ρ Rfar(r₃)²`, so all
  three and `cellIntegrand` are integrable (`integrable_mainPart`, …, `integrable_cellIntegrand`),
  `cellIntegrand = mainPart + bonusPart - farPart` (`cellIntegrand_eq`) and
  `cellVal C = (1/2)(∫_C main + ∫_C bonus - ∫_C far)` (`cellVal_eq_parts`).
* Item (d): `cellVal` depends on `C` only up to null sets (`cellVal_congr_ae`) and is additive on
  almost disjoint cells (`cellVal_union`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Elementary facts -/

theorem nrm_nonneg (p : Pt) : 0 ≤ nrm p := BHHBounds.euclidDist_nonneg _ _

theorem atomProb_eq_zero_of_forall_not {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt)
    {E : (Fin m → ℕ) → Prop} (h : ∀ N, ¬ E N) : atomProb S O E = 0 := by
  unfold atomProb
  have he : {k : AtomIdx m → ℕ | E (setCount k)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k hk => h _ hk
  rw [he, measure_empty, ENNReal.toReal_zero]

theorem known_eq_length {L : List Pt} {A : Set Pt} (h : ∀ q ∈ L, q ∈ A) :
    known L A = L.length := by
  classical
  unfold known
  rw [List.filter_eq_self.mpr fun q hq => decide_eq_true (h q hq)]

theorem pE23_nonneg (κ c t : ℝ) (p1 p2 p3 : Pt) : 0 ≤ pE23 κ c t p1 p2 p3 := by
  simp only [pE23]; exact atomProb_nonneg _ _ _

theorem pE23_le_one (κ c t : ℝ) (p1 p2 p3 : Pt) : pE23 κ c t p1 p2 p3 ≤ 1 := by
  simp only [pE23]; exact atomProb_le_one _ _ _

theorem pE123_nonneg (κ c t : ℝ) (p1 p2 p3 : Pt) : 0 ≤ pE123 κ c t p1 p2 p3 := by
  simp only [pE123]; exact atomProb_nonneg _ _ _

theorem pE123_le_one (κ c t : ℝ) (p1 p2 p3 : Pt) : pE123 κ c t p1 p2 p3 ≤ 1 := by
  simp only [pE123]; exact atomProb_le_one _ _ _

theorem pBad23_nonneg (κ c t : ℝ) (p1 p2 p3 x : Pt) : 0 ≤ pBad23 κ c t p1 p2 p3 x := by
  simp only [pBad23]; exact atomProb_nonneg _ _ _

theorem pBad23_le_one (κ c t : ℝ) (p1 p2 p3 x : Pt) : pBad23 κ c t p1 p2 p3 x ≤ 1 := by
  simp only [pBad23]; exact atomProb_le_one _ _ _

/-! ## Far points are good: `pBad23 = 0` for `|x| ≥ Rfar` -/

/-- The radius beyond which every point is good when `p₁, p₂, p₃` lie in `O`:
`(2κr₃ + |c + t|)/(1 - κ)` (proof of Lemma 3.1 of the note). -/
def Rfar (κ c t r3 : ℝ) : ℝ := (2 * κ * r3 + |c + t|) / (1 - κ)

theorem Rfar_nonneg {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (c t : ℝ) {r3 : ℝ} (hr3 : 0 ≤ r3) :
    0 ≤ Rfar κ c t r3 :=
  div_nonneg (by positivity) (by linarith)

/-- For `|x| ≥ Rfar`, the far disc `X = B(x, g)` has radius `g ≥ |x| + r₃`. -/
theorem add_le_wR_of_Rfar_le {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {r3 ρ : ℝ} (hr3 : 0 ≤ r3)
    (hρ : Rfar κ c t r3 ≤ ρ) : ρ + r3 ≤ wR κ c t ρ r3 := by
  unfold Rfar at hρ
  unfold wR
  have h1 : 0 < 1 - κ := by linarith
  have h2 := (div_le_iff₀ h1).mp hρ
  have h3 := le_abs_self (c + t)
  rw [le_sub_iff_add_le, le_div_iff₀ hκ]
  nlinarith

/-- **Far points are good.** If `|p₁|, |p₂| ≤ r₃ = |p₃|` and `|x| ≥ Rfar`, then the far disc of `x`
holds `o, p₁, p₂, p₃`, so `x` is good and `P(x bad, E₂, E₃ | F, x) = 0`. -/
theorem pBad23_eq_zero_of_far {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {p1 p2 p3 x : Pt}
    (h1 : nrm p1 ≤ nrm p3) (h2 : nrm p2 ≤ nrm p3) (hx : Rfar κ c t (nrm p3) ≤ nrm x) :
    pBad23 κ c t p1 p2 p3 x = 0 := by
  have hg := add_le_wR_of_Rfar_le hκ hκ1 (nrm_nonneg p3) hx
  have hmem : ∀ q : Pt, nrm q ≤ nrm p3 → q ∈ cdisk x (wR κ c t (nrm x) (nrm p3)) := by
    intro q hq
    show euclidDist q x ≤ _
    have ht := BHHBounds.euclidDist_triangle q (0, 0) x
    have hs : euclidDist ((0, 0) : Pt) x = nrm x := BHHBounds.euclidDist_symm _ _
    have hq' : euclidDist q (0, 0) = nrm q := rfl
    linarith
  have hknown : known [(0, 0), p1, p2, p3] (cdisk x (wR κ c t (nrm x) (nrm p3))) = 4 := by
    rw [known_eq_length]
    · rfl
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · refine hmem _ ?_
      show euclidDist ((0, 0) : Pt) (0, 0) ≤ _
      rw [BHHBounds.euclidDist_self]
      exact nrm_nonneg p3
    · exact hmem _ h1
    · exact hmem _ h2
    · exact hmem _ le_rfl
  simp only [pBad23]
  refine atomProb_eq_zero_of_forall_not _ _ fun N hN => ?_
  rw [hknown] at hN
  omega

theorem measurable_slice_x {F : P4 → ℝ} (hF : Measurable F) (P : P3) :
    Measurable fun x : Pt => F (P, x) :=
  hF.comp (measurable_const.prodMk measurable_id)

theorem measurable_slice_p1 {H : P3 → ℝ} (hH : Measurable H) (p2 p3 : Pt) :
    Measurable fun p1 : Pt => H (p1, p2, p3) :=
  hH.comp (measurable_id.prodMk measurable_const)

theorem measurable_pBad23_x (κ c t : ℝ) (p1 p2 p3 : Pt) :
    Measurable fun x => pBad23 κ c t p1 p2 p3 x :=
  measurable_slice_x (measurable_pBad23 κ c t) (p1, p2, p3)

theorem norm_pBad23_le (κ c t : ℝ) (p1 p2 p3 x : Pt) : ‖pBad23 κ c t p1 p2 p3 x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [pBad23_nonneg κ c t p1 p2 p3 x], pBad23_le_one κ c t p1 p2 p3 x⟩

/-- **`x ↦ P(x bad, E₂, E₃ | F, x)` is integrable on the plane** (bounded by `1`, measurable, and
`0` outside the disc of radius `Rfar`). -/
theorem integrable_pBad23 {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {p1 p2 p3 : Pt}
    (h1 : nrm p1 ≤ nrm p3) (h2 : nrm p2 ≤ nrm p3) : Integrable (pBad23 κ c t p1 p2 p3) := by
  have hon : IntegrableOn (pBad23 κ c t p1 p2 p3) (cdisk (0, 0) (Rfar κ c t (nrm p3))) :=
    Measure.integrableOn_of_bounded (M := 1) (volume_cdisk_ne_top _ _)
      (measurable_pBad23_x κ c t p1 p2 p3).aestronglyMeasurable
      (ae_of_all _ fun x => norm_pBad23_le κ c t p1 p2 p3 x)
  have h := hon.of_forall_sdiff_eq_zero MeasurableSet.univ fun x hx =>
    pBad23_eq_zero_of_far hκ hκ1 h1 h2 (le_of_lt (not_le.mp hx.2))
  exact integrableOn_univ.mp h

/-- **`pBad23` is integrable on the far region** `{|x| > r₃}`, so `farTerm` is the real integral. -/
theorem integrableOn_pBad23 {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {p1 p2 p3 : Pt}
    (h1 : nrm p1 ≤ nrm p3) (h2 : nrm p2 ≤ nrm p3) :
    IntegrableOn (pBad23 κ c t p1 p2 p3) {x | nrm p3 < nrm x} :=
  (integrable_pBad23 hκ hκ1 h1 h2).integrableOn

theorem measurableSet_far (p3 : Pt) : MeasurableSet {x : Pt | nrm p3 < nrm x} :=
  measurableSet_lt measurable_const continuous_nrm.measurable

theorem farTerm_nonneg (κ c t : ℝ) (p1 p2 p3 : Pt) : 0 ≤ farTerm κ c t p1 p2 p3 :=
  setIntegral_nonneg (measurableSet_far p3) fun x _ => pBad23_nonneg κ c t p1 p2 p3 x

/-- **`farTerm ≤ π Rfar²`**: at most the area of the disc outside which every point is good. -/
theorem farTerm_le {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {p1 p2 p3 : Pt}
    (h1 : nrm p1 ≤ nrm p3) (h2 : nrm p2 ≤ nrm p3) :
    farTerm κ c t p1 p2 p3 ≤ Real.pi * Rfar κ c t (nrm p3) ^ 2 := by
  set R := Rfar κ c t (nrm p3) with hR
  have hR0 : 0 ≤ R := Rfar_nonneg hκ hκ1 c t (nrm_nonneg p3)
  unfold farTerm
  rw [← integral_indicator (measurableSet_far p3)]
  have hD : MeasurableSet (cdisk ((0, 0) : Pt) R) := measurableSet_cdisk' _ _
  have hint : Integrable ((cdisk ((0, 0) : Pt) R).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const (volume_cdisk_ne_top _ _)).integrable_indicator hD
  calc ∫ x, {x | nrm p3 < nrm x}.indicator (pBad23 κ c t p1 p2 p3) x
      ≤ ∫ x, (cdisk ((0, 0) : Pt) R).indicator (fun _ => (1 : ℝ)) x := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hint (ae_of_all _ fun x => ?_)
        · exact indicator_nonneg (fun x _ => pBad23_nonneg κ c t p1 p2 p3 x) x
        · by_cases hx : x ∈ cdisk ((0, 0) : Pt) R
          · rw [indicator_of_mem hx]
            by_cases hf : x ∈ {x : Pt | nrm p3 < nrm x}
            · rw [indicator_of_mem hf]; exact pBad23_le_one κ c t p1 p2 p3 x
            · rw [indicator_of_notMem hf]; exact zero_le_one
          · rw [indicator_of_notMem hx]
            by_cases hf : x ∈ {x : Pt | nrm p3 < nrm x}
            · rw [indicator_of_mem hf]
              exact (pBad23_eq_zero_of_far hκ hκ1 h1 h2 (le_of_lt (not_le.mp hx))).le
            · rw [indicator_of_notMem hf]
    _ = Real.pi * R ^ 2 := by
        rw [integral_indicator_const _ hD, smul_eq_mul, mul_one, measureReal_def,
          volume_cdisk _ hR0, ENNReal.toReal_ofReal (by positivity)]

/-! ## The `p₁` average -/

/-- The open disc `{|q| < r}` of the law of `p₁`. -/
theorem measurableSet_odisk (r : ℝ) : MeasurableSet {q : Pt | nrm q < r} :=
  measurableSet_lt continuous_nrm.measurable measurable_const

theorem odisk_subset (r : ℝ) : {q : Pt | nrm q < r} ⊆ cdisk (0, 0) r :=
  fun q (hq : nrm q < r) => show euclidDist q (0, 0) ≤ r from le_of_lt hq

theorem volume_odisk_ne_top (r : ℝ) : volume {q : Pt | nrm q < r} ≠ ∞ :=
  ne_top_of_le_ne_top (volume_cdisk_ne_top _ _) (measure_mono (odisk_subset r))

theorem volume_odisk_real_le {r : ℝ} (hr : 0 ≤ r) :
    volume.real {q : Pt | nrm q < r} ≤ Real.pi * r ^ 2 := by
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [← volume_cdisk (0, 0) hr]
  exact measure_mono (odisk_subset r)

/-- **The `p₁` average of a function bounded by `M` on the disc is bounded by `M`.** -/
theorem abs_p1Avg_le {r2 M : ℝ} (hM : 0 ≤ M) {h : Pt → ℝ}
    (hb : ∀ p1, nrm p1 < r2 → |h p1| ≤ M) : |p1Avg r2 h| ≤ M := by
  unfold p1Avg
  rcases le_or_gt r2 0 with hr | hr
  · have he : {q : Pt | nrm q < r2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun q (hq : nrm q < r2) => by linarith [nrm_nonneg q]
    rw [he, Measure.restrict_empty, integral_zero_measure, mul_zero, abs_zero]
    exact hM
  · have hpos : 0 < Real.pi * r2 ^ 2 := by positivity
    have hint : |∫ p1 in {q : Pt | nrm q < r2}, h p1| ≤ M * (Real.pi * r2 ^ 2) := by
      have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (volume_odisk_ne_top r2).lt_top (fun p1 hp1 => (Real.norm_eq_abs (h p1)).symm ▸ hb p1 hp1)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (volume_odisk_real_le hr.le) hM)
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    calc (Real.pi * r2 ^ 2)⁻¹ * |∫ p1 in {q : Pt | nrm q < r2}, h p1|
        ≤ (Real.pi * r2 ^ 2)⁻¹ * (M * (Real.pi * r2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hint (inv_pos.mpr hpos).le
      _ = M := by field_simp

/-- A measurable function bounded on the disc is integrable on it. -/
theorem integrableOn_odisk_of_bdd {r M : ℝ} {h : Pt → ℝ} (hh : Measurable h)
    (hb : ∀ p1, nrm p1 < r → |h p1| ≤ M) : IntegrableOn h {q : Pt | nrm q < r} :=
  Measure.integrableOn_of_bounded (M := M) (volume_odisk_ne_top r) hh.aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_odisk r)).mpr (ae_of_all _ fun p1 hp1 => by
      rw [Real.norm_eq_abs]; exact hb p1 hp1))

/-- **Linearity of the `p₁` average.** -/
theorem p1Avg_add_sub {r2 : ℝ} {f g h : Pt → ℝ} (hf : IntegrableOn f {q : Pt | nrm q < r2})
    (hg : IntegrableOn g {q : Pt | nrm q < r2}) (hh : IntegrableOn h {q : Pt | nrm q < r2}) :
    p1Avg r2 (fun p1 => f p1 + g p1 - h p1) = p1Avg r2 f + p1Avg r2 g - p1Avg r2 h := by
  unfold p1Avg
  have h1 : ∫ p1 in {q : Pt | nrm q < r2}, (f p1 + g p1 - h p1) =
      (∫ p1 in {q : Pt | nrm q < r2}, (f p1 + g p1)) - ∫ p1 in {q : Pt | nrm q < r2}, h p1 :=
    integral_sub (hf.add hg) hh
  have h2 : ∫ p1 in {q : Pt | nrm q < r2}, (f p1 + g p1) =
      (∫ p1 in {q : Pt | nrm q < r2}, f p1) + ∫ p1 in {q : Pt | nrm q < r2}, g p1 :=
    integral_add hf hg
  show (Real.pi * r2 ^ 2)⁻¹ * ∫ p1 in {q : Pt | nrm q < r2}, (f p1 + g p1 - h p1) = _
  rw [h1, h2]
  ring

/-! ## The density `ρ` -/

theorem rho_nonneg (r3 s φ : ℝ) : 0 ≤ rho r3 s φ := by
  unfold rho
  split_ifs with h
  · have h0 : 0 < r3 := lt_trans h.1 h.2.1
    have h1 : 0 ≤ r3 - s := by linarith [h.2.1]
    positivity
  · exact le_rfl

theorem rho_eq_zero_of_not {r3 s φ : ℝ} (h : ¬ (0 < s ∧ s < r3 ∧ 0 < φ ∧ φ < Real.pi)) :
    rho r3 s φ = 0 := by
  unfold rho
  rw [if_neg h]

/-- The `r₃` factor of the majorant of `ρ r₃^k`. -/
def rhoMajR (k : ℕ) (r : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun r => 4 * Real.pi ^ 2 * Real.exp (1 / 4) *
    (r ^ (k + 4) * Real.exp (-(r ^ 2 * (Real.pi - 1))))) r

/-- The `s` factor `e^{-s}` on `s > 0`. -/
def rhoMajS (s : ℝ) : ℝ := (Ioi (0 : ℝ)).indicator (fun s => Real.exp (-1 * s)) s

/-- The `φ` factor `1` on `(0, π)`. -/
def rhoMajP (φ : ℝ) : ℝ := (Ioo (0 : ℝ) Real.pi).indicator (fun _ => (1 : ℝ)) φ

theorem pi_sub_one_pos : 0 < Real.pi - 1 := by linarith [Real.pi_gt_three]

theorem integrable_rhoMajR (k : ℕ) : Integrable (rhoMajR k) := by
  have h := ((integrable_pow_mul_exp_neg_sq (k + 4) pi_sub_one_pos).const_mul
    (4 * Real.pi ^ 2 * Real.exp (1 / 4))).integrableOn (s := Ioi (0 : ℝ))
  exact h.integrable_indicator measurableSet_Ioi

theorem integrable_rhoMajS : Integrable rhoMajS :=
  (exp_neg_integrableOn_Ioi 0 one_pos).integrable_indicator measurableSet_Ioi

theorem integrable_rhoMajP : Integrable rhoMajP :=
  (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioo

theorem rhoMajR_nonneg (k : ℕ) (r : ℝ) : 0 ≤ rhoMajR k r := by
  unfold rhoMajR
  refine indicator_nonneg (fun r (hr : 0 < r) => ?_) r
  positivity

theorem rhoMajS_nonneg (s : ℝ) : 0 ≤ rhoMajS s :=
  indicator_nonneg (fun s _ => (Real.exp_pos _).le) s

theorem rhoMajP_nonneg (φ : ℝ) : 0 ≤ rhoMajP φ :=
  indicator_nonneg (fun _ _ => zero_le_one) φ

/-- The pointwise bound `ρ r₃^k ≤ rhoMajR k r₃ · rhoMajS s · rhoMajP φ`. -/
theorem rho_mul_pow_le (k : ℕ) (r3 s φ : ℝ) :
    |rho r3 s φ * r3 ^ k| ≤ rhoMajR k r3 * (rhoMajS s * rhoMajP φ) := by
  by_cases h : 0 < s ∧ s < r3 ∧ 0 < φ ∧ φ < Real.pi
  · obtain ⟨hs0, hsr, hφ0, hφπ⟩ := h
    have hr0 : 0 < r3 := lt_trans hs0 hsr
    have hrs : 0 ≤ r3 - s := by linarith
    unfold rho rhoMajR rhoMajS rhoMajP
    rw [if_pos ⟨hs0, hsr, hφ0, hφπ⟩, indicator_of_mem (show r3 ∈ Ioi (0 : ℝ) from hr0),
      indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs0),
      indicator_of_mem (show φ ∈ Ioo (0 : ℝ) Real.pi from ⟨hφ0, hφπ⟩), mul_one]
    have hcube : (r3 - s) ^ 3 ≤ r3 ^ 3 := pow_le_pow_left₀ hrs (by linarith) 3
    have hexp : Real.exp (-(Real.pi * r3 ^ 2)) ≤
        Real.exp (1 / 4) * Real.exp (-(r3 ^ 2 * (Real.pi - 1))) * Real.exp (-1 * s) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg (r3 - 1 / 2)]
    have hpos : 0 ≤ 4 * Real.pi ^ 2 * r3 * (r3 - s) ^ 3 * Real.exp (-(Real.pi * r3 ^ 2)) * r3 ^ k := by
      positivity
    rw [abs_of_nonneg hpos]
    have hpk : 0 ≤ r3 ^ k := by positivity
    calc 4 * Real.pi ^ 2 * r3 * (r3 - s) ^ 3 * Real.exp (-(Real.pi * r3 ^ 2)) * r3 ^ k
        ≤ 4 * Real.pi ^ 2 * r3 * r3 ^ 3 * (Real.exp (1 / 4) *
            Real.exp (-(r3 ^ 2 * (Real.pi - 1))) * Real.exp (-1 * s)) * r3 ^ k := by
          gcongr
      _ = 4 * Real.pi ^ 2 * Real.exp (1 / 4) *
            (r3 ^ (k + 4) * Real.exp (-(r3 ^ 2 * (Real.pi - 1)))) * Real.exp (-1 * s) := by
          ring
  · rw [rho_eq_zero_of_not h, zero_mul, abs_zero]
    exact mul_nonneg (rhoMajR_nonneg k r3) (mul_nonneg (rhoMajS_nonneg s) (rhoMajP_nonneg φ))

/-- **`ρ r₃^k` is integrable on `ℝ³`** for every `k`. -/
theorem integrable_rho_mul_pow (k : ℕ) :
    Integrable fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2 * q.1 ^ k := by
  have hG : Integrable fun q : ℝ × ℝ × ℝ => rhoMajR k q.1 * (rhoMajS q.2.1 * rhoMajP q.2.2) :=
    (integrable_rhoMajR k).mul_prod (integrable_rhoMajS.mul_prod integrable_rhoMajP)
  refine hG.mono' (measurable_rho.mul (measurable_fst.pow_const k)).aestronglyMeasurable
    (ae_of_all _ fun q => ?_)
  rw [Real.norm_eq_abs]
  exact rho_mul_pow_le k q.1 q.2.1 q.2.2

theorem integrable_rho : Integrable fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2 := by
  have h := integrable_rho_mul_pow 0
  simpa only [pow_zero, mul_one] using h

/-- `ρ (A r₃ + B)²` is integrable. -/
theorem integrable_rho_mul_sq (A B : ℝ) :
    Integrable fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2 * (A * q.1 + B) ^ 2 := by
  have h := (((integrable_rho_mul_pow 2).const_mul (A ^ 2)).add
    ((integrable_rho_mul_pow 1).const_mul (2 * A * B))).add (integrable_rho.const_mul (B ^ 2))
  refine h.congr (ae_of_all _ fun q => ?_)
  simp only [Pi.add_apply]
  ring

/-! ## The three parts of the integrand -/

/-- On the support of `ρ`: `|p₂| = r₂ = r₃ - s ≤ r₃ = |p₃|`, and the disc of `p₁` lies in `O`. -/
theorem supp_facts {r3 s φ : ℝ} (h : 0 < s ∧ s < r3 ∧ 0 < φ ∧ φ < Real.pi) :
    nrm (pt3 r3) = r3 ∧ nrm (pt2 r3 s φ) = r3 - s ∧ nrm (pt2 r3 s φ) ≤ nrm (pt3 r3) := by
  have hr0 : 0 ≤ r3 := (lt_trans h.1 h.2.1).le
  have h3 := nrm_pt3 hr0
  have h2 := nrm_pt2 h.2.1.le φ
  refine ⟨h3, h2, ?_⟩
  rw [h3, h2]
  linarith [h.1]

theorem abs_p1Avg_pE23_le (κ c t r2 : ℝ) (p2 p3 : Pt) :
    |p1Avg r2 fun p1 => pE23 κ c t p1 p2 p3| ≤ 1 :=
  abs_p1Avg_le zero_le_one fun p1 _ => by
    rw [abs_le]; exact ⟨by linarith [pE23_nonneg κ c t p1 p2 p3], pE23_le_one κ c t p1 p2 p3⟩

theorem abs_p1Avg_pE123_le (κ c t r2 : ℝ) (p2 p3 : Pt) :
    |p1Avg r2 fun p1 => pE123 κ c t p1 p2 p3| ≤ 1 :=
  abs_p1Avg_le zero_le_one fun p1 _ => by
    rw [abs_le]; exact ⟨by linarith [pE123_nonneg κ c t p1 p2 p3], pE123_le_one κ c t p1 p2 p3⟩

/-- The bound of `farTerm` on the disc of `p₁`. -/
theorem abs_farTerm_le_of_supp {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {r3 s φ : ℝ}
    (h : 0 < s ∧ s < r3 ∧ 0 < φ ∧ φ < Real.pi) (p1 : Pt) (hp1 : nrm p1 < r3 - s) :
    |farTerm κ c t p1 (pt2 r3 s φ) (pt3 r3)| ≤ Real.pi * Rfar κ c t r3 ^ 2 := by
  obtain ⟨h3, h2, h23⟩ := supp_facts h
  have h1 : nrm p1 ≤ nrm (pt3 r3) := by rw [h3]; linarith [h.1]
  rw [abs_of_nonneg (farTerm_nonneg _ _ _ _ _ _)]
  have := farTerm_le (c := c) (t := t) hκ hκ1 h1 h23
  rwa [h3] at this

theorem norm_mainPart_le (κ c t : ℝ) (q : ℝ × ℝ × ℝ) :
    ‖mainPart κ c t q‖ ≤ rho q.1 q.2.1 q.2.2 := by
  rw [Real.norm_eq_abs, mainPart, abs_mul, abs_of_nonneg (rho_nonneg _ _ _)]
  exact mul_le_of_le_one_right (rho_nonneg _ _ _) (abs_p1Avg_pE23_le _ _ _ _ _ _)

theorem norm_bonusPart_le (κ c t : ℝ) (q : ℝ × ℝ × ℝ) :
    ‖bonusPart κ c t q‖ ≤ rho q.1 q.2.1 q.2.2 := by
  rw [Real.norm_eq_abs, bonusPart, abs_mul, abs_of_nonneg (rho_nonneg _ _ _)]
  exact mul_le_of_le_one_right (rho_nonneg _ _ _) (abs_p1Avg_pE123_le _ _ _ _ _ _)

theorem norm_farPart_le {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (q : ℝ × ℝ × ℝ) :
    ‖farPart κ c t q‖ ≤ Real.pi * (rho q.1 q.2.1 q.2.2 * Rfar κ c t q.1 ^ 2) := by
  rw [Real.norm_eq_abs, farPart, abs_mul, abs_of_nonneg (rho_nonneg _ _ _)]
  by_cases h : 0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < Real.pi
  · have hb := abs_p1Avg_le (by positivity) fun p1 hp1 =>
      abs_farTerm_le_of_supp (c := c) (t := t) hκ hκ1 h p1 hp1
    calc rho q.1 q.2.1 q.2.2 * |p1Avg (q.1 - q.2.1) fun p1 =>
          farTerm κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)|
        ≤ rho q.1 q.2.1 q.2.2 * (Real.pi * Rfar κ c t q.1 ^ 2) :=
          mul_le_mul_of_nonneg_left hb (rho_nonneg _ _ _)
      _ = Real.pi * (rho q.1 q.2.1 q.2.2 * Rfar κ c t q.1 ^ 2) := by ring
  · rw [rho_eq_zero_of_not h, zero_mul, zero_mul, mul_zero]

/-- **The main part is integrable.** -/
theorem integrable_mainPart (κ c t : ℝ) : Integrable (mainPart κ c t) :=
  integrable_rho.mono' (measurable_mainPart κ c t).aestronglyMeasurable
    (ae_of_all _ (norm_mainPart_le κ c t))

/-- **The bonus part is integrable.** -/
theorem integrable_bonusPart (κ c t : ℝ) : Integrable (bonusPart κ c t) :=
  integrable_rho.mono' (measurable_bonusPart κ c t).aestronglyMeasurable
    (ae_of_all _ (norm_bonusPart_le κ c t))

/-- **The far part is integrable.** -/
theorem integrable_farPart {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    Integrable (farPart κ c t) := by
  have hG : Integrable fun q : ℝ × ℝ × ℝ =>
      Real.pi * (rho q.1 q.2.1 q.2.2 * Rfar κ c t q.1 ^ 2) := by
    have h := (integrable_rho_mul_sq (2 * κ / (1 - κ)) (|c + t| / (1 - κ))).const_mul Real.pi
    refine h.congr (ae_of_all _ fun q => ?_)
    simp only [Rfar]
    have : (1 - κ) ≠ 0 := by linarith
    field_simp
  exact hG.mono' (measurable_farPart κ c t).aestronglyMeasurable
    (ae_of_all _ (norm_farPart_le hκ hκ1))

/-- **`cellIntegrand = mainPart + bonusPart - farPart`** (linearity of the `p₁` average, with the
three `p₁` integrands integrable on the disc wherever `ρ ≠ 0`). -/
theorem cellIntegrand_eq {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (q : ℝ × ℝ × ℝ) :
    cellIntegrand κ c t q = mainPart κ c t q + bonusPart κ c t q - farPart κ c t q := by
  unfold cellIntegrand mainPart bonusPart farPart
  by_cases h : 0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < Real.pi
  · have m1 : Measurable fun p1 : Pt => pE23 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1) :=
      measurable_slice_p1 (measurable_pE23 κ c t) _ _
    have m2 : Measurable fun p1 : Pt => pE123 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1) :=
      measurable_slice_p1 (measurable_pE123 κ c t) _ _
    have m3 : Measurable fun p1 : Pt => farTerm κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1) :=
      measurable_slice_p1 (measurable_farTerm κ c t) _ _
    have i1 := integrableOn_odisk_of_bdd (r := q.1 - q.2.1) (M := 1) m1
      fun p1 _ => by
        rw [abs_le]
        exact ⟨by linarith [pE23_nonneg κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)],
          pE23_le_one κ c t p1 _ _⟩
    have i2 := integrableOn_odisk_of_bdd (r := q.1 - q.2.1) (M := 1) m2
      fun p1 _ => by
        rw [abs_le]
        exact ⟨by linarith [pE123_nonneg κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)],
          pE123_le_one κ c t p1 _ _⟩
    have i3 := integrableOn_odisk_of_bdd (r := q.1 - q.2.1) m3
      fun p1 hp1 => abs_farTerm_le_of_supp (c := c) (t := t) hκ hκ1 h p1 hp1
    rw [p1Avg_add_sub i1 i2 i3]
    ring
  · rw [rho_eq_zero_of_not h]
    ring

/-- **The integrand of `cellVal` is integrable on `ℝ³`.** -/
theorem integrable_cellIntegrand {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    Integrable (cellIntegrand κ c t) := by
  have h := ((integrable_mainPart κ c t).add (integrable_bonusPart κ c t)).sub
    (integrable_farPart (c := c) (t := t) hκ hκ1)
  exact h.congr (ae_of_all _ fun q => (cellIntegrand_eq hκ hκ1 q).symm)

/-- **`cellVal` as the three parts of Lemma 3.2**:
`cellVal C = (1/2) (∫_C ρ Ē P(E₂E₃|F) + ∫_C ρ Ē P(E₁E₂E₃|F) - ∫_C ρ Ē farTerm)`, every integral
of an integrable function. -/
theorem cellVal_eq_parts {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (C : Set (ℝ × ℝ × ℝ)) :
    cellVal κ c t C = (1 / 2) * ((∫ q in C, mainPart κ c t q) + (∫ q in C, bonusPart κ c t q) -
      ∫ q in C, farPart κ c t q) := by
  unfold cellVal
  have h1 : ∫ q in C, (mainPart κ c t q + bonusPart κ c t q - farPart κ c t q) =
      (∫ q in C, (mainPart κ c t q + bonusPart κ c t q)) - ∫ q in C, farPart κ c t q :=
    integral_sub ((integrable_mainPart κ c t).integrableOn.add
      (integrable_bonusPart κ c t).integrableOn)
      (integrable_farPart (c := c) (t := t) hκ hκ1).integrableOn
  have h2 : ∫ q in C, (mainPart κ c t q + bonusPart κ c t q) =
      (∫ q in C, mainPart κ c t q) + ∫ q in C, bonusPart κ c t q :=
    integral_add (integrable_mainPart κ c t).integrableOn (integrable_bonusPart κ c t).integrableOn
  rw [integral_congr_ae (ae_of_all _ fun q => cellIntegrand_eq hκ hκ1 q), h1, h2]

/-- **`cellVal` depends on the cell only up to null sets.** -/
theorem cellVal_congr_ae (κ c t : ℝ) {C C' : Set (ℝ × ℝ × ℝ)} (h : C =ᵐ[volume] C') :
    cellVal κ c t C = cellVal κ c t C' := by
  unfold cellVal
  rw [setIntegral_congr_set h]

/-- **`cellVal` is additive on almost disjoint cells.** -/
theorem cellVal_union {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {C C' : Set (ℝ × ℝ × ℝ)}
    (hd : AEDisjoint volume C C') (hC' : MeasurableSet C') :
    cellVal κ c t (C ∪ C') = cellVal κ c t C + cellVal κ c t C' := by
  unfold cellVal
  rw [setIntegral_union₀ hd hC'.nullMeasurableSet
    (integrable_cellIntegrand (c := c) (t := t) hκ hκ1).integrableOn
    (integrable_cellIntegrand (c := c) (t := t) hκ hκ1).integrableOn]
  ring

/-- `|cellVal C| ≤ (1/2) ∫ |cellIntegrand|`, a bound independent of `C`. -/
theorem abs_cellVal_le {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (C : Set (ℝ × ℝ × ℝ)) :
    |cellVal κ c t C| ≤ (1 / 2) * ∫ q, |cellIntegrand κ c t q| := by
  unfold cellVal
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc |∫ q in C, cellIntegrand κ c t q| ≤ ∫ q in C, |cellIntegrand κ c t q| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ q, |cellIntegrand κ c t q| :=
        setIntegral_le_integral (integrable_cellIntegrand hκ hκ1).abs
          (ae_of_all _ fun q => abs_nonneg _)

end Gap2

end

end TSPConstantL2
