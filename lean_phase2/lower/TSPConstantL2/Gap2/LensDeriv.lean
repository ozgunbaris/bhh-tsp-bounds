/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Monotone
import TSPConstant.Geom.Lens.Area

/-!
# G12, first part: derivatives and smoothness of the lens area

`lens s t ρ` (phase 1, `Limit/Pair.lean`) is the area of `B(o, s) ∩ B((ρ, 0), t)`. On the crossing
set `|s - t| < ρ < s + t`, `s, t > 0` (`LensCross`) it equals the arccos form `lensArccos`
(phase 1, `lens_eq_lensArccos`). This file proves:

* `contDiffAt_lens`, `contDiffOn_lens`: `lens` is `C^n` for every `n` on the open crossing set
  (Lemma G0 of `paper/proof_note_gaps_closed.md` for two discs, `C^∞` in place of analytic).
* `hasDerivAt_lens_comp`: along any differentiable curve `τ ↦ (s τ, t τ, ρ τ)` through a crossing
  point, `d/dτ lens = 2 s θ_s s' + 2 t θ_t t' - (√P / ρ) ρ'`, where `θ_s = arccos((ρ² + s² - t²)/(2ρs))`
  is the half-angle of the lens at the centre of radius `s` (`lensAng s t ρ`),
  `P = (s + t - ρ)(ρ + s - t)(ρ - s + t)(ρ + s + t)` (`lensP`), and `√P / ρ = 2h` is the chord.
* `area_cdisk_sdiff_eq`: `|B(p, s) \ B(q, t)| = π s² - lens s t |p - q|` for `s ≥ 0`.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Notation -/

/-- The two discs of radii `s`, `t` at distance `ρ` cross: `s, t > 0` and `|s - t| < ρ < s + t`. -/
def LensCross (s t ρ : ℝ) : Prop := 0 < s ∧ 0 < t ∧ |s - t| < ρ ∧ ρ < s + t

/-- The product under the root of the lens formula; `√P / 2` is the area of the kite and
`√P / (2ρ)` the half chord. -/
def lensP (s t ρ : ℝ) : ℝ := (s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t)

/-- The cosine of the half-angle of the lens at the centre of the disc of radius `s`. -/
def lensCos (s t ρ : ℝ) : ℝ := (ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s)

/-- The half-angle of the lens at the centre of the disc of radius `s`. -/
def lensAng (s t ρ : ℝ) : ℝ := Real.arccos (lensCos s t ρ)

theorem lensArccos_eq (s t ρ : ℝ) :
    lensArccos s t ρ = s ^ 2 * lensAng s t ρ + t ^ 2 * lensAng t s ρ - √(lensP s t ρ) / 2 :=
  rfl

theorem lensP_comm (s t ρ : ℝ) : lensP t s ρ = lensP s t ρ := by unfold lensP; ring

theorem lensP_eq (s t ρ : ℝ) :
    lensP s t ρ = -ρ ^ 4 + 2 * ρ ^ 2 * (s ^ 2 + t ^ 2) - (s ^ 2 - t ^ 2) ^ 2 := by
  unfold lensP; ring

namespace LensCross

variable {s t ρ : ℝ}

theorem rho_pos (h : LensCross s t ρ) : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) h.2.2.1

theorem symm (h : LensCross s t ρ) : LensCross t s ρ :=
  ⟨h.2.1, h.1, by rw [abs_sub_comm]; exact h.2.2.1, by linarith [h.2.2.2]⟩

theorem lensP_pos (h : LensCross s t ρ) : 0 < lensP s t ρ := by
  obtain ⟨hs, ht, h1, h2⟩ := h
  have h1' := abs_lt.mp h1
  have e1 : 0 < s + t - ρ := by linarith
  have e2 : 0 < ρ + s - t := by linarith
  have e3 : 0 < ρ - s + t := by linarith
  have e4 : 0 < ρ + s + t := by linarith
  unfold lensP; positivity

end LensCross

theorem one_sub_lensCos_sq {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    1 - lensCos s t ρ ^ 2 = lensP s t ρ / (2 * ρ * s) ^ 2 :=
  WP_N3a.one_sub_sq_cos hs hρ

theorem sqrt_one_sub_lensCos_sq {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    √(1 - ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s)) ^ 2) = √(lensP s t ρ) / (2 * ρ * s) := by
  rw [show (ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s) = lensCos s t ρ from rfl,
    one_sub_lensCos_sq hs hρ, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem LensCross.lensCos_lt_one {s t ρ : ℝ} (h : LensCross s t ρ) : |lensCos s t ρ| < 1 := by
  have h1 := one_sub_lensCos_sq (t := t) h.1 h.rho_pos
  have h2 : 0 < lensP s t ρ / (2 * ρ * s) ^ 2 := by
    have := h.lensP_pos; have := h.1; have := h.rho_pos; positivity
  have h3 : lensCos s t ρ ^ 2 < 1 := by linarith
  exact (sq_lt_one_iff_abs_lt_one _).mp h3

theorem sin_lensAng {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    Real.sin (lensAng s t ρ) = √(lensP s t ρ) / (2 * ρ * s) := by
  rw [lensAng, Real.sin_arccos, ← sqrt_one_sub_lensCos_sq hs hρ]; rfl

theorem cos_lensAng {s t ρ : ℝ} (h : LensCross s t ρ) :
    Real.cos (lensAng s t ρ) = lensCos s t ρ := by
  have := abs_lt.mp h.lensCos_lt_one
  exact Real.cos_arccos this.1.le this.2.le

/-! ## The crossing set is open -/

theorem eventually_lensCross {s t ρ : ℝ → ℝ} {τ : ℝ} (hs : ContinuousAt s τ)
    (ht : ContinuousAt t τ) (hρ : ContinuousAt ρ τ) (h : LensCross (s τ) (t τ) (ρ τ)) :
    ∀ᶠ y in 𝓝 τ, LensCross (s y) (t y) (ρ y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := continuousAt_const.eventually_lt hs h1
  have e2 := continuousAt_const.eventually_lt ht h2
  have e3 := ((hs.sub ht).abs).eventually_lt hρ h3
  have e4 := hρ.eventually_lt (hs.add ht) h4
  filter_upwards [e1, e2, e3, e4] with y y1 y2 y3 y4
  exact ⟨y1, y2, y3, y4⟩

/-- The crossing set as a subset of `ℝ × ℝ × ℝ`. -/
def lensCrossSet : Set (ℝ × ℝ × ℝ) := {p | LensCross p.1 p.2.1 p.2.2}

theorem isOpen_lensCrossSet : IsOpen lensCrossSet := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.2.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have h3 : IsOpen {p : ℝ × ℝ × ℝ | |p.1 - p.2.1| < p.2.2} :=
    isOpen_lt (continuous_fst.sub (continuous_fst.comp continuous_snd)).abs
      (continuous_snd.comp continuous_snd)
  have h4 : IsOpen {p : ℝ × ℝ × ℝ | p.2.2 < p.1 + p.2.1} :=
    isOpen_lt (continuous_snd.comp continuous_snd)
      (continuous_fst.add (continuous_fst.comp continuous_snd))
  have he : lensCrossSet = {p : ℝ × ℝ × ℝ | 0 < p.1} ∩ {p | 0 < p.2.1} ∩
      {p | |p.1 - p.2.1| < p.2.2} ∩ {p | p.2.2 < p.1 + p.2.1} := by
    ext p; simp only [lensCrossSet, LensCross, mem_setOf_eq, mem_inter_iff, and_assoc]
  rw [he]
  exact ((h1.inter h2).inter h3).inter h4

/-! ## Smoothness -/

/-- `lensArccos` is `C^n` at every crossing point. -/
theorem contDiffAt_lensArccos {n : WithTop ℕ∞} {p : ℝ × ℝ × ℝ} (h : p ∈ lensCrossSet) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => lensArccos q.1 q.2.1 q.2.2) p := by
  have hc : LensCross p.1 p.2.1 p.2.2 := h
  have hs := hc.1
  have ht := hc.2.1
  have hρ := hc.rho_pos
  have hd1 : 2 * p.2.2 * p.1 ≠ 0 := by positivity
  have hd2 : 2 * p.2.2 * p.2.1 ≠ 0 := by positivity
  have hc1 := abs_lt.mp hc.lensCos_lt_one
  have hc2 := abs_lt.mp hc.symm.lensCos_lt_one
  have hP : lensP p.1 p.2.1 p.2.2 ≠ 0 := hc.lensP_pos.ne'
  have f1 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ =>
      (q.2.2 ^ 2 + q.1 ^ 2 - q.2.1 ^ 2) / (2 * q.2.2 * q.1)) p := by
    fun_prop (disch := exact hd1)
  have f2 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ =>
      (q.2.2 ^ 2 + q.2.1 ^ 2 - q.1 ^ 2) / (2 * q.2.2 * q.2.1)) p := by
    fun_prop (disch := exact hd2)
  have a1 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ =>
      Real.arccos ((q.2.2 ^ 2 + q.1 ^ 2 - q.2.1 ^ 2) / (2 * q.2.2 * q.1))) p :=
    (Real.contDiffAt_arccos (by unfold lensCos at hc1; linarith [hc1.1])
      (by unfold lensCos at hc1; linarith [hc1.2])).comp p f1
  have a2 : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ =>
      Real.arccos ((q.2.2 ^ 2 + q.2.1 ^ 2 - q.1 ^ 2) / (2 * q.2.2 * q.2.1))) p :=
    (Real.contDiffAt_arccos (by unfold lensCos at hc2; linarith [hc2.1])
      (by unfold lensCos at hc2; linarith [hc2.2])).comp p f2
  have fP : ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ =>
      (q.1 + q.2.1 - q.2.2) * (q.2.2 + q.1 - q.2.1) * (q.2.2 - q.1 + q.2.1) *
        (q.2.2 + q.1 + q.2.1)) p := by fun_prop
  have sP := fP.sqrt hP
  unfold lensArccos
  exact (((contDiffAt_fst.pow 2).mul a1).add
    (((contDiffAt_fst.comp p contDiffAt_snd).pow 2).mul a2)).sub (sP.div_const 2)

/-- **Lemma G0 for two discs**: the lens area is `C^n` near every crossing point. -/
theorem contDiffAt_lens {n : WithTop ℕ∞} {p : ℝ × ℝ × ℝ} (h : p ∈ lensCrossSet) :
    ContDiffAt ℝ n (fun q : ℝ × ℝ × ℝ => lens q.1 q.2.1 q.2.2) p := by
  refine (contDiffAt_lensArccos h).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_lensCrossSet.mem_nhds h] with q hq
  exact lens_eq_lensArccos hq.1 hq.2.1 hq.2.2.1 hq.2.2.2

theorem contDiffOn_lens {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun q : ℝ × ℝ × ℝ => lens q.1 q.2.1 q.2.2) lensCrossSet :=
  fun _ hp => (contDiffAt_lens hp).contDiffWithinAt

/-! ## First derivative along a curve -/

/-- The derivative of `lensArccos` along a curve through a crossing point. -/
theorem hasDerivAt_lensArccos_comp {s t ρ : ℝ → ℝ} {s' t' ρ' τ : ℝ} (hs : HasDerivAt s s' τ)
    (ht : HasDerivAt t t' τ) (hρ : HasDerivAt ρ ρ' τ) (hc : LensCross (s τ) (t τ) (ρ τ)) :
    HasDerivAt (fun y => lensArccos (s y) (t y) (ρ y))
      (2 * s τ * lensAng (s τ) (t τ) (ρ τ) * s' + 2 * t τ * lensAng (t τ) (s τ) (ρ τ) * t' -
        √(lensP (s τ) (t τ) (ρ τ)) / ρ τ * ρ') τ := by
  have hs0 := hc.1
  have ht0 := hc.2.1
  have hρ0 := hc.rho_pos
  have hP := hc.lensP_pos
  have hc1 := abs_lt.mp hc.lensCos_lt_one
  have hc2 := abs_lt.mp hc.symm.lensCos_lt_one
  unfold lensCos at hc1 hc2
  have d1 : 2 * ρ τ * s τ ≠ 0 := by positivity
  have d2 : 2 * ρ τ * t τ ≠ 0 := by positivity
  have k1 : HasDerivAt (fun y => (ρ y ^ 2 + s y ^ 2 - t y ^ 2) / (2 * ρ y * s y)) _ τ :=
    (((hρ.pow 2).add (hs.pow 2)).sub (ht.pow 2)).div ((hρ.const_mul 2).mul hs) d1
  have k2 : HasDerivAt (fun y => (ρ y ^ 2 + t y ^ 2 - s y ^ 2) / (2 * ρ y * t y)) _ τ :=
    (((hρ.pow 2).add (ht.pow 2)).sub (hs.pow 2)).div ((hρ.const_mul 2).mul ht) d2
  have a1 := HasDerivAt.comp (h₂ := Real.arccos)
    (h := fun y => (ρ y ^ 2 + s y ^ 2 - t y ^ 2) / (2 * ρ y * s y)) τ
    (Real.hasDerivAt_arccos (ne_of_gt hc1.1) (ne_of_lt hc1.2)) k1
  have a2 := HasDerivAt.comp (h₂ := Real.arccos)
    (h := fun y => (ρ y ^ 2 + t y ^ 2 - s y ^ 2) / (2 * ρ y * t y)) τ
    (Real.hasDerivAt_arccos (ne_of_gt hc2.1) (ne_of_lt hc2.2)) k2
  have kP : HasDerivAt (fun y => (s y + t y - ρ y) * (ρ y + s y - t y) * (ρ y - s y + t y) *
      (ρ y + s y + t y)) _ τ :=
    ((((hs.add ht).sub hρ).mul ((hρ.add hs).sub ht)).mul ((hρ.sub hs).add ht)).mul
      ((hρ.add hs).add ht)
  have sP := kP.sqrt hP.ne'
  have h : HasDerivAt (fun y => lensArccos (s y) (t y) (ρ y)) _ τ :=
    (((hs.pow 2).mul a1).add ((ht.pow 2).mul a2)).sub (sP.div_const 2)
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply,
    Pi.pow_apply]
  rw [sqrt_one_sub_lensCos_sq hs0 hρ0, sqrt_one_sub_lensCos_sq ht0 hρ0, lensP_comm (s τ) (t τ) (ρ τ)]
  have hq : 0 < √(lensP (s τ) (t τ) (ρ τ)) := Real.sqrt_pos.mpr hP
  have hq2 : √(lensP (s τ) (t τ) (ρ τ)) / ρ τ =
      lensP (s τ) (t τ) (ρ τ) / (ρ τ * √(lensP (s τ) (t τ) (ρ τ))) := by
    rw [eq_div_iff (by positivity)]
    field_simp
    rw [Real.sq_sqrt hP.le]
  rw [hq2]
  simp only [lensAng, lensCos, Nat.cast_ofNat]
  rw [show (s τ + t τ - ρ τ) * (ρ τ + s τ - t τ) * (ρ τ - s τ + t τ) * (ρ τ + s τ + t τ) =
    lensP (s τ) (t τ) (ρ τ) from rfl]
  generalize Real.arccos ((ρ τ ^ 2 + s τ ^ 2 - t τ ^ 2) / (2 * ρ τ * s τ)) = A1
  generalize Real.arccos ((ρ τ ^ 2 + t τ ^ 2 - s τ ^ 2) / (2 * ρ τ * t τ)) = A2
  generalize hQ : √(lensP (s τ) (t τ) (ρ τ)) = Q at hq ⊢
  unfold lensP
  field_simp
  ring

/-- **The derivative of the lens area along a curve** through a crossing point:
`d/dτ lens = 2 s θ_s s' + 2 t θ_t t' - (√P / ρ) ρ'`. -/
theorem hasDerivAt_lens_comp {s t ρ : ℝ → ℝ} {s' t' ρ' τ : ℝ} (hs : HasDerivAt s s' τ)
    (ht : HasDerivAt t t' τ) (hρ : HasDerivAt ρ ρ' τ) (hc : LensCross (s τ) (t τ) (ρ τ)) :
    HasDerivAt (fun y => lens (s y) (t y) (ρ y))
      (2 * s τ * lensAng (s τ) (t τ) (ρ τ) * s' + 2 * t τ * lensAng (t τ) (s τ) (ρ τ) * t' -
        √(lensP (s τ) (t τ) (ρ τ)) / ρ τ * ρ') τ := by
  refine (hasDerivAt_lensArccos_comp hs ht hρ hc).congr_of_eventuallyEq ?_
  filter_upwards [eventually_lensCross hs.continuousAt ht.continuousAt hρ.continuousAt hc]
    with y hy
  exact lens_eq_lensArccos hy.1 hy.2.1 hy.2.2.1 hy.2.2.2

/-- The partial derivatives at a crossing point: `∂_s lens = 2 s θ_s`. -/
theorem hasDerivAt_lens_left {s t ρ : ℝ} (hc : LensCross s t ρ) :
    HasDerivAt (fun y => lens y t ρ) (2 * s * lensAng s t ρ) s := by
  have h := hasDerivAt_lens_comp (hasDerivAt_id s) (hasDerivAt_const s t)
    (hasDerivAt_const s ρ) hc
  simpa using h

/-- `∂_ρ lens = -√P / ρ = -2h` (minus the chord length). -/
theorem hasDerivAt_lens_dist {s t ρ : ℝ} (hc : LensCross s t ρ) :
    HasDerivAt (fun y => lens s t y) (-(√(lensP s t ρ) / ρ)) ρ := by
  have h := hasDerivAt_lens_comp (hasDerivAt_const ρ s) (hasDerivAt_const ρ t)
    (hasDerivAt_id ρ) hc
  simpa using h

/-! ## Areas of differences of discs -/

/-- `|B(p, s) \ B(q, t)| = π s² - lens s t |p - q|` for `s ≥ 0`. -/
theorem area_cdisk_sdiff_eq (p q : Pt) {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    area (cdisk p s \ cdisk q t) = Real.pi * s ^ 2 - lens s t (euclidDist p q) := by
  have h := measure_sdiff_add_inter (μ := volume) (cdisk p s) (measurableSet_cdisk' q t)
  have hfin := volume_cdisk_ne_top p s
  have h1 : volume (cdisk p s \ cdisk q t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  have h2 : volume (cdisk p s ∩ cdisk q t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have h3 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2] at h3
  rw [← area_cdisk_inter, ← WP_N3a.area_cdisk_eq p hs, area, area, area, ← h3]
  ring

end Gap2

end

end TSPConstantL2
