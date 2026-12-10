/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.TriCell.Basic
import TSPConstant.Geom.Lens.Area

/-!
# The ring bound (Lemma 6.6)

Helper module of WP-N3b (BLUEPRINT.md Sections 4.2 and 5.6): Lemma 6.6 (`lem:ring`,
paper:928-957), the lower bound of the area of a ring around one vertex of a triangle outside two
disks around the other two vertices,
`½ (s'² - s²) (2π - Ω(ψ(s; ℓ', b'), ψ(s; ℓ'', b''), ω)) ≤ |{s < |q - v| ≤ s'} \ (B' ∪ B'')|`.

The paper measures arcs on the circles `|q - v| = ρ`. The proof here uses cones instead: the set
`coneSet v u β` of points `q` whose direction from `v` makes an angle at most `β` with `u`.

* `area_annulus_inter_cone_le`: the part of the ring in a cone of half-angle `β ≤ π` has area at
  most `(s'² - s²) β` (polar coordinates after a translation and a rotation);
* `annulus_inter_cdisk_subset_cone`: for `b ≥ ℓ = |v' - v|` the points of the ring in
  `B(v', b)` lie in the cone around `v' - v` of half-angle `ψ(s; ℓ, b)`, because the cosine
  `(ρ² + ℓ² - b²)/(2ρℓ)` does not decrease in `ρ` (paper:944-946);
* `exists_cone_union`: two cones of half-angles `ψ'`, `ψ''` around directions at angle `ω` lie in
  one cone of half-angle `max (ψ' + ψ'' + ω, 2ψ', 2ψ'')/2` (paper:948-951);
* `ring_area_ge`: Lemma 6.6, with `Ω` as in the paper (`arcOmega`) and `arcOmega_mono`, the
  monotonicity that Proposition 6.7 (iv) uses.

Helpers are in the namespace `TSPConstant.WP_N3b`.
-/

open MeasureTheory Set InnerProductGeometry Complex
open scoped ENNReal

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist sqDist euclidNorm)

/-- `ψ(ρ; ℓ, b)` of Lemma 6.6: the half-width of the arc of the circle `|q - v| = ρ` inside a disk
of radius `b` at distance `ℓ` from `v`; `Real.arccos` restricts its argument to `[-1, 1]`, as the
paper's `max (-1, min (1, ·))` does. -/
def ringPsi (ρ ℓ b : ℝ) : ℝ := Real.arccos ((ρ ^ 2 + ℓ ^ 2 - b ^ 2) / (2 * ρ * ℓ))

/-- `Ω(ψ', ψ'', ω)` of Lemma 6.6, an upper bound of the angular measure of the union of two arcs
of half-widths `ψ'`, `ψ''` whose centres are `ω` apart. -/
def arcOmega (a b w : ℝ) : ℝ :=
  min (2 * Real.pi) (max (2 * a + 2 * b - max 0 (a + b - w)) (max (2 * a) (2 * b)))

/-- The points `q` whose direction from `v` makes an angle at most `β` with the vector `u`. -/
def coneSet (v : Pt) (u : ℂ) (β : ℝ) : Set Pt := {q | angle (ptC q - ptC v) u ≤ β}

namespace WP_N3b

/-! ## `Ω` -/

/-- `Ω` is nondecreasing in each argument (Lemma 6.6, last sentence). -/
theorem arcOmega_mono {a a' b b' w w' : ℝ} (ha : a ≤ a') (hb : b ≤ b') (hw : w ≤ w') :
    arcOmega a b w ≤ arcOmega a' b' w' := by
  unfold arcOmega
  refine min_le_min le_rfl (max_le_max ?_ (max_le_max (by linarith) (by linarith)))
  have : max 0 (a' + b' - w') ≤ max 0 (a + b - w) + ((a' - a) + (b' - b)) := by
    refine max_le ?_ ?_
    · have := le_max_left 0 (a + b - w)
      linarith
    · have := le_max_right 0 (a + b - w)
      linarith
  linarith

/-- `Ω ≤ 2π`. -/
theorem arcOmega_le_two_pi (a b w : ℝ) : arcOmega a b w ≤ 2 * Real.pi := min_le_left _ _

/-- The form of `Ω` that the cone bounds give: for `a, b ≥ 0`,
`min (2π, min (2a + 2b, max (a + b + w, 2a, 2b))) ≤ Ω(a, b, w)`. -/
theorem min_le_arcOmega (a b w : ℝ) :
    min (2 * Real.pi) (min (2 * a + 2 * b) (max (a + b + w) (max (2 * a) (2 * b)))) ≤
      arcOmega a b w := by
  unfold arcOmega
  refine min_le_min le_rfl ?_
  rcases le_total 0 (a + b - w) with h | h
  · rw [max_eq_right h]
    rcases le_total (a + b + w) (max (2 * a) (2 * b)) with h' | h'
    · exact (min_le_right _ _).trans ((max_eq_right h').le.trans (le_max_right _ _))
    · rw [max_eq_left h']
      have e : a + b + w = 2 * a + 2 * b - (a + b - w) := by ring
      exact (min_le_right _ _).trans (e.le.trans (le_max_left _ _))
  · rw [max_eq_left h]
    exact (min_le_left _ _).trans (by simp)

/-! ## Angles of complex vectors -/

/-- `|toIocMod 2π (-π) x| ≤ |x|`. -/
theorem abs_toIocMod_le (x : ℝ) :
    |toIocMod Real.two_pi_pos (-Real.pi) x| ≤ |x| := by
  have hm := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) x
  by_cases hx : x ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)
  · rw [(toIocMod_eq_self Real.two_pi_pos).2 hx]
  · simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx hm
    rw [abs_le]
    have hpi := Real.pi_pos
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]
      constructor <;> linarith [hm.1, hm.2]
    · rw [abs_of_pos (by linarith)]
      constructor <;> linarith [hm.1, hm.2]

/-- The angle between two unit complex numbers is at most the difference of their arguments. -/
theorem angle_exp_le (x y : ℝ) :
    angle (Complex.exp (x * I)) (Complex.exp (y * I)) ≤ |x - y| := by
  rw [angle_exp_exp]
  exact abs_toIocMod_le (x - y)

/-- Angles do not see positive real factors. -/
theorem angle_ofReal_mul_left {r : ℝ} (hr : 0 < r) (x y : ℂ) :
    angle ((r : ℂ) * x) y = angle x y := by
  rw [← Complex.real_smul]
  exact angle_smul_left_of_pos x y hr

/-- **Two cones in one** (paper:948-951): directions within `ψ'` of `u'` or within `ψ''` of `u''`
lie within `max (ψ' + ψ'' + ω, 2ψ', 2ψ'')/2` of one direction `m`, where `ω` is the angle between
`u'` and `u''`. -/
theorem exists_cone_union {u' u'' : ℂ} (hu' : u' ≠ 0) (hu'' : u'' ≠ 0) (ψ' ψ'' : ℝ) :
    ∃ m : ℂ, m ≠ 0 ∧ ∀ x : ℂ, (angle x u' ≤ ψ' ∨ angle x u'' ≤ ψ'') →
      angle x m ≤ max (ψ' + ψ'' + angle u' u'') (max (2 * ψ') (2 * ψ'')) / 2 := by
  set d := (u'' / u').arg with hd
  set ω := angle u' u'' with hω
  have hωd : ω = |d| := by
    rw [hω, angle_eq_abs_arg hu' hu'', hd, ← inv_div, arg_inv]
    split_ifs with h
    · rw [h, abs_of_pos Real.pi_pos]
    · rw [abs_neg]
  have hω0 : 0 ≤ ω := angle_nonneg _ _
  set σ : ℝ := if 0 ≤ d then 1 else -1 with hσ
  have hdσ : d = σ * ω := by
    rw [hωd, hσ]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have hσ1 : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  have hL : max ψ' (ω + ψ'') - min (-ψ') (ω - ψ'') ≤
      max (ψ' + ψ'' + ω) (max (2 * ψ') (2 * ψ'')) := by
    have e1 : 2 * ψ' ≤ max (ψ' + ψ'' + ω) (max (2 * ψ') (2 * ψ'')) :=
      le_max_of_le_right (le_max_left _ _)
    have e2 : ψ' + ψ'' + ω ≤ max (ψ' + ψ'' + ω) (max (2 * ψ') (2 * ψ'')) := le_max_left _ _
    have e3 : 2 * ψ'' ≤ max (ψ' + ψ'' + ω) (max (2 * ψ') (2 * ψ'')) :=
      le_max_of_le_right (le_max_right _ _)
    rcases max_cases ψ' (ω + ψ'') with ⟨hA, _⟩ | ⟨hA, _⟩ <;>
      rcases min_cases (-ψ') (ω - ψ'') with ⟨hB, _⟩ | ⟨hB, _⟩ <;>
      rw [hA, hB] <;> linarith
  set A := max ψ' (ω + ψ'')
  set B := min (-ψ') (ω - ψ'')
  set γ := (A + B) / 2 with hγdef
  refine ⟨u' * Complex.exp ((σ * γ : ℝ) * I), mul_ne_zero hu' (Complex.exp_ne_zero _), ?_⟩
  have hA1 : ψ' ≤ A := le_max_left _ _
  have hA2 : ω + ψ'' ≤ A := le_max_right _ _
  have hB1 : B ≤ -ψ' := min_le_left _ _
  have hB2 : B ≤ ω - ψ'' := min_le_right _ _
  have hm1 : angle u' (u' * Complex.exp ((σ * γ : ℝ) * I)) ≤ |γ| := by
    have := angle_exp_le 0 (σ * γ)
    rw [ofReal_zero, zero_mul, Complex.exp_zero] at this
    rw [show angle u' (u' * Complex.exp ((σ * γ : ℝ) * I)) =
      angle (u' * 1) (u' * Complex.exp ((σ * γ : ℝ) * I)) by rw [mul_one], angle_mul_left hu']
    refine this.trans (le_of_eq ?_)
    rw [zero_sub, abs_neg, abs_mul, hσ1, one_mul]
  have hm2 : angle u'' (u' * Complex.exp ((σ * γ : ℝ) * I)) ≤ |ω - γ| := by
    have hu : u'' = u' * ((‖u'' / u'‖ : ℂ) * Complex.exp (d * I)) := by
      rw [norm_mul_exp_arg_mul_I, mul_div_cancel₀ _ hu']
    have hn : 0 < ‖u'' / u'‖ := norm_pos_iff.2 (div_ne_zero hu'' hu')
    rw [hu, angle_mul_left hu', angle_ofReal_mul_left hn]
    refine (angle_exp_le d (σ * γ)).trans (le_of_eq ?_)
    rw [hdσ, ← mul_sub, abs_mul, hσ1, one_mul]
  intro x hx
  have hγ1 : ψ' + |γ| ≤ (A - B) / 2 := by
    have : |γ| ≤ (A - B) / 2 - ψ' := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hγ2 : ψ'' + |ω - γ| ≤ (A - B) / 2 := by
    have : |ω - γ| ≤ (A - B) / 2 - ψ'' := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  rcases hx with hx | hx
  · have := angle_le_angle_add_angle x u' (u' * Complex.exp ((σ * γ : ℝ) * I))
    linarith
  · have := angle_le_angle_add_angle x u'' (u' * Complex.exp ((σ * γ : ℝ) * I))
    linarith

/-! ## Areas of rings and cones -/

/-- `area (A \ B) = area A - area (A ∩ B)` for a set `A` of finite area and a measurable `B`. -/
theorem area_sdiff_eq {A B : Set Pt} (hA : volume A ≠ ⊤) (hB : MeasurableSet B) :
    area (A \ B) = area A - area (A ∩ B) := by
  have h := measure_inter_add_sdiff (μ := volume) A hB
  have h1 : volume (A ∩ B) ≠ ⊤ := ne_top_of_le_ne_top hA (measure_mono inter_subset_left)
  have h2 : volume (A \ B) ≠ ⊤ := ne_top_of_le_ne_top hA (measure_mono sdiff_subset)
  unfold area
  rw [← h, ENNReal.toReal_add h1 h2]
  ring

/-- The ring is the larger closed disk minus the smaller one. -/
theorem annulus_eq_sdiff (v : Pt) (s s' : ℝ) : annulus v s s' = cdisk v s' \ cdisk v s := by
  ext q
  simp only [annulus, cdisk, mem_ofPred_eq, mem_sdiff, not_le]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The ring has finite area. -/
theorem volume_annulus_ne_top (v : Pt) (s s' : ℝ) : volume (annulus v s s') ≠ ⊤ := by
  rw [annulus_eq_sdiff]
  exact ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top v s') (measure_mono sdiff_subset)

/-- **Area of a ring**: `π (s'² - s²)` for `0 ≤ s ≤ s'`. -/
theorem area_annulus (v : Pt) {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') :
    area (annulus v s s') = Real.pi * (s' ^ 2 - s ^ 2) := by
  rw [annulus_eq_sdiff, area_sdiff_eq (WP_N3a.volume_cdisk_ne_top v s')
    (WP_N3a.measurableSet_cdisk v s)]
  have hsub : cdisk v s' ∩ cdisk v s = cdisk v s := by
    refine inter_eq_right.2 fun q hq => ?_
    simp only [cdisk, mem_ofPred_eq] at hq ⊢
    linarith
  rw [hsub, WP_N3a.area_cdisk_eq v (hs.trans hss), WP_N3a.area_cdisk_eq v hs]
  ring

/-- The Euclidean norm of a rotated point. -/
theorem euclidNorm_rot (c sn : ℝ) (hcs : c ^ 2 + sn ^ 2 = 1) (p : Pt) :
    euclidNorm (BHHBounds.Geometry.rotLinearEquiv c sn hcs p) = euclidNorm p := by
  simp only [euclidNorm, BHHBounds.Geometry.rotLinearEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * hcs

/-- The Euclidean norm of a point of polar coordinates `(r, θ)` with `r ≥ 0`. -/
theorem euclidNorm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    euclidNorm (r * Real.cos θ, r * Real.sin θ) = r := by
  unfold euclidNorm
  have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  simp only
  rw [this, Real.sqrt_sq hr]

/-- `∫⁻ r in (s, s'], r = (s'² - s²)/2`. -/
theorem lintegral_Ioc_ofReal_id {s s' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') :
    ∫⁻ r in Ioc s s', ENNReal.ofReal r = ENNReal.ofReal ((s' ^ 2 - s ^ 2) / 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hss, integral_id]
  · exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
      fun r hr => hs.trans hr.1.le)

/-- **The part of a ring in a cone** (the polar computation behind Lemma 6.6): for
`0 ≤ s ≤ s'` and a half-angle `0 ≤ β ≤ π`, the points of the ring `s < |q - v| ≤ s'` whose
direction from `v` is within `β` of `u` have area at most `(s'² - s²) β`. -/
theorem area_annulus_inter_cone_le (v : Pt) {u : ℂ} (hu : u ≠ 0) {s s' β : ℝ} (hs : 0 ≤ s)
    (hss : s ≤ s') (hβ0 : 0 ≤ β) (hβ : β ≤ Real.pi) :
    area (annulus v s s' ∩ coneSet v u β) ≤ (s' ^ 2 - s ^ 2) * β := by
  set n := ‖u‖ with hn
  have hn0 : 0 < n := norm_pos_iff.2 hu
  have hcs : (u.re / n) ^ 2 + (u.im / n) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), hn, norm_eq_sqrt,
      Real.sq_sqrt (by positivity)]
  set R := BHHBounds.Geometry.rotLinearEquiv (u.re / n) (u.im / n) hcs
  set S2 : Set Pt := {y | s < euclidNorm y ∧ euclidNorm y ≤ s' ∧
    euclidNorm y * Real.cos β ≤ y.1}
  have hS2 : MeasurableSet S2 := by
    have hc : Continuous euclidNorm := by unfold euclidNorm; fun_prop
    exact (measurableSet_lt measurable_const hc.measurable).inter
      ((measurableSet_le hc.measurable measurable_const).inter
        (measurableSet_le (hc.measurable.mul measurable_const) measurable_fst))
  have hsub : annulus v s s' ∩ coneSet v u β ⊆ (fun q => R (q - v)) ⁻¹' S2 := by
    rintro q ⟨⟨h1, h2⟩, h3⟩
    simp only [coneSet, mem_ofPred_eq] at h3
    have hnorm : euclidNorm (R (q - v)) = euclidDist q v := by
      rw [euclidNorm_rot]
      simp [euclidNorm, euclidDist, sqDist]
    have hx : ‖ptC q - ptC v‖ = euclidDist q v := norm_ptC_sub q v
    have hx0 : 0 < ‖ptC q - ptC v‖ := by rw [hx]; linarith
    have hcos : Real.cos β ≤ Real.cos (angle (ptC q - ptC v) u) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hβ h3
    rw [cos_angle, le_div_iff₀ (mul_pos hx0 hn0), inner_eq] at hcos
    have hfst : (R (q - v)).1 = ((ptC q - ptC v).re * u.re + (ptC q - ptC v).im * u.im) / n := by
      simp only [R, BHHBounds.Geometry.rotLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.fst_sub, Prod.snd_sub, Complex.sub_re, Complex.sub_im, ptC_re,
        ptC_im]
      field_simp
    simp only [S2, mem_preimage, mem_ofPred_eq]
    rw [hnorm, hfst, le_div_iff₀ hn0]
    rw [hx] at hcos
    exact ⟨h1, h2, by linarith⟩
  have hmp : MeasurePreserving (fun q => R (q - v)) volume volume :=
    (BHHBounds.Geometry.measurePreserving_rotLinearEquiv _ _ hcs).comp
      (measurePreserving_sub_right volume v)
  have hvol : volume S2 ≤ ENNReal.ofReal ((s' ^ 2 - s ^ 2) * β) := by
    set T : Set (ℝ × ℝ) := Ioc s s' ×ˢ Icc (-β) β
    have hT : MeasurableSet T := measurableSet_Ioc.prod measurableSet_Icc
    have hpt : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • S2.indicator 1 (polarCoord.symm p) ≤
        T.indicator (fun p => ENNReal.ofReal p.1) p := by
      intro p hp
      have hp' : 0 < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi := ⟨hp.1, hp.2.1, hp.2.2⟩
      by_cases hS : polarCoord.symm p ∈ S2
      · rw [indicator_of_mem hS]
        rw [polarCoord_symm_apply] at hS
        simp only [S2, mem_ofPred_eq, euclidNorm_polar hp'.1.le] at hS
        obtain ⟨h1, h2, h3⟩ := hS
        have hc : Real.cos β ≤ Real.cos p.2 := le_of_mul_le_mul_left h3 hp'.1
        have habs : |p.2| ≤ β := by
          rw [← Real.cos_abs p.2] at hc
          by_contra hlt
          push Not at hlt
          have := Real.cos_lt_cos_of_nonneg_of_le_pi hβ0 (abs_le.2 ⟨by linarith, by linarith⟩)
            hlt
          linarith
        have hpT : p ∈ T := ⟨⟨h1, h2⟩, abs_le.1 habs⟩
        rw [indicator_of_mem hpT]
        simp
      · rw [indicator_of_notMem hS]
        simp
    calc volume S2 = ∫⁻ p, S2.indicator 1 p := (lintegral_indicator_one hS2).symm
      _ = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • S2.indicator 1 (polarCoord.symm p) :=
          (lintegral_comp_polarCoord_symm _).symm
      _ ≤ ∫⁻ p in polarCoord.target, T.indicator (fun p => ENNReal.ofReal p.1) p :=
          setLIntegral_mono ((ENNReal.measurable_ofReal.comp measurable_fst).indicator hT) hpt
      _ ≤ ∫⁻ p, T.indicator (fun p => ENNReal.ofReal p.1) p := setLIntegral_le_lintegral _ _
      _ = ∫⁻ p in T, ENNReal.ofReal p.1 := lintegral_indicator hT _
      _ = (∫⁻ r in Ioc s s', ENNReal.ofReal r) * volume (Icc (-β) β) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          have := lintegral_prod_mul (μ := volume.restrict (Ioc s s'))
            (ν := volume.restrict (Icc (-β) β)) (f := ENNReal.ofReal) (g := fun _ => 1)
            ENNReal.measurable_ofReal.aemeasurable aemeasurable_const
          simp only [mul_one, lintegral_const, one_mul, Measure.restrict_apply_univ] at this
          exact this
      _ = ENNReal.ofReal ((s' ^ 2 - s ^ 2) * β) := by
          rw [lintegral_Ioc_ofReal_id hs hss, Real.volume_Icc, ← ENNReal.ofReal_mul
            (by nlinarith)]
          congr 1
          ring
  unfold area
  have hds : 0 ≤ s' ^ 2 - s ^ 2 := by nlinarith
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hds hβ0) ?_
  calc volume (annulus v s s' ∩ coneSet v u β) ≤ volume ((fun q => R (q - v)) ⁻¹' S2) :=
        measure_mono hsub
    _ = volume S2 := hmp.measure_preimage hS2.nullMeasurableSet
    _ ≤ _ := hvol

/-- **The disk in the ring lies in a cone** (paper:944-946): for `ℓ = |v' - v| > 0` and
`b ≥ ℓ`, the points of the ring `s < |q - v| ≤ s'` in `B(v', b)` make an angle at most
`ψ(s; ℓ, b)` with the direction of `v'` from `v`. -/
theorem annulus_inter_cdisk_subset_cone {v v' : Pt} {s s' b : ℝ} (hs : 0 < s)
    (hl : 0 < euclidDist v' v) (hb : euclidDist v' v ≤ b) :
    annulus v s s' ∩ cdisk v' b ⊆ coneSet v (ptC v' - ptC v) (ringPsi s (euclidDist v' v) b) := by
  rintro q ⟨⟨h1, _⟩, h3⟩
  simp only [cdisk, mem_ofPred_eq] at h3
  simp only [coneSet, mem_ofPred_eq]
  have hx : ‖ptC q - ptC v‖ = euclidDist q v := norm_ptC_sub q v
  have hu : ‖ptC v' - ptC v‖ = euclidDist v' v := norm_ptC_sub v' v
  have hxu : ‖ptC q - ptC v - (ptC v' - ptC v)‖ = euclidDist q v' := by
    rw [show ptC q - ptC v - (ptC v' - ptC v) = ptC q - ptC v' by ring]
    exact norm_ptC_sub q v'
  have hinner : inner ℝ (ptC q - ptC v) (ptC v' - ptC v) =
      (‖ptC q - ptC v‖ ^ 2 + ‖ptC v' - ptC v‖ ^ 2 -
        ‖ptC q - ptC v - (ptC v' - ptC v)‖ ^ 2) / 2 := by
    rw [norm_sub_sq_real (ptC q - ptC v) (ptC v' - ptC v)]
    ring
  unfold angle ringPsi
  apply Real.arccos_le_arccos
  rw [hinner, hx, hu, hxu]
  set ρ := euclidDist q v
  set ℓ := euclidDist v' v
  set d := euclidDist q v'
  have hd0 : 0 ≤ d := BHHBounds.euclidDist_nonneg q v'
  have hρ : 0 < ρ := hs.trans h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdb : d ^ 2 ≤ b ^ 2 := by nlinarith
  have hk : 0 ≤ (ρ - s) * (b ^ 2 - ℓ ^ 2 + ρ * s) := by
    apply mul_nonneg (by linarith)
    nlinarith
  nlinarith [mul_pos hρ hl, mul_pos hs hl]

/-- **Lemma 6.6** (`lem:ring`, paper:928-957): for a triangle `v, v', v''` with
`ℓ' = |v' - v| > 0`, `ℓ'' = |v'' - v| > 0`, interior angle `ω` at `v`, radii `0 < s ≤ s'`,
`b' ≥ ℓ'` and `b'' ≥ ℓ''`, the ring `s < |q - v| ≤ s'` outside `B(v', b') ∪ B(v'', b'')` has area
at least `½ (s'² - s²) (2π - Ω(ψ(s; ℓ', b'), ψ(s; ℓ'', b''), ω))`. -/
theorem ring_area_ge {v v' v'' : Pt} {s s' b' b'' : ℝ} (hs : 0 < s) (hss : s ≤ s')
    (hl' : 0 < euclidDist v' v) (hl'' : 0 < euclidDist v'' v)
    (hb' : euclidDist v' v ≤ b') (hb'' : euclidDist v'' v ≤ b'') :
    (s' ^ 2 - s ^ 2) / 2 * (2 * Real.pi - arcOmega (ringPsi s (euclidDist v' v) b')
      (ringPsi s (euclidDist v'' v) b'') (vAngle v v' v'')) ≤
      area (annulus v s s' \ (cdisk v' b' ∪ cdisk v'' b'')) := by
  set ψ' := ringPsi s (euclidDist v' v) b'
  set ψ'' := ringPsi s (euclidDist v'' v) b''
  set ω := vAngle v v' v''
  set u' := ptC v' - ptC v
  set u'' := ptC v'' - ptC v
  have hu' : u' ≠ 0 := by
    rw [← norm_pos_iff, norm_ptC_sub]
    exact hl'
  have hu'' : u'' ≠ 0 := by
    rw [← norm_pos_iff, norm_ptC_sub]
    exact hl''
  have hψ'0 : 0 ≤ ψ' := Real.arccos_nonneg _
  have hψ''0 : 0 ≤ ψ'' := Real.arccos_nonneg _
  have hψ'1 : ψ' ≤ Real.pi := Real.arccos_le_pi _
  have hψ''1 : ψ'' ≤ Real.pi := Real.arccos_le_pi _
  set R := annulus v s s'
  set X := cdisk v' b' ∪ cdisk v'' b''
  have hX : MeasurableSet X :=
    (WP_N3a.measurableSet_cdisk v' b').union (WP_N3a.measurableSet_cdisk v'' b'')
  have hR := volume_annulus_ne_top v s s'
  have hRX : R ∩ X ⊆ (R ∩ coneSet v u' ψ') ∪ (R ∩ coneSet v u'' ψ'') := by
    rintro q ⟨hqR, hqX | hqX⟩
    · exact Or.inl ⟨hqR, annulus_inter_cdisk_subset_cone hs hl' hb' ⟨hqR, hqX⟩⟩
    · exact Or.inr ⟨hqR, annulus_inter_cdisk_subset_cone hs hl'' hb'' ⟨hqR, hqX⟩⟩
  have hfin : ∀ A : Set Pt, A ⊆ R → volume A ≠ ⊤ := fun A hA =>
    ne_top_of_le_ne_top hR (measure_mono hA)
  have hmono : ∀ A : Set Pt, A ⊆ R → ∀ B : Set Pt, B ⊆ A → area B ≤ area A := fun A hA B hB =>
    ENNReal.toReal_mono (hfin A hA) (measure_mono hB)
  have hds : 0 ≤ s' ^ 2 - s ^ 2 := by nlinarith
  have b1 : area (R ∩ X) ≤ (s' ^ 2 - s ^ 2) / 2 * (2 * Real.pi) := by
    have := hmono R le_rfl (R ∩ X) inter_subset_left
    rw [area_annulus v hs.le hss] at this
    linarith
  have b2 : area (R ∩ X) ≤ (s' ^ 2 - s ^ 2) / 2 * (2 * ψ' + 2 * ψ'') := by
    have hU : (R ∩ coneSet v u' ψ') ∪ (R ∩ coneSet v u'' ψ'') ⊆ R :=
      union_subset inter_subset_left inter_subset_left
    have h1 := hmono _ hU _ hRX
    have h2 : area ((R ∩ coneSet v u' ψ') ∪ (R ∩ coneSet v u'' ψ'')) ≤
        area (R ∩ coneSet v u' ψ') + area (R ∩ coneSet v u'' ψ'') := by
      unfold area
      rw [← ENNReal.toReal_add (hfin _ inter_subset_left) (hfin _ inter_subset_left)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin _ inter_subset_left,
        hfin _ inter_subset_left⟩) (measure_union_le _ _)
    have h3 := area_annulus_inter_cone_le v hu' hs.le hss hψ'0 hψ'1
    have h4 := area_annulus_inter_cone_le v hu'' hs.le hss hψ''0 hψ''1
    nlinarith
  have b3 : area (R ∩ X) ≤ (s' ^ 2 - s ^ 2) / 2 * max (ψ' + ψ'' + ω) (max (2 * ψ') (2 * ψ'')) := by
    set L := max (ψ' + ψ'' + ω) (max (2 * ψ') (2 * ψ''))
    rcases le_or_gt L (2 * Real.pi) with hL | hL
    · obtain ⟨m, hm, hcone⟩ := WP_N3b.exists_cone_union hu' hu'' ψ' ψ''
      have hsub : R ∩ X ⊆ R ∩ coneSet v m (L / 2) := by
        intro q hq
        rcases hRX hq with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
        · exact ⟨hq1, hcone _ (Or.inl hq2)⟩
        · exact ⟨hq1, hcone _ (Or.inr hq2)⟩
      have h1 := hmono _ inter_subset_left _ hsub
      have hL0 : 0 ≤ L / 2 := by
        have : 0 ≤ L := le_max_of_le_right (le_max_of_le_left (by linarith))
        linarith
      have h2 := area_annulus_inter_cone_le v hm hs.le hss hL0 (by linarith)
      nlinarith
    · exact b1.trans (mul_le_mul_of_nonneg_left hL.le (by linarith))
  have hΩ : (s' ^ 2 - s ^ 2) / 2 * min (2 * Real.pi)
      (min (2 * ψ' + 2 * ψ'') (max (ψ' + ψ'' + ω) (max (2 * ψ') (2 * ψ'')))) ≤
      (s' ^ 2 - s ^ 2) / 2 * arcOmega ψ' ψ'' ω :=
    mul_le_mul_of_nonneg_left (WP_N3b.min_le_arcOmega ψ' ψ'' ω) (by linarith)
  have hmin : area (R ∩ X) ≤ (s' ^ 2 - s ^ 2) / 2 * min (2 * Real.pi)
      (min (2 * ψ' + 2 * ψ'') (max (ψ' + ψ'' + ω) (max (2 * ψ') (2 * ψ'')))) := by
    rw [mul_min_of_nonneg _ _ (by linarith), mul_min_of_nonneg _ _ (by linarith)]
    exact le_min b1 (le_min b2 b3)
  rw [area_sdiff_eq hR hX, area_annulus v hs.le hss]
  nlinarith

end WP_N3b

end

end TSPConstant
