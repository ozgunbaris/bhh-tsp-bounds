/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.LensDeriv
import TSPConstantL2.Gap2.AreaMono
import TSPConstantL2.Gap2Cert.Pick

/-!
# G11, the mean-value refinement of `fc` (`fc_min_box` of `vp_tables.py`): real analysis

`fc = Λ(r₂, g, ρ)/(π r₂²)` at `r₂ = r₃ - s`, `g = (r₃ + u - c - t)/κ - r₃`, `ρ = r₃ + u`. This file
proves the facts behind the mean-value rule of `fc_min_box`:

* `lensDC s t ρ a b c = 2 s θ_s a + 2 t θ_t b - 2 s √(1 - cos² θ_s) c` with the clamped angles
  `θ_s = arccos((ρ² + s² - t²)/(2ρs))` (`Real.arccos` clamps its argument to `[-1, 1]`, and
  `Real.sqrt` is `0` on negative numbers);
* `hasDerivAt_lens_clamp`: along a differentiable curve with `s, t, ρ > 0` and
  `ρ ∉ {s + t, s - t, t - s}`, the derivative of `Λ` is `lensDC` (crossing discs by
  `hasDerivAt_lens_comp`, disjoint discs `0`, nested discs `2π min · min'`);
* `continuousOn_lens`: `Λ` is continuous on `s, t, ρ > 0` (`lens_eq_lensClamp`);
* `slope_bounds_off`, `pickMin_sound_off`, `box_min_off`: the mean-value rule of `pick` for a
  function that is continuous and differentiable off a finite set;
* `fcLine_slope`: on a segment where `r₂, g, ρ` are affine with `r₂, g, ρ > 0` and the three
  transition functions `ρ - r₂ - g`, `ρ - r₂ + g`, `ρ + r₂ - g` have nonzero slopes,
  `Λ/(π r₂²)` has slopes between the bounds of the derivative formula `fcDL`.
-/

open Set Filter Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

/-! ## The derivative of the lens area with clamped angles -/

/-- `2 s θ_s a + 2 t θ_t b - 2 s sin θ_s · c`, the derivative of `Λ(s, t, ρ)` along the rates
`(a, b, c)` with clamped angles. -/
def lensDC (s t ρ a b c : ℝ) : ℝ :=
  2 * s * Real.arccos (lensCos s t ρ) * a + 2 * t * Real.arccos (lensCos t s ρ) * b -
    2 * s * √(1 - lensCos s t ρ ^ 2) * c

/-- `cos θ_s ≥ 1` when `(ρ - s)² ≥ t²` (disjoint discs, or the disc of radius `s` around the
other one). -/
theorem lensCos_ge_one_of_sq {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (h : t ^ 2 ≤ (ρ - s) ^ 2) :
    1 ≤ lensCos s t ρ := by
  unfold lensCos
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- `cos θ_s ≤ -1` when `(ρ + s)² ≤ t²`. -/
theorem lensCos_le_neg_one_of_sq {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (h : (ρ + s) ^ 2 ≤ t ^ 2) : lensCos s t ρ ≤ -1 := by
  unfold lensCos
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem sqrt_one_sub_sq_eq_zero {c : ℝ} (h : 1 ≤ |c|) : √(1 - c ^ 2) = 0 := by
  refine Real.sqrt_eq_zero'.2 ?_
  have : 1 ≤ c ^ 2 := by
    have h1 : (1 : ℝ) ^ 2 ≤ |c| ^ 2 := pow_le_pow_left₀ zero_le_one h 2
    rwa [one_pow, sq_abs] at h1
  linarith

/-- **The derivative of `Λ` along a curve, clamped form**: off the three transition values of
`ρ`, `d/dτ Λ(s, t, ρ) = lensDC s t ρ s' t' ρ'`. -/
theorem hasDerivAt_lens_clamp {s t ρ : ℝ → ℝ} {s' t' ρ' τ : ℝ} (hs : HasDerivAt s s' τ)
    (ht : HasDerivAt t t' τ) (hρ : HasDerivAt ρ ρ' τ) (h0 : 0 < s τ) (h1 : 0 < t τ)
    (h2 : 0 < ρ τ) (hA : ρ τ ≠ s τ + t τ) (hB : ρ τ ≠ s τ - t τ) (hC : ρ τ ≠ t τ - s τ) :
    HasDerivAt (fun y => lens (s y) (t y) (ρ y)) (lensDC (s τ) (t τ) (ρ τ) s' t' ρ') τ := by
  have cs := hs.continuousAt
  have ct := ht.continuousAt
  have cρ := hρ.continuousAt
  have eρ : ∀ᶠ y in 𝓝 τ, 0 < ρ y := cρ.eventually (lt_mem_nhds h2)
  have es : ∀ᶠ y in 𝓝 τ, 0 < s y := cs.eventually (lt_mem_nhds h0)
  have et : ∀ᶠ y in 𝓝 τ, 0 < t y := ct.eventually (lt_mem_nhds h1)
  rcases lt_or_gt_of_ne hA with hA | hA
  · rcases lt_or_ge (|s τ - t τ|) (ρ τ) with hX | hX
    · -- crossing discs
      have hc : LensCross (s τ) (t τ) (ρ τ) := ⟨h0, h1, hX, hA⟩
      refine (hasDerivAt_lens_comp hs ht hρ hc).congr_deriv ?_
      unfold lensDC lensAng
      have e := sqrt_one_sub_lensCos_sq (t := t τ) h0 h2
      rw [show lensCos (s τ) (t τ) (ρ τ) = (ρ τ ^ 2 + s τ ^ 2 - t τ ^ 2) / (2 * ρ τ * s τ) from rfl,
        e]
      field_simp
    · -- nested discs
      have hX' : ρ τ < |s τ - t τ| := by
        refine lt_of_le_of_ne hX fun h => ?_
        rcases abs_choice (s τ - t τ) with h' | h'
        · exact hB (h.trans h')
        · exact hC (by rw [h, h']; ring)
      rcases lt_or_ge (s τ) (t τ) with hst | hst
      · -- the disc of radius `s` lies inside the other one
        rw [abs_of_neg (by linarith)] at hX'
        have ev : ∀ᶠ y in 𝓝 τ, ρ y < t y - s y := cρ.eventually_lt (ct.sub cs) (by linarith)
        have heq : (fun y => lens (s y) (t y) (ρ y)) =ᶠ[𝓝 τ] fun y => Real.pi * s y ^ 2 := by
          filter_upwards [ev, eρ, es, et] with y hy hy2 hy3 hy4
          rw [lens_of_le_abs_sub hy3.le hy4.le (by
              rw [abs_of_pos hy2, abs_of_neg (by linarith)]; linarith),
            min_eq_left (by linarith)]
        have hd : HasDerivAt (fun y => Real.pi * s y ^ 2) (Real.pi * (2 * s τ * s')) τ := by
          have := (hs.pow 2).const_mul Real.pi
          convert this using 1
          simp
        refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
        have hc1 : lensCos (s τ) (t τ) (ρ τ) ≤ -1 := lensCos_le_neg_one_of_sq h0 h2 (by nlinarith)
        unfold lensDC
        rw [Real.arccos_of_le_neg_one hc1,
          Real.arccos_of_one_le (lensCos_ge_one_of_sq h1 h2 (by nlinarith)),
          sqrt_one_sub_sq_eq_zero (by rw [abs_of_neg (by linarith)]; linarith)]
        ring
      · -- the disc of radius `t` lies inside the other one
        have hst' : t τ < s τ := by
          rcases hst.lt_or_eq with h | h
          · exact h
          · rw [h, sub_self, abs_zero] at hX'; linarith
        rw [abs_of_pos (by linarith)] at hX'
        have ev : ∀ᶠ y in 𝓝 τ, ρ y < s y - t y := cρ.eventually_lt (cs.sub ct) (by linarith)
        have heq : (fun y => lens (s y) (t y) (ρ y)) =ᶠ[𝓝 τ] fun y => Real.pi * t y ^ 2 := by
          filter_upwards [ev, eρ, es, et] with y hy hy2 hy3 hy4
          rw [lens_of_le_abs_sub hy3.le hy4.le (by
              rw [abs_of_pos hy2, abs_of_pos (by linarith)]; linarith),
            min_eq_right (by linarith)]
        have hd : HasDerivAt (fun y => Real.pi * t y ^ 2) (Real.pi * (2 * t τ * t')) τ := by
          have := (ht.pow 2).const_mul Real.pi
          convert this using 1
          simp
        refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
        have hc1 : 1 ≤ lensCos (s τ) (t τ) (ρ τ) := lensCos_ge_one_of_sq h0 h2 (by nlinarith)
        unfold lensDC
        rw [Real.arccos_of_one_le hc1,
          Real.arccos_of_le_neg_one (lensCos_le_neg_one_of_sq h1 h2 (by nlinarith)),
          sqrt_one_sub_sq_eq_zero (by rw [abs_of_pos (by linarith)]; exact hc1)]
        ring
  · -- disjoint discs
    have ev : ∀ᶠ y in 𝓝 τ, s y + t y < ρ y := (cs.add ct).eventually_lt cρ hA
    have heq : (fun y => lens (s y) (t y) (ρ y)) =ᶠ[𝓝 τ] fun _ => (0 : ℝ) := by
      filter_upwards [ev, eρ] with y hy hy2
      exact lens_of_add_le (by rw [abs_of_pos hy2]; linarith)
    refine ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq heq).congr_deriv ?_
    have hc1 : 1 ≤ lensCos (s τ) (t τ) (ρ τ) := lensCos_ge_one_of_sq h0 h2 (by nlinarith)
    unfold lensDC
    rw [Real.arccos_of_one_le hc1, Real.arccos_of_one_le (lensCos_ge_one_of_sq h1 h2 (by nlinarith)),
      sqrt_one_sub_sq_eq_zero (by rw [abs_of_pos (by linarith)]; exact hc1)]
    ring

/-! ## Continuity of the lens area -/

theorem continuousAt_lensClamp {p : ℝ × ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2.1) (h3 : 0 < p.2.2) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => lensClamp q.1 q.2.1 q.2.2) p := by
  unfold lensClamp
  have c1 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) p := continuous_fst.continuousAt
  have c2 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) p := continuous_snd.fst.continuousAt
  have c3 : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) p := continuous_snd.snd.continuousAt
  have d1 : 2 * p.2.2 * p.1 ≠ 0 := by positivity
  have d2 : 2 * p.2.2 * p.2.1 ≠ 0 := by positivity
  have a1 : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
      Real.arccos ((q.2.2 ^ 2 + q.1 ^ 2 - q.2.1 ^ 2) / (2 * q.2.2 * q.1))) p :=
    Real.continuous_arccos.continuousAt.comp
      ((((c3.pow 2).add (c1.pow 2)).sub (c2.pow 2)).div ((c3.const_mul 2).mul c1) d1)
  have a2 : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
      Real.arccos ((q.2.2 ^ 2 + q.2.1 ^ 2 - q.1 ^ 2) / (2 * q.2.2 * q.2.1))) p :=
    Real.continuous_arccos.continuousAt.comp
      ((((c3.pow 2).add (c2.pow 2)).sub (c1.pow 2)).div ((c3.const_mul 2).mul c2) d2)
  have m : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
      max 0 (q.1 + q.2.1 - q.2.2) * max 0 (q.2.2 + q.1 - q.2.1) * max 0 (q.2.2 - q.1 + q.2.1) *
        (q.2.2 + q.1 + q.2.1)) p :=
    (((continuousAt_const.max ((c1.add c2).sub c3)).mul
      (continuousAt_const.max ((c3.add c1).sub c2))).mul
      (continuousAt_const.max ((c3.sub c1).add c2))).mul ((c3.add c1).add c2)
  exact (((c1.pow 2).mul a1).add ((c2.pow 2).mul a2)).sub
    ((Real.continuous_sqrt.continuousAt.comp m).div_const 2)

/-- `Λ` is continuous on `s, t, ρ > 0`. -/
theorem continuousAt_lens {p : ℝ × ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2.1) (h3 : 0 < p.2.2) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => lens q.1 q.2.1 q.2.2) p := by
  have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2} := by
    have := (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_fst).inter
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd.fst).inter
        (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_snd.snd))
    exact this
  refine (continuousAt_lensClamp h1 h2 h3).congr ?_
  filter_upwards [hopen.mem_nhds ⟨h1, h2, h3⟩] with q hq
  exact (lens_eq_lensClamp hq.1 hq.2.1 hq.2.2).symm

/-- `Λ` along a continuous curve with positive radii and distance is continuous. -/
theorem continuousOn_lens_comp {s t ρ : ℝ → ℝ} {S : Set ℝ} (hs : ContinuousOn s S)
    (ht : ContinuousOn t S) (hρ : ContinuousOn ρ S) (hpos : ∀ y ∈ S, 0 < s y ∧ 0 < t y ∧ 0 < ρ y) :
    ContinuousOn (fun y => lens (s y) (t y) (ρ y)) S := by
  intro y hy
  have h := hpos y hy
  have h1 : ContinuousWithinAt (fun y => (t y, ρ y)) S y := (ht y hy).prodMk (hρ y hy)
  have hc : ContinuousWithinAt (fun y => (s y, t y, ρ y)) S y := (hs y hy).prodMk h1
  have hL : ContinuousAt (fun q : ℝ × ℝ × ℝ => lens q.1 q.2.1 q.2.2) (s y, t y, ρ y) :=
    continuousAt_lens h.1 h.2.1 h.2.2
  have key : ContinuousWithinAt ((fun q : ℝ × ℝ × ℝ => lens q.1 q.2.1 q.2.2) ∘
      fun y => (s y, t y, ρ y)) S y :=
    ContinuousAt.comp_continuousWithinAt (f := fun y => (s y, t y, ρ y)) (x := y) hL hc
  exact key

/-! ## The mean-value rule off a finite set -/

/-- `d⁻ (x₂ - x₁) ≤ g x₂ - g x₁ ≤ d⁺ (x₂ - x₁)` for `g` continuous on `[a, b]` and differentiable
off a finite set with derivative in `[d⁻, d⁺]`. -/
theorem slope_bounds_off (S : Finset ℝ) {g g' : ℝ → ℝ} {a b dl dh : ℝ}
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt g (g' x) x)
    (hb : ∀ x ∈ Icc a b, g' x ∈ Icc dl dh)
    {x1 x2 : ℝ} (h1 : x1 ∈ Icc a b) (h2 : x2 ∈ Icc a b) (h12 : x1 ≤ x2) :
    dl * (x2 - x1) ≤ g x2 - g x1 ∧ g x2 - g x1 ≤ dh * (x2 - x1) := by
  have hsub : Icc x1 x2 ⊆ Icc a b := Icc_subset_Icc h1.1 h2.2
  have hsub' : Ioo x1 x2 ⊆ Ioo a b := Ioo_subset_Ioo h1.1 h2.2
  constructor
  · have := le_of_hasDerivAt_nonneg_off_finset S (f := fun x => g x - dl * x) h12
      ((hc.mono hsub).sub (continuousOn_const.mul continuousOn_id)) fun x hx hxS =>
        ⟨g' x - dl, ((hd x (hsub' hx) hxS).sub ((hasDerivAt_id x).const_mul dl)).congr_deriv
          (by simp), by linarith [(hb x (hsub (Ioo_subset_Icc_self hx))).1]⟩
    linarith
  · have := le_of_hasDerivAt_nonneg_off_finset S (f := fun x => dh * x - g x) h12
      ((continuousOn_const.mul continuousOn_id).sub (hc.mono hsub)) fun x hx hxS =>
        ⟨dh - g' x, (((hasDerivAt_id x).const_mul dh).sub (hd x (hsub' hx) hxS)).congr_deriv
          (by simp), by linarith [(hb x (hsub (Ioo_subset_Icc_self hx))).2]⟩
    linarith

theorem pickMin_sound_off {g g' : ℝ → ℝ} {a b dl dh x e : ℝ}
    (hc : ContinuousOn g (Icc a b))
    (hd : ∃ S : Finset ℝ, ∀ x ∈ Ioo a b, x ∉ S → HasDerivAt g (g' x) x)
    (hb : ∀ x ∈ Icc a b, g' x ∈ Icc dl dh)
    (hp : PickMin a b dl dh x e) {y : ℝ} (hy : y ∈ Icc a b) : g x - e ≤ g y := by
  obtain ⟨S, hd⟩ := hd
  obtain ⟨hx, he, hcase⟩ := hp
  rcases hcase with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ | hm
  · have := (slope_bounds_off S hc hd hb hx hy hy.1).1
    nlinarith [hy.1]
  · have := (slope_bounds_off S hc hd hb hy hx hy.2).2
    nlinarith [hy.2]
  · have hmy := hm y hy
    rcases le_total x y with hxy | hxy
    · have := (slope_bounds_off S hc hd hb hx hy hxy).1
      rw [abs_of_nonneg (sub_nonneg.2 hxy)] at hmy
      have : -dl * (y - x) ≤ max dh (-dl) * (y - x) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 hxy)
      nlinarith
    · have := (slope_bounds_off S hc hd hb hy hx hxy).2
      rw [abs_of_nonpos (sub_nonpos.2 hxy)] at hmy
      have : dh * (x - y) ≤ max dh (-dl) * (x - y) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hxy)
      linarith

/-- The rule of `pick` for a minimum in two variables, for functions that are continuous along
each coordinate segment and differentiable off finite sets. -/
theorem box_min_off {F F3 Fs : ℝ → ℝ → ℝ} {a3 b3 as bs : ℝ}
    (c3 : ∀ s ∈ Icc as bs, ContinuousOn (fun r => F r s) (Icc a3 b3))
    (cs : ∀ r ∈ Icc a3 b3, ContinuousOn (fun s => F r s) (Icc as bs))
    (h3 : ∀ s ∈ Icc as bs, ∃ S : Finset ℝ, ∀ r ∈ Ioo a3 b3, r ∉ S →
      HasDerivAt (fun r => F r s) (F3 r s) r)
    (hs : ∀ r ∈ Icc a3 b3, ∃ S : Finset ℝ, ∀ s ∈ Ioo as bs, s ∉ S →
      HasDerivAt (fun s => F r s) (Fs r s) s)
    {d3l d3h dsl dsh : ℝ} (hb3 : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, F3 r s ∈ Icc d3l d3h)
    (hbs : ∀ r ∈ Icc a3 b3, ∀ s ∈ Icc as bs, Fs r s ∈ Icc dsl dsh)
    {x3 e3 xs es : ℝ} (p3 : PickMin a3 b3 d3l d3h x3 e3) (ps : PickMin as bs dsl dsh xs es)
    {r s : ℝ} (hr : r ∈ Icc a3 b3) (hs' : s ∈ Icc as bs) : F x3 xs - e3 - es ≤ F r s := by
  have h1 := pickMin_sound_off (g := fun r => F r s) (g' := fun r => F3 r s) (c3 s hs')
    (h3 s hs') (fun r hr => hb3 r hr s hs') p3 hr
  have h2 := pickMin_sound_off (g := fun s => F x3 s) (g' := fun s => Fs x3 s)
    (cs x3 p3.1) (hs x3 p3.1) (fun s hs => hbs x3 p3.1 s hs) ps hs'
  linarith

/-! ## `Λ/(π r₂²)` along a line -/

/-- The affine function `A + B x`. -/
def aff (A B x : ℝ) : ℝ := A + B * x

theorem hasDerivAt_aff (A B x : ℝ) : HasDerivAt (aff A B) B x := by
  have := ((hasDerivAt_id x).const_mul B).const_add A
  rw [mul_one] at this
  exact this

theorem aff_ne_zero {A B x : ℝ} (hB : B ≠ 0) (hx : x ≠ -A / B) : aff A B x ≠ 0 := by
  intro h
  apply hx
  unfold aff at h
  field_simp
  linarith

/-- The derivative of `Λ(r₂, g, ρ)/(π r₂²)` with the rates `(a, b, c)` of `(r₂, g, ρ)`, at the value
`F` of the quotient. -/
def fcDL (r2 g ρ F a b c : ℝ) : ℝ :=
  lensDC r2 g ρ a b c / (Real.pi * r2 ^ 2) - 2 * F * a / r2

/-- `Λ(r₂, g, ρ)/(π r₂²)`. -/
def fcQ (r2 g ρ : ℝ) : ℝ := (Real.pi * r2 ^ 2)⁻¹ * lens r2 g ρ

theorem hasDerivAt_fcQ {s t ρ : ℝ → ℝ} {s' t' ρ' τ : ℝ} (hs : HasDerivAt s s' τ)
    (ht : HasDerivAt t t' τ) (hρ : HasDerivAt ρ ρ' τ) (h0 : 0 < s τ) (h1 : 0 < t τ)
    (h2 : 0 < ρ τ) (hA : ρ τ ≠ s τ + t τ) (hB : ρ τ ≠ s τ - t τ) (hC : ρ τ ≠ t τ - s τ) :
    HasDerivAt (fun y => fcQ (s y) (t y) (ρ y))
      (fcDL (s τ) (t τ) (ρ τ) (fcQ (s τ) (t τ) (ρ τ)) s' t' ρ') τ := by
  have hL := hasDerivAt_lens_clamp hs ht hρ h0 h1 h2 hA hB hC
  have hD : HasDerivAt (fun y => Real.pi * s y ^ 2) (Real.pi * (2 * s τ * s')) τ := by
    have := (hs.pow 2).const_mul Real.pi
    convert this using 1
    simp
  have hD0 : Real.pi * s τ ^ 2 ≠ 0 := by positivity
  have hI := hD.inv hD0
  have := hI.mul hL
  unfold fcQ fcDL
  refine this.congr_deriv ?_
  simp only [Pi.inv_apply]
  field_simp
  ring

/-- **`Λ(r₂, g, ρ)/(π r₂²)` on a segment** where `r₂ = a0 + a1 x`, `g = b0 + b1 x`, `ρ = d0 + d1 x`
are positive and the transition functions `ρ - r₂ - g`, `ρ - r₂ + g`, `ρ + r₂ - g` have nonzero
slopes: continuous, and differentiable off a finite set with derivative `fcDL`. -/
theorem fcLine_slope {a b d : ℝ → ℝ} {a0 a1 b0 b1 d0 d1 lo hi : ℝ}
    (ha : ∀ x, a x = a0 + a1 * x) (hb : ∀ x, b x = b0 + b1 * x) (hd : ∀ x, d x = d0 + d1 * x)
    (hpos : ∀ x ∈ Icc lo hi, 0 < a x ∧ 0 < b x ∧ 0 < d x)
    (k1 : d1 - a1 - b1 ≠ 0) (k2 : d1 - a1 + b1 ≠ 0) (k3 : d1 + a1 - b1 ≠ 0) :
    ContinuousOn (fun x => fcQ (a x) (b x) (d x)) (Icc lo hi) ∧
      ∃ S : Finset ℝ, ∀ x ∈ Ioo lo hi, x ∉ S →
        HasDerivAt (fun x => fcQ (a x) (b x) (d x))
          (fcDL (a x) (b x) (d x) (fcQ (a x) (b x) (d x)) a1 b1 d1) x := by
  have ea : a = aff a0 a1 := funext ha
  have eb : b = aff b0 b1 := funext hb
  have ed : d = aff d0 d1 := funext hd
  subst ea eb ed
  have ca : Continuous (aff a0 a1) := by unfold aff; fun_prop
  have cb : Continuous (aff b0 b1) := by unfold aff; fun_prop
  have cd : Continuous (aff d0 d1) := by unfold aff; fun_prop
  refine ⟨?_, ?_⟩
  · have hl := continuousOn_lens_comp ca.continuousOn cb.continuousOn cd.continuousOn hpos
    unfold fcQ
    refine ContinuousOn.mul ?_ hl
    refine ContinuousOn.inv₀ (continuousOn_const.mul (ca.continuousOn.pow 2)) fun x hx => ?_
    exact mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hpos x hx).1.ne')
  · refine ⟨{-(d0 - a0 - b0) / (d1 - a1 - b1), -(d0 - a0 + b0) / (d1 - a1 + b1),
      -(d0 + a0 - b0) / (d1 + a1 - b1)}, fun x hx hxS => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxS
    obtain ⟨n1, n2, n3⟩ := hxS
    have hp := hpos x (Ioo_subset_Icc_self hx)
    have e1 := aff_ne_zero k1 n1
    have e2 := aff_ne_zero k2 n2
    have e3 := aff_ne_zero k3 n3
    unfold aff at e1 e2 e3
    refine hasDerivAt_fcQ (hasDerivAt_aff a0 a1 x) (hasDerivAt_aff b0 b1 x)
      (hasDerivAt_aff d0 d1 x) hp.1 hp.2.1 hp.2.2 ?_ ?_ ?_
    · intro h; apply e1; unfold aff at h; linarith
    · intro h; apply e2; unfold aff at h; linarith
    · intro h; apply e3; unfold aff at h; linarith

end Gap2

end

end TSPConstantL2
