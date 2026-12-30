/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.LensDeriv

/-!
# G9(f): `A_x` is nondecreasing in `r₃` at fixed `u` (Lemma 3.7(f) of the proof note)

For `|x| = r₃ + u`, `u ≥ 0`, the far disc `X = B(x, g)` has radius `g(r₃) = (r₃ + u - c - t)/κ - r₃`,
affine in `r₃` with slope `g' = 1/κ - 1`. For `1/3 < κ ≤ 2/3` (so `1/2 ≤ g' < 2`; the run has
`κ = 0.54`) the area `A(r₃) = |X \ B(o, r₃)|` is nondecreasing in `r₃ > 0` (`Ax_mono_r3`).

Proof (no slice comparison applies: at fixed `g` the area decreases in `r₃`, so the growth of `g`
must be weighed against it). `A = π g² - lens(g, r₃, r₃ + u)` for `g ≥ 0`. Off the two values of
`r₃` where `g = u` or `g = 2r₃ + u` (tangencies), `A` is differentiable with
`A' = 2πgg'` (discs apart), `2π(gg' - r₃)` (`O` inside `X`) or, for crossing discs,
`A' = 2gg'(π - θ_X) - 2r₃(θ_O - sin θ_O)` (`deriv_far_area_nonneg`); all three are `≥ 0`
(the last by `θ_X ≤ π/2 - θ_O/2`, `g ≥ 2r₃ sin(θ_O/2)` and Jordan's inequality). `A` is continuous
(`lens_eq_lensClamp`), and `le_of_hasDerivAt_nonneg_off_finset` gives monotonicity.
-/

open MeasureTheory Set Filter Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Monotonicity from a nonnegative derivative off a finite set -/

/-- A function continuous on `[a, b]` with a nonnegative derivative at every interior point outside
a finite set satisfies `f a ≤ f b`. -/
theorem le_of_hasDerivAt_nonneg_off_finset (S : Finset ℝ) :
    ∀ {f : ℝ → ℝ} {a b : ℝ}, a ≤ b → ContinuousOn f (Icc a b) →
      (∀ x ∈ Ioo a b, x ∉ S → ∃ d, HasDerivAt f d x ∧ 0 ≤ d) → f a ≤ f b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro f a b hab hf hd
    have hD : ∀ x ∈ interior (Icc a b), ∃ d, HasDerivAt f d x ∧ 0 ≤ d := by
      intro x hx
      rw [interior_Icc] at hx
      exact hd x hx (Finset.notMem_empty x)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
      (fun x hx => (hD x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hD x hx).choose_spec.1.deriv]; exact (hD x hx).choose_spec.2)
    exact hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  | insert c S hcS ih =>
    intro f a b hab hf hd
    by_cases hc : c ∈ Ioo a b
    · have h1 : f a ≤ f c := ih hc.1.le (hf.mono (Icc_subset_Icc_right hc.2.le))
        fun x hx hxS => hd x ⟨hx.1, hx.2.trans hc.2⟩ (by
          rw [Finset.mem_insert]; push Not; exact ⟨hx.2.ne, hxS⟩)
      have h2 : f c ≤ f b := ih hc.2.le (hf.mono (Icc_subset_Icc_left hc.1.le))
        fun x hx hxS => hd x ⟨hc.1.trans hx.1, hx.2⟩ (by
          rw [Finset.mem_insert]; push Not; exact ⟨hx.1.ne', hxS⟩)
      exact h1.trans h2
    · exact ih hab hf fun x hx hxS => hd x hx (by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hc (h ▸ hx), hxS⟩)

/-! ## The derivative in the crossing case -/

/-- **The derivative of `A` in the crossing case is nonnegative**: for crossing discs of radii
`g, r > 0` at distance `ρ = r + u ≥ r` and `g' ≥ 1/2`,
`2πgg' - (2gθ_X g' + 2rθ_O - √P/ρ) ≥ 0`. -/
theorem deriv_far_area_nonneg {g r u g' : ℝ} (hu : 0 ≤ u) (hg' : 1 / 2 ≤ g')
    (hc : LensCross g r (r + u)) :
    0 ≤ 2 * Real.pi * g * g' -
      (2 * g * lensAng g r (r + u) * g' + 2 * r * lensAng r g (r + u) * 1 -
        √(lensP g r (r + u)) / (r + u) * 1) := by
  have hg := hc.1
  have hr := hc.2.1
  have hρ := hc.rho_pos
  have hcr := hc.symm
  have hlt : g < r + u + r := by
    have := (abs_lt.mp hc.2.2.1).2
    linarith
  generalize hρdef : r + u = ρ at hc hcr hρ hlt ⊢
  have hsin : √(lensP g r ρ) / ρ = 2 * r * Real.sin (lensAng r g ρ) := by
    rw [sin_lensAng hr hρ, lensP_comm]
    field_simp
  have hθ0 : 0 ≤ lensAng r g ρ := Real.arccos_nonneg _
  have hθπ : lensAng r g ρ ≤ Real.pi := Real.arccos_le_pi _
  have hc2 : Real.cos (lensAng r g ρ) = lensCos r g ρ := cos_lensAng hcr
  generalize hθ : lensAng r g ρ = θ at hsin hθ0 hθπ hc2 ⊢
  generalize hθ1 : lensAng g r ρ = θ1
  have hS0 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have h3 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    rw [h2]; linarith
  generalize hS : Real.sin (θ / 2) = S at hS0 hcos
  -- cos θ_X ≥ S
  have hc1nn : 0 ≤ lensCos g r ρ := by
    unfold lensCos
    apply div_nonneg _ (by positivity)
    nlinarith
  have hpoly : lensCos g r ρ ^ 2 - (1 - lensCos r g ρ) / 2 =
      (ρ - r) * ((ρ + r) ^ 2 - g ^ 2) * (g ^ 2 + r * (ρ - r)) / (4 * ρ ^ 2 * g ^ 2 * r) := by
    unfold lensCos
    field_simp
    ring
  have hpoly0 : 0 ≤ (ρ - r) * ((ρ + r) ^ 2 - g ^ 2) * (g ^ 2 + r * (ρ - r)) /
      (4 * ρ ^ 2 * g ^ 2 * r) := by
    have h1 : 0 ≤ (ρ + r) ^ 2 - g ^ 2 := by
      have : 0 < ρ + r - g := by linarith
      nlinarith
    have h2 : 0 ≤ ρ - r := by linarith
    positivity
  have hSsq : S ^ 2 ≤ lensCos g r ρ ^ 2 := by
    have : S ^ 2 = (1 - lensCos r g ρ) / 2 := by rw [← hc2, hcos]; ring
    rw [this]; linarith
  have hSc : S ≤ lensCos g r ρ := by nlinarith
  -- θ_X ≤ π/2 - θ/2
  have hθ1le : θ1 ≤ Real.pi / 2 - θ / 2 := by
    have h1 : θ1 ≤ Real.arccos S := by rw [← hθ1]; exact Real.arccos_le_arccos hSc
    have h2 : Real.arccos S = Real.pi / 2 - θ / 2 := by
      rw [← hS, ← Real.cos_pi_div_two_sub, Real.arccos_cos (by linarith) (by linarith)]
    linarith
  -- g ≥ 2 r S
  have hg2 : g ^ 2 - (2 * r * S) ^ 2 = (ρ - r) * (g ^ 2 + r * (ρ - r)) / ρ := by
    have : (2 * r * S) ^ 2 = 2 * r ^ 2 * (1 - lensCos r g ρ) := by
      rw [← hc2, hcos]; ring
    rw [this]
    unfold lensCos
    field_simp
    ring
  have hgS : 2 * r * S ≤ g := by
    have h2 : 0 ≤ ρ - r := by linarith
    have h0 : 0 ≤ (ρ - r) * (g ^ 2 + r * (ρ - r)) / ρ := by positivity
    have h2rS : 0 ≤ 2 * r * S := by positivity
    nlinarith
  -- Jordan's inequality
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hJ : θ / Real.pi ≤ S := by
    have := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    rw [hS] at this
    calc θ / Real.pi = 2 / Real.pi * (θ / 2) := by field_simp
      _ ≤ S := this
  have hsinθ : 2 * Real.pi * (θ - Real.sin θ) ≤ θ * (Real.pi + θ) := by
    rcases le_total θ (Real.pi / 2) with h | h
    · have hs := mul_le_mul_of_nonneg_left (Real.mul_le_sin hθ0 h) hpi.le
      have e : Real.pi * (2 / Real.pi * θ) = 2 * θ := by field_simp
      rw [e] at hs
      have h4 : 0 ≤ θ * (4 - Real.pi) := mul_nonneg hθ0 (by linarith)
      nlinarith [sq_nonneg θ]
    · have hs := mul_le_mul_of_nonneg_left
        (Real.mul_le_sin (x := Real.pi - θ) (by linarith) (by linarith)) hpi.le
      rw [Real.sin_pi_sub] at hs
      have e : Real.pi * (2 / Real.pi * (Real.pi - θ)) = 2 * (Real.pi - θ) := by field_simp
      rw [e] at hs
      have h4 : 0 ≤ (Real.pi - θ) * (4 - θ) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  -- assemble
  rw [hsin]
  have hA : 0 ≤ g' * (Real.pi / 2 + θ / 2) := by positivity
  have e1 : g * g' * (Real.pi / 2 + θ / 2) ≤ g * g' * (Real.pi - θ1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e2 : (2 * r * S) * (g' * (Real.pi / 2 + θ / 2)) ≤ g * (g' * (Real.pi / 2 + θ / 2)) :=
    mul_le_mul_of_nonneg_right hgS hA
  have e3 : (θ / Real.pi) * (2 * r * (g' * (Real.pi / 2 + θ / 2))) ≤
      S * (2 * r * (g' * (Real.pi / 2 + θ / 2))) :=
    mul_le_mul_of_nonneg_right hJ (by positivity)
  have e4 : (1 / 2) * (2 * r * (θ / Real.pi) * (Real.pi / 2 + θ / 2)) ≤
      g' * (2 * r * (θ / Real.pi) * (Real.pi / 2 + θ / 2)) :=
    mul_le_mul_of_nonneg_right hg' (by positivity)
  have e5 : r * (θ - Real.sin θ) ≤ (1 / 2) * (2 * r * (θ / Real.pi) * (Real.pi / 2 + θ / 2)) := by
    have : (1 / 2) * (2 * r * (θ / Real.pi) * (Real.pi / 2 + θ / 2)) =
        r * (θ * (Real.pi + θ)) / (2 * Real.pi) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hsinθ hr.le
    linarith
  have chain : r * (θ - Real.sin θ) ≤ g * g' * (Real.pi - θ1) := by
    have q1 : g * (g' * (Real.pi / 2 + θ / 2)) = g * g' * (Real.pi / 2 + θ / 2) := by ring
    have q2 : (2 * r * S) * (g' * (Real.pi / 2 + θ / 2)) =
        S * (2 * r * (g' * (Real.pi / 2 + θ / 2))) := by ring
    have q3 : (θ / Real.pi) * (2 * r * (g' * (Real.pi / 2 + θ / 2))) =
        g' * (2 * r * (θ / Real.pi) * (Real.pi / 2 + θ / 2)) := by ring
    linarith
  linarith

/-! ## Continuity of the lens area off zero radii -/

theorem continuousAt_lensClamp_comp {s t ρ : ℝ → ℝ} {x : ℝ} (hs : ContinuousAt s x)
    (ht : ContinuousAt t x) (hρ : ContinuousAt ρ x) (hs0 : s x ≠ 0) (ht0 : t x ≠ 0)
    (hρ0 : ρ x ≠ 0) : ContinuousAt (fun y => lensClamp (s y) (t y) (ρ y)) x := by
  have d1 : 2 * ρ x * s x ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero two_ne_zero hρ0) hs0
  have d2 : 2 * ρ x * t x ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero two_ne_zero hρ0) ht0
  have f1 : ContinuousAt (fun y => (ρ y ^ 2 + s y ^ 2 - t y ^ 2) / (2 * ρ y * s y)) x :=
    (((hρ.pow 2).add (hs.pow 2)).sub (ht.pow 2)).div ((continuousAt_const.mul hρ).mul hs) d1
  have f2 : ContinuousAt (fun y => (ρ y ^ 2 + t y ^ 2 - s y ^ 2) / (2 * ρ y * t y)) x :=
    (((hρ.pow 2).add (ht.pow 2)).sub (hs.pow 2)).div ((continuousAt_const.mul hρ).mul ht) d2
  have a1 := Real.continuous_arccos.continuousAt.comp f1
  have a2 := Real.continuous_arccos.continuousAt.comp f2
  have m1 : ContinuousAt (fun y => max 0 (s y + t y - ρ y)) x :=
    continuousAt_const.max ((hs.add ht).sub hρ)
  have m2 : ContinuousAt (fun y => max 0 (ρ y + s y - t y)) x :=
    continuousAt_const.max ((hρ.add hs).sub ht)
  have m3 : ContinuousAt (fun y => max 0 (ρ y - s y + t y)) x :=
    continuousAt_const.max ((hρ.sub hs).add ht)
  have sq := ((((m1.mul m2).mul m3).mul ((hρ.add hs).add ht)).sqrt).div_const 2
  exact (((hs.pow 2).mul a1).add ((ht.pow 2).mul a2)).sub sq

/-! ## The far area as a function of `r₃` -/

/-- The radius `g(r) = (r + u - c - t)/κ - r` of the far disc at `|x| = r + u`, `r₃ = r`. -/
def gFar (κ c t u r : ℝ) : ℝ := (r + u - c - t) / κ - r

/-- The far area `A(r) = |B(x, g(r)) \ B(o, r)|` with `x = (r + u) v`. -/
def AFar (κ c t u : ℝ) (v : Pt) (r : ℝ) : ℝ :=
  area (cdisk (ray v (r + u)) (gFar κ c t u r) \ cdisk (0, 0) r)

theorem hasDerivAt_gFar (κ c t u r : ℝ) : HasDerivAt (gFar κ c t u) (1 / κ - 1) r := by
  have h := (((((hasDerivAt_id' r).add_const u).sub_const c).sub_const t).div_const κ).sub
    (hasDerivAt_id' r)
  unfold gFar
  convert h using 1

theorem gFar_eq (κ c t u r : ℝ) (hκ : κ ≠ 0) :
    gFar κ c t u r = gFar κ c t u 0 + (1 / κ - 1) * r := by
  unfold gFar; field_simp; ring

theorem AFar_eq {κ c t u : ℝ} {v : Pt} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {r : ℝ} (hr : 0 ≤ r + u)
    (hg : 0 ≤ gFar κ c t u r) :
    AFar κ c t u v r = Real.pi * gFar κ c t u r ^ 2 - lens (gFar κ c t u r) r (r + u) := by
  unfold AFar
  rw [area_cdisk_sdiff_eq _ _ hg]
  congr 2
  show nrm (ray v (r + u)) = r + u
  exact nrm_ray hv hr

theorem AFar_le_zero {κ c t u : ℝ} {v : Pt} {r : ℝ} (hg : gFar κ c t u r ≤ 0) :
    AFar κ c t u v r ≤ 0 := by
  unfold AFar
  rcases hg.lt_or_eq with h | h
  · rw [WP_N3a.cdisk_eq_empty _ h, empty_sdiff, area, measure_empty, ENNReal.toReal_zero]
  · calc _ ≤ area (cdisk (ray v (r + u)) (gFar κ c t u r)) :=
          area_le_area sdiff_subset (volume_cdisk_ne_top _ _)
      _ = 0 := by rw [WP_N3a.area_cdisk_eq _ h.ge, h]; ring

/-- **G9(f) (Lemma 3.7(f))**: for `1/3 < κ ≤ 2/3` and `u ≥ 0`, the far area
`A(r₃) = |B(x, g) \ B(o, r₃)|` with `|x| = r₃ + u` is nondecreasing in `r₃ > 0`. -/
theorem AFar_mono {κ c t u : ℝ} (hκ1 : 1 / 3 < κ) (hκ2 : κ ≤ 2 / 3) (hu : 0 ≤ u) {v : Pt}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') :
    AFar κ c t u v r ≤ AFar κ c t u v r' := by
  have hκ : 0 < κ := by linarith
  set g' := 1 / κ - 1 with hg'
  have hg'2 : 1 / 2 ≤ g' := by
    rw [hg', le_sub_iff_add_le, le_div_iff₀ hκ]; linarith
  have hg'3 : g' < 2 := by
    rw [hg', sub_lt_iff_lt_add, div_lt_iff₀ hκ]; linarith
  set g := gFar κ c t u with hgdef
  have hgaff : ∀ y, g y = g 0 + g' * y := fun y => gFar_eq κ c t u y hκ.ne'
  have hgd : ∀ y, HasDerivAt g g' y := fun y => hasDerivAt_gFar κ c t u y
  rcases le_or_gt (g r) 0 with hg0 | hg0
  · exact (AFar_le_zero hg0).trans (area_nonneg _)
  -- g > 0 on [r, r']
  have hgpos : ∀ y, r ≤ y → 0 < g y := by
    intro y hy
    rw [hgaff y]; rw [hgaff r] at hg0
    nlinarith
  set F : ℝ → ℝ := fun y => Real.pi * g y ^ 2 - lens (g y) y (y + u) with hF
  have hAF : ∀ y, r ≤ y → AFar κ c t u v y = F y := fun y hy =>
    AFar_eq hv (by linarith) (hgpos y hy).le
  rw [hAF r le_rfl, hAF r' hrr]
  -- continuity
  have hcont : ContinuousOn F (Icc r r') := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hr hy.1
    have hgy := hgpos y hy.1
    have hcl : ContinuousAt (fun z => Real.pi * g z ^ 2 - lensClamp (g z) z (z + u)) y :=
      (continuousAt_const.mul ((hgd y).continuousAt.pow 2)).sub
        (continuousAt_lensClamp_comp (hgd y).continuousAt continuousAt_id
          (continuousAt_id.add continuousAt_const) hgy.ne' hy0.ne' (by simp; linarith))
    refine (hcl.continuousWithinAt).congr (fun z hz => ?_) ?_
    · have hz0 : 0 < z := lt_of_lt_of_le hr hz.1
      simp only [hF]
      rw [lens_eq_lensClamp (hgpos z hz.1) hz0 (by linarith)]
    · simp only [hF]
      rw [lens_eq_lensClamp hgy hy0 (by linarith)]
  -- the two tangency values of `r`
  have hg'0 : g' ≠ 0 := by linarith
  have h2g : 2 - g' ≠ 0 := by linarith
  refine le_of_hasDerivAt_nonneg_off_finset {(u - g 0) / g', (g 0 - u) / (2 - g')} hrr hcont ?_
  intro y hy hyS
  have hy0 : 0 < y := lt_of_lt_of_le hr hy.1.le
  have hgy := hgpos y hy.1.le
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
  push Not at hyS
  have hne1 : g y ≠ u := by
    intro h; apply hyS.1; rw [hgaff y] at h; rw [eq_div_iff hg'0]; linear_combination h
  have hne2 : g y ≠ 2 * y + u := by
    intro h; apply hyS.2; rw [hgaff y] at h; rw [eq_div_iff h2g]; linear_combination -h
  have hρd : HasDerivAt (fun z => z + u) 1 y := (hasDerivAt_id' y).add_const u
  have hsq : HasDerivAt (fun z => Real.pi * g z ^ 2) (Real.pi * (↑2 * g y ^ (2 - 1) * g')) y :=
    ((hgd y).pow 2).const_mul Real.pi
  have hsqe : Real.pi * (↑2 * g y ^ (2 - 1) * g') = 2 * Real.pi * g y * g' := by norm_num; ring
  have hpos : ∀ᶠ z in 𝓝 y, 0 < z := continuousAt_const.eventually_lt continuousAt_id hy0
  rcases lt_or_gt_of_ne hne1 with h1 | h1
  · -- the discs are apart: `lens = 0` near `y`
    refine ⟨Real.pi * (↑2 * g y ^ (2 - 1) * g'), ?_, by rw [hsqe]; positivity⟩
    refine (hsq.sub_const 0).congr_of_eventuallyEq ?_
    filter_upwards [(hgd y).continuousAt.eventually_lt continuousAt_const h1, hpos] with z hz hz0
    simp only [hF]
    rw [lens_of_add_le (by rw [abs_of_pos (by linarith)]; linarith)]
  rcases lt_or_gt_of_ne hne2 with h2 | h2
  · -- crossing discs
    have hc : LensCross (g y) y (y + u) := by
      refine ⟨hgy, hy0, ?_, by linarith⟩
      rw [abs_lt]; constructor <;> linarith
    have hl := hasDerivAt_lens_comp (t := fun z => z) (hgd y) (hasDerivAt_id' y) hρd hc
    refine ⟨_, hsq.sub hl, ?_⟩
    have := deriv_far_area_nonneg hu hg'2 hc
    rw [hsqe]
    exact this
  · -- `B(o, y)` inside `X`: `lens = π y²` near `y`
    have hy2 : HasDerivAt (fun z => Real.pi * z ^ 2) (Real.pi * (↑2 * y ^ (2 - 1) * 1)) y :=
      ((hasDerivAt_id' y).pow 2).const_mul Real.pi
    refine ⟨Real.pi * (↑2 * g y ^ (2 - 1) * g') - Real.pi * (↑2 * y ^ (2 - 1) * 1),
      ?_, ?_⟩
    · refine (hsq.sub hy2).congr_of_eventuallyEq ?_
      have hcz : ContinuousAt (fun z => 2 * z + u) y :=
        (continuousAt_const.mul continuousAt_id).add continuousAt_const
      filter_upwards [hcz.eventually_lt (hgd y).continuousAt h2, hpos] with z hz hz0
      simp only [hF]
      rw [lens_of_le_abs_sub (by linarith) (by linarith)
        (by rw [abs_of_pos (by linarith : 0 < z + u), abs_of_pos (by linarith : 0 < g z - z)];
            linarith),
        min_eq_right (by linarith)]
      rfl
    · have hy2e : Real.pi * (↑2 * y ^ (2 - 1) * 1) = 2 * Real.pi * y := by norm_num; ring
      rw [hsqe, hy2e]
      have h3 : y ≤ g y * g' := by nlinarith [mul_nonneg hgy.le (sub_nonneg.2 hg'2)]
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      nlinarith

/-- **G9(f) for `Ax`**: with `|p₃| = r₃` and `x = (r₃ + u) v`, `A_x` is nondecreasing in `r₃ > 0`
(`1/3 < κ ≤ 2/3`, `u ≥ 0`). -/
theorem Ax_mono_r3 {κ c t u : ℝ} (hκ1 : 1 / 3 < κ) (hκ2 : κ ≤ 2 / 3) (hu : 0 ≤ u) {v : Pt}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) {p3 p3' : Pt} (hp : 0 < nrm p3) (h : nrm p3 ≤ nrm p3') :
    Ax κ c t p3 (ray v (nrm p3 + u)) ≤ Ax κ c t p3' (ray v (nrm p3' + u)) := by
  have e : ∀ q : Pt, 0 ≤ nrm q → Ax κ c t q (ray v (nrm q + u)) = AFar κ c t u v (nrm q) := by
    intro q hq
    unfold Ax AFar gdisk Od gFar wR
    rw [nrm_ray hv (by linarith)]
  rw [e p3 hp.le, e p3' (hp.le.trans h)]
  exact AFar_mono hκ1 hκ2 hu hv hp h

end Gap2

end

end TSPConstantL2
