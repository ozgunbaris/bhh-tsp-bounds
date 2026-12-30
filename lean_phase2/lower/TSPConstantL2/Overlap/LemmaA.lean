/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.LensCalc
import TSPConstantL2.Overlap.BoxDiscs
import TSPConstant.Geom.Lens.Area

/-!
# Lemma A: `A = |B(x, g) \ B(o, r₃)|` is nondecreasing in `r₃`

Lemma A of `gap2/verified_proto/README_A3.md` (Lemma 3.7(f) and Section 4.7 of the proof note), used
by Lemma O7 for `A⁻ = A(r₃^lo, u_a)` and `A⁺ = A(r₃^hi, u_b)` (with the monotonicity in `u` from
Lemma O4(b)). For a far point `x = (r₃ + u) e(θ)`, `u ≥ 0`, with `g = g_{r₃}(r₃ + u) = a + k r₃`
(`a = (u - c - t)/κ`, `k = 1/κ - 1`), `lemmaA` states that `A(r₃) = |B(x, g) \ B(o, r₃)|` is
nondecreasing in `r₃ > 0` when `π²/12 ≤ k < 2` (`κ = 0.54` gives `k = 0.85185`).

* `volume_real_sdiff_eq`: `A = π max(g, 0)² - Λ(r₃, g, r₃ + u)` with the phase-1 lens area `Λ`.
* `Fa_mono`: `Fa a k u r = π max(a + kr, 0)² - Λ(r, a + kr, r + u)` is nondecreasing on `r > 0`.
  Below `L` the discs are disjoint (`g ≤ u`, `Fa = π max(g, 0)²`) or `B(o, r) ⊆ X`
  (`g ≥ 2r + u`, `Fa = π(g² - r²)`, nondecreasing because `k ≥ 1/2`); above `L` they cross,
  `Fa' = 2gk(π - β) - 2rα + √P/ρ ≥ 0` (`hasDerivAt_Fa`, `lemA_deriv_nonneg`), and `Fa` is
  continuous on `r > 0` (`continuousAt_Fa`).
-/

open MeasureTheory Set Real Filter Topology

namespace TSPConstantL2.Overlap

noncomputable section

open BHHBounds (Pt euclidDist sqDist)
open TSPConstant (cdisk area lens lensArccos lensClamp)

theorem lensArccos_eq_lensAc (s t ρ : ℝ) : lensArccos s t ρ = lensAc s t ρ := rfl

/-- `π max(a + kr, 0)² - Λ(r, a + kr, r + u)`. -/
def Fa (a k u r : ℝ) : ℝ := π * max (a + k * r) 0 ^ 2 - lens r (a + k * r) (r + u)

theorem Fa_nonneg {a k u r : ℝ} (hr : 0 ≤ r) : 0 ≤ Fa a k u r := by
  unfold Fa
  rcases le_or_gt (a + k * r) 0 with hg | hg
  · rw [TSPConstant.lens_of_nonpos_right hg, max_eq_right hg]; simp
  · have h1 := TSPConstant.lens_le_pi_mul_sq_min r (a + k * r) (r + u)
    have h2 : min r (a + k * r) ^ 2 ≤ max (a + k * r) 0 ^ 2 := by
      rw [max_eq_left hg.le]
      exact pow_le_pow_left₀ (le_min hr hg.le) (min_le_right _ _) 2
    nlinarith [Real.pi_pos]

theorem Fa_le (a k u r : ℝ) : Fa a k u r ≤ π * max (a + k * r) 0 ^ 2 := by
  unfold Fa; linarith [TSPConstant.lens_nonneg r (a + k * r) (r + u)]

/-- `Fa` is continuous at every `r > 0`. -/
theorem continuousAt_Fa {a k u x : ℝ} (hx : 0 < x) (hu : 0 ≤ u) : ContinuousAt (Fa a k u) x := by
  have hg_c : ContinuousAt (fun y : ℝ => a + k * y) x := by fun_prop
  rcases le_or_gt (a + k * x) 0 with hg | hg
  · have hF0 : Fa a k u x = 0 := by
      unfold Fa; rw [TSPConstant.lens_of_nonpos_right hg, max_eq_right hg]; simp
    have hup : ContinuousAt (fun y : ℝ => π * max (a + k * y) 0 ^ 2) x := by fun_prop
    have h0 : Tendsto (fun y : ℝ => π * max (a + k * y) 0 ^ 2) (𝓝 x) (𝓝 0) := by
      have := hup.tendsto
      rwa [show π * max (a + k * x) 0 ^ 2 = 0 by simp [max_eq_right hg]] at this
    rw [ContinuousAt, hF0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_gt_nhds hx] with y hy using Fa_nonneg hy.le
    · exact Eventually.of_forall fun y => Fa_le a k u y
  · have hev : ∀ᶠ y in 𝓝 x, 0 < y ∧ 0 < a + k * y :=
      (eventually_gt_nhds hx).and (hg_c.tendsto.eventually (eventually_gt_nhds hg))
    have heq : (fun y => π * (a + k * y) ^ 2 - lensClamp y (a + k * y) (y + u)) =ᶠ[𝓝 x]
        Fa a k u := by
      filter_upwards [hev] with y hy
      unfold Fa
      rw [max_eq_left hy.2.le, TSPConstant.lens_eq_lensClamp hy.1 hy.2 (by linarith [hy.1])]
    refine ContinuousAt.congr ?_ heq
    have hxu : 0 < x + u := by linarith
    have hd1 : 2 * (x + u) * x ≠ 0 := by positivity
    have hd2 : 2 * (x + u) * (a + k * x) ≠ 0 := by positivity
    unfold lensClamp
    fun_prop (disch := assumption)

/-- In the crossing regime `u < a + kx < 2x + u`, `Fa' = 2gk(π - β) - 2xα + √P/ρ`. -/
theorem hasDerivAt_Fa {a k u x : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hgu : u < a + k * x)
    (hg2 : a + k * x < 2 * x + u) :
    HasDerivAt (Fa a k u)
      (2 * (a + k * x) * k * (π - Real.arccos (cosA (a + k * x) x (x + u))) -
        2 * x * Real.arccos (cosA x (a + k * x) (x + u)) +
          √(Pq x (a + k * x) (x + u)) / (x + u)) x := by
  have hg_c : ContinuousAt (fun y : ℝ => a + k * y) x := by fun_prop
  have hc2 : ContinuousAt (fun y : ℝ => 2 * y + u) x := by fun_prop
  have hev : ∀ᶠ y in 𝓝 x, 0 < y ∧ u < a + k * y ∧ a + k * y < 2 * y + u :=
    (eventually_gt_nhds hx).and ((hg_c.tendsto.eventually (eventually_gt_nhds hgu)).and
      (hg_c.eventually_lt hc2 hg2))
  have heq : Fa a k u =ᶠ[𝓝 x] fun y => π * (a + k * y) ^ 2 - lensAc y (a + k * y) (y + u) := by
    filter_upwards [hev] with y hy
    obtain ⟨hy0, hy1, hy2⟩ := hy
    have hgy : 0 < a + k * y := by linarith
    unfold Fa
    rw [max_eq_left hgy.le, TSPConstant.lens_eq_lensArccos hy0 hgy
      (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) (by linarith), lensArccos_eq_lensAc]
  have hgx : 0 < a + k * x := by linarith
  have hL := hasDerivAt_lensPath hx hgx (by linarith)
    (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) (by linarith : x + u < x + (a + k * x))
  have hQ : HasDerivAt (fun y : ℝ => π * (a + k * y) ^ 2) (π * (2 * (a + k * x) * k)) x := by
    have e := ((((hasDerivAt_id x).const_mul k).const_add a).pow 2).const_mul π
    exact e.congr_deriv (by simp only [id]; norm_num)
  refine ((hQ.sub hL).congr_deriv ?_).congr_of_eventuallyEq heq
  ring

/-- **`Fa` is nondecreasing on `r > 0`** for `π²/12 ≤ k < 2`, `u ≥ 0`. -/
theorem Fa_mono {a k u : ℝ} (hk : π ^ 2 / 12 ≤ k) (hk2 : k < 2) (hu : 0 ≤ u) :
    MonotoneOn (Fa a k u) (Ioi 0) := by
  have hpi3 := Real.pi_gt_three
  have hk12 : 1 / 2 ≤ k := le_trans (by nlinarith) hk
  have hk0 : 0 < k := by linarith
  have h2k : 0 < 2 - k := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = if a ≤ u then (u - a) / k else (a - u) / (2 - k) := ⟨_, rfl⟩
  -- below `L`
  have low : ∀ x y, 0 < x → x ≤ y → y ≤ L → Fa a k u x ≤ Fa a k u y := by
    intro x y hx hxy hyL
    by_cases hau : a ≤ u
    · rw [hL, if_pos hau] at hyL
      have hreg : ∀ z, 0 < z → z ≤ (u - a) / k → Fa a k u z = π * max (a + k * z) 0 ^ 2 := by
        intro z hz hzL
        have : k * z ≤ u - a := by rw [le_div_iff₀ hk0] at hzL; linarith
        unfold Fa
        rw [TSPConstant.lens_of_add_le (by rw [abs_of_pos (by linarith)]; linarith), sub_zero]
      rw [hreg x hx (hxy.trans hyL), hreg y (hx.trans_le hxy) hyL]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) ?_ 2) Real.pi_pos.le
      exact max_le_max (by nlinarith) le_rfl
    · push Not at hau
      rw [hL, if_neg (not_le.2 hau)] at hyL
      have hreg : ∀ z, 0 < z → z ≤ (a - u) / (2 - k) →
          Fa a k u z = π * (a + k * z) ^ 2 - π * z ^ 2 ∧ 2 * z + u ≤ a + k * z := by
        intro z hz hzL
        have h1 : (2 - k) * z ≤ a - u := by rw [le_div_iff₀ h2k] at hzL; linarith
        have h2 : 2 * z + u ≤ a + k * z := by linarith
        refine ⟨?_, h2⟩
        unfold Fa
        rw [TSPConstant.lens_of_le_abs_sub hz.le (by linarith)
          (by rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]; linarith),
          min_eq_left (by linarith), max_eq_left (by linarith)]
      obtain ⟨ex, hx2⟩ := hreg x hx (hxy.trans hyL)
      obtain ⟨ey, hy2⟩ := hreg y (hx.trans_le hxy) hyL
      rw [ex, ey]
      have hm : 0 ≤ (y - x) * (k * ((a + k * y) + (a + k * x)) - (y + x)) := by
        refine mul_nonneg (by linarith) ?_
        have := mul_le_mul_of_nonneg_left (show 2 * (y + x) ≤ (a + k * y) + (a + k * x) by
          linarith) hk0.le
        nlinarith
      have : (a + k * x) ^ 2 - x ^ 2 ≤ (a + k * y) ^ 2 - y ^ 2 := by nlinarith
      nlinarith [Real.pi_pos]
  -- above `L`
  have hreg2 : ∀ z, L < z → 0 < z → u < a + k * z ∧ a + k * z < 2 * z + u := by
    intro z hzL hz
    by_cases hau : a ≤ u
    · rw [hL, if_pos hau, div_lt_iff₀ hk0] at hzL
      constructor <;> nlinarith
    · push Not at hau
      rw [hL, if_neg (not_le.2 hau), div_lt_iff₀ h2k] at hzL
      constructor <;> nlinarith
  have high : MonotoneOn (Fa a k u) (Ici L ∩ Ioi 0) := by
    have hint : interior (Ici L ∩ Ioi 0) = Ioi L ∩ Ioi 0 := by
      rw [interior_inter, interior_Ici, interior_Ioi]
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z =>
      2 * (a + k * z) * k * (π - Real.arccos (cosA (a + k * z) z (z + u))) -
        2 * z * Real.arccos (cosA z (a + k * z) (z + u)) + √(Pq z (a + k * z) (z + u)) / (z + u))
      ((convex_Ici L).inter (convex_Ioi 0))
      (fun z hz => (continuousAt_Fa hz.2 hu).continuousWithinAt) (fun z hz => ?_) (fun z hz => ?_)
    · rw [hint] at hz
      obtain ⟨h1, h2⟩ := hreg2 z hz.1 hz.2
      exact (hasDerivAt_Fa hz.2 hu h1 h2).hasDerivWithinAt
    · rw [hint] at hz
      obtain ⟨h1, h2⟩ := hreg2 z hz.1 hz.2
      have hz0 : (0 : ℝ) < z := hz.2
      exact lemA_deriv_nonneg hk hz0 (by linarith) (by linarith)
        (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩) (by linarith)
  intro x hx y hy hxy
  have hx0 : (0 : ℝ) < x := hx
  by_cases hyL : y ≤ L
  · exact low x y hx0 hxy hyL
  by_cases hxL : L ≤ x
  · exact high ⟨hxL, hx⟩ ⟨hxL.trans hxy, hy⟩ hxy
  push Not at hyL hxL
  have hL0 : 0 < L := hx0.trans hxL
  exact (low x L hx0 hxL.le le_rfl).trans (high ⟨mem_Ici.2 (le_refl L), hL0⟩ ⟨mem_Ici.2 hyL.le, hy⟩ hyL.le)

/-- `|B(q e(θ), g) \ B(o, R)| = π max(g, 0)² - Λ(R, g, q)` for `q, R ≥ 0`. -/
theorem volume_real_sdiff_eq {q R g θ : ℝ} (hq : 0 ≤ q) (hR : 0 ≤ R) :
    volume.real (disc (smulPt q (ePt θ)) g \ disc (0, 0) R) = π * max g 0 ^ 2 - lens R g q := by
  have hX : disc (smulPt q (ePt θ)) g = cdisk (smulPt q (ePt θ)) g := rfl
  have hO : disc (0, 0) R = cdisk (0, 0) R := rfl
  rw [hX, hO]
  set X := cdisk (smulPt q (ePt θ)) g
  have h := measure_sdiff_add_inter (μ := volume) X (TSPConstant.WP_N3a.measurableSet_cdisk (0, 0) R)
  have hfin := TSPConstant.WP_N3a.volume_cdisk_ne_top (smulPt q (ePt θ)) g
  have h1 : volume (X \ cdisk (0, 0) R) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  have h2 : volume (X ∩ cdisk (0, 0) R) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have h3 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2] at h3
  have hd : euclidDist (smulPt q (ePt θ)) (0, 0) = q := by
    show ed (smulPt q (ePt θ)) (0, 0) = q
    rw [show ((0 : ℝ), (0 : ℝ)) = smulPt 0 (ePt θ) by simp [smulPt],
      ed_smulPt q 0 (ePt_norm θ), sub_zero, abs_of_nonneg hq]
  have hI : (volume (X ∩ cdisk (0, 0) R)).toReal = lens R g q := by
    have := TSPConstant.area_cdisk_inter (smulPt q (ePt θ)) (0, 0) g R
    rw [hd, TSPConstant.lens_comm] at this
    exact this
  have hXa : (volume X).toReal = π * max g 0 ^ 2 := by
    rcases le_or_gt 0 g with hg | hg
    · rw [max_eq_left hg]; exact TSPConstant.WP_N3a.area_cdisk_eq _ hg
    · rw [max_eq_right hg.le, show X = ∅ from TSPConstant.WP_N3a.cdisk_eq_empty _ hg]; simp
  rw [measureReal_def]
  linarith

/-- **Lemma A**: for `x = (r₃ + u) e(θ)`, `u ≥ 0`, and `π²/12 ≤ 1/κ - 1 < 2`, the area
`|B(x, g_{r₃}(r₃ + u)) \ B(o, r₃)|` is nondecreasing in `r₃ > 0`. -/
theorem lemmaA {κ c t u θ r r' : ℝ} (hκ : 0 < κ) (hk : π ^ 2 / 12 ≤ 1 / κ - 1)
    (hk2 : 1 / κ - 1 < 2) (hu : 0 ≤ u) (hr : 0 < r) (hrr : r ≤ r') :
    volume.real (disc (smulPt (r + u) (ePt θ)) (gR κ c t r (r + u)) \ disc (0, 0) r) ≤
      volume.real (disc (smulPt (r' + u) (ePt θ)) (gR κ c t r' (r' + u)) \ disc (0, 0) r') := by
  have hg : ∀ z, gR κ c t z (z + u) = (u - c - t) / κ + (1 / κ - 1) * z := by
    intro z; unfold gR; field_simp; ring
  rw [volume_real_sdiff_eq (by linarith) hr.le, volume_real_sdiff_eq (by linarith) (by linarith),
    hg, hg]
  exact Fa_mono hk hk2 hu hr (lt_of_lt_of_le hr hrr) hrr

/-- Monotonicity in `u` (Lemma O4(b)): for `κ ≤ 1` the disc `X` grows along the ray. -/
theorem lemmaA_u {κ c t u u' θ r : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (huu : u ≤ u') :
    volume.real (disc (smulPt (r + u) (ePt θ)) (gR κ c t r (r + u)) \ disc (0, 0) r) ≤
      volume.real (disc (smulPt (r + u') (ePt θ)) (gR κ c t r (r + u')) \ disc (0, 0) r) := by
  refine measureReal_mono (sdiff_subset_sdiff_left (disc_ray_mono (ePt_norm θ) (gR κ c t r)
    (by linarith) ?_)) (ne_top_of_le_ne_top
      (TSPConstant.WP_N3a.volume_cdisk_ne_top (smulPt (r + u') (ePt θ)) (gR κ c t r (r + u')))
      (measure_mono sdiff_subset))
  have := le_div_self_of (x := r + u' - (r + u)) (by linarith) hκ hκ1
  have e : gR κ c t r (r + u') - gR κ c t r (r + u) = (r + u' - (r + u)) / κ := by
    unfold gR; ring
  linarith

/-- **Lemma A over a box** (used by Lemma O7): for `0 < r₃^lo ≤ r₃ ≤ r₃^hi` and
`0 ≤ u_a ≤ u ≤ u_b`, `A(r₃^lo, u_a) ≤ A(r₃, u) ≤ A(r₃^hi, u_b)`. -/
theorem lemmaA_box {κ c t θ r3lo r3 r3hi ua u ub : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hk : π ^ 2 / 12 ≤ 1 / κ - 1) (hk2 : 1 / κ - 1 < 2) (hr : 0 < r3lo) (h1 : r3lo ≤ r3)
    (h2 : r3 ≤ r3hi) (hu : 0 ≤ ua) (h3 : ua ≤ u) (h4 : u ≤ ub) :
    volume.real (disc (smulPt (r3lo + ua) (ePt θ)) (gR κ c t r3lo (r3lo + ua)) \ disc (0, 0) r3lo) ≤
        volume.real (disc (smulPt (r3 + u) (ePt θ)) (gR κ c t r3 (r3 + u)) \ disc (0, 0) r3) ∧
      volume.real (disc (smulPt (r3 + u) (ePt θ)) (gR κ c t r3 (r3 + u)) \ disc (0, 0) r3) ≤
        volume.real (disc (smulPt (r3hi + ub) (ePt θ)) (gR κ c t r3hi (r3hi + ub)) \
          disc (0, 0) r3hi) :=
  ⟨(lemmaA hκ hk hk2 hu hr h1).trans (lemmaA_u hκ hκ1 h3),
    (lemmaA hκ hk hk2 (hu.trans h3) (hr.trans_le h1) h2).trans (lemmaA_u hκ hκ1 h4)⟩

end

end TSPConstantL2.Overlap
