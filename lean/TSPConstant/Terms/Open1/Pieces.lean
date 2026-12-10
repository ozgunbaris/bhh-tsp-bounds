/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Open1.Bridge

/-!
# The pieces of Proposition 8.9 at the marked triangle

Helper module of `Terms/Open1` (package WP-T45). For the triangle `r R_θ (triV z)` of size `r`,
angle `θ` and shape `z` (with `(z.1, |z.2|) ∈ D`), the open vertex `k` and data admissible in the
sense of `T2Data.Admissible`:

* the quadrant `{t_e/r > s₀, t_f/r > Ā_f}` and the strips `{s_j < t_e/r ≤ s_{j-1}, t_f/r > b_j}`
  of the proof of Proposition 8.9 (paper:1429-1436) are count events in disks around the
  vertices, pairwise disjoint and contained in the joint event of `O_k` at the level `2κrζ + c`;
* their probabilities tend to the values of Lemmas 8.7 and 8.8 (WP-P5b), and the areas scale with
  `r²` and are invariant under the reflection of the shape;
* `ofReal_h2val_le`: the lower limit of the conditional probabilities is at least the value
  `h2val D r`, the bracket of Proposition 8.9 before the size integral;
* `lintegral_h2val`: the integral over `r > r̄` of `2κ r⁴ h2val D r` is `κ` times the value of
  the data (the size integral `I₇`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T45

/-! ### Areas of the reflected shape -/

theorem area_free_abs (z : Pt) (p q q' : Fin 3) (ρ xe xf : ℝ) :
    area (cdisk (triV (z.1, |z.2|) p) ρ \
        (cdisk (triV (z.1, |z.2|) q) xe ∪ cdisk (triV (z.1, |z.2|) q') xf)) =
      area (cdisk (triV z p) ρ \ (cdisk (triV z q) xe ∪ cdisk (triV z q') xf)) := by
  by_cases h : z.2 < 0
  · simp only [WP_T3.triV_abs_eq h]
    exact WP_P5b.area_free_reflect _ _ _ _ _ _
  · rw [abs_of_nonneg (not_lt.mp h)]

theorem area_union_abs (z : Pt) (p q q' : Fin 3) (xe xf ρ : ℝ) :
    area (cdisk (triV (z.1, |z.2|) q) xe ∪ cdisk (triV (z.1, |z.2|) q') xf ∪
        cdisk (triV (z.1, |z.2|) p) ρ) =
      area (cdisk (triV z q) xe ∪ cdisk (triV z q') xf ∪ cdisk (triV z p) ρ) := by
  by_cases h : z.2 < 0
  · simp only [WP_T3.triV_abs_eq h]
    exact WP_P5b.area_union_reflect _ _ _ _ _ _
  · rw [abs_of_nonneg (not_lt.mp h)]

theorem area_ring_abs (z : Pt) (p q q' : Fin 3) (s s' b b' : ℝ) :
    area (annulus (triV (z.1, |z.2|) p) s s' \
        (cdisk (triV (z.1, |z.2|) q) b ∪ cdisk (triV (z.1, |z.2|) q') b')) =
      area (annulus (triV z p) s s' \ (cdisk (triV z q) b ∪ cdisk (triV z q') b')) := by
  by_cases h : z.2 < 0
  · simp only [WP_T3.triV_abs_eq h]
    exact area_ring_reflect _ _ _ _ _ _ _
  · rw [abs_of_nonneg (not_lt.mp h)]

theorem area_ringIn_abs (z : Pt) (p q q' : Fin 3) (s s' b ρ : ℝ) :
    area ((annulus (triV (z.1, |z.2|) q) s s' ∩ cdisk (triV (z.1, |z.2|) p) ρ) \
        cdisk (triV (z.1, |z.2|) q') b) =
      area ((annulus (triV z q) s s' ∩ cdisk (triV z p) ρ) \ cdisk (triV z q') b) := by
  by_cases h : z.2 < 0
  · simp only [WP_T3.triV_abs_eq h]
    exact WP_P5b.area_ringIn_reflect _ _ _ _ _ _ _
  · rw [abs_of_nonneg (not_lt.mp h)]

/-! ### Positivity of the union areas -/

theorem area_le_area {A B : Set Pt} (h : A ⊆ B) (hB : Bornology.IsBounded B) :
    area A ≤ area B :=
  ENNReal.toReal_mono hB.measure_lt_top.ne (measure_mono h)

theorem area_union3_pos (p q q' : Pt) {xe xf ρ : ℝ} (hρ : 0 < ρ) :
    0 < area (cdisk q xe ∪ cdisk q' xf ∪ cdisk p ρ) := by
  have h := area_le_area (A := cdisk p ρ) (B := cdisk q xe ∪ cdisk q' xf ∪ cdisk p ρ)
    subset_union_right (((WP_P5b.isBounded_cdisk q xe).union (WP_P5b.isBounded_cdisk q' xf)).union
      (WP_P5b.isBounded_cdisk p ρ))
  rw [area_cdisk p hρ.le] at h
  have : 0 < Real.pi * ρ ^ 2 := by positivity
  linarith

/-! ### The Poisson values of the pieces -/

/-- The Poisson value of a strip of Proposition 8.9 at size `r` (Lemma 8.8 with the bounds of the
data). -/
def g2Strip (r : ℝ) (s : T2Strip) : ℝ :=
  Real.exp (-(r ^ 2 * s.Ubar)) * (r ^ 2 * s.L * (1 - Real.exp (-(r ^ 2 * s.Dlow))) +
    r ^ 2 * s.Lring)

/-- The lower bound of the probability of `{γ > 2κrζ + c} ∩ O_k` at size `r` (proof of
Proposition 8.9, paper:1434-1436). -/
def h2val (D : T2Data) (r : ℝ) : ℝ :=
  r ^ 2 * D.L0 * Real.exp (-(r ^ 2 * D.U0)) + (D.strips.map (g2Strip r)).sum

theorem g2Strip_nonneg (r : ℝ) {s : T2Strip} (hL : 0 ≤ s.L) (hD : 0 ≤ s.Dlow)
    (hLr : 0 ≤ s.Lring) : 0 ≤ g2Strip r s :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg r) hL)
    (WP_P5b.one_sub_exp_neg_nonneg (mul_nonneg (sq_nonneg r) hD)))
    (mul_nonneg (sq_nonneg r) hLr))

/-! ### The pieces as count events -/

variable {κ c : ℝ}

/-- The quadrant event and the strip events of the proof of Proposition 8.9 (paper:1429) for the
radii `x_e`, `x_f` (no free point within `r x_e` of `v_e`, within `r x_f` of `v_f`, one within
`r μ_k` of `v_k`). -/
def quadEv (v : Fin 2 → Pt) (k : Fin 3) (μ : ℝ) (m : ℕ) (xe xf : ℝ) : Set (Fin m → Tor) :=
  {w | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) xe)) = 0 ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (farV k)) xf)) = 0 ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) μ)) = 1}

/-- The strip event of Lemma 8.8: `s < t_e ≤ s'`, `t_f > b`, one free point within `μ_k`. -/
def stripEv (v : Fin 2 → Pt) (k : Fin 3) (μ : ℝ) (m : ℕ) (s s' b : ℝ) : Set (Fin m → Tor) :=
  {w | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) s)) = 0 ∧
    1 ≤ countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) s')) ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (farV k)) b)) = 0 ∧
    countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) μ)) = 1}

theorem stripEv_subset (v : Fin 2 → Pt) (k : Fin 3) (μ : ℝ) (m : ℕ) (s s' b : ℝ) :
    stripEv v k μ m s s' b ⊆ quadEv v k μ m s b := fun _ hw => ⟨hw.1, hw.2.2.1, hw.2.2.2⟩

theorem disjoint_quad_strip {v : Fin 2 → Pt} {k : Fin 3} {μ : ℝ} {m : ℕ} {s0 xf s s' b : ℝ}
    (h : s' ≤ s0) : Disjoint (quadEv v k μ m s0 xf) (stripEv v k μ m s s' b) := by
  refine Set.disjoint_left.mpr fun w hq hs => ?_
  have h1 := WP_P5b.countIn_torImage_mono (2 + m + 1) w (WP_P5b.cdisk_mono
    (WP_T3.vert v (nearV k)) h)
  have h2 := hs.2.1
  rw [hq.1] at h1
  omega

theorem disjoint_stripEv {v : Fin 2 → Pt} {k : Fin 3} {μ : ℝ} {m : ℕ} {s s' b t t' b' : ℝ}
    (h : s' ≤ t) : Disjoint (stripEv v k μ m s s' b) (stripEv v k μ m t t' b') := by
  refine Set.disjoint_left.mpr fun w hs ht => ?_
  have h1 := WP_P5b.countIn_torImage_mono (2 + m + 1) w (WP_P5b.cdisk_mono
    (WP_T3.vert v (nearV k)) h)
  have h2 := hs.2.1
  rw [ht.1] at h1
  omega

/-! ### The data at the marked triangle -/

theorem vert_V_apply (r θ : ℝ) (z : Pt) (a : Fin 3) :
    WP_T3.vert (WP_T3.V r θ z) a = r • rot θ (triV z a) :=
  congrFun (WP_T3.vert_V r θ z) a

theorem dist_V {r : ℝ} (hr : 0 < r) (θ : ℝ) (z : Pt) (a b : Fin 3) :
    euclidDist (WP_T3.vert (WP_T3.V r θ z) a) (WP_T3.vert (WP_T3.V r θ z) b) =
      r * side (z.1, |z.2|) a b := by
  rw [vert_V_apply, vert_V_apply, euclidDist_rotScale hr.le, WP_T3.side_abs]
  rfl

theorem shapeD_abs {z : Pt} (hz : z ∈ shapeS) : ((z.1, |z.2|) : Pt) ∈ shapeD := by
  rw [shapeS_eq] at hz
  exact ⟨abs_nonneg _, hz.1.le, by rw [sq_abs]; exact hz.2.le⟩

/-- **Inclusion of the pieces** (proof of Proposition 8.9, paper:1431-1433): for admissible data
and radii `s ≥ Ā_e`, `b ≥ Ā_f` with `s + b ≥ ā`, the event with no free point within `r s` of
`v_e`, within `r b` of `v_f`, and one within `r μ_k` of `v_k` lies in the joint event of `O_k` at
the level `2κrζ + c`, for large `m`. -/
theorem eventually_quadEv_subset (hκ : 0 < κ) {r θ ζ : ℝ} (hr : 0 < r) {z : Pt}
    (hz : z ∈ shapeS) {k : Fin 3} {D : T2Data} (hD : D.Admissible κ c k (z.1, |z.2|) ζ)
    {s b : ℝ} (hs : D.Ae ≤ s) (hb : D.Af ≤ b) (hsb : D.abar ≤ s + b) :
    ∀ᶠ m : ℕ in atTop, quadEv (WP_T3.V r θ z) k (r * longSide (z.1, |z.2|) k) m (r * s) (r * b) ⊆
      {w | (marked (2 + m + 1) (WP_T3.V r θ z) w, 2 * κ * r * ζ + c) ∈
        evEv (openSet2 k) κ c (2 + m + 1) (stdTuple 2 m)} := by
  have hzD : (z.1, |z.2|) ∈ shapeD := shapeD_abs hz
  have hv : WP_T3.V r θ z ∈ sorted3 := (rotScale_mem_sorted3 hr θ z).mpr hz
  have hAe := hD.Ae_ge
  have hAf := hD.Af_ge
  have hab := hD.abar_ge
  have hfar := side_far_eq hzD k
  have hnear := side_near_le hzD k
  have hse := WP_T3.side_le_longSide (z.1, |z.2|) (nearV_ne k)
  have hse2 := WP_T3.side_le_longSide (z.1, |z.2|) (nearV_ne_farV k)
  have hsf := WP_T3.side_le_longSide (z.1, |z.2|) (farV_ne k)
  have hsf2 := WP_T3.side_le_longSide (z.1, |z.2|) (nearV_ne_farV k).symm
  have h1 := le_max_left (longSide (z.1, |z.2|) (nearV k))
    (2 * ζ + side (z.1, |z.2|) (nearV k) k / κ - longSide (z.1, |z.2|) k)
  have h2 := le_max_right (longSide (z.1, |z.2|) (nearV k))
    (2 * ζ + side (z.1, |z.2|) (nearV k) k / κ - longSide (z.1, |z.2|) k)
  have h3 := le_max_left (longSide (z.1, |z.2|) (farV k))
    (2 * ζ + (1 - κ) * longSide (z.1, |z.2|) k / κ)
  have h4 := le_max_right (longSide (z.1, |z.2|) (farV k))
    (2 * ζ + (1 - κ) * longSide (z.1, |z.2|) k / κ)
  have hsk : side (z.1, |z.2|) k (nearV k) = side (z.1, |z.2|) (nearV k) k := WP_T3.side_symm _ _ _
  have e1 : κ * (2 * ζ + side (z.1, |z.2|) (nearV k) (farV k) / κ) =
      2 * κ * ζ + side (z.1, |z.2|) (nearV k) (farV k) := by field_simp
  have e2 : κ * (2 * ζ + (1 - κ) * longSide (z.1, |z.2|) k / κ) =
      2 * κ * ζ + (1 - κ) * longSide (z.1, |z.2|) k := by field_simp
  have e3 : κ * (2 * ζ + side (z.1, |z.2|) (nearV k) k / κ - longSide (z.1, |z.2|) k) =
      2 * κ * ζ + side (z.1, |z.2|) (nearV k) k - κ * longSide (z.1, |z.2|) k := by field_simp
  have k1 : 2 * κ * ζ + side (z.1, |z.2|) (nearV k) (farV k) ≤ κ * (s + b) := by
    rw [← e1]; exact mul_le_mul_of_nonneg_left (hab.trans hsb) hκ.le
  have k2 : 2 * κ * ζ + (1 - κ) * longSide (z.1, |z.2|) k ≤ κ * b := by
    rw [← e2]; exact mul_le_mul_of_nonneg_left (h4.trans (hAf.trans hb)) hκ.le
  have k3 : 2 * κ * ζ + side (z.1, |z.2|) (nearV k) k - κ * longSide (z.1, |z.2|) k ≤ κ * s := by
    rw [← e3]; exact mul_le_mul_of_nonneg_left (h2.trans (hAe.trans hs)) hκ.le
  have hr0 := hr.le
  have m1 := mul_le_mul_of_nonneg_left k1 hr0
  have m2 := mul_le_mul_of_nonneg_left k2 hr0
  have m3 := mul_le_mul_of_nonneg_left k3 hr0
  refine eventually_open2_subset hκ hv k (Re := r * s) (Rf := r * b)
    (M := r * longSide (z.1, |z.2|) k)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [dist_V hr, hfar]
  · rw [dist_V hr, ← hfar]; exact mul_le_mul_of_nonneg_left hnear hr0
  · rw [dist_V hr]
    exact mul_le_mul_of_nonneg_left (hse.trans (h1.trans (hAe.trans hs))) hr0
  · rw [dist_V hr]
    exact mul_le_mul_of_nonneg_left (hse2.trans (h1.trans (hAe.trans hs))) hr0
  · rw [dist_V hr]
    exact mul_le_mul_of_nonneg_left (hsf.trans (h3.trans (hAf.trans hb))) hr0
  · rw [dist_V hr]
    exact mul_le_mul_of_nonneg_left (hsf2.trans (h3.trans (hAf.trans hb))) hr0
  · rw [dist_V hr]; linear_combination m1
  · linear_combination m2
  · rw [dist_V hr, hsk]; linear_combination m3


/-! ### The scaled areas -/

section Areas

variable {r : ℝ} (hr : 0 < r) (θ : ℝ) (z : Pt) (k : Fin 3)
include hr

theorem area_free_V (ρ xe xf : ℝ) :
    area (cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * ρ) \
        (cdisk (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * xe) ∪
          cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * xf))) =
      r ^ 2 * area (cdisk (triV (z.1, |z.2|) k) ρ \
        (cdisk (triV (z.1, |z.2|) (nearV k)) xe ∪ cdisk (triV (z.1, |z.2|) (farV k)) xf)) := by
  simp only [vert_V_apply]
  rw [WP_P5b.area_free_rotScale θ hr, area_free_abs]

theorem area_union_V (xe xf ρ : ℝ) :
    area (cdisk (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * xe) ∪
        cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * xf) ∪
          cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * ρ)) =
      r ^ 2 * area (cdisk (triV (z.1, |z.2|) (nearV k)) xe ∪
        cdisk (triV (z.1, |z.2|) (farV k)) xf ∪ cdisk (triV (z.1, |z.2|) k) ρ) := by
  simp only [vert_V_apply]
  rw [WP_P5b.area_union_rotScale θ hr, area_union_abs]

theorem area_ring_V (s s' b ρ : ℝ) :
    area (annulus (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * s) (r * s') \
        (cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * b) ∪
          cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * ρ))) =
      r ^ 2 * area (annulus (triV (z.1, |z.2|) (nearV k)) s s' \
        (cdisk (triV (z.1, |z.2|) (farV k)) b ∪ cdisk (triV (z.1, |z.2|) k) ρ)) := by
  simp only [vert_V_apply]
  rw [area_ring_rotScale θ hr, area_ring_abs]

theorem area_ringIn_V (s s' b ρ : ℝ) :
    area ((annulus (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * s) (r * s') ∩
        cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * ρ)) \
          cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * b)) =
      r ^ 2 * area ((annulus (triV (z.1, |z.2|) (nearV k)) s s' ∩
        cdisk (triV (z.1, |z.2|) k) ρ) \ cdisk (triV (z.1, |z.2|) (farV k)) b) := by
  simp only [vert_V_apply]
  rw [WP_P5b.area_ringIn_rotScale θ hr, area_ringIn_abs]

end Areas

/-! ### The pointwise bound of the lower limit -/

/-- **The pieces of Proposition 8.9 at the marked triangle** (paper:1429-1436): for data admissible
at the shape `(z.1, |z.2|)` and the level `ζ` for the open vertex `k`, the lower limit of the
conditional probabilities of the joint event of `O_k` at the level `2κrζ + c` is at least the
Poisson value `h2val D r` of the quadrant and the strips scaled by `r`. -/
theorem ofReal_h2val_le (hκ : 0 < κ) {r θ ζ : ℝ} (hr : 0 < r) {z : Pt} (hz : z ∈ shapeS)
    {k : Fin 3} {D : T2Data} (hD : D.Admissible κ c k (z.1, |z.2|) ζ) :
    ENNReal.ofReal (h2val D r) ≤
      evLam (openSet2 k) κ c (WP_T3.V r θ z) (2 * κ * r * ζ + c) := by
  have hs0e : D.Ae ≤ D.s0 := (le_max_left _ _).trans hD.s0_ge
  have hs0f : D.abar ≤ D.s0 + D.Af := by
    have := (le_max_right D.Ae (D.abar - D.Af)).trans hD.s0_ge
    linarith
  have hstrip : ∀ s ∈ D.strips, D.Ae ≤ s.sLo ∧ D.Af ≤ s.b ∧ D.abar ≤ s.sLo + s.b := by
    intro s hs
    obtain ⟨h1, -, -, h4, -⟩ := hD.strip_ok s hs
    have := (le_max_left (D.abar - s.sLo) D.Af).trans h4
    exact ⟨h1, (le_max_right _ _).trans h4, by linarith⟩
  -- inclusion and measurability of the pieces
  have hQ := eventually_quadEv_subset (θ := θ) hκ hr hz hD hs0e le_rfl hs0f
  have hS : ∀ᶠ m : ℕ in atTop, ∀ s ∈ D.strips,
      stripEv (WP_T3.V r θ z) k (r * longSide (z.1, |z.2|) k) m (r * s.sLo) (r * s.sHi)
        (r * s.b) ⊆ {w | (marked (2 + m + 1) (WP_T3.V r θ z) w, 2 * κ * r * ζ + c) ∈
          evEv (openSet2 k) κ c (2 + m + 1) (stdTuple 2 m)} :=
    (eventually_all_finite D.strips.finite_toSet).mpr fun s hs =>
      (eventually_quadEv_subset (θ := θ) hκ hr hz hD (hstrip s hs).1 (hstrip s hs).2.1
        (hstrip s hs).2.2).mono fun m h => (stripEv_subset _ _ _ _ _ _ _).trans h
  have hmQ := eventually_measurableSet_law_disk 2
    (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (WP_T3.vert (WP_T3.V r θ z) (farV k))
    (WP_T3.vert (WP_T3.V r θ z) k) (r * D.s0) (r * D.Af) (r * longSide (z.1, |z.2|) k)
  have hmS : ∀ᶠ m : ℕ in atTop, ∀ s ∈ D.strips, MeasurableSet
      (stripEv (WP_T3.V r θ z) k (r * longSide (z.1, |z.2|) k) m (r * s.sLo) (r * s.sHi)
        (r * s.b)) :=
    (eventually_all_finite D.strips.finite_toSet).mpr fun s _ =>
      eventually_measurableSet_strip_disk 2 _ _ _ _ _ _ _
  -- the measure of the event is at least the sum over the pieces
  have hbound : ∀ᶠ m : ℕ in atTop,
      torPi m (quadEv (WP_T3.V r θ z) k (r * longSide (z.1, |z.2|) k) m (r * D.s0) (r * D.Af)) +
        (D.strips.map fun s => torPi m (stripEv (WP_T3.V r θ z) k
          (r * longSide (z.1, |z.2|) k) m (r * s.sLo) (r * s.sHi) (r * s.b))).sum ≤
        evP (openSet2 k) κ c m (WP_T3.V r θ z) (2 * κ * r * ζ + c) := by
    filter_upwards [hQ, hS, hmQ, hmS] with m hQm hSm hmQm hmSm
    have h := WP_T3.list_sum_measure_le (torPi m)
      (quadEv (WP_T3.V r θ z) k (r * longSide (z.1, |z.2|) k) m (r * D.s0) (r * D.Af) ::
        D.strips.map fun s => stripEv (WP_T3.V r θ z) k (r * longSide (z.1, |z.2|) k) m
          (r * s.sLo) (r * s.sHi) (r * s.b))
      {w | (marked (2 + m + 1) (WP_T3.V r θ z) w, 2 * κ * r * ζ + c) ∈
        evEv (openSet2 k) κ c (2 + m + 1) (stdTuple 2 m)}
      (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hmQm
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
          exact hmSm s hs)
      (List.pairwise_cons.mpr ⟨fun t ht => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
          obtain ⟨-, -, h3, -⟩ := hD.strip_ok s hs
          exact disjoint_quad_strip (mul_le_mul_of_nonneg_left h3 hr.le),
        List.pairwise_map.mpr (hD.strip_disj.imp_of_mem fun {s s'} hs hs' hss' => by
          obtain ⟨-, h2, -⟩ := hD.strip_ok s hs
          obtain ⟨-, h2', -⟩ := hD.strip_ok s' hs'
          rcases WP_T3.Ioc_disjoint_cases h2 h2' hss' with h | h
          · exact disjoint_stripEv (mul_le_mul_of_nonneg_left h hr.le)
          · exact (disjoint_stripEv (mul_le_mul_of_nonneg_left h hr.le)).symm)⟩)
      (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hQm
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
          exact hSm s hs)
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at h
    exact h
  -- the limit of the sum over the pieces
  have hlim := (tendsto_torPi_law_disk 2
    (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (WP_T3.vert (WP_T3.V r θ z) (farV k))
    (WP_T3.vert (WP_T3.V r θ z) k) (r * D.s0) (r * D.Af) (r * longSide (z.1, |z.2|) k)).add
    (tendsto_list_sum D.strips fun s hs => tendsto_torPi_strip_disk 2
      (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (WP_T3.vert (WP_T3.V r θ z) (farV k))
      (WP_T3.vert (WP_T3.V r θ z) k)
      (mul_le_mul_of_nonneg_left (hD.strip_ok s hs).2.1.le hr.le) (r * s.b)
      (r * longSide (z.1, |z.2|) k))
  -- the limit is at least the Poisson value of the data
  have hval : ENNReal.ofReal (h2val D r) ≤
      ENNReal.ofReal (area (cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * longSide (z.1, |z.2|) k) \
          (cdisk (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * D.s0) ∪
            cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * D.Af))) *
        Real.exp (-area (cdisk (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * D.s0) ∪
          cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * D.Af) ∪
            cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * longSide (z.1, |z.2|) k)))) +
      (D.strips.map fun s => ENNReal.ofReal (Real.exp
        (-area (cdisk (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * s.sLo) ∪
          cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * s.b) ∪
            cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * longSide (z.1, |z.2|) k))) *
        (area (cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * longSide (z.1, |z.2|) k) \
            (cdisk (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * s.sHi) ∪
              cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * s.b))) *
          (1 - Real.exp (-area (annulus (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * s.sLo)
            (r * s.sHi) \ (cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * s.b) ∪
              cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * longSide (z.1, |z.2|) k))))) +
          area ((annulus (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * s.sLo) (r * s.sHi) ∩
            cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * longSide (z.1, |z.2|) k)) \
              cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * s.b))))).sum := by
    unfold h2val
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [area_free_V hr, area_union_V hr]
      have hL := hD.L0_le
      exact law_value_le (mul_nonneg (sq_nonneg r) hL.1)
        (mul_le_mul_of_nonneg_left hL.2 (sq_nonneg r))
        (mul_le_mul_of_nonneg_left hD.U0_ge (sq_nonneg r))
    · refine (WP_T3.ofReal_list_sum_le _ _).trans (List.sum_le_sum fun s hs => ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      rw [area_free_V hr, area_union_V hr, area_ring_V hr, area_ringIn_V hr]
      obtain ⟨-, -, -, -, h5, h6, h7, h8, h9, h10, h11⟩ := hD.strip_ok s hs
      unfold g2Strip
      exact strip_value_le (mul_le_mul_of_nonneg_left h5 (sq_nonneg r))
        (mul_nonneg (sq_nonneg r) h6) (mul_le_mul_of_nonneg_left h7 (sq_nonneg r))
        (mul_nonneg (sq_nonneg r) h8) (mul_le_mul_of_nonneg_left h9 (sq_nonneg r))
        (mul_nonneg (sq_nonneg r) h10) (mul_le_mul_of_nonneg_left h11 (sq_nonneg r))
  calc ENNReal.ofReal (h2val D r) ≤ _ := hval
    _ = liminf _ atTop := hlim.liminf_eq.symm
    _ ≤ evLam (openSet2 k) κ c (WP_T3.V r θ z) (2 * κ * r * ζ + c) := liminf_le_liminf hbound

end WP_T45

end

end TSPConstant
