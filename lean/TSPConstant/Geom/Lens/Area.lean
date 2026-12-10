/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.

The proof of `segArea_eq_arccos` is adapted from the proof of `segArea_neg_one` of D. O'Keefe,
BHHBounds version 2.0.0 (repository
https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d), file
BHHBounds/Geometry/DiskIntersection.lean. Copyright (c) 2026 Devin O'Keefe. Released under the MIT
license; the license text is in the file LICENSE-OKeefe at the root of this Lean project. Changes:
the lower limit `c ∈ [-1, 1]` in place of `-1`, and the value `arccos c - c √(1 - c²)` in place of
`π`.
-/
import TSPConstant.Limit.Pair
import TSPConstant.OKeefe.Geometry.DiskIntersection
import TSPConstant.OKeefe.Geometry.Bridge

/-!
# Lens areas: the arccos form and monotonicity

Helper module of WP-N3a, the first part of WP-N3 (BLUEPRINT.md Sections 4.2 and 5.6): the real
facts about the frozen lens area `lens s t ρ`, the area `Λ(s, t, ρ)` of `B(o, s) ∩ B(u, t)` for
`|u| = ρ` (paper:592), from O'Keefe's `volume_disk_inter`. They are the facts of Appendix A,
paragraph "Intersection of two disks" (paper:4000-4015), and the monotonicity that the proof of
Proposition 5.3 (`prop:Jcells`) uses (paper:699-700). The module imports only `Limit/Pair` and
O'Keefe's geometry, so that torus-free modules can use it; `TSPConstant/Geom/Lens.lean` proves the
enclosures of `TSPCheck/Geom/Lens.lean` from it.

* `lens_eq_diskInterArea`, `area_cdisk_inter`: the lens area is O'Keefe's `diskInterArea` at the
  distance `|ρ|`, and the area of `B(p, s) ∩ B(q, t)` for any centres is `Λ(s, t, |p - q|)`.
* The special cases of paper:4002: `lens_of_add_le` (`Λ = 0` for `|ρ| ≥ s + t`) and
  `lens_of_le_abs_sub` (`Λ = π min(s, t)²` for `|ρ| ≤ |s - t|`), the radii at most `0`
  (`lens_of_nonpos_left`, `lens_of_nonpos_right`), the symmetries `lens_abs`, `lens_comm` and the
  bounds `lens_nonneg`, `lens_le_pi_mul_sq_left`, `lens_le_pi_mul_sq_min`.
* The arccos form (A.1) (paper:4004-4009): `lens_eq_lensArccos` for `|s - t| < ρ < s + t`, from
  the closed form `segArea_eq_arccos` of O'Keefe's circular segment; and `lens_eq_lensClamp` for
  all `s, t, ρ > 0`, the form with the factors under the root restricted to nonnegative values
  that the code evaluates (paper:4012-4015). The arccosine of Mathlib restricts its argument to
  `[-1, 1]` by itself, so `lensClamp` needs no restriction of the arguments.
* Monotonicity (paper:699-700, :4010-4011): `lens_le_lens` (nondecreasing in `s` and `t`,
  nonincreasing in `|ρ|`, with the forms `lens_mono_left`, `lens_mono_right`, `lens_anti_abs`,
  `lens_monotone_left`, `lens_monotone_right`, `lens_antitoneOn`); `lens_sdiff_le` for the area
  `|B(o, s) \ B(u, t)| = π s² - Λ(s, t, ρ)` (`area_cdisk_sdiff`), nondecreasing in `s ≥ 0` and in
  `|ρ|` and nonincreasing in `t`; `lens_union_le` for `|B(o, s) ∪ B(u, t)| = π s² + π t² - Λ`
  (`area_cdisk_union`), nondecreasing in `s ≥ 0`, `t ≥ 0` and `|ρ|`. The paper derives the
  monotonicity in `ρ` from `∂Λ/∂ρ`, the negative chord length; the proof here is O'Keefe's
  comparison of the vertical slices (`diskInterArea_antitone_d`).

Helpers are in the namespace `TSPConstant.WP_N3a`.
-/

open MeasureTheory Set

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist sqDist)
open BHHBounds.Geometry (diskInterArea segArea)

/-! ## Disks -/

namespace WP_N3a

/-- `cdisk p r` is empty for `r < 0`. -/
theorem cdisk_eq_empty (p : Pt) {r : ℝ} (hr : r < 0) : cdisk p r = ∅ := by
  ext q
  simp only [cdisk, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
  exact lt_of_lt_of_le hr (BHHBounds.euclidDist_nonneg q p)

/-- `cdisk p r` is measurable. -/
theorem measurableSet_cdisk (p : Pt) (r : ℝ) : MeasurableSet (cdisk p r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cdisk_eq_empty p hr]
    exact MeasurableSet.empty
  · rw [cdisk_eq_disk p hr]
    exact BHHBounds.measurableSet_disk p r

/-- `cdisk p r` has finite area. -/
theorem volume_cdisk_ne_top (p : Pt) (r : ℝ) : volume (cdisk p r) ≠ ⊤ := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cdisk_eq_empty p hr, measure_empty]
    exact ENNReal.zero_ne_top
  · rw [cdisk_eq_disk p hr, BHHBounds.Geometry.volume_disk p hr]
    exact ENNReal.ofReal_ne_top

/-- The disk of radius `r ≥ 0` has the area `π r²` (O'Keefe's `volume_disk`). -/
theorem area_cdisk_eq (p : Pt) {r : ℝ} (hr : 0 ≤ r) : area (cdisk p r) = Real.pi * r ^ 2 := by
  rw [area, cdisk_eq_disk p hr, BHHBounds.Geometry.volume_disk p hr,
    ENNReal.toReal_ofReal (by positivity)]

/-- The area of a subset of a disk is at most the area of a larger subset of a disk. -/
theorem area_mono_of_subset_cdisk {A B : Set Pt} {p : Pt} {r : ℝ} (hAB : A ⊆ B)
    (hB : B ⊆ cdisk p r) : area A ≤ area B :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top (volume_cdisk_ne_top p r) (measure_mono hB))
    (measure_mono hAB)

/-- The Euclidean distance from the origin to `(ρ, 0)` is `|ρ|`. -/
theorem euclidDist_zero_axis (ρ : ℝ) : euclidDist ((0 : ℝ), (0 : ℝ)) (ρ, 0) = |ρ| := by
  unfold euclidDist sqDist
  rw [show ((0 : ℝ) - ρ) ^ 2 + ((0 : ℝ) - 0) ^ 2 = ρ ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- The Euclidean distance from `(ρ, 0)` to the origin is `|ρ|`. -/
theorem euclidDist_axis_zero (ρ : ℝ) : euclidDist (ρ, (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) = |ρ| := by
  rw [BHHBounds.euclidDist_symm, euclidDist_zero_axis]

end WP_N3a

open WP_N3a

/-! ## The lens area through O'Keefe's `diskInterArea` -/

/-- The area of the intersection of two disks with nonnegative radii is O'Keefe's
`diskInterArea` at the distance of the centres (`volume_disk_inter`). -/
theorem area_cdisk_inter_of_nonneg (p q : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    area (cdisk p s ∩ cdisk q t) = diskInterArea (euclidDist p q) s t := by
  rw [area, cdisk_eq_disk p hs, cdisk_eq_disk q ht,
    BHHBounds.Geometry.volume_disk_inter p q hs ht,
    ENNReal.toReal_ofReal (BHHBounds.Geometry.diskInterArea_nonneg _ _ _)]

/-- `Λ(s, t, ρ)` is O'Keefe's `diskInterArea` at the distance `|ρ|`. -/
theorem lens_eq_diskInterArea {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ρ : ℝ) :
    lens s t ρ = diskInterArea |ρ| s t := by
  rw [lens, area_cdisk_inter_of_nonneg _ _ hs ht, euclidDist_zero_axis]

/-- The lens area vanishes for a negative first radius (the disk is empty). -/
theorem lens_of_neg_left {s : ℝ} (hs : s < 0) (t ρ : ℝ) : lens s t ρ = 0 := by
  rw [lens, cdisk_eq_empty _ hs, empty_inter, area, measure_empty, ENNReal.toReal_zero]

/-- The lens area vanishes for a negative second radius (the disk is empty). -/
theorem lens_of_neg_right {t : ℝ} (ht : t < 0) (s ρ : ℝ) : lens s t ρ = 0 := by
  rw [lens, cdisk_eq_empty _ ht, inter_empty, area, measure_empty, ENNReal.toReal_zero]

/-- The lens area vanishes when the first radius is at most `0`. -/
theorem lens_of_nonpos_left {s : ℝ} (hs : s ≤ 0) (t ρ : ℝ) : lens s t ρ = 0 := by
  rcases hs.lt_or_eq with hs | rfl
  · exact lens_of_neg_left hs t ρ
  rcases lt_or_ge t 0 with ht | ht
  · exact lens_of_neg_right ht 0 ρ
  rw [lens_eq_diskInterArea le_rfl ht]
  unfold diskInterArea
  exact ite_eq_left (Or.inl le_rfl)

/-- The lens area vanishes when the second radius is at most `0`. -/
theorem lens_of_nonpos_right {t : ℝ} (ht : t ≤ 0) (s ρ : ℝ) : lens s t ρ = 0 := by
  rcases ht.lt_or_eq with ht | rfl
  · exact lens_of_neg_right ht s ρ
  rcases lt_or_ge s 0 with hs | hs
  · exact lens_of_neg_left hs 0 ρ
  rw [lens_eq_diskInterArea hs le_rfl]
  unfold diskInterArea
  exact ite_eq_left (Or.inr (Or.inl le_rfl))

/-- **The area of the intersection of two disks** with arbitrary centres and radii is the lens
area at the distance of the centres. -/
theorem area_cdisk_inter (p q : Pt) (s t : ℝ) :
    area (cdisk p s ∩ cdisk q t) = lens s t (euclidDist p q) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [cdisk_eq_empty p hs, empty_inter, lens_of_neg_left hs, area, measure_empty,
      ENNReal.toReal_zero]
  rcases lt_or_ge t 0 with ht | ht
  · rw [cdisk_eq_empty q ht, inter_empty, lens_of_neg_right ht, area, measure_empty,
      ENNReal.toReal_zero]
  rw [area_cdisk_inter_of_nonneg p q hs ht, lens_eq_diskInterArea hs ht,
    abs_of_nonneg (BHHBounds.euclidDist_nonneg p q)]

/-- `Λ(s, t, ρ)` depends on `ρ` only through `|ρ|`. -/
theorem lens_abs (s t ρ : ℝ) : lens s t |ρ| = lens s t ρ := by
  have h := area_cdisk_inter ((0 : ℝ), (0 : ℝ)) (ρ, 0) s t
  rw [euclidDist_zero_axis] at h
  exact h.symm

/-- `Λ(s, t, ρ) = Λ(t, s, ρ)`. -/
theorem lens_comm (s t ρ : ℝ) : lens s t ρ = lens t s ρ := by
  have h := area_cdisk_inter (ρ, (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) t s
  rw [euclidDist_axis_zero, lens_abs, inter_comm] at h
  exact h

/-- `Λ(s, t, ρ) ≥ 0`. -/
theorem lens_nonneg (s t ρ : ℝ) : 0 ≤ lens s t ρ := ENNReal.toReal_nonneg

/-- `Λ(s, t, ρ) ≤ π s²` for `s ≥ 0`. -/
theorem lens_le_pi_mul_sq_left {s : ℝ} (hs : 0 ≤ s) (t ρ : ℝ) :
    lens s t ρ ≤ Real.pi * s ^ 2 := by
  rw [← area_cdisk_eq ((0 : ℝ), (0 : ℝ)) hs]
  exact area_mono_of_subset_cdisk inter_subset_left subset_rfl

/-- `Λ(s, t, ρ) ≤ π min(s, t)²` for all real `s`, `t`, `ρ` (paper:4002). -/
theorem lens_le_pi_mul_sq_min (s t ρ : ℝ) : lens s t ρ ≤ Real.pi * min s t ^ 2 := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [lens_of_neg_left hs]
    positivity
  rcases lt_or_ge t 0 with ht | ht
  · rw [lens_of_neg_right ht]
    positivity
  rw [lens_eq_diskInterArea hs ht]
  exact BHHBounds.Geometry.diskInterArea_le_min_disk (abs_nonneg ρ) hs ht

/-- The first special case of paper:4002: `Λ = 0` for `ρ ≥ s + t`. -/
theorem lens_of_add_le {s t ρ : ℝ} (h : s + t ≤ |ρ|) : lens s t ρ = 0 := by
  rcases lt_or_ge s 0 with hs | hs
  · exact lens_of_neg_left hs t ρ
  rcases lt_or_ge t 0 with ht | ht
  · exact lens_of_neg_right ht s ρ
  rw [lens_eq_diskInterArea hs ht]
  unfold diskInterArea
  exact ite_eq_left (Or.inr (Or.inr h))

/-- The second special case of paper:4002: `Λ = π min(s, t)²` for `ρ ≤ |s - t|`. -/
theorem lens_of_le_abs_sub {s t ρ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : |ρ| ≤ |s - t|) :
    lens s t ρ = Real.pi * min s t ^ 2 := by
  rw [lens_eq_diskInterArea hs ht]
  unfold diskInterArea
  split_ifs with h1
  · have hm : min s t = 0 := by
      have hρ := abs_nonneg ρ
      rcases le_total s t with hst | hst
      · rw [min_eq_left hst]
        rw [abs_of_nonpos (by linarith : s - t ≤ 0)] at h
        rcases h1 with h1 | h1 | h1 <;> linarith
      · rw [min_eq_right hst]
        rw [abs_of_nonneg (by linarith : 0 ≤ s - t)] at h
        rcases h1 with h1 | h1 | h1 <;> linarith
    rw [hm]
    ring
  · rfl

/-! ## The closed form of the circular segment -/

/-- The circular segment `segArea c = 2 ∫_c^1 √(1 - x²) dx` of O'Keefe is
`arccos c - c √(1 - c²)` for `c ∈ [-1, 1]`. -/
theorem segArea_eq_arccos {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    segArea c = Real.arccos c - c * Real.sqrt (1 - c ^ 2) := by
  unfold segArea
  let F : ℝ → ℝ := fun t => t * Real.sqrt (1 - t ^ 2) + Real.arcsin t
  have hcont : ContinuousOn F (Icc c 1) := by
    unfold F
    fun_prop
  have hderiv : ∀ t ∈ Ioo c 1, HasDerivAt F (2 * Real.sqrt (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : -1 < t := lt_of_le_of_lt hc.1 ht.1
    have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.2]
    have hsq : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t2
    have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
      have := (hasDerivAt_pow 2 t).const_sub 1
      refine this.congr_deriv ?_
      norm_num
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
        (-2 * t / (2 * Real.sqrt (1 - t ^ 2))) t := h1.sqrt (ne_of_gt h1t2)
    have h3 : HasDerivAt (fun x : ℝ => x * Real.sqrt (1 - x ^ 2))
        (1 * Real.sqrt (1 - t ^ 2) + t * (-2 * t / (2 * Real.sqrt (1 - t ^ 2)))) t :=
      (hasDerivAt_id t).mul h2
    have h4 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t :=
      Real.hasDerivAt_arcsin (by linarith) (by linarith [ht.2])
    refine (h3.add h4).congr_deriv ?_
    field_simp [ne_of_gt hsq]
    nlinarith [Real.sq_sqrt (le_of_lt h1t2)]
  have hint : IntervalIntegrable (fun t : ℝ => 2 * Real.sqrt (1 - t ^ 2)) volume c 1 :=
    (by fun_prop : Continuous fun t : ℝ => 2 * Real.sqrt (1 - t ^ 2)).intervalIntegrable c 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2 hcont hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc]
  dsimp only [F]
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_one]
  norm_num
  ring

/-! ## The arccos form (A.1) -/

/-- The right side of (A.1) (paper:4003-4009). -/
def lensArccos (s t ρ : ℝ) : ℝ :=
  s ^ 2 * Real.arccos ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s)) +
    t ^ 2 * Real.arccos ((ρ ^ 2 + t ^ 2 - s ^ 2) / (2 * ρ * t)) -
    Real.sqrt ((s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t)) / 2

/-- (A.1) with the factors under the root restricted to nonnegative values, the form that the
code evaluates (paper:4012-4013); `Real.arccos` itself restricts its argument to `[-1, 1]`. -/
def lensClamp (s t ρ : ℝ) : ℝ :=
  s ^ 2 * Real.arccos ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s)) +
    t ^ 2 * Real.arccos ((ρ ^ 2 + t ^ 2 - s ^ 2) / (2 * ρ * t)) -
    Real.sqrt (max 0 (s + t - ρ) * max 0 (ρ + s - t) * max 0 (ρ - s + t) * (ρ + s + t)) / 2

namespace WP_N3a

/-- `1 - c₁² = P / (2ρs)²` for the cosine `c₁` of (A.1) and the product `P` under its root. -/
theorem one_sub_sq_cos {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    1 - ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s)) ^ 2 =
      (s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t) / (2 * ρ * s) ^ 2 := by
  field_simp
  ring

/-- `s² c₁ √(1 - c₁²) = c₁ s √P / (2ρ)` written without the root of `1 - c₁²`. -/
theorem sq_mul_cos_mul_sqrt {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    s ^ 2 * ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s) *
        Real.sqrt (1 - ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s)) ^ 2)) =
      (ρ ^ 2 + s ^ 2 - t ^ 2) / (4 * ρ ^ 2) *
        Real.sqrt ((s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t)) := by
  rw [one_sub_sq_cos hs hρ, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (by positivity)]
  field_simp
  ring

end WP_N3a

/-- **The arccos form (A.1) of the lens area** (paper:4003-4009): for `|s - t| < ρ < s + t`,
`Λ(s, t, ρ) = s² arccos((ρ² + s² - t²)/(2ρs)) + t² arccos((ρ² + t² - s²)/(2ρt))
- ½ √((s + t - ρ)(ρ + s - t)(ρ - s + t)(ρ + s + t))`. -/
theorem lens_eq_lensArccos {s t ρ : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : |s - t| < ρ)
    (h2 : ρ < s + t) : lens s t ρ = lensArccos s t ρ := by
  have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) h1
  have hst := abs_lt.mp h1
  rw [lens_eq_diskInterArea hs.le ht.le, abs_of_pos hρ]
  unfold diskInterArea
  rw [ite_eq_right (by
      push Not
      exact ⟨hs, ht, h2⟩),
    ite_eq_right (not_le.mpr h1)]
  have hP : 0 ≤ (s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t) := by
    have e1 : 0 < s + t - ρ := by linarith
    have e2 : 0 < ρ + s - t := by linarith
    have e3 : 0 < ρ - s + t := by linarith
    positivity
  have hmem : ∀ {a b : ℝ}, 0 < a → (a + b - ρ) * (ρ + a - b) * (ρ - a + b) * (ρ + a + b) =
      (s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t) →
      (ρ ^ 2 + a ^ 2 - b ^ 2) / (2 * ρ * a) ∈ Icc (-1 : ℝ) 1 := by
    intro a b ha hab
    have h := WP_N3a.one_sub_sq_cos (t := b) ha hρ
    rw [hab] at h
    have h' : ((ρ ^ 2 + a ^ 2 - b ^ 2) / (2 * ρ * a)) ^ 2 ≤ 1 := by
      have : 0 ≤ (s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t) / (2 * ρ * a) ^ 2 :=
        div_nonneg hP (sq_nonneg _)
      linarith
    exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h')
  have hm1 := hmem hs rfl
  have hm2 := hmem (a := t) (b := s) ht (by ring)
  simp only []
  rw [segArea_eq_arccos hm1, segArea_eq_arccos hm2, lensArccos]
  have e1 := WP_N3a.sq_mul_cos_mul_sqrt (t := t) hs hρ
  have e2 := WP_N3a.sq_mul_cos_mul_sqrt (t := s) ht hρ
  rw [show (t + s - ρ) * (ρ + t - s) * (ρ - t + s) * (ρ + t + s) =
    (s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t) by ring] at e2
  have key : s ^ 2 * ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s) *
        Real.sqrt (1 - ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s)) ^ 2)) +
      t ^ 2 * ((ρ ^ 2 + t ^ 2 - s ^ 2) / (2 * ρ * t) *
        Real.sqrt (1 - ((ρ ^ 2 + t ^ 2 - s ^ 2) / (2 * ρ * t)) ^ 2)) =
      Real.sqrt ((s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t)) / 2 := by
    rw [e1, e2]
    field_simp
    ring
  linear_combination -key

/-- **(A.1) in the restricted form of the code** (paper:4012-4015): for `s, t, ρ > 0`, in every
case of paper:4002, `Λ(s, t, ρ) = lensClamp s t ρ`, because the arccosine and the restriction of
the factors to nonnegative values give `0` for `ρ ≥ s + t` and `π min(s, t)²` for
`ρ ≤ |s - t|`. -/
theorem lens_eq_lensClamp {s t ρ : ℝ} (hs : 0 < s) (ht : 0 < t) (hρ : 0 < ρ) :
    lens s t ρ = lensClamp s t ρ := by
  have hρs : 0 < 2 * ρ * s := by positivity
  have hρt : 0 < 2 * ρ * t := by positivity
  rcases le_or_gt (s + t) ρ with hA | hA
  · -- the disks are disjoint
    rw [lens_of_add_le (by rwa [abs_of_pos hρ]), lensClamp,
      Real.arccos_of_one_le (by rw [le_div_iff₀ hρs]; nlinarith),
      Real.arccos_of_one_le (by rw [le_div_iff₀ hρt]; nlinarith),
      max_eq_left (by linarith : s + t - ρ ≤ 0)]
    simp
  rcases le_or_gt ρ |s - t| with hB | hB
  · -- one disk contains the other
    rw [lens_of_le_abs_sub hs.le ht.le (by rwa [abs_of_pos hρ]), lensClamp]
    rcases le_total t s with hts | hts
    · rw [abs_of_nonneg (by linarith : 0 ≤ s - t)] at hB
      rw [min_eq_right hts,
        Real.arccos_of_one_le (by rw [le_div_iff₀ hρs]; nlinarith),
        Real.arccos_of_le_neg_one (by rw [div_le_iff₀ hρt]; nlinarith),
        max_eq_left (by linarith : ρ - s + t ≤ 0)]
      simp
      ring
    · rw [abs_of_nonpos (by linarith : s - t ≤ 0)] at hB
      rw [min_eq_left hts,
        Real.arccos_of_le_neg_one (by rw [div_le_iff₀ hρs]; nlinarith),
        Real.arccos_of_one_le (by rw [le_div_iff₀ hρt]; nlinarith),
        max_eq_left (by linarith : ρ + s - t ≤ 0)]
      simp
      ring
  · -- the general case
    have hst := abs_lt.mp hB
    rw [lens_eq_lensArccos hs ht hB hA, lensArccos, lensClamp,
      max_eq_right (by linarith : (0 : ℝ) ≤ s + t - ρ),
      max_eq_right (by linarith : (0 : ℝ) ≤ ρ + s - t),
      max_eq_right (by linarith : (0 : ℝ) ≤ ρ - s + t)]

/-! ## Monotonicity (paper:699-700) -/

/-- `Λ(s, t, ρ)` is nondecreasing in `s`. -/
theorem lens_mono_left {s s' : ℝ} (h : s ≤ s') (t ρ : ℝ) : lens s t ρ ≤ lens s' t ρ :=
  area_mono_of_subset_cdisk (inter_subset_inter_left _ fun _ hq => le_trans hq h)
    inter_subset_left

/-- `Λ(s, t, ρ)` is nondecreasing in `t`. -/
theorem lens_mono_right {t t' : ℝ} (h : t ≤ t') (s ρ : ℝ) : lens s t ρ ≤ lens s t' ρ :=
  area_mono_of_subset_cdisk (inter_subset_inter_right _ fun _ hq => le_trans hq h)
    inter_subset_left

/-- `Λ(s, t, ρ)` is nonincreasing in `|ρ|` (O'Keefe's `diskInterArea_antitone_d`). -/
theorem lens_anti_abs {ρ ρ' : ℝ} (h : |ρ| ≤ |ρ'|) (s t : ℝ) : lens s t ρ' ≤ lens s t ρ := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [lens_of_neg_left hs, lens_of_neg_left hs]
  rcases lt_or_ge t 0 with ht | ht
  · rw [lens_of_neg_right ht, lens_of_neg_right ht]
  rw [lens_eq_diskInterArea hs ht, lens_eq_diskInterArea hs ht]
  exact BHHBounds.Geometry.diskInterArea_antitone_d hs ht (abs_nonneg ρ) h

/-- `s ↦ Λ(s, t, ρ)` is monotone (paper:699). -/
theorem lens_monotone_left (t ρ : ℝ) : Monotone fun s => lens s t ρ :=
  fun _ _ h => lens_mono_left h t ρ

/-- `t ↦ Λ(s, t, ρ)` is monotone (paper:699). -/
theorem lens_monotone_right (s ρ : ℝ) : Monotone fun t => lens s t ρ :=
  fun _ _ h => lens_mono_right h s ρ

/-- `ρ ↦ Λ(s, t, ρ)` is antitone on `ρ ≥ 0` (paper:699, :4011). -/
theorem lens_antitoneOn (s t : ℝ) : AntitoneOn (fun ρ => lens s t ρ) (Ici 0) := by
  intro ρ hρ ρ' hρ' h
  exact lens_anti_abs (by rwa [abs_of_nonneg (mem_Ici.mp hρ), abs_of_nonneg (mem_Ici.mp hρ')])
    s t

/-- **Monotonicity of the lens area** (paper:699): `Λ(s, t, ρ) ≤ Λ(s', t', ρ')` for `s ≤ s'`,
`t ≤ t'` and `|ρ'| ≤ |ρ|`. -/
theorem lens_le_lens {s s' t t' ρ ρ' : ℝ} (hs : s ≤ s') (ht : t ≤ t') (hρ : |ρ'| ≤ |ρ|) :
    lens s t ρ ≤ lens s' t' ρ' :=
  (lens_anti_abs hρ s t).trans ((lens_mono_left hs t ρ').trans (lens_mono_right ht s' ρ'))

/-- The area of `B(o, s) \ B(u, t)` is `π s² - Λ(s, t, ρ)` for `s ≥ 0` (paper:700). -/
theorem area_cdisk_sdiff {s : ℝ} (hs : 0 ≤ s) (t ρ : ℝ) :
    area (cdisk ((0 : ℝ), (0 : ℝ)) s \ cdisk (ρ, 0) t) = Real.pi * s ^ 2 - lens s t ρ := by
  have h := measure_sdiff_add_inter (μ := volume) (cdisk ((0 : ℝ), (0 : ℝ)) s)
    (measurableSet_cdisk (ρ, 0) t)
  have hfin := volume_cdisk_ne_top ((0 : ℝ), (0 : ℝ)) s
  have h1 : volume (cdisk ((0 : ℝ), (0 : ℝ)) s \ cdisk (ρ, 0) t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
  have h2 : volume (cdisk ((0 : ℝ), (0 : ℝ)) s ∩ cdisk (ρ, 0) t) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  have h3 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2] at h3
  rw [← area_cdisk_eq ((0 : ℝ), (0 : ℝ)) hs, lens, area, area, area, ← h3]
  ring

/-- **Monotonicity of `|B(o, s) \ B(u, t)| = π s² - Λ(s, t, ρ)`** (paper:700): nondecreasing in
`s ≥ 0` and in `|ρ|`, nonincreasing in `t`. -/
theorem lens_sdiff_le {s s' t t' ρ ρ' : ℝ} (hs : 0 ≤ s) (hss : s ≤ s') (htt : t' ≤ t)
    (hρ : |ρ| ≤ |ρ'|) :
    Real.pi * s ^ 2 - lens s t ρ ≤ Real.pi * s' ^ 2 - lens s' t' ρ' := by
  have hs' : 0 ≤ s' := hs.trans hss
  calc Real.pi * s ^ 2 - lens s t ρ ≤ Real.pi * s ^ 2 - lens s t ρ' := by
        linarith [lens_anti_abs hρ s t]
    _ = area (cdisk ((0 : ℝ), (0 : ℝ)) s \ cdisk (ρ', 0) t) := (area_cdisk_sdiff hs t ρ').symm
    _ ≤ area (cdisk ((0 : ℝ), (0 : ℝ)) s' \ cdisk (ρ', 0) t') :=
        area_mono_of_subset_cdisk
          (sdiff_subset_sdiff (fun _ hq => le_trans hq hss) (fun _ hq => le_trans hq htt))
          sdiff_subset
    _ = Real.pi * s' ^ 2 - lens s' t' ρ' := area_cdisk_sdiff hs' t' ρ'

/-- The area of `B(o, s) ∪ B(u, t)` is `π s² + π t² - Λ(s, t, ρ)` for `s, t ≥ 0`, the case of two
disks of Lemma A.2 (N) (`lem:union`, paper:4104). -/
theorem area_cdisk_union {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ρ : ℝ) :
    area (cdisk ((0 : ℝ), (0 : ℝ)) s ∪ cdisk (ρ, 0) t) =
      Real.pi * s ^ 2 + Real.pi * t ^ 2 - lens s t ρ := by
  have h := measure_union_add_inter (μ := volume) (cdisk ((0 : ℝ), (0 : ℝ)) s)
    (measurableSet_cdisk (ρ, 0) t)
  have hA := volume_cdisk_ne_top ((0 : ℝ), (0 : ℝ)) s
  have hB := volume_cdisk_ne_top (ρ, (0 : ℝ)) t
  have h1 : volume (cdisk ((0 : ℝ), (0 : ℝ)) s ∪ cdisk (ρ, 0) t) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hA, hB⟩) (measure_union_le _ _)
  have h2 : volume (cdisk ((0 : ℝ), (0 : ℝ)) s ∩ cdisk (ρ, 0) t) ≠ ⊤ :=
    ne_top_of_le_ne_top hA (measure_mono inter_subset_left)
  have h3 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_add hA hB] at h3
  rw [← area_cdisk_eq ((0 : ℝ), (0 : ℝ)) hs, ← area_cdisk_eq (ρ, (0 : ℝ)) ht, lens, area, area,
    area, area]
  linarith

/-- **Monotonicity of `|B(o, s) ∪ B(u, t)| = π s² + π t² - Λ(s, t, ρ)`**: nondecreasing in
`s ≥ 0`, `t ≥ 0` and `|ρ|`. -/
theorem lens_union_le {s s' t t' ρ ρ' : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hss : s ≤ s')
    (htt : t ≤ t') (hρ : |ρ| ≤ |ρ'|) :
    Real.pi * s ^ 2 + Real.pi * t ^ 2 - lens s t ρ ≤
      Real.pi * s' ^ 2 + Real.pi * t' ^ 2 - lens s' t' ρ' := by
  have h1 := lens_sdiff_le hs hss (le_refl t) hρ
  have h2 := lens_sdiff_le ht htt (le_refl s') (le_refl |ρ'|)
  rw [lens_comm t s' ρ', lens_comm t' s' ρ'] at h2
  linarith

end

end TSPConstant
