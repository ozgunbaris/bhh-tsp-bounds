/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Pair
import TSPConstant.OKeefe.Geometry.DiskIntersection
import TSPConstant.OKeefe.Geometry.Bridge

/-!
# Facts about `J` that Stage 3 needs

Frozen statements (BLUEPRINT.md Sections 3 and 5.4, AP:350-357), owned by WP-T2. The module is free
of the torus model, so that `Cert/JSound` can import it (BLUEPRINT.md Section 1.4, item 9).

* `Ew_le_tail`: the inequality behind Lemma 5.2 (`lem:tail`, paper:654-660), which Stage 3 uses for
  `ρ > 6`.
* `integrableOn_Ew`: the integrand of `J_def` is integrable, so that `J_def κ₀ c₀ ≤ Jb` has its
  intended meaning (BLUEPRINT.md Section 5.3).

Both are proved from the closed form (5.3) of Proposition 5.1 (`prop:Jformula`) alone, without
the joint law of `d₃(o)` and `d₃(u)`:

* `G(s, t; ρ)` of (5.1) is at most `P(Poi(π s²) ≤ 2)` and at most `P(Poi(π t²) ≤ 2)`
  (`WP_T2.GJ_le_tail2_left`, `WP_T2.GJ_le_tail2_right`), because the factor of the other disk is a
  probability and the Poisson convolution `∑_m e^{-B} B^m/m! · Q(k - m, A) = Q(k, A + B)` holds for
  `k = 1, 2` (`WP_T2.sum_pw_mul_poiCdf`); the lens area is at most the area of either disk
  (`WP_T2.lens_le_left`, `WP_T2.lens_le_right`);
* hence `∫_0^a G(s, a - s; ρ) ds ≤ 2 ∫_{a/2}^a P(Poi(π s²) ≤ 2) ds` (`WP_T2.integral_GJ_le`), and
  with `Θ(a) ≤ ∫_a^∞ P(Poi(π s²) ≤ 2) ds` this is the bound
  `E^{o,u}[w(o,u)] ≤ 2κ ∫_{a/2}^∞ P(Poi(π s²) ≤ 2) ds` of the proof of Lemma 5.2 (paper:654-656);
* `P(Poi(π s²) ≤ 2) ≤ 16 e^{-π s²/2}` (`WP_T2.tail2_le_gauss`) gives
  `∫_b^∞ P(Poi(π s²) ≤ 2) ds ≤ 32 e^{-π b²/4}` (`WP_T2.setIntegral_tail2_le`), and with
  `a(ρ)/2 ≥ ρ/2` the integrand `2πρ E^{o,u}[w]` of (5.4) is at most a multiple of `ρ e^{-π ρ²/16}`;
  measurability of `E^{o,u}[w]` in `ρ` comes from the measurability of the lens area in the radii
  and the distance (`WP_T2.measurable_lens`) and of parametric integrals (`WP_T2.measurable_Ew`).

The helpers are in the namespace `TSPConstant.WP_T2`; `Terms/Pair` uses them for the limit of
Proposition 5.1.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T2

/-! ### Poisson weights -/

/-- The Poisson weight `e^{-A} A^k / k!` is nonnegative for `A ≥ 0`. -/
theorem pw_nonneg {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : 0 ≤ pw A k := by
  unfold pw
  positivity

/-- `Q(k, A) = P(Poi(A) ≤ k)` is nonnegative for `A ≥ 0`. -/
theorem poiCdf_nonneg {A : ℝ} (hA : 0 ≤ A) (k : ℤ) : 0 ≤ poiCdf k A :=
  Finset.sum_nonneg fun j _ => pw_nonneg hA j

/-- `Q(k, A) = P(Poi(A) ≤ k)` is at most `1` for `A ≥ 0`, because the partial sums of the
exponential series are at most `e^A`. -/
theorem poiCdf_le_one {A : ℝ} (hA : 0 ≤ A) (k : ℤ) : poiCdf k A ≤ 1 := by
  unfold poiCdf pw
  have h := Real.sum_le_exp_of_nonneg hA (k + 1).toNat
  have he : 0 < Real.exp (-A) := Real.exp_pos _
  calc ∑ j ∈ Finset.range (k + 1).toNat, Real.exp (-A) * A ^ j / (j.factorial : ℝ)
      = Real.exp (-A) * ∑ j ∈ Finset.range (k + 1).toNat, A ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ Real.exp (-A) * Real.exp A := mul_le_mul_of_nonneg_left h he.le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- `Q(k, A)` does not decrease in `k` for `A ≥ 0` (paper:697-698). -/
theorem poiCdf_mono {A : ℝ} (hA : 0 ≤ A) {k k' : ℤ} (hk : k ≤ k') :
    poiCdf k A ≤ poiCdf k' A :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Int.toNat_le_toNat (by omega)))
    fun j _ _ => pw_nonneg hA j

/-- The Poisson weight is continuous in the mean. -/
theorem continuous_pw (k : ℕ) : Continuous fun A : ℝ => pw A k := by
  unfold pw
  fun_prop

/-- `Q(k, A)` is continuous in the mean `A`. -/
theorem continuous_poiCdf (k : ℤ) : Continuous fun A : ℝ => poiCdf k A := by
  unfold poiCdf
  exact continuous_finsetSum _ fun j _ => continuous_pw j

/-- `Q(-1, A) = 0` (paper:594). -/
theorem poiCdf_neg_one (A : ℝ) : poiCdf (-1) A = 0 := by
  simp [poiCdf]

/-- `Q(0, A) = e^{-A}`. -/
theorem poiCdf_zero (A : ℝ) : poiCdf 0 A = Real.exp (-A) := by
  simp [poiCdf, pw]

/-- `Q(1, A) = e^{-A} (1 + A)`. -/
theorem poiCdf_one (A : ℝ) : poiCdf 1 A = Real.exp (-A) * (1 + A) := by
  simp [poiCdf, pw, Finset.sum_range_succ]
  ring

/-- `Q(2, A) = e^{-A} (1 + A + A²/2)`. -/
theorem poiCdf_two (A : ℝ) : poiCdf 2 A = Real.exp (-A) * (1 + A + A ^ 2 / 2) := by
  simp [poiCdf, pw, Finset.sum_range_succ]
  ring

/-- The Poisson weight of no point. -/
theorem pw_zero (A : ℝ) : pw A 0 = Real.exp (-A) := by
  simp [pw]

/-- The Poisson weight of one point. -/
theorem pw_one (A : ℝ) : pw A 1 = Real.exp (-A) * A := by
  simp [pw]

/-- The Poisson weight of two points. -/
theorem pw_two (A : ℝ) : pw A 2 = Real.exp (-A) * A ^ 2 / 2 := by
  simp [pw]

/-- **The Poisson convolution for at most two points**: the sum over the count `m` of the common
region of the weight of `m` times the probability of at most `k - m` points in the other region is
the probability of at most `k` points in the union, for `k = 1, 2`. -/
theorem sum_pw_mul_poiCdf {k : ℤ} (hk : k = 1 ∨ k = 2) (A B : ℝ) :
    ∑ m ∈ Finset.range 3, pw B m * poiCdf (k - m) A = poiCdf k (A + B) := by
  have hexp : Real.exp (-(A + B)) = Real.exp (-B) * Real.exp (-A) := by
    rw [← Real.exp_add]
    ring_nf
  rcases hk with rfl | rfl
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_add, sub_zero, sub_self]
    rw [show (1 : ℤ) - 2 = -1 by norm_num, poiCdf_neg_one, poiCdf_one, poiCdf_zero, poiCdf_one,
      pw_zero, pw_one, pw_two, hexp]
    ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_add, sub_zero, sub_self]
    rw [show (2 : ℤ) - 1 = 1 by norm_num, poiCdf_two, poiCdf_one, poiCdf_zero, poiCdf_two,
      pw_zero, pw_one, pw_two, hexp]
    ring

/-! ### The tail functions `P(Poi(π s²) ≤ 1)` and `P(Poi(π s²) ≤ 2)` -/

/-- `P(Poi(π s²) ≤ 1)`, the integrand of `Theta`. -/
def tail1 (s : ℝ) : ℝ := Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2)

/-- `P(Poi(π s²) ≤ 2)`, the integrand of `Ew_le_tail`. -/
def tail2 (s : ℝ) : ℝ :=
  Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2 + Real.pi ^ 2 * s ^ 4 / 2)

/-- `tail1 s = Q(1, π s²)`. -/
theorem tail1_eq (s : ℝ) : tail1 s = poiCdf 1 (Real.pi * s ^ 2) := by
  rw [poiCdf_one, tail1]

/-- `tail2 s = Q(2, π s²)`. -/
theorem tail2_eq (s : ℝ) : tail2 s = poiCdf 2 (Real.pi * s ^ 2) := by
  rw [poiCdf_two, tail2]
  ring

/-- `tail1` is nonnegative. -/
theorem tail1_nonneg (s : ℝ) : 0 ≤ tail1 s := by
  unfold tail1
  positivity

/-- `tail2` is nonnegative. -/
theorem tail2_nonneg (s : ℝ) : 0 ≤ tail2 s := by
  unfold tail2
  positivity

/-- `P(Poi(π s²) ≤ 1) ≤ P(Poi(π s²) ≤ 2)`. -/
theorem tail1_le_tail2 (s : ℝ) : tail1 s ≤ tail2 s := by
  unfold tail1 tail2
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have : 0 ≤ Real.pi ^ 2 * s ^ 4 / 2 := by positivity
  linarith

/-- `tail2` is a probability, so at most `1`. -/
theorem tail2_le_one (s : ℝ) : tail2 s ≤ 1 := by
  rw [tail2_eq]
  exact poiCdf_le_one (by positivity) 2

/-- `P(Poi(π s²) ≤ 2) ≤ 16 e^{-π s²/2}`. -/
theorem tail2_le_gauss (s : ℝ) : tail2 s ≤ 16 * Real.exp (-(Real.pi / 2) * s ^ 2) := by
  unfold tail2
  set x := Real.pi * s ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg (x := x / 2) (by positivity)
  have hpoly : 1 + x + Real.pi ^ 2 * s ^ 4 / 2 ≤ 16 * Real.exp (x / 2) := by
    have : Real.pi ^ 2 * s ^ 4 = x ^ 2 := by rw [hx]; ring
    rw [this]
    nlinarith
  have he : Real.exp (-(Real.pi / 2) * s ^ 2) = Real.exp (-x) * Real.exp (x / 2) := by
    rw [← Real.exp_add, hx]
    ring_nf
  rw [he]
  calc Real.exp (-x) * (1 + x + Real.pi ^ 2 * s ^ 4 / 2)
      ≤ Real.exp (-x) * (16 * Real.exp (x / 2)) :=
        mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
    _ = 16 * (Real.exp (-x) * Real.exp (x / 2)) := by ring

/-- `tail1` is continuous. -/
theorem continuous_tail1 : Continuous tail1 := by
  unfold tail1
  fun_prop

/-- `tail2` is continuous. -/
theorem continuous_tail2 : Continuous tail2 := by
  unfold tail2
  fun_prop

/-- `tail2` is integrable on the line (Gaussian bound `tail2_le_gauss`). -/
theorem integrable_tail2 : Integrable tail2 := by
  have hb : 0 < Real.pi / 2 := by positivity
  refine ((integrable_exp_neg_mul_sq hb).const_mul 16).mono'
    continuous_tail2.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (tail2_nonneg s)]
  exact tail2_le_gauss s

/-- `tail1` is integrable on the line. -/
theorem integrable_tail1 : Integrable tail1 :=
  integrable_tail2.mono' continuous_tail1.aestronglyMeasurable
    (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (tail1_nonneg s)]
      exact tail1_le_tail2 s)

/-! ### `Theta` -/

/-- `Θ(a)` of (5.2) is the integral of `tail1` over `(a, ∞)`. -/
theorem Theta_eq (a : ℝ) : Theta a = ∫ s in Ioi a, tail1 s := rfl

/-- `Θ(a) ≥ 0`. -/
theorem Theta_nonneg (a : ℝ) : 0 ≤ Theta a :=
  setIntegral_nonneg measurableSet_Ioi fun s _ => tail1_nonneg s

/-- `Θ(a) ≤ ∫_a^∞ P(Poi(π s²) ≤ 2) ds` (proof of Lemma 5.2, paper:654-656). -/
theorem Theta_le (a : ℝ) : Theta a ≤ ∫ s in Ioi a, tail2 s :=
  setIntegral_mono_on integrable_tail1.integrableOn integrable_tail2.integrableOn
    measurableSet_Ioi fun s _ => tail1_le_tail2 s

/-- `Θ` is decreasing (proof of Proposition 5.3, paper:692). -/
theorem antitone_Theta : Antitone Theta := by
  intro a b hab
  exact setIntegral_mono_set integrable_tail1.integrableOn
    (Eventually.of_forall fun s => tail1_nonneg s)
    (Eventually.of_forall (Ioi_subset_Ioi hab))

/-- `Θ` is measurable. -/
theorem measurable_Theta : Measurable Theta := antitone_Theta.measurable

/-! ### The lens area -/

/-- The lens area `Λ(s, t, ρ)` is nonnegative. -/
theorem lens_nonneg (s t ρ : ℝ) : 0 ≤ lens s t ρ := ENNReal.toReal_nonneg

/-- The area of a disk of radius `r ≥ 0` (O'Keefe's `volume_disk`). -/
theorem volume_cdisk (p : Pt) {r : ℝ} (hr : 0 ≤ r) :
    volume (cdisk p r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [cdisk_eq_disk p hr, BHHBounds.Geometry.volume_disk p hr]

/-- The lens area is at most the area `π s²` of the first disk. -/
theorem lens_le_left {s : ℝ} (hs : 0 ≤ s) (t ρ : ℝ) : lens s t ρ ≤ Real.pi * s ^ 2 := by
  unfold lens area
  have h : volume (cdisk (0, 0) s ∩ cdisk (ρ, 0) t) ≤ volume (cdisk (0, 0) s) :=
    measure_mono inter_subset_left
  rw [volume_cdisk _ hs] at h
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

/-- The lens area is at most the area `π t²` of the second disk. -/
theorem lens_le_right (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (ρ : ℝ) : lens s t ρ ≤ Real.pi * t ^ 2 := by
  unfold lens area
  have h : volume (cdisk (0, 0) s ∩ cdisk (ρ, 0) t) ≤ volume (cdisk (ρ, 0) t) :=
    measure_mono inter_subset_right
  rw [volume_cdisk _ ht] at h
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

/-- The lens area is a measurable function of the two radii and the distance of the centres. -/
theorem measurable_lens : Measurable fun x : ℝ × ℝ × ℝ => lens x.1 x.2.1 x.2.2 := by
  have hd : Continuous fun q : Pt × Pt => euclidDist q.1 q.2 := BHHBounds.continuous_euclidDist
  have hS : MeasurableSet {p : (ℝ × ℝ × ℝ) × Pt |
      euclidDist p.2 (0, 0) ≤ p.1.1 ∧ euclidDist p.2 (p.1.2.2, 0) ≤ p.1.2.1} := by
    rw [Set.ofPred_and]
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_le (hd.comp (continuous_snd.prodMk continuous_const)).measurable
        (continuous_fst.comp continuous_fst).measurable
    · exact measurableSet_le (hd.comp (continuous_snd.prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_const))).measurable
        (continuous_fst.comp (continuous_snd.comp continuous_fst)).measurable
  have h := measurable_measure_prodMk_left (ν := (volume : Measure Pt)) hS
  exact ENNReal.measurable_toReal.comp h


/-! ### `G(s, t; ρ)` of (5.1) -/

/-- `G(s, t; ρ)` of (5.1) with its local definitions unfolded. -/
theorem GJ_eq (s t ρ : ℝ) : GJ s t ρ = ∑ m ∈ Finset.range 3, pw (lens s t ρ) m *
    poiCdf ((if ρ ≤ s then 1 else 2) - m) (Real.pi * s ^ 2 - lens s t ρ) *
    poiCdf ((if ρ ≤ t then 1 else 2) - m) (Real.pi * t ^ 2 - lens s t ρ) := rfl

/-- `G(s, t; ρ) ≥ 0` for `s, t ≥ 0`. -/
theorem GJ_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ρ : ℝ) : 0 ≤ GJ s t ρ := by
  rw [GJ_eq]
  have h1 : 0 ≤ Real.pi * s ^ 2 - lens s t ρ := sub_nonneg.mpr (lens_le_left hs t ρ)
  have h2 : 0 ≤ Real.pi * t ^ 2 - lens s t ρ := sub_nonneg.mpr (lens_le_right s ht ρ)
  exact Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (pw_nonneg (lens_nonneg s t ρ) m)
    (poiCdf_nonneg h1 _)) (poiCdf_nonneg h2 _)

/-- The limits `n₁`, `n₂` of (5.1) are `1` or `2`. -/
theorem ite_one_two (p : Prop) [Decidable p] :
    ((if p then 1 else 2 : ℤ) = 1 ∨ (if p then 1 else 2 : ℤ) = 2) := by
  split_ifs <;> simp

/-- The limits `n₁`, `n₂` of (5.1) are at most `2`. -/
theorem ite_one_two_le (p : Prop) [Decidable p] : (if p then 1 else 2 : ℤ) ≤ 2 := by
  split_ifs <;> norm_num

/-- `G(s, t; ρ) ≤ P(Poi(π s²) ≤ 2)`: the joint probability is at most the marginal one of the
first disk (Lemma 5.2, paper:654-656). -/
theorem GJ_le_tail2_left {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ρ : ℝ) : GJ s t ρ ≤ tail2 s := by
  rw [GJ_eq]
  have h1 : 0 ≤ Real.pi * s ^ 2 - lens s t ρ := sub_nonneg.mpr (lens_le_left hs t ρ)
  have h2 : 0 ≤ Real.pi * t ^ 2 - lens s t ρ := sub_nonneg.mpr (lens_le_right s ht ρ)
  have hn1 := ite_one_two (ρ ≤ s)
  have hn1' := ite_one_two_le (ρ ≤ s)
  calc ∑ m ∈ Finset.range 3, pw (lens s t ρ) m *
        poiCdf ((if ρ ≤ s then 1 else 2) - m) (Real.pi * s ^ 2 - lens s t ρ) *
        poiCdf ((if ρ ≤ t then 1 else 2) - m) (Real.pi * t ^ 2 - lens s t ρ)
      ≤ ∑ m ∈ Finset.range 3, pw (lens s t ρ) m *
        poiCdf ((if ρ ≤ s then 1 else 2) - m) (Real.pi * s ^ 2 - lens s t ρ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h0 : 0 ≤ pw (lens s t ρ) m *
            poiCdf ((if ρ ≤ s then 1 else 2) - m) (Real.pi * s ^ 2 - lens s t ρ) :=
          mul_nonneg (pw_nonneg (lens_nonneg s t ρ) m) (poiCdf_nonneg h1 _)
        exact mul_le_of_le_one_right h0 (poiCdf_le_one h2 _)
    _ = poiCdf (if ρ ≤ s then 1 else 2) (Real.pi * s ^ 2 - lens s t ρ + lens s t ρ) :=
        sum_pw_mul_poiCdf hn1 _ _
    _ = poiCdf (if ρ ≤ s then 1 else 2) (Real.pi * s ^ 2) := by rw [sub_add_cancel]
    _ ≤ poiCdf 2 (Real.pi * s ^ 2) := poiCdf_mono (by positivity) hn1'
    _ = tail2 s := (tail2_eq s).symm

/-- `G(s, t; ρ) ≤ P(Poi(π t²) ≤ 2)`. -/
theorem GJ_le_tail2_right {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ρ : ℝ) : GJ s t ρ ≤ tail2 t := by
  rw [GJ_eq]
  have h1 : 0 ≤ Real.pi * s ^ 2 - lens s t ρ := sub_nonneg.mpr (lens_le_left hs t ρ)
  have h2 : 0 ≤ Real.pi * t ^ 2 - lens s t ρ := sub_nonneg.mpr (lens_le_right s ht ρ)
  have hn2 := ite_one_two (ρ ≤ t)
  have hn2' := ite_one_two_le (ρ ≤ t)
  calc ∑ m ∈ Finset.range 3, pw (lens s t ρ) m *
        poiCdf ((if ρ ≤ s then 1 else 2) - m) (Real.pi * s ^ 2 - lens s t ρ) *
        poiCdf ((if ρ ≤ t then 1 else 2) - m) (Real.pi * t ^ 2 - lens s t ρ)
      ≤ ∑ m ∈ Finset.range 3, pw (lens s t ρ) m *
        poiCdf ((if ρ ≤ t then 1 else 2) - m) (Real.pi * t ^ 2 - lens s t ρ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h0 : 0 ≤ pw (lens s t ρ) m *
            poiCdf ((if ρ ≤ t then 1 else 2) - m) (Real.pi * t ^ 2 - lens s t ρ) :=
          mul_nonneg (pw_nonneg (lens_nonneg s t ρ) m) (poiCdf_nonneg h2 _)
        rw [mul_right_comm]
        exact mul_le_of_le_one_right h0 (poiCdf_le_one h1 _)
    _ = poiCdf (if ρ ≤ t then 1 else 2) (Real.pi * t ^ 2 - lens s t ρ + lens s t ρ) :=
        sum_pw_mul_poiCdf hn2 _ _
    _ = poiCdf (if ρ ≤ t then 1 else 2) (Real.pi * t ^ 2) := by rw [sub_add_cancel]
    _ ≤ poiCdf 2 (Real.pi * t ^ 2) := poiCdf_mono (by positivity) hn2'
    _ = tail2 t := (tail2_eq t).symm

/-- `G(s, t; ρ) ≤ 1` for `s, t ≥ 0`. -/
theorem GJ_le_one {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ρ : ℝ) : GJ s t ρ ≤ 1 :=
  (GJ_le_tail2_left hs ht ρ).trans (tail2_le_one s)

/-- `Q(n - m, A)` with `n = 1` or `2` chosen by a condition. -/
theorem poiCdf_ite (p : Prop) [Decidable p] (m : ℕ) (A : ℝ) :
    poiCdf ((if p then 1 else 2) - m) A = if p then poiCdf (1 - m) A else poiCdf (2 - m) A := by
  split_ifs <;> rfl

/-- `G(s, t; ρ)` is a measurable function of `(s, t, ρ)`. -/
theorem measurable_GJ : Measurable fun x : ℝ × ℝ × ℝ => GJ x.1 x.2.1 x.2.2 := by
  have hL := measurable_lens
  have hA1 : Measurable fun x : ℝ × ℝ × ℝ => Real.pi * x.1 ^ 2 - lens x.1 x.2.1 x.2.2 :=
    (measurable_const.mul (measurable_fst.pow_const 2)).sub hL
  have hA2 : Measurable fun x : ℝ × ℝ × ℝ => Real.pi * x.2.1 ^ 2 - lens x.1 x.2.1 x.2.2 :=
    (measurable_const.mul ((measurable_fst.comp measurable_snd).pow_const 2)).sub hL
  have hset1 : MeasurableSet {x : ℝ × ℝ × ℝ | x.2.2 ≤ x.1} :=
    measurableSet_le (measurable_snd.comp measurable_snd) measurable_fst
  have hset2 : MeasurableSet {x : ℝ × ℝ × ℝ | x.2.2 ≤ x.2.1} :=
    measurableSet_le (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)
  simp only [GJ_eq, poiCdf_ite]
  refine Finset.measurable_sum _ fun m _ => ?_
  refine (((continuous_pw m).measurable.comp hL).mul ?_).mul ?_
  · exact Measurable.ite hset1 ((continuous_poiCdf _).measurable.comp hA1)
      ((continuous_poiCdf _).measurable.comp hA1)
  · exact Measurable.ite hset2 ((continuous_poiCdf _).measurable.comp hA2)
      ((continuous_poiCdf _).measurable.comp hA2)

/-- `G(f x, g x; h x)` is measurable for measurable `f`, `g`, `h`. -/
theorem measurable_GJ_comp {α : Type*} [MeasurableSpace α] {f g h : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun x => GJ (f x) (g x) (h x) := by
  have := measurable_GJ.comp (hf.prodMk (hg.prodMk hh))
  simp only [Function.comp_def] at this
  exact this

/-! ### `a(ρ)` -/

/-- `a(ρ) > 0` for `ρ ≥ 0` (paper:590). -/
theorem aJ_pos {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < aJ κ c ρ := by
  unfold aJ
  exact div_pos (by linarith) hκ

/-- `a(ρ) > ρ` for `ρ ≥ 0`, since `0 < κ < 1` and `c < 0` (paper:591). -/
theorem lt_aJ {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ < aJ κ c ρ := by
  unfold aJ
  rw [lt_div_iff₀ hκ]
  nlinarith

/-- `a(ρ)` is measurable in `ρ`. -/
theorem measurable_aJ (κ c : ℝ) : Measurable fun ρ => aJ κ c ρ := by
  unfold aJ
  fun_prop

/-! ### Measurability and sign of `E^{o,u}[w(o,u)]` -/

/-- A parametric integral over `(lo ρ, hi ρ]` of a jointly measurable function is measurable. -/
theorem measurable_setIntegral_Ioc {g : ℝ × ℝ → ℝ} (hg : Measurable g) {lo hi : ℝ → ℝ}
    (hlo : Measurable lo) (hhi : Measurable hi) :
    Measurable fun ρ => ∫ s in Ioc (lo ρ) (hi ρ), g (ρ, s) := by
  have hset : MeasurableSet {p : ℝ × ℝ | lo p.1 < p.2 ∧ p.2 ≤ hi p.1} := by
    rw [Set.ofPred_and]
    exact (measurableSet_lt (hlo.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hhi.comp measurable_fst))
  classical
  have hG : Measurable fun p : ℝ × ℝ => if lo p.1 < p.2 ∧ p.2 ≤ hi p.1 then g p else 0 :=
    Measurable.ite hset hg measurable_const
  have h2 : (fun ρ => ∫ s in Ioc (lo ρ) (hi ρ), g (ρ, s)) = fun ρ =>
      ∫ s, (fun p : ℝ × ℝ => if lo p.1 < p.2 ∧ p.2 ≤ hi p.1 then g p else 0) (ρ, s) := by
    funext ρ
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext s
    simp only [indicator_apply, mem_Ioc]
  rw [h2]
  exact (hG.stronglyMeasurable.integral_prod_right').measurable

/-- A parametric interval integral `∫_0^{u ρ}` of a jointly measurable function is measurable. -/
theorem measurable_intervalIntegral_param {g : ℝ × ℝ → ℝ} (hg : Measurable g) {u : ℝ → ℝ}
    (hu : Measurable u) : Measurable fun ρ => ∫ s in (0 : ℝ)..u ρ, g (ρ, s) := by
  have h1 := measurable_setIntegral_Ioc hg (lo := fun _ => 0) (hi := u) measurable_const hu
  have h2 := measurable_setIntegral_Ioc hg (lo := u) (hi := fun _ => 0) hu measurable_const
  exact h1.sub h2

/-- `E^{o,u}[w(o,u)]` of (5.3) unfolded. -/
theorem Ew_eq (κ c ρ : ℝ) : Ew κ c ρ =
    κ * (2 * Theta (aJ κ c ρ) + ∫ s in (0 : ℝ)..aJ κ c ρ, GJ s (aJ κ c ρ - s) ρ) := rfl

/-- `E^{o,u}[w(o,u)]` of (5.3) is measurable in `ρ`. -/
theorem measurable_Ew (κ c : ℝ) : Measurable fun ρ => Ew κ c ρ := by
  have ha := measurable_aJ κ c
  have hg : Measurable fun p : ℝ × ℝ => GJ p.2 (aJ κ c p.1 - p.2) p.1 :=
    measurable_GJ_comp measurable_snd ((ha.comp measurable_fst).sub measurable_snd) measurable_fst
  have hI : Measurable fun ρ => ∫ s in (0 : ℝ)..aJ κ c ρ, GJ s (aJ κ c ρ - s) ρ :=
    measurable_intervalIntegral_param hg ha
  have hT : Measurable fun ρ => 2 * Theta (aJ κ c ρ) := (measurable_Theta.comp ha).const_mul 2
  exact (hT.add hI).const_mul κ

/-- `E^{o,u}[w(o,u)] ≥ 0` for `ρ ≥ 0`. -/
theorem Ew_nonneg {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ Ew κ c ρ := by
  have ha := aJ_pos hκ hc hρ
  have hI : 0 ≤ ∫ s in (0 : ℝ)..aJ κ c ρ, GJ s (aJ κ c ρ - s) ρ :=
    intervalIntegral.integral_nonneg ha.le fun u hu => GJ_nonneg hu.1 (by linarith [hu.2]) ρ
  have hT := Theta_nonneg (aJ κ c ρ)
  rw [Ew_eq]
  positivity

/-- `s ↦ G(s, a - s; ρ)`, the integrand of (5.3), is measurable. -/
theorem measurable_GJ_diag (a ρ : ℝ) : Measurable fun s : ℝ => GJ s (a - s) ρ :=
  measurable_GJ_comp measurable_id (measurable_const.sub measurable_id) measurable_const

/-- The integrand of the joint term of (5.3) is integrable on `[0, a]`. -/
theorem intervalIntegrable_GJ {a : ℝ} (ha : 0 ≤ a) (ρ : ℝ) :
    IntervalIntegrable (fun s => GJ s (a - s) ρ) volume 0 a := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
  refine Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
    (measurable_GJ_diag a ρ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hs0 : 0 ≤ s := hs.1.le
  have ht0 : 0 ≤ a - s := by linarith [hs.2]
  rw [Real.norm_of_nonneg (GJ_nonneg hs0 ht0 ρ)]
  exact GJ_le_one hs0 ht0 ρ

/-! ### The tail inequality of Lemma 5.2 -/

/-- `∫_0^a G(s, a - s; ρ) ds ≤ 2 ∫_{a/2}^a P(Poi(π s²) ≤ 2) ds`. -/
theorem integral_GJ_le {a : ℝ} (ha : 0 ≤ a) (ρ : ℝ) :
    ∫ s in (0 : ℝ)..a, GJ s (a - s) ρ ≤ 2 * ∫ s in (a / 2)..a, tail2 s := by
  have hc2 : Continuous fun s => tail2 (max s (a - s)) :=
    continuous_tail2.comp (continuous_id.max (continuous_const.sub continuous_id))
  have h1 : ∫ s in (0 : ℝ)..a, GJ s (a - s) ρ ≤ ∫ s in (0 : ℝ)..a, tail2 (max s (a - s)) := by
    refine intervalIntegral.integral_mono_on ha (intervalIntegrable_GJ ha ρ)
      (hc2.intervalIntegrable _ _) fun s hs => ?_
    have hs0 : 0 ≤ s := hs.1
    have ht0 : 0 ≤ a - s := by linarith [hs.2]
    rcases le_total s (a - s) with h | h
    · rw [max_eq_right h]
      exact GJ_le_tail2_right hs0 ht0 ρ
    · rw [max_eq_left h]
      exact GJ_le_tail2_left hs0 ht0 ρ
  have h2 : ∫ s in (0 : ℝ)..a, tail2 (max s (a - s)) = 2 * ∫ s in (a / 2)..a, tail2 s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a / 2)
      (hc2.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have e1 : ∫ s in (0 : ℝ)..a / 2, tail2 (max s (a - s)) =
        ∫ s in (0 : ℝ)..a / 2, tail2 (a - s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by linarith)] at hs
      show tail2 (max s (a - s)) = tail2 (a - s)
      rw [max_eq_right (by linarith [hs.2])]
    have e2 : ∫ s in (a / 2)..a, tail2 (max s (a - s)) = ∫ s in (a / 2)..a, tail2 s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le (by linarith)] at hs
      show tail2 (max s (a - s)) = tail2 s
      rw [max_eq_left (by linarith [hs.1])]
    rw [e1, e2, intervalIntegral.integral_comp_sub_left (fun s => tail2 s) a,
      show a - a / 2 = a / 2 by ring, sub_zero]
    ring
  linarith

/-- The tail inequality behind Lemma 5.2 with the integrand `tail2`. -/
theorem Ew_le_tail2 {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Ew κ c ρ ≤ 2 * κ * ∫ s in Ioi (aJ κ c ρ / 2), tail2 s := by
  have ha : 0 < aJ κ c ρ := aJ_pos hκ hc hρ
  have hJ := integral_GJ_le ha.le ρ
  have hT := Theta_le (aJ κ c ρ)
  have hsplit : ∫ s in Ioi (aJ κ c ρ / 2), tail2 s =
      (∫ s in (aJ κ c ρ / 2)..aJ κ c ρ, tail2 s) + ∫ s in Ioi (aJ κ c ρ), tail2 s := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        integrable_tail2.integrableOn integrable_tail2.integrableOn,
      Ioc_union_Ioi_eq_Ioi (by linarith)]
  rw [Ew_eq, hsplit]
  have := mul_le_mul_of_nonneg_left (show 2 * Theta (aJ κ c ρ) +
      ∫ s in (0 : ℝ)..aJ κ c ρ, GJ s (aJ κ c ρ - s) ρ ≤
      2 * ((∫ s in (aJ κ c ρ / 2)..aJ κ c ρ, tail2 s) + ∫ s in Ioi (aJ κ c ρ), tail2 s) by
    linarith) hκ.le
  linarith

/-- `∫_b^∞ P(Poi(π s²) ≤ 2) ds ≤ 32 e^{-π b²/4}` for `b ≥ 0`. -/
theorem setIntegral_tail2_le {b : ℝ} (hb : 0 ≤ b) :
    ∫ s in Ioi b, tail2 s ≤ 32 * Real.exp (-(Real.pi / 4) * b ^ 2) := by
  have hq : 0 < Real.pi / 4 := by positivity
  have hg : Integrable fun s : ℝ => 16 * Real.exp (-(Real.pi / 4) * b ^ 2) *
      Real.exp (-(Real.pi / 4) * s ^ 2) := (integrable_exp_neg_mul_sq hq).const_mul _
  calc ∫ s in Ioi b, tail2 s
      ≤ ∫ s in Ioi b, 16 * Real.exp (-(Real.pi / 4) * b ^ 2) *
          Real.exp (-(Real.pi / 4) * s ^ 2) := by
        refine setIntegral_mono_on integrable_tail2.integrableOn hg.integrableOn
          measurableSet_Ioi fun s hs => ?_
        have hs' : b < s := hs
        refine (tail2_le_gauss s).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
        have : b ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hb hs'.le 2
        nlinarith [Real.pi_pos]
    _ ≤ ∫ s, 16 * Real.exp (-(Real.pi / 4) * b ^ 2) * Real.exp (-(Real.pi / 4) * s ^ 2) :=
        setIntegral_le_integral hg (Eventually.of_forall fun s => by positivity)
    _ = 16 * Real.exp (-(Real.pi / 4) * b ^ 2) * 2 := by
        rw [integral_const_mul, integral_gaussian,
          show Real.pi / (Real.pi / 4) = 2 ^ 2 by field_simp; norm_num,
          Real.sqrt_sq (by norm_num)]
    _ = 32 * Real.exp (-(Real.pi / 4) * b ^ 2) := by ring

/-- The integrand of `J_def` is integrable on `(0, ∞)`: it is at most
`128 π κ ρ e^{-π ρ²/16}`. -/
theorem integrableOn_Ew' {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    IntegrableOn (fun ρ => 2 * Real.pi * ρ * Ew κ c ρ) (Ioi 0) := by
  have hq : 0 < Real.pi / 16 := by positivity
  have hg : Integrable fun ρ : ℝ => 2 * Real.pi * (2 * κ * 32) *
      (ρ * Real.exp (-(Real.pi / 16) * ρ ^ 2)) :=
    (integrable_mul_exp_neg_mul_sq hq).const_mul _
  refine hg.integrableOn.mono' ?_ ?_
  · exact ((measurable_const.mul measurable_id).mul (measurable_Ew κ c)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ0 : 0 < ρ := hρ
    have hE0 := Ew_nonneg hκ hc hρ0.le
    rw [Real.norm_of_nonneg (by positivity)]
    have hb : ρ / 2 ≤ aJ κ c ρ / 2 := by linarith [lt_aJ hκ hκ1 hc hρ0.le]
    have h1 := Ew_le_tail2 hκ hc hρ0.le
    have h2 := setIntegral_tail2_le (b := aJ κ c ρ / 2) (by linarith)
    have h3 : Real.exp (-(Real.pi / 4) * (aJ κ c ρ / 2) ^ 2) ≤
        Real.exp (-(Real.pi / 16) * ρ ^ 2) := by
      apply Real.exp_le_exp.mpr
      have : (ρ / 2) ^ 2 ≤ (aJ κ c ρ / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hb 2
      nlinarith [Real.pi_pos]
    calc 2 * Real.pi * ρ * Ew κ c ρ
        ≤ 2 * Real.pi * ρ * (2 * κ * (32 * Real.exp (-(Real.pi / 16) * ρ ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Ew κ c ρ ≤ 2 * κ * ∫ s in Ioi (aJ κ c ρ / 2), tail2 s := h1
            _ ≤ 2 * κ * (32 * Real.exp (-(Real.pi / 4) * (aJ κ c ρ / 2) ^ 2)) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ 2 * κ * (32 * Real.exp (-(Real.pi / 16) * ρ ^ 2)) := by gcongr
      _ = 2 * Real.pi * (2 * κ * 32) * (ρ * Real.exp (-(Real.pi / 16) * ρ ^ 2)) := by ring

end WP_T2

set_option linter.unusedVariables false in
/-- The tail inequality behind Lemma 5.2 (paper:654-660), passed to Stage 3 for `ρ > 6`. -/
theorem Ew_le_tail {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {ρ : ℝ} (hρ : 0 < ρ) :
    Ew κ c ρ ≤ 2 * κ * ∫ s in Ioi (aJ κ c ρ / 2),
      Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2 + Real.pi ^ 2 * s ^ 4 / 2) :=
  WP_T2.Ew_le_tail2 hκ hc hρ.le

/-- The integrand of `J_def` is integrable on `(0, ∞)` (BLUEPRINT.md Section 5.3). -/
theorem integrableOn_Ew {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    IntegrableOn (fun ρ => 2 * Real.pi * ρ * Ew κ c ρ) (Ioi 0) :=
  WP_T2.integrableOn_Ew' hκ hκ1 hc

end

end TSPConstant
