/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.OKeefe.Asymptotics
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The torus model: `n` uniform points of the unit torus

The lower bound is proved for `n` independent uniform points of the unit torus `Tor = (ℝ/ℤ)²`.
Distances are rescaled by `√n`, so the rescaled torus has area `n` and one point per unit area.
This model takes the place of the Poisson process of the paper (Lemma 2.1, `lem:poisson`,
paper:387-389): the torus has no boundary, its measure is invariant under translations, and the
expected torus tour length is at most O'Keefe's expected tour length in the unit square, so a
lower bound for the torus is a lower bound for `β`.

Results (package WP-P1 of `lean_work/design/BLUEPRINT.md`, Sections 4.1 and 5.2):
* `torDist_triangle`: the torus distance satisfies the triangle inequality (used by the gap term,
  paper:2096);
* `torTourLength_le`, `integral_torTourLength_le`: the torus tour length of the quotient points is
  at most O'Keefe's `tourLength`, so `E L_torus(n) ≤ expectedTourLength n`;
* `measurePreserving_toTorPi`: the quotient map sends O'Keefe's `unitSquarePi n` to `torPi n`;
* `torPi_map_add_const`, `measurePreserving_torPi_perm`, `lintegral_fix_first`: `torPi n` is
  invariant under a common translation and under permutations of the points, and an integrand
  that is invariant under common translations may have its first point fixed at the origin;
* `torDist_toTor_eq`, `torDist_iota_eq`: torus and plane distance agree when both coordinate
  differences are at most `1/2`, or at most `√n/2` in rescaled coordinates;
* `measurePreserving_iota`, `volume_torImage`: the rescaled quotient map `iota n` sends `1/n` times
  Lebesgue measure on `cubeQ n = (-√n/2, √n/2]²` to the torus measure, so a bounded measurable
  plane set has a torus image of measure `area / n` for all large `n`;
* `volume_torBall`, `torBall_eq_torImage`: a rescaled torus ball has measure `1/n` times the area
  of the plane disk inside `cubeQ n`, and for a disk well inside `cubeQ n` the ball is the torus
  image of the disk (planar regime).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

/-! ### Helpers of this package -/

namespace WP_P1

theorem sqrt_pos_of_ne {n : ℕ} (hn : n ≠ 0) : 0 < Real.sqrt n :=
  Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)

theorem euclidDist_smul (c : ℝ) (a b : Pt) :
    euclidDist (c • a) (c • b) = |c| * euclidDist a b := by
  unfold BHHBounds.euclidDist BHHBounds.sqDist
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * a.1 - c * b.1) ^ 2 + (c * a.2 - c * b.2) ^ 2 =
      c ^ 2 * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem abs_fst_sub_le_euclidDist (a b : Pt) : |a.1 - b.1| ≤ euclidDist a b := by
  unfold BHHBounds.euclidDist BHHBounds.sqDist
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem abs_snd_sub_le_euclidDist (a b : Pt) : |a.2 - b.2| ≤ euclidDist a b := by
  unfold BHHBounds.euclidDist BHHBounds.sqDist
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem abs_inv_mul_sub_le {s x y : ℝ} (hs : 0 < s) (h : |x - y| ≤ s / 2) :
    |s⁻¹ * x - s⁻¹ * y| ≤ 1 / 2 := by
  rw [← mul_sub, abs_mul, abs_inv, abs_of_pos hs]
  calc s⁻¹ * |x - y| ≤ s⁻¹ * (s / 2) := by gcongr
    _ = 1 / 2 := by rw [← mul_div_assoc, inv_mul_cancel₀ hs.ne']

theorem inv_mul_mem_Ioc_iff {s x : ℝ} (hs : 0 < s) :
    s⁻¹ * x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) ↔ x ∈ Ioc (-(s / 2)) (s / 2) := by
  rw [mem_Ioc, mem_Ioc, inv_mul_eq_div, lt_div_iff₀ hs, div_le_iff₀ hs]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The norm of `UnitAddCircle` near the antipode: `‖x‖ = 1 - |x|` for `1/2 ≤ |x| ≤ 1`. -/
theorem norm_coe_eq_one_sub {x : ℝ} (h1 : 1 / 2 ≤ |x|) (h2 : |x| ≤ 1) :
    ‖(x : UnitAddCircle)‖ = 1 - |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h1 h2 ⊢
    have e : ((x - 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hab : |x - 1| = 1 - x := by
      rw [abs_of_nonpos (by linarith : x - 1 ≤ 0)]
      ring
    have hle : |x - 1| ≤ |(1 : ℝ)| / 2 := by
      rw [hab, abs_one]
      linarith
    rw [← e, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := x - 1) one_ne_zero).mpr hle,
      hab]
  · rw [abs_of_neg hx] at h1 h2 ⊢
    have e : ((x + 1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    have hab : |x + 1| = 1 - -x := by
      rw [abs_of_nonneg (by linarith : 0 ≤ x + 1)]
      ring
    have hle : |x + 1| ≤ |(1 : ℝ)| / 2 := by
      rw [hab, abs_one]
      linarith
    rw [← e, (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := x + 1) one_ne_zero).mpr hle,
      hab]

/-- One coordinate in rescaled coordinates `s = √n`: if `|a| + r < s/2`, `b` lies in
`(-s/2, s/2]` and the rescaled torus coordinate distance of `a` and `b` is at most `r`, then the
plane coordinate difference `|a - b|` is at most `s/2`. -/
theorem abs_sub_le_of_norm_coe {s a b r : ℝ} (hs : 0 < s) (ha : |a| + r < s / 2)
    (hb : b ∈ Ioc (-(s / 2)) (s / 2))
    (h : s * ‖((s⁻¹ * a : ℝ) : UnitAddCircle) - ((s⁻¹ * b : ℝ) : UnitAddCircle)‖ ≤ r) :
    |a - b| ≤ s / 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have hr : 0 ≤ r := le_trans (mul_nonneg hs.le (norm_nonneg _)) h
  have hb' : |b| ≤ s / 2 := abs_le.mpr ⟨hb.1.le, hb.2⟩
  have hab : |a - b| ≤ |a| + |b| := abs_sub _ _
  have hx : |s⁻¹ * (a - b)| = s⁻¹ * |a - b| := by
    rw [abs_mul, abs_inv, abs_of_pos hs]
  have hlow : 1 / 2 ≤ |s⁻¹ * (a - b)| := by
    rw [hx, le_inv_mul_iff₀ hs]
    linarith
  have hup : |s⁻¹ * (a - b)| ≤ 1 := by
    rw [hx, inv_mul_le_iff₀ hs]
    linarith
  rw [← AddCircle.coe_sub, ← mul_sub, norm_coe_eq_one_sub hlow hup, hx, mul_sub,
    mul_inv_cancel_left₀ hs.ne', mul_one] at h
  linarith

/-- The representative in `(-1/2, 1/2]` of a point of `UnitAddCircle`. -/
def rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc 1 (-(1 / 2)) x : ℝ)

theorem rep_mem (x : UnitAddCircle) : rep x ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
  have h : rep x ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) x).2
  have e : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  rw [e] at h
  exact h

theorem coe_rep (x : UnitAddCircle) : ((rep x : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIoc

theorem rep_coe {y : ℝ} (hy : y ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) : rep (y : UnitAddCircle) = y := by
  have hy' : y ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := by
    rwa [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  exact AddCircle.equivIoc_coe_of_mem hy'

theorem measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 (-(1 / 2))).measurable

/-- O'Keefe's tour length is integrable for the uniform points of the square, by the bound
`4 √n + 4` of `BHHBounds.tourLength_unitSquare_le`. -/
theorem integrable_tourLength (n : ℕ) :
    Integrable (fun x : Fin n → Pt => BHHBounds.tourLength x) (BHHBounds.unitSquarePi n) := by
  have hae : ∀ᵐ x ∂BHHBounds.unitSquarePi n, ∀ i, x i ∈ BHHBounds.unitSquare := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => BHHBounds.unitSquareMeasure)
      i).quasiMeasurePreserving.ae BHHBounds.ae_mem_unitSquareMeasure
  refine Integrable.of_bound (BHHBounds.measurable_tourLength n).aestronglyMeasurable
    (4 * Real.sqrt n + 4) ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (BHHBounds.tourLength_nonneg x)]
  exact BHHBounds.tourLength_unitSquare_le x hx

end WP_P1

/-! ### The torus and its distance -/

/-- The unit torus `(ℝ/ℤ)²`; `volume` is the product of the Haar probability measures. -/
abbrev Tor := UnitAddCircle × UnitAddCircle

/-- The torus distance; the norm of `UnitAddCircle` is the distance to the nearest integer. -/
def torDist (a b : Tor) : ℝ := Real.sqrt (‖a.1 - b.1‖ ^ 2 + ‖a.2 - b.2‖ ^ 2)

theorem torDist_comm (a b : Tor) : torDist a b = torDist b a := by
  unfold torDist
  rw [norm_sub_rev a.1, norm_sub_rev a.2]

theorem torDist_add_right (a b c : Tor) : torDist (a + c) (b + c) = torDist a b := by
  unfold torDist
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub]

theorem torDist_nonneg (a b : Tor) : 0 ≤ torDist a b := Real.sqrt_nonneg _

theorem torDist_self (a : Tor) : torDist a a = 0 := by
  simp [torDist]

/-- Every coordinate distance of `UnitAddCircle` is at most `1/2`. -/
theorem norm_unitAddCircle_le_half (x : UnitAddCircle) : ‖x‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := x) one_ne_zero

/-- Every torus distance is at most `√(1/2)`, so the rescaled distances are at most `√(n/2)`. -/
theorem torDist_le_sqrt_half (a b : Tor) : torDist a b ≤ Real.sqrt (1 / 2) := by
  unfold torDist
  apply Real.sqrt_le_sqrt
  have h1 := norm_unitAddCircle_le_half (a.1 - b.1)
  have h2 := norm_unitAddCircle_le_half (a.2 - b.2)
  have n1 := norm_nonneg (a.1 - b.1)
  have n2 := norm_nonneg (a.2 - b.2)
  nlinarith

/-- Every torus distance is at most `1`, so all sample quantities on the torus are bounded. -/
theorem torDist_le_one (a b : Tor) : torDist a b ≤ 1 := by
  refine (torDist_le_sqrt_half a b).trans ?_
  rw [Real.sqrt_le_one]
  norm_num

theorem norm_fst_sub_le_torDist (a b : Tor) : ‖a.1 - b.1‖ ≤ torDist a b := by
  have h := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖a.2 - b.2‖) :
    ‖a.1 - b.1‖ ^ 2 ≤ ‖a.1 - b.1‖ ^ 2 + ‖a.2 - b.2‖ ^ 2)
  rwa [abs_of_nonneg (norm_nonneg _)] at h

theorem norm_snd_sub_le_torDist (a b : Tor) : ‖a.2 - b.2‖ ≤ torDist a b := by
  have h := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg ‖a.1 - b.1‖) :
    ‖a.2 - b.2‖ ^ 2 ≤ ‖a.1 - b.1‖ ^ 2 + ‖a.2 - b.2‖ ^ 2)
  rwa [abs_of_nonneg (norm_nonneg _)] at h

/-- The triangle inequality of the torus distance (needed by the gap term, paper:2096). -/
theorem torDist_triangle (a b c : Tor) : torDist a c ≤ torDist a b + torDist b c := by
  unfold torDist
  set p := ‖a.1 - b.1‖
  set q := ‖b.1 - c.1‖
  set r := ‖a.2 - b.2‖
  set t := ‖b.2 - c.2‖
  have hp : 0 ≤ p := norm_nonneg _
  have hq : 0 ≤ q := norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have ht : 0 ≤ t := norm_nonneg _
  have h1 : ‖a.1 - c.1‖ ≤ p + q := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h2 : ‖a.2 - c.2‖ ≤ r + t := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hsq : ‖a.1 - c.1‖ ^ 2 + ‖a.2 - c.2‖ ^ 2 ≤ (p + q) ^ 2 + (r + t) ^ 2 := by
    have := norm_nonneg (a.1 - c.1)
    have := norm_nonneg (a.2 - c.2)
    nlinarith
  -- Minkowski's inequality in the plane, from O'Keefe's `euclidDist_triangle`
  have hmink : Real.sqrt ((p + q) ^ 2 + (r + t) ^ 2) ≤
      Real.sqrt (p ^ 2 + r ^ 2) + Real.sqrt (q ^ 2 + t ^ 2) := by
    have := BHHBounds.euclidDist_triangle (p, r) (0, 0) (-q, -t)
    simp only [BHHBounds.euclidDist, BHHBounds.sqDist] at this
    convert this using 2 <;> ring_nf
  exact (Real.sqrt_le_sqrt hsq).trans hmink

theorem continuous_torDist : Continuous (fun p : Tor × Tor => torDist p.1 p.2) := by
  unfold torDist
  have h1 : Continuous (fun p : Tor × Tor => ‖p.1.1 - p.2.1‖) :=
    continuous_norm.comp
      ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))
  have h2 : Continuous (fun p : Tor × Tor => ‖p.1.2 - p.2.2‖) :=
    continuous_norm.comp
      ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd))
  exact Real.continuous_sqrt.comp ((h1.pow 2).add (h2.pow 2))

theorem measurable_torDist : Measurable (fun p : Tor × Tor => torDist p.1 p.2) :=
  continuous_torDist.measurable

/-- The distance from a fixed torus point is continuous. -/
theorem continuous_torDist_left (a : Tor) : Continuous (fun z : Tor => torDist a z) := by
  unfold torDist
  have h1 : Continuous (fun z : Tor => ‖a.1 - z.1‖) :=
    continuous_norm.comp (continuous_const.sub continuous_fst)
  have h2 : Continuous (fun z : Tor => ‖a.2 - z.2‖) :=
    continuous_norm.comp (continuous_const.sub continuous_snd)
  exact Real.continuous_sqrt.comp ((h1.pow 2).add (h2.pow 2))

theorem measurable_torDist_left (a : Tor) : Measurable (fun z : Tor => torDist a z) :=
  (continuous_torDist_left a).measurable

/-! ### The quotient map from the plane -/

/-- The quotient map from the plane to the torus. -/
def toTor (p : Pt) : Tor := ((p.1 : UnitAddCircle), (p.2 : UnitAddCircle))

theorem toTor_add (p q : Pt) : toTor (p + q) = toTor p + toTor q := by
  simp only [toTor, Prod.fst_add, Prod.snd_add, AddCircle.coe_add, Prod.mk_add_mk]

theorem toTor_zero : toTor 0 = 0 := by
  simp only [toTor, Prod.fst_zero, Prod.snd_zero, AddCircle.coe_zero, Prod.mk_zero_zero]

theorem toTor_neg (p : Pt) : toTor (-p) = -toTor p := by
  simp only [toTor, Prod.fst_neg, Prod.snd_neg, AddCircle.coe_neg, Prod.neg_mk]

theorem toTor_sub (p q : Pt) : toTor (p - q) = toTor p - toTor q := by
  simp only [toTor, Prod.fst_sub, Prod.snd_sub, AddCircle.coe_sub, Prod.mk_sub_mk]

theorem continuous_toTor : Continuous toTor :=
  ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' 1).comp continuous_snd)

theorem measurable_toTor : Measurable toTor := continuous_toTor.measurable

theorem norm_coe_sub_le (s t : ℝ) : ‖(s : UnitAddCircle) - (t : UnitAddCircle)‖ ≤ |s - t| := by
  rw [← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The torus distance is at most the Euclidean distance of any two representatives. -/
theorem torDist_toTor_le (a b : Pt) : torDist (toTor a) (toTor b) ≤ euclidDist a b := by
  unfold torDist toTor BHHBounds.euclidDist BHHBounds.sqDist
  apply Real.sqrt_le_sqrt
  have h1 := norm_coe_sub_le a.1 b.1
  have h2 := norm_coe_sub_le a.2 b.2
  have n1 := norm_nonneg ((a.1 : UnitAddCircle) - (b.1 : UnitAddCircle))
  have n2 := norm_nonneg ((a.2 : UnitAddCircle) - (b.2 : UnitAddCircle))
  have e1 : ‖(a.1 : UnitAddCircle) - (b.1 : UnitAddCircle)‖ ^ 2 ≤ (a.1 - b.1) ^ 2 := by
    rw [← sq_abs (a.1 - b.1)]
    exact pow_le_pow_left₀ n1 h1 2
  have e2 : ‖(a.2 : UnitAddCircle) - (b.2 : UnitAddCircle)‖ ^ 2 ≤ (a.2 - b.2) ^ 2 := by
    rw [← sq_abs (a.2 - b.2)]
    exact pow_le_pow_left₀ n2 h2 2
  linarith

/-- The torus is locally the plane: for coordinates that differ by at most `1/2` the two
distances agree. -/
theorem torDist_toTor_eq {a b : Pt} (h1 : |a.1 - b.1| ≤ 1 / 2) (h2 : |a.2 - b.2| ≤ 1 / 2) :
    torDist (toTor a) (toTor b) = euclidDist a b := by
  unfold torDist toTor BHHBounds.euclidDist BHHBounds.sqDist
  have k1 : ‖(a.1 : UnitAddCircle) - (b.1 : UnitAddCircle)‖ = |a.1 - b.1| := by
    rw [← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using h1)
  have k2 : ‖(a.2 : UnitAddCircle) - (b.2 : UnitAddCircle)‖ = |a.2 - b.2| := by
    rw [← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using h2)
  rw [k1, k2, sq_abs, sq_abs]

/-! ### Tour length on the torus -/

/-- The length of a shortest closed tour for the torus distance. -/
def torTourLength {n : ℕ} (x : Fin n → Tor) : ℝ :=
  ⨅ σ : Equiv.Perm (Fin n), ∑ i : Fin n, torDist (x (σ i)) (x (σ (finRotate n i)))

/-- `L_torus ≤ L_square` for every configuration of plane points. -/
theorem torTourLength_le {n : ℕ} (x : Fin n → Pt) :
    torTourLength (fun i => toTor (x i)) ≤ BHHBounds.tourLength x := by
  unfold torTourLength BHHBounds.tourLength
  exact ciInf_mono (Set.Finite.bddBelow (Set.finite_range _))
    fun _ => Finset.sum_le_sum fun _ _ => torDist_toTor_le _ _

theorem torTourLength_nonneg {n : ℕ} (x : Fin n → Tor) : 0 ≤ torTourLength x :=
  Real.iInf_nonneg fun _ => Finset.sum_nonneg fun _ _ => torDist_nonneg _ _

theorem torTourLength_le_card {n : ℕ} (x : Fin n → Tor) : torTourLength x ≤ n := by
  unfold torTourLength
  refine (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) 1).trans ?_
  calc ∑ i : Fin n, torDist (x ((1 : Equiv.Perm (Fin n)) i))
          (x ((1 : Equiv.Perm (Fin n)) (finRotate n i)))
      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => torDist_le_one _ _
    _ = n := by simp

/-- The length of the tour `σ` for the torus distance. -/
def torTourSum {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Tor) : ℝ :=
  ∑ i : Fin n, torDist (x (σ i)) (x (σ (finRotate n i)))

/-- Measurability of a distance between two sample points. The route through `Measurable.sub`
and `Measurable.norm` is used because `Continuous.measurable` composed with the coordinate maps
of `Fin n → Tor` runs into a time-out at `whnf` (Lean 4.36.0, Mathlib v4.36.0). -/
theorem measurable_torDist_apply {n : ℕ} (a b : Fin n) :
    Measurable (fun x : Fin n → Tor => torDist (x a) (x b)) := by
  unfold torDist
  have ha := measurable_pi_apply (X := fun _ : Fin n => Tor) a
  have hb := measurable_pi_apply (X := fun _ : Fin n => Tor) b
  have h1 : Measurable (fun x : Fin n → Tor => ‖(x a).1 - (x b).1‖) :=
    ((measurable_fst.comp ha).sub (measurable_fst.comp hb)).norm
  have h2 : Measurable (fun x : Fin n → Tor => ‖(x a).2 - (x b).2‖) :=
    ((measurable_snd.comp ha).sub (measurable_snd.comp hb)).norm
  exact ((h1.pow_const 2).add (h2.pow_const 2)).sqrt

theorem measurable_torTourSum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable (torTourSum σ) := by
  unfold torTourSum
  exact Finset.measurable_sum _ fun i _ => measurable_torDist_apply (σ i) (σ (finRotate n i))

theorem measurable_torTourLength (n : ℕ) :
    Measurable (fun x : Fin n → Tor => torTourLength x) := by
  have h : (fun x : Fin n → Tor => torTourLength x) = fun x => ⨅ σ, torTourSum σ x := rfl
  rw [h]
  exact Measurable.iInf (f := fun σ x => torTourSum σ x) fun σ => measurable_torTourSum σ

/-! ### The measures -/

/-- The Haar measure of `UnitAddCircle` has total mass `1` (FX:219). -/
instance instProbUnitAddCircle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The product measure of the torus is invariant under translations. -/
instance instIsAddLeftInvariantTor : (volume : Measure Tor).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

/-- `n` independent uniform points of the torus: the product measure `volume` on `Fin n → Tor`
(`MeasureTheory.volume_pi`). Stated as `volume`, so that instance search finds the translation
invariance of the product, which it does not find for the term `Measure.pi fun _ => volume`. -/
def torPi (n : ℕ) : Measure (Fin n → Tor) := volume

/-- `torPi n` is a probability measure (FX:222). -/
instance instProbTorPi (n : ℕ) : IsProbabilityMeasure (torPi n) := by
  unfold torPi
  infer_instance

theorem torPi_eq (n : ℕ) : torPi n = Measure.pi fun _ : Fin n => (volume : Measure Tor) :=
  volume_pi

theorem integrable_torTourLength (n : ℕ) :
    Integrable (fun x : Fin n → Tor => torTourLength x) (torPi n) := by
  refine Integrable.of_bound (measurable_torTourLength n).aestronglyMeasurable (n : ℝ)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (torTourLength_nonneg x)]
  exact torTourLength_le_card x

theorem measurePreserving_coe_Icc :
    MeasurePreserving ((↑) : ℝ → UnitAddCircle) (volume.restrict (Icc (0 : ℝ) 1)) volume := by
  have h := UnitAddCircle.measurePreserving_mk 0
  rw [zero_add] at h
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h

/-- The quotient map sends the uniform measure of `[0, 1]²` to the torus measure. -/
theorem measurePreserving_toTor :
    MeasurePreserving toTor BHHBounds.unitSquareMeasure (volume : Measure Tor) := by
  unfold BHHBounds.unitSquareMeasure
  have h := measurePreserving_coe_Icc.prod measurePreserving_coe_Icc
  rw [← Measure.volume_eq_prod] at h
  exact h

/-- The quotient map sends O'Keefe's `unitSquarePi n` to `torPi n`. -/
theorem measurePreserving_toTorPi (n : ℕ) :
    MeasurePreserving (fun x : Fin n → Pt => fun i => toTor (x i)) (BHHBounds.unitSquarePi n)
      (torPi n) := by
  rw [torPi_eq]
  exact measurePreserving_pi _ _ fun _ => measurePreserving_toTor

/-- **The expected torus tour length is at most O'Keefe's expected tour length in the square**
(AP:81). With `L_torus ≤ L_square` pointwise (`torTourLength_le`) and the measure preservation of
the quotient map, this replaces Lemma 2.1 (`lem:poisson`, paper:387) in the lower bound. -/
theorem integral_torTourLength_le (n : ℕ) :
    ∫ x, torTourLength x ∂torPi n ≤ BHHBounds.expectedTourLength n := by
  have hmp := measurePreserving_toTorPi n
  have hcomp : ∫ x, torTourLength x ∂(torPi n) =
      ∫ x, torTourLength (fun i => toTor (x i)) ∂(BHHBounds.unitSquarePi n) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (measurable_torTourLength n).aestronglyMeasurable]
  rw [hcomp]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => torTourLength_nonneg _)
    (WP_P1.integrable_tourLength n) (Filter.Eventually.of_forall fun x => torTourLength_le x)

/-! ### Invariance under translations and permutations -/

/-- Invariance under a common translation of all points (Haar measure of the group `Torⁿ`). -/
theorem torPi_map_add_const (n : ℕ) (a : Tor) :
    (torPi n).map (fun x : Fin n → Tor => fun i => x i + a) = torPi n := by
  have h : (fun x : Fin n → Tor => fun i => x i + a) = fun x => (fun _ => a) + x := by
    funext x i
    simp [add_comm]
  rw [h]
  unfold torPi
  exact map_add_left_eq_self _ _

theorem measurePreserving_torPi_add_const (n : ℕ) (a : Tor) :
    MeasurePreserving (fun x : Fin n → Tor => fun i => x i + a) (torPi n) (torPi n) :=
  ⟨by fun_prop, torPi_map_add_const n a⟩

/-- Invariance under a permutation of the points. -/
theorem measurePreserving_torPi_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → Tor => x ∘ σ) (torPi n) (torPi n) := by
  rw [torPi_eq]
  have h := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin n => (volume : Measure Tor)) σ.symm
  refine ⟨by fun_prop, ?_⟩
  have hfun : (fun x : Fin n → Tor => x ∘ σ) =
      MeasurableEquiv.piCongrLeft (fun _ => Tor) σ.symm := by
    funext x i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hfun]
  exact h.map_eq

/-! ### Fixing the first point at the origin -/

/-- Splitting off the first point. -/
theorem lintegral_torPi_succ (n : ℕ) (h : (Fin (n + 1) → Tor) → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ x, h x ∂torPi (n + 1) =
      ∫⁻ a, ∫⁻ u, h (Fin.cons a u) ∂torPi n ∂(volume : Measure Tor) := by
  rw [torPi_eq, torPi_eq]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure Tor)) 0
  have hsymm := hmp.symm
  rw [← hsymm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  rw [lintegral_prod
    (fun z => h ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Tor) 0).symm z))
    (hh.comp (MeasurableEquiv.measurable _)).aemeasurable]
  refine lintegral_congr fun a => lintegral_congr fun u => ?_
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [MeasurableEquiv.piFinSuccAbove]
  · simp [MeasurableEquiv.piFinSuccAbove]

/-- For an integrand that is invariant under a common translation of all points (every function
of the torus distances is), the first point may be fixed at the origin. This is the exact step
that the unit square lacks. -/
theorem lintegral_fix_first (n : ℕ) (h : (Fin (n + 1) → Tor) → ℝ≥0∞) (hh : Measurable h)
    (hinv : ∀ x a, h (fun i => x i + a) = h x) :
    ∫⁻ x, h x ∂torPi (n + 1) = ∫⁻ u, h (Fin.cons 0 u) ∂torPi n := by
  rw [lintegral_torPi_succ n h hh]
  have hshift : ∀ a : Tor, ∫⁻ u, h (Fin.cons a u) ∂torPi n = ∫⁻ u, h (Fin.cons 0 u) ∂torPi n := by
    intro a
    have e1 : ∀ u : Fin n → Tor, h (Fin.cons a u) = h (Fin.cons 0 ((fun _ => -a) + u)) := by
      intro u
      rw [← hinv (Fin.cons 0 ((fun _ => -a) + u)) a]
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    simp_rw [e1]
    unfold torPi
    exact lintegral_add_left_eq_self (fun u => h (Fin.cons 0 u)) (fun _ => -a)
  simp_rw [hshift]
  simp

/-! ### The simplest count law -/

/-- The void probability: no point of the sample lies in `A`. -/
theorem torPi_void (n : ℕ) (A : Set Tor) (hA : MeasurableSet A) :
    torPi n {x | ∀ i, x i ∉ A} = (1 - volume A) ^ n := by
  rw [torPi_eq]
  have hset : {x : Fin n → Tor | ∀ i, x i ∉ A} = Set.univ.pi (fun _ => Aᶜ) := by
    ext x
    simp
  rw [hset, Measure.pi_pi]
  simp [measure_compl hA (measure_ne_top _ _)]

/-! ### Rescaled coordinates -/

/-- The torus point of a plane point in rescaled coordinates (one point per unit area). -/
def iota (n : ℕ) (p : Pt) : Tor := toTor ((Real.sqrt n)⁻¹ • p)

/-- A plane set in rescaled coordinates, as a set of the torus. -/
def torImage (n : ℕ) (R : Set Pt) : Set Tor := iota n '' R

/-- The rescaled fundamental square `(-√n/2, √n/2]²`. -/
def cubeQ (n : ℕ) : Set Pt :=
  Ioc (-(Real.sqrt n / 2)) (Real.sqrt n / 2) ×ˢ Ioc (-(Real.sqrt n / 2)) (Real.sqrt n / 2)

theorem iota_zero (n : ℕ) : iota n 0 = 0 := by
  simp only [iota, smul_zero, toTor_zero]

theorem iota_add (n : ℕ) (p q : Pt) : iota n (p + q) = iota n p + iota n q := by
  simp only [iota, smul_add, toTor_add]

theorem iota_neg (n : ℕ) (p : Pt) : iota n (-p) = -iota n p := by
  simp only [iota, smul_neg, toTor_neg]

theorem iota_sub (n : ℕ) (p q : Pt) : iota n (p - q) = iota n p - iota n q := by
  simp only [iota, smul_sub, toTor_sub]

theorem continuous_iota (n : ℕ) : Continuous (iota n) :=
  continuous_toTor.comp (continuous_const_smul _)

theorem measurable_iota (n : ℕ) : Measurable (iota n) := (continuous_iota n).measurable

/-- The rescaled torus distance is at most the plane distance, for all plane points. -/
theorem torDist_iota_le (n : ℕ) (p q : Pt) :
    Real.sqrt n * torDist (iota n p) (iota n q) ≤ euclidDist p q := by
  have hs := Real.sqrt_nonneg (n : ℝ)
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact BHHBounds.euclidDist_nonneg p q
  · calc Real.sqrt n * torDist (iota n p) (iota n q)
        ≤ Real.sqrt n * euclidDist ((Real.sqrt n)⁻¹ • p) ((Real.sqrt n)⁻¹ • q) :=
          mul_le_mul_of_nonneg_left (torDist_toTor_le _ _) hs
      _ = euclidDist p q := by
          rw [WP_P1.euclidDist_smul, abs_inv, abs_of_pos hpos, mul_inv_cancel_left₀ hpos.ne']

/-- **Planar regime** (AP:236): the rescaled torus distance equals the plane distance when both
coordinate differences are at most `√n/2`. -/
theorem torDist_iota_eq {n : ℕ} {p q : Pt} (h1 : |p.1 - q.1| ≤ Real.sqrt n / 2)
    (h2 : |p.2 - q.2| ≤ Real.sqrt n / 2) :
    Real.sqrt n * torDist (iota n p) (iota n q) = euclidDist p q := by
  have hs := Real.sqrt_nonneg (n : ℝ)
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0] at h1 h2 ⊢
    have e1 : p.1 - q.1 = 0 := abs_nonpos_iff.mp (by linarith)
    have e2 : p.2 - q.2 = 0 := abs_nonpos_iff.mp (by linarith)
    simp [BHHBounds.euclidDist, BHHBounds.sqDist, e1, e2]
  · have k1 : |((Real.sqrt n)⁻¹ • p).1 - ((Real.sqrt n)⁻¹ • q).1| ≤ 1 / 2 := by
      simpa only [Prod.smul_fst, smul_eq_mul] using WP_P1.abs_inv_mul_sub_le hpos h1
    have k2 : |((Real.sqrt n)⁻¹ • p).2 - ((Real.sqrt n)⁻¹ • q).2| ≤ 1 / 2 := by
      simpa only [Prod.smul_snd, smul_eq_mul] using WP_P1.abs_inv_mul_sub_le hpos h2
    unfold iota
    rw [torDist_toTor_eq k1 k2, WP_P1.euclidDist_smul, abs_inv, abs_of_pos hpos,
      mul_inv_cancel_left₀ hpos.ne']

/-- The rescaled square is the preimage of the unit fundamental square `(-1/2, 1/2]²`. -/
theorem cubeQ_eq_preimage {n : ℕ} (hn : n ≠ 0) :
    cubeQ n = (fun p : Pt => (Real.sqrt n)⁻¹ • p) ⁻¹'
      (Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
  have hs := WP_P1.sqrt_pos_of_ne hn
  ext p
  simp only [cubeQ, mem_prod, mem_preimage, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    WP_P1.inv_mul_mem_Ioc_iff hs]

/-- The quotient map sends Lebesgue measure on the unit fundamental square `(-1/2, 1/2]²` to the
torus measure. -/
theorem measurePreserving_toTor_Ioc :
    MeasurePreserving toTor
      (volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioc (-(1 / 2 : ℝ)) (1 / 2)))
      (volume : Measure Tor) := by
  have h1 : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc (-(1 / 2 : ℝ)) (1 / 2))) volume := by
    have h := UnitAddCircle.measurePreserving_mk (-(1 / 2))
    rwa [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  have h := h1.prod h1
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ,
    ← Measure.volume_eq_prod UnitAddCircle UnitAddCircle] at h
  exact h

/-- **The rescaled quotient map is measure preserving**: `iota n` sends `1/n` times Lebesgue
measure on `cubeQ n` to the torus measure. -/
theorem measurePreserving_iota {n : ℕ} (hn : n ≠ 0) :
    MeasurePreserving (iota n) ((n : ℝ≥0∞)⁻¹ • volume.restrict (cubeQ n))
      (volume : Measure Tor) := by
  have hs := WP_P1.sqrt_pos_of_ne hn
  have : Measure.IsAddHaarMeasure (volume : Measure Pt) :=
    Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨measurable_iota n, ?_⟩
  ext S hS
  have hpre : iota n ⁻¹' S ∩ cubeQ n = (fun p : Pt => (Real.sqrt n)⁻¹ • p) ⁻¹'
      (toTor ⁻¹' S ∩ Ioc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
    rw [cubeQ_eq_preimage hn]
    rfl
  have hfin : Module.finrank ℝ Pt = 2 := by simp
  rw [Measure.map_apply (measurable_iota n) hS, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_iota n hS), hpre,
    Measure.addHaar_preimage_smul volume (inv_ne_zero hs.ne'), hfin,
    ← Measure.restrict_apply (measurable_toTor hS),
    measurePreserving_toTor_Ioc.measure_preimage hS.nullMeasurableSet, inv_pow, inv_inv,
    Real.sq_sqrt (Nat.cast_nonneg n), abs_of_nonneg (Nat.cast_nonneg (n : ℕ)),
    ENNReal.ofReal_natCast, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n), one_mul]

/-- Change of variables from the torus to `cubeQ n`: `∫_{cubeQ n} f ∘ iota n = n ∫_Tor f`. -/
theorem lintegral_comp_iota {n : ℕ} (hn : n ≠ 0) {f : Tor → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in cubeQ n, f (iota n v) = n * ∫⁻ z, f z := by
  rw [← (measurePreserving_iota hn).lintegral_comp hf, lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n),
    one_mul]

/-- The representative in `cubeQ n` of a torus point, in rescaled coordinates. -/
def torLift (n : ℕ) (z : Tor) : Pt := Real.sqrt n • (WP_P1.rep z.1, WP_P1.rep z.2)

theorem measurable_torLift (n : ℕ) : Measurable (torLift n) :=
  (measurable_const_smul (Real.sqrt n)).comp
    ((WP_P1.measurable_rep.comp measurable_fst).prodMk (WP_P1.measurable_rep.comp measurable_snd))

theorem torLift_mem_cubeQ {n : ℕ} (hn : n ≠ 0) (z : Tor) : torLift n z ∈ cubeQ n := by
  have hs := WP_P1.sqrt_pos_of_ne hn
  simp only [torLift, cubeQ, mem_prod, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · rw [← WP_P1.inv_mul_mem_Ioc_iff hs, inv_mul_cancel_left₀ hs.ne']
    exact WP_P1.rep_mem z.1
  · rw [← WP_P1.inv_mul_mem_Ioc_iff hs, inv_mul_cancel_left₀ hs.ne']
    exact WP_P1.rep_mem z.2

theorem iota_torLift {n : ℕ} (hn : n ≠ 0) (z : Tor) : iota n (torLift n z) = z := by
  have hs := WP_P1.sqrt_pos_of_ne hn
  simp only [iota, torLift, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, toTor, WP_P1.coe_rep]

theorem torLift_iota {n : ℕ} (hn : n ≠ 0) {p : Pt} (hp : p ∈ cubeQ n) :
    torLift n (iota n p) = p := by
  have hs := WP_P1.sqrt_pos_of_ne hn
  obtain ⟨h1, h2⟩ := hp
  simp only [torLift, iota, toTor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [WP_P1.rep_coe ((WP_P1.inv_mul_mem_Ioc_iff hs).mpr h1),
    WP_P1.rep_coe ((WP_P1.inv_mul_mem_Ioc_iff hs).mpr h2)]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, mul_inv_cancel_left₀ hs.ne']
  · simp only [Prod.smul_snd, smul_eq_mul, mul_inv_cancel_left₀ hs.ne']

/-- `iota n` is injective on `cubeQ n`. -/
theorem injOn_iota {n : ℕ} (hn : n ≠ 0) : InjOn (iota n) (cubeQ n) := by
  intro p hp q hq hpq
  rw [← torLift_iota hn hp, ← torLift_iota hn hq, hpq]

/-- `iota n` maps `cubeQ n` onto the torus. -/
theorem iota_image_cubeQ {n : ℕ} (hn : n ≠ 0) : iota n '' cubeQ n = univ :=
  eq_univ_of_forall fun z => ⟨torLift n z, torLift_mem_cubeQ hn z, iota_torLift hn z⟩

/-- The torus measure of the set of points whose representative lies in `R` is `1/n` times the
area of `R ∩ cubeQ n`. -/
theorem volume_torLift_preimage {n : ℕ} (hn : n ≠ 0) {R : Set Pt} (hR : MeasurableSet R) :
    (n : ℝ≥0∞) * volume (torLift n ⁻¹' R) = volume (R ∩ cubeQ n) := by
  have hmp := measurePreserving_iota hn
  have hS : MeasurableSet (torLift n ⁻¹' R) := measurable_torLift n hR
  rw [← hmp.measure_preimage hS.nullMeasurableSet, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurable_iota n hS)]
  have hset : iota n ⁻¹' (torLift n ⁻¹' R) ∩ cubeQ n = R ∩ cubeQ n := by
    ext p
    simp only [mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [torLift_iota hn h2] at h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rwa [torLift_iota hn h2], h2⟩
  rw [hset, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n), one_mul]

/-- The representative map sends the torus measure to `1/n` times Lebesgue measure on
`cubeQ n`. -/
theorem measurePreserving_torLift {n : ℕ} (hn : n ≠ 0) :
    MeasurePreserving (torLift n) (volume : Measure Tor)
      ((n : ℝ≥0∞)⁻¹ • volume.restrict (cubeQ n)) := by
  refine ⟨measurable_torLift n, ?_⟩
  ext R hR
  rw [Measure.map_apply (measurable_torLift n) hR, smul_apply, smul_eq_mul,
    Measure.restrict_apply hR, ← volume_torLift_preimage hn hR, ← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top n), one_mul]

/-- For a plane set inside `cubeQ n`, the torus image is the set of torus points whose
representative lies in it. -/
theorem torImage_eq_preimage {n : ℕ} (hn : n ≠ 0) {R : Set Pt} (hR : R ⊆ cubeQ n) :
    torImage n R = torLift n ⁻¹' R := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    change torLift n (iota n p) ∈ R
    rw [torLift_iota hn (hR hp)]
    exact hp
  · intro hz
    exact ⟨torLift n z, hz, iota_torLift hn z⟩

theorem measurableSet_torImage {n : ℕ} (hn : n ≠ 0) {R : Set Pt} (hR : MeasurableSet R)
    (hRQ : R ⊆ cubeQ n) : MeasurableSet (torImage n R) := by
  rw [torImage_eq_preimage hn hRQ]
  exact measurable_torLift n hR

/-- The torus image of a measurable set inside `cubeQ n` has measure `area / n`. -/
theorem volume_torImage_of_subset {n : ℕ} (hn : n ≠ 0) {R : Set Pt} (hR : MeasurableSet R)
    (hRQ : R ⊆ cubeQ n) : (n : ℝ≥0∞) * volume (torImage n R) = volume R := by
  rw [torImage_eq_preimage hn hRQ, volume_torLift_preimage hn hR, inter_eq_left.mpr hRQ]

/-- **Torus images of bounded sets** (AP:230): a bounded measurable plane set has a torus image
of measure `area / n` once `√n` exceeds twice its sup-norm bound. -/
theorem volume_torImage {R : Set Pt} (hR : MeasurableSet R) (hb : Bornology.IsBounded R) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) * volume (torImage n R) = volume R := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Pt)).mp hb
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_gt_atTop (2 * C), eventually_ne_atTop 0] with n hn hn0
  refine volume_torImage_of_subset hn0 hR fun p hp => ?_
  have hp' := hC hp
  rw [mem_closedBall_zero_iff] at hp'
  have h1 : |p.1| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le p).trans hp'
  have h2 : |p.2| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le p).trans hp'
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  simp only [cubeQ, mem_prod, mem_Ioc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### Torus balls -/

/-- The rescaled distance from the origin of the torus is the plane distance of the
representative in `cubeQ n` from the origin. -/
theorem sqrt_mul_torDist_zero {n : ℕ} (hn : n ≠ 0) (z : Tor) :
    Real.sqrt n * torDist 0 z = euclidDist (torLift n z) (0, 0) := by
  obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := torLift_mem_cubeQ hn z
  have h := torDist_iota_eq (n := n) (p := 0) (q := torLift n z)
    (by rw [Prod.fst_zero, zero_sub, abs_neg, abs_le]; constructor <;> linarith)
    (by rw [Prod.snd_zero, zero_sub, abs_neg, abs_le]; constructor <;> linarith)
  rw [iota_zero, iota_torLift hn z] at h
  rw [h, BHHBounds.euclidDist_symm]
  rfl

/-- **Measure of a rescaled torus ball**: `n` times the measure of the ball of rescaled radius `r`
is the area of the plane disk of radius `r` inside `cubeQ n`. -/
theorem volume_torBall {n : ℕ} (hn : n ≠ 0) (a : Tor) (r : ℝ) :
    (n : ℝ≥0∞) * volume {z : Tor | Real.sqrt n * torDist a z ≤ r} =
      volume ({q : Pt | euclidDist q (0, 0) ≤ r} ∩ cubeQ n) := by
  have hshift : ∀ z : Tor, torDist a z = torDist 0 (-a + z) := by
    intro z
    rw [← torDist_add_right 0 (-a + z) a]
    congr 1 <;> abel
  have htr : {z : Tor | Real.sqrt n * torDist a z ≤ r} =
      (fun z => -a + z) ⁻¹' {z : Tor | Real.sqrt n * torDist 0 z ≤ r} := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, hshift z]
  have hball : {z : Tor | Real.sqrt n * torDist 0 z ≤ r} =
      torLift n ⁻¹' {q : Pt | euclidDist q (0, 0) ≤ r} := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, sqrt_mul_torDist_zero hn z]
  have hmeas : MeasurableSet {q : Pt | euclidDist q (0, 0) ≤ r} :=
    measurableSet_le
      (BHHBounds.continuous_euclidDist.comp (continuous_id.prodMk continuous_const)).measurable
      measurable_const
  rw [htr, measure_preimage_add, hball, volume_torLift_preimage hn hmeas]

/-- For a radius below `√n/2` the rescaled torus ball has measure `1/n` times the area of the
plane disk. -/
theorem volume_torBall_of_lt {n : ℕ} (hn : n ≠ 0) (a : Tor) {r : ℝ}
    (hr : r < Real.sqrt n / 2) :
    (n : ℝ≥0∞) * volume {z : Tor | Real.sqrt n * torDist a z ≤ r} =
      volume {q : Pt | euclidDist q (0, 0) ≤ r} := by
  rw [volume_torBall hn a r, inter_eq_left.mpr]
  intro q hq
  have h1 := WP_P1.abs_fst_sub_le_euclidDist q (0, 0)
  have h2 := WP_P1.abs_snd_sub_le_euclidDist q (0, 0)
  simp only [sub_zero] at h1 h2
  have hq' : euclidDist q (0, 0) ≤ r := hq
  obtain ⟨h1a, h1b⟩ := abs_le.mp (h1.trans hq')
  obtain ⟨h2a, h2b⟩ := abs_le.mp (h2.trans hq')
  simp only [cubeQ, mem_prod, mem_Ioc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **Planar regime around a marked point**: if `|p.1| + r` and `|p.2| + r` are below `√n/2`
(so the plane disk of radius `r` around `p` lies inside `cubeQ n`) and either the rescaled torus
distance from `iota n p` to `z` or the plane distance from `p` to the representative of `z` is at
most `r`, then the two distances agree. -/
theorem sqrt_mul_torDist_iota_eq_of_le {n : ℕ} (hn : n ≠ 0) {p : Pt} {r : ℝ}
    (h1 : |p.1| + r < Real.sqrt n / 2) (h2 : |p.2| + r < Real.sqrt n / 2) {z : Tor}
    (h : Real.sqrt n * torDist (iota n p) z ≤ r ∨ euclidDist (torLift n z) p ≤ r) :
    Real.sqrt n * torDist (iota n p) z = euclidDist (torLift n z) p := by
  have hs := WP_P1.sqrt_pos_of_ne hn
  obtain ⟨hv1, hv2⟩ := torLift_mem_cubeQ hn z
  set v := torLift n z with hv
  have hz : iota n v = z := iota_torLift hn z
  have hclose : |p.1 - v.1| ≤ Real.sqrt n / 2 ∧ |p.2 - v.2| ≤ Real.sqrt n / 2 := by
    rcases h with h | h
    · rw [← hz] at h
      have c1 : Real.sqrt n * ‖(iota n p).1 - (iota n v).1‖ ≤ r :=
        (mul_le_mul_of_nonneg_left (norm_fst_sub_le_torDist _ _) hs.le).trans h
      have c2 : Real.sqrt n * ‖(iota n p).2 - (iota n v).2‖ ≤ r :=
        (mul_le_mul_of_nonneg_left (norm_snd_sub_le_torDist _ _) hs.le).trans h
      simp only [iota, toTor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at c1 c2
      exact ⟨WP_P1.abs_sub_le_of_norm_coe hs h1 hv1 c1, WP_P1.abs_sub_le_of_norm_coe hs h2 hv2 c2⟩
    · rw [BHHBounds.euclidDist_symm] at h
      have e1 := (WP_P1.abs_fst_sub_le_euclidDist p v).trans h
      have e2 := (WP_P1.abs_snd_sub_le_euclidDist p v).trans h
      have a1 := abs_nonneg p.1
      have a2 := abs_nonneg p.2
      constructor <;> linarith
  rw [← hz, torDist_iota_eq hclose.1 hclose.2, BHHBounds.euclidDist_symm]

/-- The plane disk of radius `r` around `p` lies in `cubeQ n` when `|p.1| + r` and `|p.2| + r`
are below `√n/2`. -/
theorem disk_subset_cubeQ {n : ℕ} {p : Pt} {r : ℝ} (h1 : |p.1| + r < Real.sqrt n / 2)
    (h2 : |p.2| + r < Real.sqrt n / 2) : {q : Pt | euclidDist q p ≤ r} ⊆ cubeQ n := by
  intro q hq
  have hq' : euclidDist q p ≤ r := hq
  have e1 := (WP_P1.abs_fst_sub_le_euclidDist q p).trans hq'
  have e2 := (WP_P1.abs_snd_sub_le_euclidDist q p).trans hq'
  obtain ⟨e1a, e1b⟩ := abs_le.mp e1
  obtain ⟨e2a, e2b⟩ := abs_le.mp e2
  obtain ⟨p1a, p1b⟩ := abs_le.mp (le_refl |p.1|)
  obtain ⟨p2a, p2b⟩ := abs_le.mp (le_refl |p.2|)
  simp only [cubeQ, mem_prod, mem_Ioc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- **Closed torus balls in the planar regime**: the rescaled closed torus ball of radius `r`
around `iota n p` is the torus image of the plane disk of radius `r` around `p`. -/
theorem torBall_eq_torImage {n : ℕ} (hn : n ≠ 0) {p : Pt} {r : ℝ}
    (h1 : |p.1| + r < Real.sqrt n / 2) (h2 : |p.2| + r < Real.sqrt n / 2) :
    {z : Tor | Real.sqrt n * torDist (iota n p) z ≤ r} =
      torImage n {q : Pt | euclidDist q p ≤ r} := by
  rw [torImage_eq_preimage hn (disk_subset_cubeQ h1 h2)]
  ext z
  simp only [mem_ofPred_eq, mem_preimage]
  constructor
  · intro h
    rwa [← sqrt_mul_torDist_iota_eq_of_le hn h1 h2 (Or.inl h)]
  · intro h
    rwa [sqrt_mul_torDist_iota_eq_of_le hn h1 h2 (Or.inr h)]

/-- **Open torus balls in the planar regime**: the rescaled open torus ball of radius `r` around
`iota n p` is the torus image of the open plane disk of radius `r` around `p`. -/
theorem torBallLt_eq_torImage {n : ℕ} (hn : n ≠ 0) {p : Pt} {r : ℝ}
    (h1 : |p.1| + r < Real.sqrt n / 2) (h2 : |p.2| + r < Real.sqrt n / 2) :
    {z : Tor | Real.sqrt n * torDist (iota n p) z < r} =
      torImage n {q : Pt | euclidDist q p < r} := by
  have hsub : {q : Pt | euclidDist q p < r} ⊆ cubeQ n :=
    fun q hq => disk_subset_cubeQ h1 h2 (show euclidDist q p ≤ r from le_of_lt hq)
  rw [torImage_eq_preimage hn hsub]
  ext z
  simp only [mem_ofPred_eq, mem_preimage]
  constructor
  · intro h
    rwa [← sqrt_mul_torDist_iota_eq_of_le hn h1 h2 (Or.inl h.le)]
  · intro h
    rwa [sqrt_mul_torDist_iota_eq_of_le hn h1 h2 (Or.inr h.le)]

end

end TSPConstant
