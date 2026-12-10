/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib
import TSPConstant.OKeefe.Defs
import TSPConstant.OKeefe.Geometry.DiskMeasure
import TSPConstant.Limit.Triangle

/-!
# Rotation and scaling of plane points, the sorted three-point region and the size integrals

Frozen definition and statement (BLUEPRINT.md Section 5.2, AP:293-304), owned by WP-P7a:
`rot` and `lintegral_rotScale`, the change of variables `u = r e_θ` for the first of `k + 1`
plane points and `w_j ↦ r R_θ w_j` for the other `k`, with Jacobian `r^(2k+1)`. With `k = 1` it
gives Lemma 6.3 (`lem:shape`), with `k = 2` Lemma 8.41 (`lem:shape4`). Mathlib's norm on
`Pt = ℝ × ℝ` is the maximum norm, so the polar step is O'Keefe's `lintegral_polar_eq` (from
`lintegral_comp_polarCoord_symm`) and the scaling step uses `Measure.map_addHaar_smul`, the case
`r • id` of `Measure.map_linearMap_addHaar_eq_smul_addHaar`, with `lintegral_map`.

The other declarations are not frozen (BLUEPRINT.md Section 4.1); they are the plane facts that
the closed-triple term (Lemma 6.3, Proposition 6.5 `prop:scale`) uses:

* `lintegral_rotScale_two`, `setLIntegral_sorted3`: the case `k = 1` for two marked points
  `v : Fin 2 → Pt`, and its restriction to the sorted triangles `sorted3` (longest side from the
  origin to `v 0`, shortest from the origin to `v 1`), whose shapes form the set `shapeS`;
* `setLIntegral_shapeS_abs`: `shapeS` is `shapeD`, its reflection in the first axis and a null
  set, so a function of `(ξ, |η|)` has twice its integral over `shapeD` (no measurability needed);
* `lintegral_sorted3_shape`: Lemma 6.3 in the sorted form, the factor `4π` with the shape map
  `shape3`;
* the null sets: `volume_ties3` (triangles with two equal sides, which no labelling sorts),
  `shapeS_pos_ae_eq_shapeD`, `volume_euclidSphere`, `volume_snd_eq_zero`;
* rotation, scaling and reflection of distances, disks, rings and areas (`area_eq_rotScale`,
  `unionArea_rotScale`, `area_ring_rotScale` and the reflected forms);
* the size integrals `Ip` of (eq:H): integrability, `lintegral_Ip`, `lintegral_Ip_sub`,
  monotonicity, positivity, `Ip_eq_upperGamma` (the form `U^{-p/2} Γ(p/2, U r₀²)` of
  paper:848-851), `Ip_zero`, the recursion `Ip_add_two` and `Ip_two`;
* `lintegral_Ioi_affine`: the substitution `x = 2κrζ + c` of the level (paper:878).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist sqDist)

/-- Rotation of the plane by `θ`. -/
def rot (θ : ℝ) (p : Pt) : Pt :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

/-- `rot` is continuous in the angle and the point jointly, in the compositional form that
`fun_prop` uses, so that `fun_prop` proves the continuity of terms such as `r • rot θ z` without
unfolding `rot`. -/
@[fun_prop]
theorem continuous_rot {α : Type*} [TopologicalSpace α] {f : α → ℝ} {g : α → Pt}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => rot (f x) (g x) := by
  unfold rot
  fun_prop

/-- `rot` is measurable in the angle and the point jointly, in the compositional form that
`fun_prop` uses. The Tonelli exchanges after `setLIntegral_sorted3` (Lemma 6.3) and after
`lintegral_rotScale` with `k = 2` (Lemma 8.41) need the measurability of such terms. -/
@[fun_prop]
theorem measurable_rot {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → Pt}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => rot (f x) (g x) := by
  unfold rot
  fun_prop

namespace WP_P7a

lemma cos_sq_add_neg_sin_sq (θ : ℝ) : Real.cos θ ^ 2 + (-Real.sin θ) ^ 2 = 1 := by
  rw [neg_sq]; exact Real.cos_sq_add_sin_sq θ

/-- The rotation `rot θ` as O'Keefe's linear equivalence `rotLinearEquiv (cos θ) (-sin θ)`. -/
def rotL (θ : ℝ) : Pt ≃ₗ[ℝ] Pt :=
  BHHBounds.Geometry.rotLinearEquiv (Real.cos θ) (-Real.sin θ) (cos_sq_add_neg_sin_sq θ)

lemma rotL_apply (θ : ℝ) (p : Pt) : rotL θ p = rot θ p := by
  simp only [rotL, BHHBounds.Geometry.rotLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, rot]
  ext <;> ring

lemma coe_rotL (θ : ℝ) : ⇑(rotL θ) = rot θ := funext (rotL_apply θ)

/-- `rot θ` as a measurable equivalence. -/
def rotE (θ : ℝ) : Pt ≃ᵐ Pt := (rotL θ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

lemma coe_rotE (θ : ℝ) : ⇑(rotE θ) = rot θ := coe_rotL θ

/-- The reflection `(ξ, η) ↦ (ξ, -η)` as a measurable equivalence. -/
def reflE : Pt ≃ᵐ Pt where
  toFun z := (z.1, -z.2)
  invFun z := (z.1, -z.2)
  left_inv z := by simp
  right_inv z := by simp
  measurable_toFun := by
    change Measurable fun z : Pt => (z.1, -z.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun z : Pt => (z.1, -z.2)
    fun_prop

lemma finrank_pt : Module.finrank ℝ Pt = 2 := by
  simp [Module.finrank_prod]

lemma finrank_pts (k : ℕ) : Module.finrank ℝ (Fin k → Pt) = 2 * k := by
  simp [Module.finrank_pi_fintype, Module.finrank_prod]
  ring

/-- Scaling of `k` plane points by `r > 0`, with the Jacobian `r^(2k)`, as a lower integral. -/
lemma lintegral_eq_smul (k : ℕ) {r : ℝ} (hr : 0 < r) (g : (Fin k → Pt) → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ y, g y = ENNReal.ofReal (r ^ (2 * k)) * ∫⁻ w, g (r • w) := by
  have hmap := Measure.map_addHaar_smul (volume : Measure (Fin k → Pt)) hr.ne'
  have h1 : ∫⁻ w, g (r • w) = ENNReal.ofReal ((r ^ (2 * k))⁻¹) * ∫⁻ y, g y := by
    rw [← lintegral_map hg (measurable_const_smul r), hmap, lintegral_smul_measure, finrank_pts,
      abs_of_nonneg (by positivity), smul_eq_mul]
  rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

lemma measurable_euclidDist_comp {α : Type*} [MeasurableSpace α] {f g : α → Pt}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => euclidDist (f x) (g x) := by
  unfold euclidDist sqDist
  fun_prop

/-- Lower integrals over one plane point written as a function of `Fin 1`. -/
lemma lintegral_funUnique (g : Pt → ℝ≥0∞) : ∫⁻ w : Fin 1 → Pt, g (w 0) = ∫⁻ z, g z :=
  (volume_preserving_funUnique (Fin 1) Pt).lintegral_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) Pt).measurableEmbedding g

lemma measurable_vec2 : Measurable (fun p : Pt × (Fin 1 → Pt) => ![p.1, p.2 0]) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact measurable_fst
  · exact (measurable_pi_apply 0).comp measurable_snd

lemma smul_zero_pt (r : ℝ) : r • ((0, 0) : Pt) = (0, 0) := by
  simp

lemma Ip_integrand_nonneg (p : ℕ) (U : ℝ) {r0 r : ℝ} (hr0 : 0 ≤ r0) (hr : r ∈ Ioi r0) :
    0 ≤ r ^ (p - 1) * Real.exp (-(r ^ 2 * U)) :=
  mul_nonneg (pow_nonneg (hr0.trans (le_of_lt hr)) _) (Real.exp_pos _).le

lemma exp_sub_exp_nonneg {r U Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ Real.exp (-(r ^ 2 * U)) - Real.exp (-(r ^ 2 * (U + Δ))) := by
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) hΔ]

end WP_P7a

open WP_P7a

/-! ## Rotation and scaling of `k + 1` plane points -/

/-- Rotations preserve Lebesgue measure on the plane. -/
theorem measurePreserving_rot (θ : ℝ) : MeasurePreserving (rot θ) volume volume := by
  have h := BHHBounds.Geometry.measurePreserving_rotLinearEquiv (Real.cos θ) (-Real.sin θ)
    (cos_sq_add_neg_sin_sq θ)
  rwa [← rotL, coe_rotL] at h

/-- The common rotation of `k` plane points preserves Lebesgue measure on `(ℝ²)^k`. -/
theorem measurePreserving_rot_pi (k : ℕ) (θ : ℝ) :
    MeasurePreserving (fun w : Fin k → Pt => fun j => rot θ (w j)) volume volume :=
  volume_preserving_pi fun _ => measurePreserving_rot θ

/-- **Rotation and scaling of `k + 1` plane points** (Jacobian `r^(2k+1)`). -/
theorem lintegral_rotScale (k : ℕ) (f : Pt → (Fin k → Pt) → ℝ≥0∞)
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ u, ∫⁻ w, f u w = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ w : Fin k → Pt,
        ENNReal.ofReal (r ^ (2 * k + 1)) * f (r • rot θ (1, 0)) (fun j => r • rot θ (w j)) := by
  have hF : Measurable (fun u => ∫⁻ w, f u w) := hf.lintegral_prod_right'
  rw [BHHBounds.Geometry.lintegral_polar_eq hF]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr0 : 0 < r := hr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun θ => ?_)
  have hu : r • rot θ (1, 0) = (r * Real.cos θ, r * Real.sin θ) := by
    simp [rot]
  rw [hu]
  have hfu : Measurable (f (r * Real.cos θ, r * Real.sin θ)) := hf.of_uncurry_left
  have hrot : ∫⁻ w, f (r * Real.cos θ, r * Real.sin θ) (r • w) =
      ∫⁻ w : Fin k → Pt, f (r * Real.cos θ, r * Real.sin θ) (fun j => r • rot θ (w j)) :=
    ((measurePreserving_rot_pi k θ).lintegral_comp
      (f := fun y => f (r * Real.cos θ, r * Real.sin θ) (r • y))
      (hfu.comp (measurable_const_smul r))).symm
  rw [lintegral_eq_smul k hr0 _ hfu, hrot, ← mul_assoc, ← ENNReal.ofReal_mul hr0.le,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr (fun w => ?_)
  congr 2
  ring

/-! ## Distances under rotation, scaling and reflection -/

theorem sqDist_rot (θ : ℝ) (p q : Pt) : sqDist (rot θ p) (rot θ q) = sqDist p q := by
  simp only [sqDist, rot]
  linear_combination ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * Real.cos_sq_add_sin_sq θ

theorem euclidDist_rot (θ : ℝ) (p q : Pt) : euclidDist (rot θ p) (rot θ q) = euclidDist p q := by
  simp only [euclidDist, sqDist_rot]

theorem sqDist_smul (r : ℝ) (p q : Pt) : sqDist (r • p) (r • q) = r ^ 2 * sqDist p q := by
  simp only [sqDist, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem euclidDist_smul {r : ℝ} (hr : 0 ≤ r) (p q : Pt) :
    euclidDist (r • p) (r • q) = r * euclidDist p q := by
  rw [euclidDist, sqDist_smul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, euclidDist]

theorem euclidDist_reflect (p q : Pt) : euclidDist (p.1, -p.2) (q.1, -q.2) = euclidDist p q := by
  simp only [euclidDist, sqDist]
  ring_nf

theorem rot_zero (θ : ℝ) : rot θ (0, 0) = (0, 0) := by
  simp [rot]

theorem rot_one_zero (θ : ℝ) : rot θ (1, 0) = (Real.cos θ, Real.sin θ) := by
  simp [rot]

theorem euclidDist_rotScale {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (p q : Pt) :
    euclidDist (r • rot θ p) (r • rot θ q) = r * euclidDist p q := by
  rw [euclidDist_smul hr, euclidDist_rot]

theorem euclidDist_rotScale_zero {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) (p : Pt) :
    euclidDist (r • rot θ p) (0, 0) = r * euclidDist p (0, 0) := by
  conv_lhs => rw [← smul_zero_pt r, ← rot_zero θ]
  exact euclidDist_rotScale hr θ p (0, 0)

theorem euclidDist_one_zero : euclidDist ((1, 0) : Pt) (0, 0) = 1 := by
  simp [euclidDist, sqDist]

/-! ## Three plane points: the case `k = 1` -/

/-- Lower integrals over two plane points, as iterated integrals. -/
theorem lintegral_fin_two (φ : (Fin 2 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v, φ v = ∫⁻ u, ∫⁻ z, φ ![u, z] := by
  have hmp := (volume_preserving_finTwoArrow Pt).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.finTwoArrow).symm.measurableEmbedding,
    Measure.volume_eq_prod, lintegral_prod]
  · rfl
  · exact (hφ.comp (MeasurableEquiv.finTwoArrow).symm.measurable).aemeasurable

/-- **Rotation and scaling of three plane points** (`lintegral_rotScale` with `k = 1`): for the
triangle `(0, v 0, v 1)`, `v 0 = r e_θ` and `v 1 = r R_θ z`, with Jacobian `r³` (Lemma 6.3). -/
theorem lintegral_rotScale_two (φ : (Fin 2 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v, φ v = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ z : Pt,
      ENNReal.ofReal (r ^ 3) * φ ![r • rot θ (1, 0), r • rot θ z] := by
  rw [lintegral_fin_two φ hφ]
  have h := lintegral_rotScale 1 (fun u w => φ ![u, w 0]) (hφ.comp measurable_vec2)
  calc ∫⁻ u, ∫⁻ z, φ ![u, z] = ∫⁻ u, ∫⁻ w : Fin 1 → Pt, φ ![u, w 0] :=
        lintegral_congr fun u => (lintegral_funUnique (fun z => φ ![u, z])).symm
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ w : Fin 1 → Pt,
          ENNReal.ofReal (r ^ (2 * 1 + 1)) * φ ![r • rot θ (1, 0), r • rot θ (w 0)] := h
    _ = _ := by
        refine lintegral_congr fun r => lintegral_congr fun θ => ?_
        have e := lintegral_funUnique
          (fun z => ENNReal.ofReal (r ^ 3) * φ ![r • rot θ (1, 0), r • rot θ z])
        have h3 : (2 * 1 + 1 : ℕ) = 3 := rfl
        rw [h3]
        exact e

/-! ## The sorted three-point region -/

/-- The sorted triangles `(0, v 0, v 1)`: the side from the origin to `v 0` is the longest, the
side from `v 0` to `v 1` the middle one and the side from the origin to `v 1` the shortest, all
strictly. With the origin, `v 0`, `v 1` as the vertices `0, 1, 2` of `triV z`, the shape `z` lies
in `shapeD` or in its reflection in the first axis (`setLIntegral_sorted3`,
`setLIntegral_shapeS_abs`). -/
def sorted3 : Set (Fin 2 → Pt) :=
  {v | euclidDist (v 1) (0, 0) < euclidDist (v 0) (v 1) ∧
    euclidDist (v 0) (v 1) < euclidDist (v 0) (0, 0)}

/-- The shapes of the sorted triangles `(0, 0), (1, 0), z`: `|z| < |z - (1, 0)| < 1`. -/
def shapeS : Set Pt := {z | euclidDist z (0, 0) < euclidDist z (1, 0) ∧ euclidDist z (1, 0) < 1}

theorem measurableSet_sorted3 : MeasurableSet sorted3 := by
  have h0 : Measurable fun v : Fin 2 → Pt => v 0 := measurable_pi_apply 0
  have h1 : Measurable fun v : Fin 2 → Pt => v 1 := measurable_pi_apply 1
  exact (measurableSet_lt (measurable_euclidDist_comp h1 measurable_const)
    (measurable_euclidDist_comp h0 h1)).inter
    (measurableSet_lt (measurable_euclidDist_comp h0 h1)
      (measurable_euclidDist_comp h0 measurable_const))

theorem measurableSet_shapeS : MeasurableSet shapeS :=
  (measurableSet_lt (measurable_euclidDist_comp measurable_id measurable_const)
    (measurable_euclidDist_comp measurable_id measurable_const)).inter
    (measurableSet_lt (measurable_euclidDist_comp measurable_id measurable_const) measurable_const)

theorem shapeS_eq : shapeS = {z : Pt | z.1 < 1 / 2 ∧ (1 - z.1) ^ 2 + z.2 ^ 2 < 1} := by
  ext z
  simp only [shapeS, mem_ofPred_eq, euclidDist]
  rw [Real.sqrt_lt_sqrt_iff (BHHBounds.sqDist_nonneg _ _), Real.sqrt_lt' one_pos]
  simp only [sqDist]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

/-- A triangle `(0, r e_θ, r R_θ z)` with `r > 0` is sorted exactly when its shape `z` is. -/
theorem rotScale_mem_sorted3 {r : ℝ} (hr : 0 < r) (θ : ℝ) (z : Pt) :
    ![r • rot θ (1, 0), r • rot θ z] ∈ sorted3 ↔ z ∈ shapeS := by
  simp only [sorted3, shapeS, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    euclidDist_rotScale_zero hr.le, euclidDist_rotScale hr.le, euclidDist_one_zero, mul_one]
  rw [mul_lt_mul_iff_right₀ hr, BHHBounds.euclidDist_symm (1, 0) z]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by nlinarith⟩

/-- **The sorted region in size, angle and shape** (Lemma 6.3 before the symmetries). -/
theorem setLIntegral_sorted3 (φ : (Fin 2 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v in sorted3, φ v = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ z in shapeS, ENNReal.ofReal (r ^ 3) * φ ![r • rot θ (1, 0), r • rot θ z] := by
  rw [← lintegral_indicator measurableSet_sorted3,
    lintegral_rotScale_two _ (hφ.indicator measurableSet_sorted3)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => lintegral_congr fun θ => ?_
  rw [← lintegral_indicator measurableSet_shapeS]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ shapeS
  · rw [indicator_of_mem ((rotScale_mem_sorted3 hr θ z).mpr hz), indicator_of_mem hz]
  · rw [indicator_of_notMem (mt (rotScale_mem_sorted3 hr θ z).mp hz), indicator_of_notMem hz,
      mul_zero]

/-! ## Null sets -/

/-- Euclidean circles `{z : |z - a|² = c}` are null. -/
theorem volume_sqDist_eq (a : Pt) (c : ℝ) : volume {z : Pt | sqDist z a = c} = 0 := by
  rcases lt_or_ge c 0 with hc | hc
  · have h : {z : Pt | sqDist z a = c} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      linarith [BHHBounds.sqDist_nonneg z a]
    rw [h, measure_empty]
  · set ρ := Real.sqrt c with hρdef
    have hρ : 0 ≤ ρ := Real.sqrt_nonneg c
    have hc' : c = ρ ^ 2 := (Real.sq_sqrt hc).symm
    have hsub : {z : Pt | sqDist z a < ρ ^ 2} ⊆ BHHBounds.disk a ρ :=
      fun z (hz : sqDist z a < ρ ^ 2) => show sqDist z a ≤ ρ ^ 2 from le_of_lt hz
    have heq : {z : Pt | sqDist z a = c} =
        BHHBounds.disk a ρ \ {z : Pt | sqDist z a < ρ ^ 2} := by
      ext z
      simp only [mem_ofPred_eq, Set.mem_sdiff, BHHBounds.disk, not_lt]
      rw [hc']
      constructor
      · intro h
        exact ⟨h.le, h.ge⟩
      · rintro ⟨h1, h2⟩
        exact le_antisymm h1 h2
    have hmeas : MeasurableSet {z : Pt | sqDist z a < ρ ^ 2} :=
      measurableSet_lt (by unfold sqDist; fun_prop) measurable_const
    rw [heq, measure_sdiff hsub hmeas.nullMeasurableSet
      (by rw [BHHBounds.Geometry.volume_openDisk a hρ]; exact ENNReal.ofReal_ne_top),
      BHHBounds.Geometry.volume_disk a hρ, BHHBounds.Geometry.volume_openDisk a hρ, tsub_self]

/-- Euclidean circles are null. -/
theorem volume_euclidSphere (a : Pt) (ρ : ℝ) : volume {z : Pt | euclidDist z a = ρ} = 0 := by
  refine measure_mono_null (fun z hz => ?_) (volume_sqDist_eq a (ρ ^ 2))
  simp only [mem_ofPred_eq] at hz ⊢
  rw [← hz, BHHBounds.euclidDist_sq]

/-- The first axis is null. -/
theorem volume_snd_eq_zero : volume {z : Pt | z.2 = 0} = 0 := by
  have h := BHHBounds.Geometry.volume_line_zero (a := 0) (b := 1) (c := 0) (Or.inr one_ne_zero)
  simpa using h

/-- The upper half of the sorted shapes lies in `shapeD`. -/
theorem shapeS_pos_subset : shapeS ∩ {z : Pt | 0 < z.2} ⊆ shapeD := by
  rintro z ⟨hz, h2⟩
  rw [shapeS_eq] at hz
  exact ⟨le_of_lt h2, le_of_lt hz.1, le_of_lt hz.2⟩

/-- `shapeD` differs from the upper half of the sorted shapes by a null set: the sides
`η = 0`, `ξ = 1/2` and the arc `(1 - ξ)² + η² = 1`. -/
theorem shapeS_pos_ae_eq_shapeD : (shapeS ∩ {z : Pt | 0 < z.2} : Set Pt) =ᵐ[volume] shapeD := by
  rw [ae_eq_set, sdiff_eq_empty.mpr shapeS_pos_subset, measure_empty]
  refine ⟨rfl, measure_mono_null (t := {z : Pt | z.2 = 0} ∪ {z : Pt | 1 * z.1 + 0 * z.2 = 1 / 2} ∪
    {z : Pt | sqDist z (1, 0) = 1}) ?_ ?_⟩
  · rintro z ⟨⟨h2, h1, h3⟩, hnot⟩
    rw [shapeS_eq] at hnot
    simp only [mem_inter_iff, mem_ofPred_eq, not_and] at hnot
    simp only [mem_union, mem_ofPred_eq, sqDist]
    rcases eq_or_lt_of_le h2 with h2' | h2'
    · exact Or.inl (Or.inl h2'.symm)
    rcases eq_or_lt_of_le h1 with h1' | h1'
    · exact Or.inl (Or.inr (by linarith))
    rcases eq_or_lt_of_le h3 with h3' | h3'
    · exact Or.inr (by linarith)
    exact absurd h2' (hnot ⟨h1', h3'⟩)
  · refine measure_union_null (measure_union_null volume_snd_eq_zero ?_) (volume_sqDist_eq _ _)
    exact BHHBounds.Geometry.volume_line_zero (Or.inl one_ne_zero)

/-- **The ties that the sorted region removes**: the triangles `(0, v 0, v 1)` with two equal
sides form a null set. Every other triangle has exactly one labelling with the strict order of
`sorted3`. -/
theorem volume_ties3 : volume {v : Fin 2 → Pt |
    euclidDist (v 0) (0, 0) = euclidDist (v 1) (0, 0) ∨
    euclidDist (v 0) (0, 0) = euclidDist (v 0) (v 1) ∨
    euclidDist (v 1) (0, 0) = euclidDist (v 0) (v 1)} = 0 := by
  set T : Set (Pt × Pt) := {p | euclidDist p.1 (0, 0) = euclidDist p.2 (0, 0) ∨
    euclidDist p.1 (0, 0) = euclidDist p.1 p.2 ∨ euclidDist p.2 (0, 0) = euclidDist p.1 p.2}
    with hTdef
  have hT : MeasurableSet T := by
    have h1 : Measurable fun p : Pt × Pt => euclidDist p.1 (0, 0) :=
      measurable_euclidDist_comp measurable_fst measurable_const
    have h2 : Measurable fun p : Pt × Pt => euclidDist p.2 (0, 0) :=
      measurable_euclidDist_comp measurable_snd measurable_const
    have h12 : Measurable fun p : Pt × Pt => euclidDist p.1 p.2 :=
      measurable_euclidDist_comp measurable_fst measurable_snd
    exact (measurableSet_eq_fun h1 h2).union
      ((measurableSet_eq_fun h1 h12).union (measurableSet_eq_fun h2 h12))
  have hpre : {v : Fin 2 → Pt | euclidDist (v 0) (0, 0) = euclidDist (v 1) (0, 0) ∨
      euclidDist (v 0) (0, 0) = euclidDist (v 0) (v 1) ∨
      euclidDist (v 1) (0, 0) = euclidDist (v 0) (v 1)} = MeasurableEquiv.finTwoArrow ⁻¹' T := rfl
  rw [hpre, (volume_preserving_finTwoArrow Pt).measure_preimage hT.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.measure_prod_null hT]
  have h0 : volume ({(0, 0)} : Set Pt) = 0 :=
    measure_mono_null (fun z (hz : z = (0, 0)) => show z.2 = 0 by rw [hz]) volume_snd_eq_zero
  filter_upwards [compl_mem_ae_iff.mpr h0] with u hu
  have hu0 : 2 * u.1 ≠ 0 ∨ 2 * u.2 ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not, mul_eq_zero, two_ne_zero, false_or] at hcon
    exact hu (Prod.ext hcon.1 hcon.2)
  have hsub : Prod.mk u ⁻¹' T ⊆ ({z : Pt | euclidDist z (0, 0) = euclidDist u (0, 0)} ∪
      {z : Pt | euclidDist z u = euclidDist u (0, 0)}) ∪
      {z : Pt | 2 * u.1 * z.1 + 2 * u.2 * z.2 = u.1 ^ 2 + u.2 ^ 2} := by
    intro z hz
    simp only [hTdef, mem_preimage, mem_ofPred_eq] at hz
    simp only [mem_union, mem_ofPred_eq]
    rcases hz with h | h | h
    · exact Or.inl (Or.inl h.symm)
    · exact Or.inl (Or.inr (by rw [BHHBounds.euclidDist_symm]; exact h.symm))
    · refine Or.inr ?_
      have h' := congrArg (· ^ 2) h
      simp only [BHHBounds.euclidDist_sq, sqDist] at h'
      linarith
  simp only [Pi.zero_apply]
  refine measure_mono_null hsub (measure_union_null (measure_union_null
    (volume_euclidSphere _ _) (volume_euclidSphere _ _)) ?_)
  exact BHHBounds.Geometry.volume_line_zero hu0

/-! ## The symmetries of Lemma 6.3 -/

/-- The reflection in the first axis preserves Lebesgue measure. -/
theorem measurePreserving_reflect : MeasurePreserving (fun z : Pt => (z.1, -z.2)) volume volume :=
  BHHBounds.Geometry.measurePreserving_reflY

/-- **The symmetries of Lemma 6.3**: the sorted shapes are `shapeD`, its reflection in the first
axis and a null set, so a function of `(ξ, |η|)` has twice its integral over `shapeD`. No
measurability is needed. -/
theorem setLIntegral_shapeS_abs (H : Pt → ℝ≥0∞) :
    ∫⁻ z in shapeS, H (z.1, |z.2|) = 2 * ∫⁻ z in shapeD, H z := by
  set P := shapeS ∩ {z : Pt | 0 < z.2} with hPdef
  set N := shapeS ∩ {z : Pt | z.2 < 0} with hNdef
  have hP : MeasurableSet P :=
    measurableSet_shapeS.inter (measurableSet_lt measurable_const measurable_snd)
  have hN : MeasurableSet N :=
    measurableSet_shapeS.inter (measurableSet_lt measurable_snd measurable_const)
  have hS : (shapeS : Set Pt) =ᵐ[volume] (P ∪ N : Set Pt) := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun z hz => ?_) volume_snd_eq_zero
      simp only [hPdef, hNdef, Set.mem_sdiff, mem_union, mem_inter_iff, mem_ofPred_eq, not_or,
        not_and, not_lt] at hz ⊢
      exact le_antisymm (hz.2.1 hz.1) (hz.2.2 hz.1)
    · rw [sdiff_eq_empty.mpr (union_subset inter_subset_left inter_subset_left), measure_empty]
  have hdisj : Disjoint P N := by
    rw [disjoint_left]
    rintro z ⟨_, hz1⟩ ⟨_, hz2⟩
    simp only [mem_ofPred_eq] at hz1 hz2
    linarith
  have hNpre : N = (fun z : Pt => (z.1, -z.2)) ⁻¹' P := by
    ext z
    simp only [hPdef, hNdef, mem_inter_iff, mem_preimage, mem_ofPred_eq, shapeS_eq, neg_sq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith⟩
  rw [setLIntegral_congr hS, lintegral_union hN hdisj]
  have h1 : ∫⁻ z in P, H (z.1, |z.2|) = ∫⁻ z in P, H z :=
    setLIntegral_congr_fun hP fun z hz => by rw [abs_of_pos hz.2]
  have h2 : ∫⁻ z in N, H (z.1, |z.2|) = ∫⁻ z in P, H z := by
    rw [setLIntegral_congr_fun hN fun z hz => by rw [abs_of_neg hz.2], hNpre]
    exact measurePreserving_reflect.setLIntegral_comp_preimage_emb reflE.measurableEmbedding H P
  rw [h1, h2, setLIntegral_congr shapeS_pos_ae_eq_shapeD, two_mul]

/-! ## The shape map and Lemma 6.3 -/

/-- The shape of the triangle `(0, v 0, v 1)` reflected into the upper half plane: with `v 0`,
`v 1` read as complex numbers, the point `v 1 / v 0` or its conjugate, so that the triangle
`(0, 0), (1, 0), shape3 v` is similar to `(0, v 0, v 1)` with ratio `|v 0|`. -/
def shape3 (v : Fin 2 → Pt) : Pt :=
  (((v 0).1 * (v 1).1 + (v 0).2 * (v 1).2) / ((v 0).1 ^ 2 + (v 0).2 ^ 2),
    |(v 0).1 * (v 1).2 - (v 0).2 * (v 1).1| / ((v 0).1 ^ 2 + (v 0).2 ^ 2))

theorem measurable_shape3 : Measurable shape3 := by
  unfold shape3
  fun_prop

theorem shape3_rotScale {r : ℝ} (hr : 0 < r) (θ : ℝ) (z : Pt) :
    shape3 ![r • rot θ (1, 0), r • rot θ z] = (z.1, |z.2|) := by
  have hcs := Real.cos_sq_add_sin_sq θ
  simp only [shape3, Matrix.cons_val_zero, Matrix.cons_val_one, rot, Prod.smul_mk, smul_eq_mul]
  have hden : (r * (Real.cos θ * 1 - Real.sin θ * 0)) ^ 2 +
      (r * (Real.sin θ * 1 + Real.cos θ * 0)) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * hcs
  have hn1 : r * (Real.cos θ * 1 - Real.sin θ * 0) * (r * (Real.cos θ * z.1 - Real.sin θ * z.2)) +
      r * (Real.sin θ * 1 + Real.cos θ * 0) * (r * (Real.sin θ * z.1 + Real.cos θ * z.2)) =
      r ^ 2 * z.1 := by
    linear_combination r ^ 2 * z.1 * hcs
  have hn2 : r * (Real.cos θ * 1 - Real.sin θ * 0) * (r * (Real.sin θ * z.1 + Real.cos θ * z.2)) -
      r * (Real.sin θ * 1 + Real.cos θ * 0) * (r * (Real.cos θ * z.1 - Real.sin θ * z.2)) =
      r ^ 2 * z.2 := by
    linear_combination r ^ 2 * z.2 * hcs
  have hr2 : (0 : ℝ) < r ^ 2 := pow_pos hr 2
  rw [hden, hn1, hn2, abs_mul, abs_of_pos hr2]
  ext
  · field_simp
  · field_simp

/-- **Lemma 6.3 (`lem:shape`) in the sorted form**: a function of the shape and the size of the
sorted triangles `(0, v 0, v 1)` has the integral `4π ∫_D ∫_0^∞ r³ G(z, r) dr dz`. The factor
`2π` comes from the rotation and the factor `2` from the reflection in the first axis. -/
theorem lintegral_sorted3_shape (G : Pt → ℝ → ℝ≥0∞) (hG : Measurable (Function.uncurry G)) :
    ∫⁻ v in sorted3, G (shape3 v) (euclidDist (v 0) (0, 0)) =
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ z in shapeD, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * G z r := by
  have hmeas : Measurable fun v : Fin 2 → Pt => G (shape3 v) (euclidDist (v 0) (0, 0)) :=
    hG.comp (measurable_shape3.prodMk
      (measurable_euclidDist_comp (measurable_pi_apply 0) measurable_const))
  rw [setLIntegral_sorted3 _ hmeas]
  have step : ∀ r ∈ Ioi (0 : ℝ), (∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ z in shapeS,
      ENNReal.ofReal (r ^ 3) * G (shape3 ![r • rot θ (1, 0), r • rot θ z])
        (euclidDist (![r • rot θ (1, 0), r • rot θ z] 0) (0, 0))) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ z in shapeD, ENNReal.ofReal (r ^ 3) * G z r := by
    intro r hr
    have hr0 : 0 < r := hr
    have hin : ∀ θ : ℝ, (∫⁻ z in shapeS, ENNReal.ofReal (r ^ 3) *
        G (shape3 ![r • rot θ (1, 0), r • rot θ z])
          (euclidDist (![r • rot θ (1, 0), r • rot θ z] 0) (0, 0))) =
        2 * ∫⁻ z in shapeD, ENNReal.ofReal (r ^ 3) * G z r := by
      intro θ
      rw [← setLIntegral_shapeS_abs (fun z => ENNReal.ofReal (r ^ 3) * G z r)]
      refine setLIntegral_congr_fun measurableSet_shapeS fun z _ => ?_
      rw [shape3_rotScale hr0, Matrix.cons_val_zero, euclidDist_rotScale_zero hr0.le,
        euclidDist_one_zero, mul_one]
    have h4 : ENNReal.ofReal (4 * Real.pi) = 2 * ENNReal.ofReal (2 * Real.pi) := by
      rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [lintegral_congr hin, setLIntegral_const, Real.volume_Ioo, sub_zero, h4]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi step, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap]
  exact ((ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 3).comp measurable_fst)).mul
    (hG.comp measurable_swap)).aemeasurable

/-! ## Areas under rotation, scaling and reflection -/

/-- Rotations preserve the Lebesgue measure of every plane set. -/
theorem volume_preimage_rot (θ : ℝ) (A : Set Pt) : volume (rot θ ⁻¹' A) = volume A := by
  have h := measurePreserving_rot θ
  rw [← coe_rotE] at h ⊢
  exact h.measure_preimage_equiv A

/-- Scaling by `r ≠ 0` multiplies Lebesgue measure by `r²`. -/
theorem volume_preimage_smul {r : ℝ} (hr : r ≠ 0) (A : Set Pt) :
    volume ((fun q : Pt => r • q) ⁻¹' A) = ENNReal.ofReal ((r ^ 2)⁻¹) * volume A := by
  rw [Measure.addHaar_preimage_smul volume hr, finrank_pt, abs_of_nonneg (by positivity)]

theorem volume_preimage_rotScale (θ : ℝ) {r : ℝ} (hr : r ≠ 0) (A : Set Pt) :
    volume ((fun q => r • rot θ q) ⁻¹' A) = ENNReal.ofReal ((r ^ 2)⁻¹) * volume A := by
  have h : (fun q => r • rot θ q) ⁻¹' A = rot θ ⁻¹' ((fun q : Pt => r • q) ⁻¹' A) := rfl
  rw [h, volume_preimage_rot, volume_preimage_smul hr]

/-- Areas scale with `r²` under `q ↦ r R_θ q`. -/
theorem area_eq_rotScale (θ : ℝ) {r : ℝ} (hr : r ≠ 0) (A : Set Pt) :
    area A = r ^ 2 * area ((fun q => r • rot θ q) ⁻¹' A) := by
  rw [area, area, volume_preimage_rotScale θ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem preimage_rotScale_cdisk (θ : ℝ) {r : ℝ} (hr : 0 < r) (p : Pt) (ρ : ℝ) :
    (fun q => r • rot θ q) ⁻¹' cdisk (r • rot θ p) (r * ρ) = cdisk p ρ := by
  ext q
  simp only [mem_preimage, cdisk, mem_ofPred_eq, euclidDist_rotScale hr.le]
  exact mul_le_mul_iff_right₀ hr

theorem preimage_rotScale_annulus (θ : ℝ) {r : ℝ} (hr : 0 < r) (p : Pt) (s s' : ℝ) :
    (fun q => r • rot θ q) ⁻¹' annulus (r • rot θ p) (r * s) (r * s') = annulus p s s' := by
  ext q
  simp only [mem_preimage, annulus, mem_ofPred_eq, euclidDist_rotScale hr.le]
  rw [mul_lt_mul_iff_right₀ hr, mul_le_mul_iff_right₀ hr]

/-- The area of a union of disks under `q ↦ r R_θ q` (`r > 0`). -/
theorem area_iUnion_cdisk_rotScale {ι : Type*} (θ : ℝ) {r : ℝ} (hr : 0 < r) (y : ι → Pt)
    (ρ : ι → ℝ) :
    area (⋃ i, cdisk (r • rot θ (y i)) (r * ρ i)) = r ^ 2 * area (⋃ i, cdisk (y i) (ρ i)) := by
  rw [area_eq_rotScale θ hr.ne', preimage_iUnion]
  simp_rw [preimage_rotScale_cdisk θ hr]

/-- The reflection in the first axis preserves the Lebesgue measure of every plane set. -/
theorem volume_preimage_reflect (A : Set Pt) :
    volume ((fun q : Pt => (q.1, -q.2)) ⁻¹' A) = volume A :=
  measurePreserving_reflect.measure_preimage_equiv (f := reflE) A

theorem preimage_reflect_cdisk (p : Pt) (ρ : ℝ) :
    (fun q : Pt => (q.1, -q.2)) ⁻¹' cdisk (p.1, -p.2) ρ = cdisk p ρ := by
  ext q
  simp only [mem_preimage, cdisk, mem_ofPred_eq, euclidDist_reflect]

theorem preimage_reflect_annulus (p : Pt) (s s' : ℝ) :
    (fun q : Pt => (q.1, -q.2)) ⁻¹' annulus (p.1, -p.2) s s' = annulus p s s' := by
  ext q
  simp only [mem_preimage, annulus, mem_ofPred_eq, euclidDist_reflect]

/-- The area of a union of disks under the reflection in the first axis. -/
theorem area_iUnion_cdisk_reflect {ι : Type*} (y : ι → Pt) (ρ : ι → ℝ) :
    area (⋃ i, cdisk ((y i).1, -(y i).2) (ρ i)) = area (⋃ i, cdisk (y i) (ρ i)) := by
  rw [area, ← volume_preimage_reflect, preimage_iUnion]
  simp_rw [preimage_reflect_cdisk]
  rfl

/-- Under `q ↦ r R_θ q` the triangle `triV z` becomes `(0, r e_θ, r R_θ z)`. -/
theorem rotScale_triV (r θ : ℝ) (z : Pt) :
    (fun i => r • rot θ (triV z i)) = ![(0, 0), r • rot θ (1, 0), r • rot θ z] := by
  funext i
  fin_cases i
  · simp [triV, rot_zero]
  · simp [triV]
  · simp [triV]

/-- The reflection in the first axis maps `triV z` to `triV (z.1, -z.2)`. -/
theorem triV_reflect (z : Pt) :
    (fun i => ((triV z i).1, -(triV z i).2)) = triV (z.1, -z.2) := by
  funext i
  fin_cases i <;> simp [triV]

theorem side_reflect (z : Pt) (i j : Fin 3) : side (z.1, -z.2) i j = side z i j := by
  simp only [side, ← triV_reflect z]
  exact euclidDist_reflect _ _

theorem unionArea_rotScale (θ : ℝ) {r : ℝ} (hr : 0 < r) (x : Fin 3 → Pt) (ρ : Fin 3 → ℝ) :
    unionArea (fun i => r • rot θ (x i)) (fun i => r * ρ i) = r ^ 2 * unionArea x ρ :=
  area_iUnion_cdisk_rotScale θ hr x ρ

theorem unionArea_reflect (x : Fin 3 → Pt) (ρ : Fin 3 → ℝ) :
    unionArea (fun i => ((x i).1, -(x i).2)) ρ = unionArea x ρ :=
  area_iUnion_cdisk_reflect x ρ

/-- The ring areas `Δ` of Lemma 6.1 under `q ↦ r R_θ q`. -/
theorem area_ring_rotScale (θ : ℝ) {r : ℝ} (hr : 0 < r) (p q q' : Pt) (s s' b b' : ℝ) :
    area (annulus (r • rot θ p) (r * s) (r * s') \
        (cdisk (r • rot θ q) (r * b) ∪ cdisk (r • rot θ q') (r * b'))) =
      r ^ 2 * area (annulus p s s' \ (cdisk q b ∪ cdisk q' b')) := by
  rw [area_eq_rotScale θ hr.ne', preimage_sdiff, preimage_union, preimage_rotScale_annulus θ hr,
    preimage_rotScale_cdisk θ hr, preimage_rotScale_cdisk θ hr]

/-- The ring areas `Δ` of Lemma 6.1 under the reflection in the first axis. -/
theorem area_ring_reflect (p q q' : Pt) (s s' b b' : ℝ) :
    area (annulus (p.1, -p.2) s s' \ (cdisk (q.1, -q.2) b ∪ cdisk (q'.1, -q'.2) b')) =
      area (annulus p s s' \ (cdisk q b ∪ cdisk q' b')) := by
  rw [area, ← volume_preimage_reflect, preimage_sdiff, preimage_union, preimage_reflect_annulus,
    preimage_reflect_cdisk, preimage_reflect_cdisk]
  rfl

/-! ## Disk areas and positivity -/

/-- The closed disk of a nonnegative radius has the area `π ρ²`. -/
theorem volume_cdisk (p : Pt) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (cdisk p ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  have h : cdisk p ρ = BHHBounds.disk p ρ := by
    ext q
    simp only [cdisk, BHHBounds.disk, mem_ofPred_eq]
    exact BHHBounds.euclidDist_le_iff hρ
  rw [h, BHHBounds.Geometry.volume_disk p hρ]

theorem area_cdisk (p : Pt) {ρ : ℝ} (hρ : 0 ≤ ρ) : area (cdisk p ρ) = Real.pi * ρ ^ 2 := by
  rw [area, volume_cdisk p hρ, ENNReal.toReal_ofReal (by positivity)]

theorem volume_cdisk_ne_top (p : Pt) (ρ : ℝ) : volume (cdisk p ρ) ≠ ∞ := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · have h : cdisk p ρ = ∅ := by
      ext q
      simp only [cdisk, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hρ (BHHBounds.euclidDist_nonneg q p)
    rw [h, measure_empty]
    exact ENNReal.zero_ne_top
  · rw [volume_cdisk p hρ]
    exact ENNReal.ofReal_ne_top

/-- A finite union of disks has finite area. -/
theorem volume_iUnion_cdisk_ne_top {ι : Type*} [Finite ι] (x : ι → Pt) (ρ : ι → ℝ) :
    volume (⋃ i, cdisk (x i) (ρ i)) ≠ ∞ := by
  have := Fintype.ofFinite ι
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun i _ => volume_cdisk_ne_top (x i) (ρ i))
    (measure_iUnion_fintype_le volume _)

/-- A finite union of disks with one positive radius has positive area. -/
theorem area_iUnion_cdisk_pos {ι : Type*} [Finite ι] (x : ι → Pt) (ρ : ι → ℝ) (i : ι)
    (hi : 0 < ρ i) : 0 < area (⋃ j, cdisk (x j) (ρ j)) := by
  refine ENNReal.toReal_pos ?_ (volume_iUnion_cdisk_ne_top x ρ)
  refine (lt_of_lt_of_le ?_ (measure_mono (subset_iUnion (fun j => cdisk (x j) (ρ j)) i))).ne'
  rw [volume_cdisk (x i) hi.le]
  exact ENNReal.ofReal_pos.mpr (by positivity)

theorem unionArea_pos (x : Fin 3 → Pt) (ρ : Fin 3 → ℝ) (i : Fin 3) (hi : 0 < ρ i) :
    0 < unionArea x ρ :=
  area_iUnion_cdisk_pos x ρ i hi

/-- The longer side at every vertex of a triangle with shape in `shapeD` is positive. -/
theorem longSide_pos {z : Pt} (hz : z ∈ shapeD) (i : Fin 3) : 0 < longSide z i := by
  have e0 : triV z 0 = (0, 0) := rfl
  have e1 : triV z 1 = (1, 0) := rfl
  have e2 : triV z 2 = z := rfl
  have h01 : side z 0 1 = 1 := by
    simp only [side, e0, e1, euclidDist, sqDist]
    norm_num
  have h10 : side z 1 0 = 1 := by
    rw [side, BHHBounds.euclidDist_symm]
    exact h01
  have h21 : 1 / 2 ≤ side z 2 1 := by
    have hz1 : z.1 ≤ 1 / 2 := hz.2.1
    simp only [side, e1, e2, euclidDist, sqDist]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg z.2]
  fin_cases i
  · change 0 < max (side z 0 1) (side z 0 2)
    rw [h01]
    exact lt_of_lt_of_le one_pos (le_max_left _ _)
  · change 0 < max (side z 1 2) (side z 1 0)
    rw [h10]
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  · change 0 < max (side z 2 0) (side z 2 1)
    exact lt_of_lt_of_le (by linarith) (le_trans h21 (le_max_right _ _))

/-! ## The size integrals `Ip` -/

/-- `r^n e^{-r²U}` is integrable on the line for `U > 0`. -/
theorem integrable_pow_mul_exp_neg_sq (n : ℕ) {U : ℝ} (hU : 0 < U) :
    Integrable fun r : ℝ => r ^ n * Real.exp (-(r ^ 2 * U)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq hU (s := (n : ℝ))
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  refine h.congr (Eventually.of_forall fun r => ?_)
  simp only [Real.rpow_natCast]
  ring_nf

/-- The integrand of `Ip p U r₀` is integrable on `(r₀, ∞)` for `U > 0`. -/
theorem integrableOn_Ip (p : ℕ) {U : ℝ} (hU : 0 < U) (r0 : ℝ) :
    IntegrableOn (fun r : ℝ => r ^ (p - 1) * Real.exp (-(r ^ 2 * U))) (Ioi r0) :=
  (integrable_pow_mul_exp_neg_sq (p - 1) hU).integrableOn

theorem Ip_nonneg (p : ℕ) (U : ℝ) {r0 : ℝ} (hr0 : 0 ≤ r0) : 0 ≤ Ip p U r0 :=
  mul_nonneg zero_le_two
    (setIntegral_nonneg measurableSet_Ioi fun _ hr => Ip_integrand_nonneg p U hr0 hr)

/-- **The size integral as a lower integral**: `∫_{r₀}^∞ r^{p-1} e^{-r²U} dr = I_p(U, r₀)/2`
(paper:897-900 for `p = 5`). -/
theorem lintegral_Ip (p : ℕ) {U r0 : ℝ} (hU : 0 < U) (hr0 : 0 ≤ r0) :
    ∫⁻ r in Ioi r0, ENNReal.ofReal (r ^ (p - 1) * Real.exp (-(r ^ 2 * U))) =
      ENNReal.ofReal (Ip p U r0 / 2) := by
  rw [Ip, mul_div_cancel_left₀ _ two_ne_zero, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ip p hU r0)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact Ip_integrand_nonneg p U hr0 hr

/-- **The difference of two size integrals**, for the strips of Lemma 6.1:
`∫_{r₀}^∞ r^{p-1} e^{-r²U}(1 - e^{-r²Δ}) dr = (I_p(U, r₀) - I_p(U + Δ, r₀))/2`. -/
theorem lintegral_Ip_sub (p : ℕ) {U Δ r0 : ℝ} (hU : 0 < U) (hΔ : 0 ≤ Δ) (hr0 : 0 ≤ r0) :
    ∫⁻ r in Ioi r0, ENNReal.ofReal (r ^ (p - 1) *
        (Real.exp (-(r ^ 2 * U)) * (1 - Real.exp (-(r ^ 2 * Δ))))) =
      ENNReal.ofReal ((Ip p U r0 - Ip p (U + Δ) r0) / 2) := by
  have hUΔ : 0 < U + Δ := by linarith
  have key : ∀ r : ℝ, r ^ (p - 1) * (Real.exp (-(r ^ 2 * U)) * (1 - Real.exp (-(r ^ 2 * Δ)))) =
      r ^ (p - 1) * Real.exp (-(r ^ 2 * U)) - r ^ (p - 1) * Real.exp (-(r ^ 2 * (U + Δ))) := by
    intro r
    rw [mul_sub, mul_one, ← Real.exp_add]
    ring_nf
  simp_rw [key]
  have hI : Ip p U r0 - Ip p (U + Δ) r0 = 2 * ∫ r in Ioi r0,
      (r ^ (p - 1) * Real.exp (-(r ^ 2 * U)) - r ^ (p - 1) * Real.exp (-(r ^ 2 * (U + Δ)))) := by
    rw [Ip, Ip, integral_sub (integrableOn_Ip p hU r0) (integrableOn_Ip p hUΔ r0)]
    ring
  have hint : IntegrableOn (fun r : ℝ => r ^ (p - 1) * Real.exp (-(r ^ 2 * U)) -
      r ^ (p - 1) * Real.exp (-(r ^ 2 * (U + Δ)))) (Ioi r0) :=
    (integrableOn_Ip p hU r0).sub (integrableOn_Ip p hUΔ r0)
  rw [hI, mul_div_cancel_left₀ _ two_ne_zero, ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 ≤ r := hr0.trans (le_of_lt hr)
  simp only [Pi.zero_apply]
  rw [← mul_sub]
  exact mul_nonneg (pow_nonneg hr' _) (exp_sub_exp_nonneg hΔ)

/-- `lintegral_Ip` with the exponent written as `n`: `∫_{r₀}^∞ r^n e^{-r²U} dr = I_{n+1}(U, r₀)/2`
(for `n = 4, 6, 8, 10` the integrals of Propositions 6.5, 8.9 and 8.15). -/
theorem lintegral_pow_mul_exp_eq_Ip (n : ℕ) {U r0 : ℝ} (hU : 0 < U) (hr0 : 0 ≤ r0) :
    ∫⁻ r in Ioi r0, ENNReal.ofReal (r ^ n * Real.exp (-(r ^ 2 * U))) =
      ENNReal.ofReal (Ip (n + 1) U r0 / 2) := by
  simpa using lintegral_Ip (n + 1) hU hr0

/-- `lintegral_Ip_sub` with the exponent written as `n`. -/
theorem lintegral_pow_mul_exp_sub_eq_Ip (n : ℕ) {U Δ r0 : ℝ} (hU : 0 < U) (hΔ : 0 ≤ Δ)
    (hr0 : 0 ≤ r0) :
    ∫⁻ r in Ioi r0, ENNReal.ofReal (r ^ n *
        (Real.exp (-(r ^ 2 * U)) * (1 - Real.exp (-(r ^ 2 * Δ))))) =
      ENNReal.ofReal ((Ip (n + 1) U r0 - Ip (n + 1) (U + Δ) r0) / 2) := by
  simpa using lintegral_Ip_sub (n + 1) hU hΔ hr0

/-- `I_p(U, r₀)` is nonincreasing in `U > 0` (paper:851). -/
theorem Ip_le_of_le (p : ℕ) {U U' r0 : ℝ} (hU : 0 < U) (hUU : U ≤ U') (hr0 : 0 ≤ r0) :
    Ip p U' r0 ≤ Ip p U r0 := by
  unfold Ip
  gcongr 2 * ?_
  refine setIntegral_mono_on (integrableOn_Ip p (hU.trans_le hUU) r0) (integrableOn_Ip p hU r0)
    measurableSet_Ioi fun r hr => ?_
  have hr' : 0 ≤ r := hr0.trans (le_of_lt hr)
  gcongr

/-- `I_p(U, r₀)` is nonincreasing in `r₀ ≥ 0` (paper:851). -/
theorem Ip_le_of_le_r0 (p : ℕ) {U r0 r1 : ℝ} (hU : 0 < U) (hr0 : 0 ≤ r0) (h : r0 ≤ r1) :
    Ip p U r1 ≤ Ip p U r0 := by
  unfold Ip
  gcongr 2 * ?_
  refine setIntegral_mono_set (integrableOn_Ip p hU r0) ?_
    (Eventually.of_forall fun x hx => Ioi_subset_Ioi h hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact Ip_integrand_nonneg p U hr0 hr

theorem Ip_sub_nonneg (p : ℕ) {U Δ r0 : ℝ} (hU : 0 < U) (hΔ : 0 ≤ Δ) (hr0 : 0 ≤ r0) :
    0 ≤ Ip p U r0 - Ip p (U + Δ) r0 :=
  sub_nonneg.mpr (Ip_le_of_le p hU (by linarith) hr0)

/-- **Recursion of the size integrals** (integration by parts):
`I_{p+2}(U, r₀) = r₀^p e^{-r₀²U}/U + p/(2U) · I_p(U, r₀)`. -/
theorem Ip_add_two (p : ℕ) {U : ℝ} (hU : 0 < U) (r0 : ℝ) :
    Ip (p + 2) U r0 = r0 ^ p * Real.exp (-(r0 ^ 2 * U)) / U + p / (2 * U) * Ip p U r0 := by
  set F : ℝ → ℝ := fun r => -(r ^ p * Real.exp (-(r ^ 2 * U))) / (2 * U) with hF
  set F' : ℝ → ℝ := fun r => r ^ (p + 1) * Real.exp (-(r ^ 2 * U)) -
    p / (2 * U) * (r ^ (p - 1) * Real.exp (-(r ^ 2 * U))) with hF'
  have hderiv : ∀ r, HasDerivAt F (F' r) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => r ^ p) (p * r ^ (p - 1)) r := hasDerivAt_pow p r
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (-(r ^ 2 * U)))
        (Real.exp (-(r ^ 2 * U)) * (-(2 * r * U))) r := by
      have hg : HasDerivAt (fun x : ℝ => x ^ 2 * (-U)) (↑2 * r ^ (2 - 1) * (-U)) r :=
        (hasDerivAt_pow 2 r).mul_const (-U)
      have hfun : (fun x : ℝ => x ^ 2 * (-U)) = fun x => -(x ^ 2 * U) := by
        funext x
        ring
      rw [hfun] at hg
      convert hg.exp using 1
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      ring
    have h3 := ((h1.mul h2).neg).div_const (2 * U)
    convert h3 using 1
    simp only [hF']
    field_simp
    ring
  have hint : IntegrableOn F' (Ioi r0) :=
    ((integrable_pow_mul_exp_neg_sq (p + 1) hU).sub
      ((integrable_pow_mul_exp_neg_sq (p - 1) hU).const_mul _)).integrableOn
  have hFint : IntegrableOn F (Ioi r0) :=
    ((integrable_pow_mul_exp_neg_sq p hU).neg.div_const _).integrableOn
  have hlim : Tendsto F atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => hderiv x) hint hFint
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hint hlim
  have hsplit : ∫ x in Ioi r0, F' x = (∫ x in Ioi r0, x ^ (p + 1) * Real.exp (-(x ^ 2 * U))) -
      p / (2 * U) * ∫ x in Ioi r0, x ^ (p - 1) * Real.exp (-(x ^ 2 * U)) := by
    rw [hF', integral_sub (integrable_pow_mul_exp_neg_sq (p + 1) hU).integrableOn
      ((integrable_pow_mul_exp_neg_sq (p - 1) hU).const_mul _).integrableOn, integral_const_mul]
  rw [hsplit] at key
  simp only [hF] at key
  have hp : p + 2 - 1 = p + 1 := by omega
  unfold Ip
  rw [hp]
  linear_combination 2 * key

/-- `I_2(U, r₀) = e^{-r₀²U}/U`. -/
theorem Ip_two {U : ℝ} (hU : 0 < U) (r0 : ℝ) : Ip 2 U r0 = Real.exp (-(r0 ^ 2 * U)) / U := by
  have h := Ip_add_two 0 hU r0
  simpa using h

/-- **`I_p` at `r₀ = 0`**: `I_p(U, 0) = U^{-p/2} Γ(p/2)` for `p ≥ 1`. -/
theorem Ip_zero (p : ℕ) (hp : 1 ≤ p) {U : ℝ} (hU : 0 < U) :
    Ip p U 0 = U ^ (-((p : ℝ) / 2)) * Real.Gamma ((p : ℝ) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((p - 1 : ℕ) : ℝ)) (b := U)
    two_pos (by have := (Nat.cast_nonneg (p - 1) : (0 : ℝ) ≤ _); linarith) hU
  have hq : ((p - 1 : ℕ) : ℝ) + 1 = p := by
    rw [Nat.cast_sub hp, Nat.cast_one]
    ring
  rw [hq] at h
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (p - 1) * Real.exp (-(r ^ 2 * U)) =
      ∫ x in Ioi (0 : ℝ), x ^ ((p - 1 : ℕ) : ℝ) * Real.exp (-U * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [Real.rpow_natCast, Real.rpow_two]
    ring_nf
  unfold Ip
  rw [hcongr, h, neg_div]
  ring

/-- **The closed form (eq:H)**: `I_p(U, r₀) = U^{-p/2} Γ(p/2, U r₀²)`, with the upper incomplete
gamma function `Γ(s, x) = ∫_x^∞ q^{s-1} e^{-q} dq` (paper:848-851; `p = 5` there). -/
theorem Ip_eq_upperGamma (p : ℕ) (hp : 1 ≤ p) {U r0 : ℝ} (hU : 0 < U) (hr0 : 0 ≤ r0) :
    Ip p U r0 =
      U ^ (-((p : ℝ) / 2)) * ∫ q in Ioi (U * r0 ^ 2), q ^ ((p : ℝ) / 2 - 1) * Real.exp (-q) := by
  have himage : (fun r : ℝ => U * r ^ 2) '' Ioi r0 = Ioi (U * r0 ^ 2) := by
    ext q
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have : r0 ^ 2 < r ^ 2 := pow_lt_pow_left₀ hr hr0 two_ne_zero
      nlinarith
    · intro hq
      have hqU : r0 ^ 2 < q / U := by rwa [lt_div_iff₀ hU, mul_comm]
      have hq0 : 0 ≤ q / U := (sq_nonneg r0).trans hqU.le
      refine ⟨Real.sqrt (q / U), (Real.lt_sqrt hr0).mpr hqU, ?_⟩
      rw [Real.sq_sqrt hq0]
      field_simp
  have hderiv : ∀ x ∈ Ioi r0,
      HasDerivWithinAt (fun r : ℝ => U * r ^ 2) (U * (2 * x)) (Ioi r0) x := by
    intro x _
    have h := ((hasDerivAt_pow 2 x).const_mul U).hasDerivWithinAt (s := Ioi r0)
    convert h using 1
    simp
  have hinj : InjOn (fun r : ℝ => U * r ^ 2) (Ioi r0) := by
    intro a ha b hb hab
    have ha' : 0 ≤ a := hr0.trans (le_of_lt ha)
    have hb' : 0 ≤ b := hr0.trans (le_of_lt hb)
    have h2 : a ^ 2 = b ^ 2 := mul_left_cancel₀ hU.ne' hab
    exact (pow_left_inj₀ ha' hb' two_ne_zero).mp h2
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun q => q ^ ((p : ℝ) / 2 - 1) * Real.exp (-q))
  rw [himage] at hcv
  have hpt : ∀ x ∈ Ioi r0, |U * (2 * x)| • ((U * x ^ 2) ^ ((p : ℝ) / 2 - 1) *
      Real.exp (-(U * x ^ 2))) =
      2 * U ^ ((p : ℝ) / 2) * (x ^ (p - 1) * Real.exp (-(x ^ 2 * U))) := by
    intro x hx
    have hx0 : 0 < x := lt_of_le_of_lt hr0 hx
    have habs : |U * (2 * x)| = U * (2 * x) := abs_of_pos (by positivity)
    have h1 : (U * x ^ 2) ^ ((p : ℝ) / 2 - 1) = U ^ ((p : ℝ) / 2 - 1) * x ^ ((p : ℝ) - 2) := by
      rw [Real.mul_rpow hU.le (sq_nonneg x), ← Real.rpow_natCast x 2, ← Real.rpow_mul hx0.le]
      congr 2
      push_cast
      ring
    have h2 : U ^ ((p : ℝ) / 2) = U ^ ((p : ℝ) / 2 - 1) * U := by
      rw [← Real.rpow_add_one hU.ne']
      ring_nf
    have h3 : x ^ (p - 1) = x ^ ((p : ℝ) - 2) * x := by
      rw [← Real.rpow_add_one hx0.ne', ← Real.rpow_natCast, Nat.cast_sub hp]
      ring_nf
    rw [habs, h1, h2, h3, smul_eq_mul]
    ring_nf
  rw [hcv, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  unfold Ip
  rw [← mul_assoc, ← mul_assoc, mul_comm (U ^ (-((p : ℝ) / 2))) 2, mul_assoc 2,
    ← Real.rpow_add hU, neg_add_cancel, Real.rpow_zero, mul_one]

/-- `I_p(U, r₀) = U^{-p/2} I_p(1, r₀√U)`: the size integrals of every `U` from those of `U = 1`. -/
theorem Ip_eq_rpow_mul_Ip_one (p : ℕ) (hp : 1 ≤ p) {U r0 : ℝ} (hU : 0 < U) (hr0 : 0 ≤ r0) :
    Ip p U r0 = U ^ (-((p : ℝ) / 2)) * Ip p 1 (r0 * Real.sqrt U) := by
  rw [Ip_eq_upperGamma p hp hU hr0, Ip_eq_upperGamma p hp one_pos (by positivity),
    Real.one_rpow, one_mul, mul_pow, Real.sq_sqrt hU.le, one_mul, mul_comm (r0 ^ 2) U]

/-- `I_p(U, r₀) > 0` for `U > 0` and `r₀ ≥ 0`. -/
theorem Ip_pos (p : ℕ) {U r0 : ℝ} (hU : 0 < U) (hr0 : 0 ≤ r0) : 0 < Ip p U r0 := by
  by_contra hle
  have h0 : ENNReal.ofReal (Ip p U r0 / 2) = 0 :=
    ENNReal.ofReal_eq_zero.mpr (by linarith [not_lt.mp hle])
  have hmeas : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (p - 1) * Real.exp (-(r ^ 2 * U))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [← lintegral_Ip p hU hr0, lintegral_eq_zero_iff hmeas, Filter.EventuallyEq,
    ae_restrict_iff' measurableSet_Ioi] at h0
  have hvol : volume (Ioi r0) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [h0] with r hr hmem
    have hr' : 0 < r := lt_of_le_of_lt hr0 hmem
    exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr' _) (Real.exp_pos _))).ne' (hr hmem)
  rw [Real.volume_Ioi] at hvol
  exact ENNReal.top_ne_zero hvol

/-! ## The substitution of the level -/

/-- **The substitution of the level** (`x = a ζ + b`, `a > 0`; paper:878 with `a = 2κr`,
`b = c`): `∫_0^∞ h(x) dx = a ∫_{-b/a}^∞ h(aζ + b) dζ`. No measurability is needed. -/
theorem lintegral_Ioi_affine {a : ℝ} (ha : 0 < a) (b : ℝ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), h x = ENNReal.ofReal a * ∫⁻ ζ in Ioi (-b / a), h (a * ζ + b) := by
  have h1 : ∫⁻ y in Ioi (-b), h (y + b) = ∫⁻ x in Ioi (0 : ℝ), h x := by
    have hpre : (fun y : ℝ => y + b) ⁻¹' Ioi 0 = Ioi (-b) := by
      ext y
      simp only [mem_preimage, mem_Ioi]
      constructor <;> intro hy <;> linarith
    rw [← hpre]
    exact (measurePreserving_add_right volume b).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight b) h (Ioi 0)
  have hemb : MeasurableEmbedding (fun ζ : ℝ => a * ζ) :=
    (Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding
  have h2 : ∫⁻ ζ in Ioi (-b / a), h (a * ζ + b) =
      ENNReal.ofReal a⁻¹ * ∫⁻ y in Ioi (-b), h (y + b) := by
    have hpre : (fun ζ : ℝ => a * ζ) ⁻¹' Ioi (-b) = Ioi (-b / a) := by
      ext ζ
      simp only [mem_preimage, mem_Ioi]
      rw [div_lt_iff₀ ha, mul_comm]
    have e1 := hemb.lintegral_map (μ := volume.restrict ((fun ζ : ℝ => a * ζ) ⁻¹' Ioi (-b)))
      (fun y => h (y + b))
    rw [← hemb.restrict_map, Real.map_volume_mul_left ha.ne', Measure.restrict_smul,
      lintegral_smul_measure] at e1
    rw [← hpre, ← e1, abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
  rw [h2, ← h1, ← mul_assoc, ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne',
    ENNReal.ofReal_one, one_mul]

end

end TSPConstant
