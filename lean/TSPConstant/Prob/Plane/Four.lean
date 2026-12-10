/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Plane.Polar
import TSPConstant.Limit.Degree
import TSPConstant.Limit.Group

/-!
# Four plane points

Owned by WP-P7b (BLUEPRINT.md Section 4.1, row `Prob/Plane/Four`); the module has no frozen
declaration. It derives the case `k = 2` of the frozen `lintegral_rotScale` (WP-P7a) for three
marked plane points `v : Fin 3 → Pt` besides the origin, in the two coordinate systems of the
paper, and proves the sorted regions, their null sets and the plane facts about the frozen
four-point objects that the degree term (WP-T7) and the group term (WP-T8) use.

* Lemma 8.41 (`lem:shape4`, paper:2675-2695): the first point is `u = r e_θ`, the others
  `r R_θ v'` and `r R_θ z'` (`lintegral_rotScale_three`, Jacobian `r⁵`). On the sorted groups
  `sorted4` (the pair of the origin and the first point strictly the longest of the six) the
  shapes form `shapeS4`, which is the frozen `shapeD4` up to a null set (`setLIntegral_sorted4`).
  For an integrand that is invariant under rotations the angle gives the factor `2π`, and with the
  factor `1/4` of the four labellings the factor `π/2` of (8.29) (`lintegral_sorted4_shape`).
* Proposition 8.30 (`prop:Mformula`, paper:2245-2282) with (8.21): the third nearest point is
  `x₃ = D e_ω` and the others `x_j = D R_ω ξ_j` (`lintegral_rotScale_three_last`). On `farLast3`
  (the last point strictly the farthest from the origin) the shapes `(ξ₁, ξ₂)` form the product of
  the open unit disks, which is the product of the closed disks `cdisk (0, 0) 1` of the frozen
  `MCell` up to a null set (`setLIntegral_farLast3`). For an invariant integrand the factor `π` of
  the proof of Proposition 8.30 (`lintegral_farLast3_shape`), and with the level `s = 2κDη` the
  lower bound `le_lintegral_farLast3_level` in the coordinates `(ξ, η, D)` of `MCell.region`.
  BLUEPRINT.md cites these coordinates as "(8.20)"; in the current paper the formula is (8.21)
  (`eq:Mformula`, paper:2248), and (8.20) is `eq:threedisks` of Lemma 8.29.
* Lower bounds by an angle-free minorant (`le_setLIntegral_sorted4`, `le_setLIntegral_farLast3`
  and their shape-first forms), for the route of `le_liminf_tuples` in which only the lower limit
  of the finite-n conditional expectations is measurable: the minorant needs no measurability.
* Null sets: the boundary of the shape regions (`shapeS4_ae_eq_shapeD4`,
  `ballPair_ae_eq_cdisk`) and the shapes with two equal distances (`ae_distinct6_shape`, which
  gives `volume_not_distinct6` of `Limit/GroupFacts`).
* The size bins `(D_lo, D_hi]` of `MCell.region` (`lintegral_IpBin`, `integral_IpBin`).
* The frozen `chi4`, `U4` and `Distinct6` under rotations and scalings, `measurable_U4`,
  `pi_le_U4`, `measurableSet_distinct6`.

The module imports no torus module, so that `Limit/GroupFacts` and Stage 3 files can import it.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist sqDist)

open WP_P7a

/-! ## Helpers -/

namespace WP_P7b

/-- Inserting a point at the place `0` of a pair of points. -/
lemma insertNth_zero_vec (u a b : Pt) :
    (Fin.insertNthEquiv (fun _ : Fin 3 => Pt) 0) (u, ![a, b]) = ![u, a, b] := by
  simp

/-- Inserting a point at the last place of a pair of points. -/
lemma insertNth_last_vec (u a b : Pt) :
    (Fin.insertNthEquiv (fun _ : Fin 3 => Pt) (Fin.last 2)) (u, ![a, b]) = ![a, b, u] := by
  rw [Fin.insertNthEquiv_last]
  funext i
  fin_cases i <;> rfl

/-- Lower integrals over two plane points as one integral over `Pt × Pt` (no measurability). -/
lemma lintegral_fin_two_prod (g : (Fin 2 → Pt) → ℝ≥0∞) :
    ∫⁻ w, g w = ∫⁻ p : Pt × Pt, g ![p.1, p.2] := by
  have hmp := (volume_preserving_finTwoArrow Pt).symm
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.finTwoArrow).symm.measurableEmbedding]
  rfl

/-- The split of three plane points into the point `i` and the other two. -/
lemma lintegral_fin_three_split (i : Fin 3) (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v, φ v = ∫⁻ u, ∫⁻ w : Fin 2 → Pt,
      φ ((Fin.insertNthEquiv (fun _ : Fin 3 => Pt) i) (u, w)) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Pt) i
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Pt) i).symm
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod, lintegral_prod]
  · rfl
  · exact (hφ.comp e.symm.measurable).aemeasurable

/-- The common rotation and scaling of a pair of points written as a vector. -/
lemma rotScale_vec2 (r θ : ℝ) (p : Pt × Pt) :
    (fun j => r • rot θ (![p.1, p.2] j)) = ![r • rot θ p.1, r • rot θ p.2] := by
  funext j
  fin_cases j <;> rfl

/-- `lintegral_rotScale` with `k = 2`, the rotated and scaled point `r e_θ` at the place `i`. -/
lemma lintegral_rotScale_three_at (i : Fin 3) (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v, φ v = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ p : Pt × Pt,
      ENNReal.ofReal (r ^ 5) * φ ((Fin.insertNthEquiv (fun _ : Fin 3 => Pt) i)
        (r • rot θ (1, 0), ![r • rot θ p.1, r • rot θ p.2])) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Pt) i
  have hf : Measurable (Function.uncurry fun (u : Pt) (w : Fin 2 → Pt) =>
      φ ((Fin.insertNthEquiv (fun _ : Fin 3 => Pt) i) (u, w))) :=
    hφ.comp e.symm.measurable
  rw [lintegral_fin_three_split i φ hφ, lintegral_rotScale 2 _ hf]
  refine lintegral_congr fun r => lintegral_congr fun θ => ?_
  rw [lintegral_fin_two_prod]
  refine lintegral_congr fun p => ?_
  rw [rotScale_vec2]

/-- Three nested set integrals of a jointly measurable function in the reverse order. -/
lemma lintegral_swap3 {A B : Set ℝ} {C : Set (Pt × Pt)} (F : ℝ → ℝ → Pt × Pt → ℝ≥0∞)
    (hF : Measurable fun q : ℝ × ℝ × (Pt × Pt) => F q.1 q.2.1 q.2.2) :
    ∫⁻ a in A, ∫⁻ b in B, ∫⁻ c in C, F a b c = ∫⁻ c in C, ∫⁻ b in B, ∫⁻ a in A, F a b c := by
  calc ∫⁻ a in A, ∫⁻ b in B, ∫⁻ c in C, F a b c
      = ∫⁻ a in A, ∫⁻ c in C, ∫⁻ b in B, F a b c := by
        refine lintegral_congr fun a => lintegral_lintegral_swap ?_
        exact (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = ∫⁻ c in C, ∫⁻ a in A, ∫⁻ b in B, F a b c := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact (hF.comp (Measurable.prodMk (measurable_fst.comp measurable_fst)
          (Measurable.prodMk measurable_snd
            (measurable_snd.comp measurable_fst)))).lintegral_prod_right'
    _ = ∫⁻ c in C, ∫⁻ b in B, ∫⁻ a in A, F a b c := by
        refine lintegral_congr fun c => lintegral_lintegral_swap ?_
        exact (hF.comp (measurable_fst.prodMk
          (measurable_snd.prodMk measurable_const))).aemeasurable

/-- Closed disks are measurable. -/
lemma measurableSet_cdisk (p : Pt) (ρ : ℝ) : MeasurableSet (cdisk p ρ) :=
  measurableSet_le (measurable_euclidDist_comp measurable_id measurable_const) measurable_const

/-- The pairs of points of the closed unit disk form a measurable set. -/
lemma measurableSet_cdisk_pair :
    MeasurableSet (cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1 : Set (Pt × Pt)) :=
  (measurableSet_cdisk _ _).prod (measurableSet_cdisk _ _)

/-- Pairs whose first point lies in a null set form a null set. -/
lemma null_fst {A : Set Pt} (hA : volume A = 0) : volume {p : Pt × Pt | p.1 ∈ A} = 0 := by
  have h : {p : Pt × Pt | p.1 ∈ A} = A ×ˢ univ := by
    ext p
    simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, hA, zero_mul]

/-- Pairs whose second point lies in a null set form a null set. -/
lemma null_snd {A : Set Pt} (hA : volume A = 0) : volume {p : Pt × Pt | p.2 ∈ A} = 0 := by
  have h : {p : Pt × Pt | p.2 ∈ A} = univ ×ˢ A := by
    ext p
    simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, hA, mul_zero]

/-- A measurable set of pairs whose sections in the second point are null is null. -/
lemma null_of_snd_sections {S : Set (Pt × Pt)} (hS : MeasurableSet S)
    (h : ∀ x : Pt, volume {z : Pt | (x, z) ∈ S} = 0) : volume S = 0 := by
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hS]
  exact Eventually.of_forall fun x => h x

/-- A measurable set of pairs whose sections in the first point are null is null. -/
lemma null_of_fst_sections {S : Set (Pt × Pt)} (hS : MeasurableSet S)
    (h : ∀ z : Pt, volume {x : Pt | (x, z) ∈ S} = 0) : volume S = 0 := by
  have hS' : MeasurableSet (Prod.swap ⁻¹' S) := measurable_swap hS
  have hswap : volume (Prod.swap ⁻¹' S) = volume S :=
    (Measure.measurePreserving_swap (μ := (volume : Measure Pt))
      (ν := (volume : Measure Pt))).measure_preimage hS.nullMeasurableSet
  rw [← hswap]
  exact null_of_snd_sections hS' fun z => h z

/-- The points at equal distance from `(0, 0)` and `(1, 0)` form a null line. -/
lemma volume_equidist : volume {z : Pt | euclidDist z (0, 0) = euclidDist z (1, 0)} = 0 := by
  refine measure_mono_null (fun z hz => ?_)
    (BHHBounds.Geometry.volume_line_zero (a := 1) (b := 0) (c := 1 / 2) (Or.inl one_ne_zero))
  simp only [mem_ofPred_eq] at hz ⊢
  have h' := congrArg (· ^ 2) hz
  simp only [BHHBounds.euclidDist_sq, sqDist] at h'
  linarith

/-- Circles, with the distance written from the centre. -/
lemma sphere' (a : Pt) (ρ : ℝ) : volume {z : Pt | ρ = euclidDist a z} = 0 := by
  refine measure_mono_null (fun z hz => ?_) (volume_euclidSphere a ρ)
  simp only [mem_ofPred_eq] at hz ⊢
  rw [BHHBounds.euclidDist_symm]
  exact hz.symm

/-- A subset of a circle is null. -/
lemma sphere_sub (c : Pt) (ρ : ℝ) {A : Set Pt} (h : ∀ z ∈ A, euclidDist z c = ρ) :
    volume A = 0 :=
  measure_mono_null (fun z hz => show euclidDist z c = ρ from h z hz) (volume_euclidSphere c ρ)

/-- The set where two distances between measurable points agree is measurable. -/
lemma measurableSet_eq_dist {f g h k : Pt × Pt → Pt} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hk : Measurable k) :
    MeasurableSet {p : Pt × Pt | euclidDist (f p) (g p) = euclidDist (h p) (k p)} :=
  measurableSet_eq_fun (measurable_euclidDist_comp hf hg) (measurable_euclidDist_comp hh hk)

/-- `IpBin` of a bin without upper end. -/
lemma IpBin_none' (p : ℕ) (U Dlo : ℝ) : IpBin p U Dlo none = Ip p U Dlo := by
  simp [IpBin]

/-- `IpBin` of a bin with an upper end. -/
lemma IpBin_some' (p : ℕ) (U Dlo D1 : ℝ) :
    IpBin p U Dlo (some D1) = Ip p U Dlo - Ip p U D1 := by
  simp [IpBin]

/-- The size integral over a bin is nonnegative. -/
lemma IpBin_nonneg' (p : ℕ) {U Dlo : ℝ} (hU : 0 < U) (hlo : 0 ≤ Dlo) (Dhi : Option ℝ)
    (hhi : ∀ D ∈ Dhi, Dlo ≤ D) : 0 ≤ IpBin p U Dlo Dhi := by
  cases Dhi with
  | none => rw [IpBin_none']; exact Ip_nonneg p U hlo
  | some D1 =>
    rw [IpBin_some', sub_nonneg]
    exact Ip_le_of_le_r0 p hU hlo (hhi D1 rfl)

end WP_P7b

open WP_P7b

/-! ## Rotations of configurations -/

/-- The rotation by the angle `0` is the identity. -/
theorem rot_zero_angle (p : Pt) : rot 0 p = p := by
  simp [rot]

/-- Rotations commute with scalings. -/
theorem rot_smul (θ r : ℝ) (p : Pt) : rot θ (r • p) = r • rot θ p := by
  ext <;> simp [rot] <;> ring

/-- `r e_θ` is the rotation by `θ` of `(r, 0)`. -/
theorem smul_rot_one_zero (θ r : ℝ) : r • rot θ (1, 0) = rot θ (r, 0) := by
  ext <;> simp [rot] <;> ring

/-- The four points `0, r e_θ, r R_θ p.1, r R_θ p.2` are the rotation by `θ` of the group
`{o, r e₁, r p.1, r p.2}` of size `r` with the shape `p` (paper:2665). -/
theorem rotScale_config4 (r θ : ℝ) (p : Pt × Pt) :
    ![(0, 0), r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] =
      fun i => rot θ (![(0, 0), (r, 0), r • p.1, r • p.2] i) := by
  funext i
  fin_cases i
  · simp [rot_zero]
  · simp [smul_rot_one_zero]
  · simp [rot_smul]
  · simp [rot_smul]

/-- The points `x_j = D R_ω ξ_j`, `x₃ = D e_ω` of the proof of Proposition 8.30 are the rotation
by `ω` of `D ξ₁, D ξ₂, D e₁`. -/
theorem rotScale_config3 (D ω : ℝ) (ξ : Pt × Pt) :
    ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)] =
      fun j => rot ω (![D • ξ.1, D • ξ.2, (D, 0)] j) := by
  funext j
  fin_cases j
  · simp [rot_smul]
  · simp [rot_smul]
  · simp [smul_rot_one_zero]

/-- The configuration of the origin and three marked points depends measurably on them. -/
theorem measurable_cons_origin :
    Measurable fun v : Fin 3 → Pt => ![(0, 0), v 0, v 1, v 2] := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact measurable_const
  · exact measurable_pi_apply 0
  · exact measurable_pi_apply 1
  · exact measurable_pi_apply 2

/-- The group `{o, r e₁, r p.1, r p.2}` of size `r` with the shape `p` depends measurably on
`(r, p)`. -/
theorem measurable_config4 :
    Measurable fun q : ℝ × (Pt × Pt) => ![(0, 0), (q.1, 0), q.1 • q.2.1, q.1 • q.2.2] := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact measurable_const
  · exact measurable_fst.prodMk measurable_const
  · exact measurable_fst.smul (measurable_fst.comp measurable_snd)
  · exact measurable_fst.smul (measurable_snd.comp measurable_snd)

/-- The points `D ξ₁, D ξ₂, D e₁` depend measurably on `(D, ξ)`. -/
theorem measurable_config3 :
    Measurable fun q : ℝ × (Pt × Pt) => ![q.1 • q.2.1, q.1 • q.2.2, (q.1, 0)] := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact measurable_fst.smul (measurable_fst.comp measurable_snd)
  · exact measurable_fst.smul (measurable_snd.comp measurable_snd)
  · exact measurable_fst.prodMk measurable_const

/-- The points `r e_θ, r R_θ p.1, r R_θ p.2` of Lemma 8.41 depend measurably on `(r, θ, p)`. -/
theorem measurable_config4_rot :
    Measurable fun q : ℝ × ℝ × (Pt × Pt) =>
      ![q.1 • rot q.2.1 (1, 0), q.1 • rot q.2.1 q.2.2.1, q.1 • rot q.2.1 q.2.2.2] := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact measurable_fst.smul (measurable_rot (measurable_fst.comp measurable_snd)
      measurable_const)
  · exact measurable_fst.smul (measurable_rot (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  · exact measurable_fst.smul (measurable_rot (measurable_fst.comp measurable_snd)
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- The points `D R_ω ξ₁, D R_ω ξ₂, D e_ω` of Proposition 8.30 depend measurably on
`(D, ω, ξ)`. -/
theorem measurable_config3_rot :
    Measurable fun q : ℝ × ℝ × (Pt × Pt) =>
      ![q.1 • rot q.2.1 q.2.2.1, q.1 • rot q.2.1 q.2.2.2, q.1 • rot q.2.1 (1, 0)] := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact measurable_fst.smul (measurable_rot (measurable_fst.comp measurable_snd)
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  · exact measurable_fst.smul (measurable_rot (measurable_fst.comp measurable_snd)
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  · exact measurable_fst.smul (measurable_rot (measurable_fst.comp measurable_snd)
      measurable_const)

/-! ## Three marked points: the case `k = 2` of `lintegral_rotScale` -/

/-- Lower integrals over three plane points, split at the first point. -/
theorem lintegral_fin_three (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v, φ v = ∫⁻ u, ∫⁻ p : Pt × Pt, φ ![u, p.1, p.2] := by
  rw [lintegral_fin_three_split 0 φ hφ]
  refine lintegral_congr fun u => ?_
  rw [lintegral_fin_two_prod]
  simp only [insertNth_zero_vec]

/-- Lower integrals over three plane points, split at the last point. -/
theorem lintegral_fin_three_last (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v, φ v = ∫⁻ u, ∫⁻ p : Pt × Pt, φ ![p.1, p.2, u] := by
  rw [lintegral_fin_three_split (Fin.last 2) φ hφ]
  refine lintegral_congr fun u => ?_
  rw [lintegral_fin_two_prod]
  simp only [insertNth_last_vec]

/-- **Rotation and scaling of four plane points in the coordinates of Lemma 8.41**
(`lintegral_rotScale` with `k = 2`): `u = r e_θ`, `v = r R_θ v'`, `z = r R_θ z'`, Jacobian `r⁵`
(paper:2689-2690). -/
theorem lintegral_rotScale_three (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v, φ v = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ p : Pt × Pt,
      ENNReal.ofReal (r ^ 5) * φ ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] := by
  rw [lintegral_rotScale_three_at 0 φ hφ]
  simp only [insertNth_zero_vec]

/-- **Rotation and scaling of four plane points in the coordinates of Proposition 8.30**
(`lintegral_rotScale` with `k = 2`, the rotated point last): `x₃ = D e_ω`, `x_j = D R_ω ξ_j`,
Jacobian `D⁵` (paper:2262-2263). -/
theorem lintegral_rotScale_three_last (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v, φ v = ∫⁻ D in Ioi (0 : ℝ), ∫⁻ ω in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ ξ : Pt × Pt,
      ENNReal.ofReal (D ^ 5) * φ ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)] := by
  rw [lintegral_rotScale_three_at (Fin.last 2) φ hφ]
  simp only [insertNth_last_vec]

/-! ## The sorted groups of the group term (Lemma 8.41) -/

/-- The sorted groups `(0, v 0, v 1, v 2)`: the distance from the origin to `v 0` is strictly
larger than the other five distances (the conditions in the order of `shapeD4`). Every group with
six different distances has exactly four labellings of this form (paper:2683-2687). -/
def sorted4 : Set (Fin 3 → Pt) :=
  {v | euclidDist (v 1) (0, 0) < euclidDist (v 0) (0, 0) ∧
    euclidDist (v 1) (v 0) < euclidDist (v 0) (0, 0) ∧
    euclidDist (v 2) (0, 0) < euclidDist (v 0) (0, 0) ∧
    euclidDist (v 2) (v 0) < euclidDist (v 0) (0, 0) ∧
    euclidDist (v 1) (v 2) < euclidDist (v 0) (0, 0)}

/-- The shapes of the sorted groups: `𝒟₄` (paper:2654) with strict inequalities. -/
def shapeS4 : Set (Pt × Pt) :=
  {p | euclidDist p.1 (0, 0) < 1 ∧ euclidDist p.1 (1, 0) < 1 ∧ euclidDist p.2 (0, 0) < 1 ∧
    euclidDist p.2 (1, 0) < 1 ∧ euclidDist p.1 p.2 < 1}

/-- The sorted groups form a measurable set. -/
theorem measurableSet_sorted4 : MeasurableSet sorted4 := by
  have h0 : Measurable fun v : Fin 3 → Pt => v 0 := measurable_pi_apply 0
  have h1 : Measurable fun v : Fin 3 → Pt => v 1 := measurable_pi_apply 1
  have h2 : Measurable fun v : Fin 3 → Pt => v 2 := measurable_pi_apply 2
  have hr := measurable_euclidDist_comp h0 (measurable_const (a := ((0, 0) : Pt)))
  exact (measurableSet_lt (measurable_euclidDist_comp h1 measurable_const) hr).inter
    ((measurableSet_lt (measurable_euclidDist_comp h1 h0) hr).inter
    ((measurableSet_lt (measurable_euclidDist_comp h2 measurable_const) hr).inter
    ((measurableSet_lt (measurable_euclidDist_comp h2 h0) hr).inter
    (measurableSet_lt (measurable_euclidDist_comp h1 h2) hr))))

/-- The strict shape domain is measurable. -/
theorem measurableSet_shapeS4 : MeasurableSet shapeS4 := by
  have h1 : Measurable fun p : Pt × Pt => p.1 := measurable_fst
  have h2 : Measurable fun p : Pt × Pt => p.2 := measurable_snd
  exact (measurableSet_lt (measurable_euclidDist_comp h1 measurable_const) measurable_const).inter
    ((measurableSet_lt (measurable_euclidDist_comp h1 measurable_const) measurable_const).inter
    ((measurableSet_lt (measurable_euclidDist_comp h2 measurable_const) measurable_const).inter
    ((measurableSet_lt (measurable_euclidDist_comp h2 measurable_const) measurable_const).inter
    (measurableSet_lt (measurable_euclidDist_comp h1 h2) measurable_const))))

/-- The shape domain `𝒟₄` (paper:2654) is measurable. -/
theorem measurableSet_shapeD4 : MeasurableSet shapeD4 := by
  have h1 : Measurable fun p : Pt × Pt => p.1 := measurable_fst
  have h2 : Measurable fun p : Pt × Pt => p.2 := measurable_snd
  exact (measurableSet_le (measurable_euclidDist_comp h1 measurable_const) measurable_const).inter
    ((measurableSet_le (measurable_euclidDist_comp h1 measurable_const) measurable_const).inter
    ((measurableSet_le (measurable_euclidDist_comp h2 measurable_const) measurable_const).inter
    ((measurableSet_le (measurable_euclidDist_comp h2 measurable_const) measurable_const).inter
    (measurableSet_le (measurable_euclidDist_comp h1 h2) measurable_const))))

/-- A group `(0, r e_θ, r R_θ p.1, r R_θ p.2)` with `r > 0` is sorted exactly when its shape `p`
lies in `shapeS4` (paper:2690). -/
theorem rotScale_mem_sorted4 {r : ℝ} (hr : 0 < r) (θ : ℝ) (p : Pt × Pt) :
    ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] ∈ sorted4 ↔ p ∈ shapeS4 := by
  simp only [sorted4, shapeS4, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    euclidDist_rotScale_zero hr.le, euclidDist_rotScale hr.le, euclidDist_one_zero,
    mul_lt_mul_iff_right₀ hr]

/-- The strict shape domain lies in `𝒟₄`. -/
theorem shapeS4_subset_shapeD4 : shapeS4 ⊆ shapeD4 := fun _ hp =>
  ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le, hp.2.2.2.2.le⟩

/-- Pairs whose first point lies on a circle form a null set. -/
theorem volume_fst_euclidSphere (a : Pt) (ρ : ℝ) :
    volume {p : Pt × Pt | euclidDist p.1 a = ρ} = 0 :=
  null_fst (volume_euclidSphere a ρ)

/-- Pairs whose second point lies on a circle form a null set. -/
theorem volume_snd_euclidSphere (a : Pt) (ρ : ℝ) :
    volume {p : Pt × Pt | euclidDist p.2 a = ρ} = 0 :=
  null_snd (volume_euclidSphere a ρ)

/-- Pairs of points at a given distance form a null set. -/
theorem volume_euclidDist_pair_eq (ρ : ℝ) :
    volume {p : Pt × Pt | euclidDist p.1 p.2 = ρ} = 0 := by
  refine null_of_snd_sections (measurableSet_eq_fun
    (measurable_euclidDist_comp measurable_fst measurable_snd) measurable_const) fun x => ?_
  refine sphere_sub x ρ fun z hz => ?_
  simp only [mem_ofPred_eq] at hz
  rw [BHHBounds.euclidDist_symm]
  exact hz

/-- **`𝒟₄` up to a null set**: the frozen `shapeD4` differs from the shapes `shapeS4` of the
sorted groups in the five circles where one of the five distances is `1`. -/
theorem shapeS4_ae_eq_shapeD4 : (shapeS4 : Set (Pt × Pt)) =ᵐ[volume] shapeD4 := by
  rw [ae_eq_set, sdiff_eq_empty.mpr shapeS4_subset_shapeD4, measure_empty]
  refine ⟨rfl, measure_mono_null (t := {p : Pt × Pt | euclidDist p.1 (0, 0) = 1} ∪
    {p : Pt × Pt | euclidDist p.1 (1, 0) = 1} ∪ {p : Pt × Pt | euclidDist p.2 (0, 0) = 1} ∪
    {p : Pt × Pt | euclidDist p.2 (1, 0) = 1} ∪ {p : Pt × Pt | euclidDist p.1 p.2 = 1}) ?_ ?_⟩
  · rintro p ⟨⟨h1, h2, h3, h4, h5⟩, hnot⟩
    simp only [shapeS4, mem_ofPred_eq, not_and] at hnot
    simp only [mem_union, mem_ofPred_eq]
    rcases eq_or_lt_of_le h1 with h1' | h1'
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1')))
    rcases eq_or_lt_of_le h2 with h2' | h2'
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2')))
    rcases eq_or_lt_of_le h3 with h3' | h3'
    · exact Or.inl (Or.inl (Or.inr h3'))
    rcases eq_or_lt_of_le h4 with h4' | h4'
    · exact Or.inl (Or.inr h4')
    rcases eq_or_lt_of_le h5 with h5' | h5'
    · exact Or.inr h5'
    exact absurd h5' (hnot h1' h2' h3' h4')
  · exact measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (volume_fst_euclidSphere _ _) (volume_fst_euclidSphere _ _))
      (volume_snd_euclidSphere _ _)) (volume_snd_euclidSphere _ _)) (volume_euclidDist_pair_eq _)

/-- **The sorted groups in size, angle and shape** (Lemma 8.41 before the integration over the
angle): `v 0 = r e_θ`, `v j = r R_θ p_j`, Jacobian `r⁵`, the shape `p` in `𝒟₄`. -/
theorem setLIntegral_sorted4 (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v in sorted4, φ v = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ p in shapeD4,
        ENNReal.ofReal (r ^ 5) * φ ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] := by
  rw [← lintegral_indicator measurableSet_sorted4,
    lintegral_rotScale_three _ (hφ.indicator measurableSet_sorted4)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => lintegral_congr fun θ => ?_
  rw [← setLIntegral_congr shapeS4_ae_eq_shapeD4, ← lintegral_indicator measurableSet_shapeS4]
  refine lintegral_congr fun p => ?_
  by_cases hp : p ∈ shapeS4
  · rw [indicator_of_mem ((rotScale_mem_sorted4 hr θ p).mpr hp), indicator_of_mem hp]
  · rw [indicator_of_notMem (mt (rotScale_mem_sorted4 hr θ p).mp hp), indicator_of_notMem hp,
      mul_zero]

/-- **The sorted groups for a rotation-invariant integrand**: the angle gives the factor `2π`, and
the group of size `r` with the shape `p` is `{o, r e₁, r p.1, r p.2}`. -/
theorem setLIntegral_sorted4_rot (Φ : (Fin 4 → Pt) → ℝ≥0∞) (hΦ : Measurable Φ)
    (hrot : ∀ (θ : ℝ) (y : Fin 4 → Pt), Φ (fun i => rot θ (y i)) = Φ y) :
    ∫⁻ v in sorted4, Φ ![(0, 0), v 0, v 1, v 2] = ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ p in shapeD4, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 5) * Φ ![(0, 0), (r, 0), r • p.1, r • p.2] := by
  rw [setLIntegral_sorted4 (fun v => Φ ![(0, 0), v 0, v 1, v 2])
    (hΦ.comp measurable_cons_origin)]
  have step : ∀ r : ℝ, (∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ p in shapeD4,
      ENNReal.ofReal (r ^ 5) * Φ ![(0, 0), ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] 0,
        ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] 1,
        ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] 2]) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in shapeD4,
        ENNReal.ofReal (r ^ 5) * Φ ![(0, 0), (r, 0), r • p.1, r • p.2] := by
    intro r
    have hin : ∀ θ : ℝ, (∫⁻ p in shapeD4,
        ENNReal.ofReal (r ^ 5) * Φ ![(0, 0), ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] 0,
          ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] 1,
          ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] 2]) =
        ∫⁻ p in shapeD4, ENNReal.ofReal (r ^ 5) * Φ ![(0, 0), (r, 0), r • p.1, r • p.2] := by
      intro θ
      refine lintegral_congr fun p => ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [rotScale_config4, hrot]
    rw [lintegral_congr hin, setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
  rw [lintegral_congr step, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap]
  exact ((ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 5).comp measurable_fst)).mul
    (hΦ.comp measurable_config4)).aemeasurable

/-- **Lemma 8.41 (`lem:shape4`) in the sorted form**: with the factor `1/4` of the four
labellings of a group whose pair `{o, v 0}` is the longest, a rotation-invariant function of the
group has the integral `(π/2) ∫_{𝒟₄} ∫_0^∞ r⁵ Φ(o, r e₁, r p.1, r p.2) dr dp`, the factor of
(8.29) and of `W_def`. -/
theorem lintegral_sorted4_shape (Φ : (Fin 4 → Pt) → ℝ≥0∞) (hΦ : Measurable Φ)
    (hrot : ∀ (θ : ℝ) (y : Fin 4 → Pt), Φ (fun i => rot θ (y i)) = Φ y) :
    ENNReal.ofReal (1 / 4) * ∫⁻ v in sorted4, Φ ![(0, 0), v 0, v 1, v 2] =
      ENNReal.ofReal (Real.pi / 2) * ∫⁻ p in shapeD4, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 5) * Φ ![(0, 0), (r, 0), r • p.1, r • p.2] := by
  rw [setLIntegral_sorted4_rot Φ hΦ hrot, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 2
  ring

/-- **A lower bound by an angle-free minorant** of the integral over the sorted groups, in the
order size, then shape. The minorant `g` needs no measurability, and it is needed only on the
strictly sorted shapes `shapeS4`, where the groups are sorted. -/
theorem le_setLIntegral_sorted4 (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ)
    (g : Pt × Pt → ℝ → ℝ≥0∞)
    (hg : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, ∀ p ∈ shapeS4,
      g p r ≤ φ ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2]) :
    ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ r in Ioi (0 : ℝ), ∫⁻ p in shapeD4, ENNReal.ofReal (r ^ 5) * g p r ≤
      ∫⁻ v in sorted4, φ v := by
  rw [setLIntegral_sorted4 φ hφ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
  calc ENNReal.ofReal (2 * Real.pi) * ∫⁻ p in shapeD4, ENNReal.ofReal (r ^ 5) * g p r
      = ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ p in shapeS4, ENNReal.ofReal (r ^ 5) * g p r := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
          setLIntegral_congr shapeS4_ae_eq_shapeD4]
    _ ≤ ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ p in shapeS4,
          ENNReal.ofReal (r ^ 5) * φ ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2] := by
        refine lintegral_mono fun θ => setLIntegral_mono' measurableSet_shapeS4 fun p hp => ?_
        gcongr
        exact hg r hr θ p hp
    _ = _ := lintegral_congr fun θ => setLIntegral_congr shapeS4_ae_eq_shapeD4

/-- **A lower bound by an angle-free minorant, shape first**: the order of `W_def` (the shape
outside, the size inside). The minorant `g` needs no measurability, and it is needed only on
`shapeS4`. -/
theorem le_setLIntegral_sorted4_shape (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ)
    (g : Pt × Pt → ℝ → ℝ≥0∞)
    (hg : ∀ p ∈ shapeS4, ∀ θ : ℝ, ∀ r : ℝ, 0 < r →
      g p r ≤ φ ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2]) :
    ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ p in shapeD4, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 5) * g p r ≤
      ∫⁻ v in sorted4, φ v := by
  have hF : Measurable fun q : ℝ × ℝ × (Pt × Pt) => ENNReal.ofReal (q.1 ^ 5) *
      φ ![q.1 • rot q.2.1 (1, 0), q.1 • rot q.2.1 q.2.2.1, q.1 • rot q.2.1 q.2.2.2] :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 5).comp measurable_fst)).mul
      (hφ.comp measurable_config4_rot)
  rw [setLIntegral_sorted4 φ hφ, lintegral_swap3 (fun r θ p => ENNReal.ofReal (r ^ 5) *
    φ ![r • rot θ (1, 0), r • rot θ p.1, r • rot θ p.2]) hF,
    ← setLIntegral_congr shapeS4_ae_eq_shapeD4, ← setLIntegral_congr shapeS4_ae_eq_shapeD4,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_shapeS4 fun p hp => ?_
  calc ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 5) * g p r
      = ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ 5) * g p r := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    _ ≤ _ := by
        refine lintegral_mono fun θ => setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        gcongr
        exact hg p hp θ r hr

/-! ## The three nearest points of the degree term (Proposition 8.30) -/

/-- The labellings `(v 0, v 1, v 2)` of the three nearest points of the origin with `v 2` strictly
the farthest: the event `|x₁|, |x₂| < |x₃|` of (8.18) (paper:2183-2187); two labellings of each set
of three nearest points with a strict third nearest point lie in it. -/
def farLast3 : Set (Fin 3 → Pt) :=
  {v | euclidDist (v 0) (0, 0) < euclidDist (v 2) (0, 0) ∧
    euclidDist (v 1) (0, 0) < euclidDist (v 2) (0, 0)}

/-- `farLast3` is measurable. -/
theorem measurableSet_farLast3 : MeasurableSet farLast3 := by
  have h0 : Measurable fun v : Fin 3 → Pt => v 0 := measurable_pi_apply 0
  have h1 : Measurable fun v : Fin 3 → Pt => v 1 := measurable_pi_apply 1
  have h2 : Measurable fun v : Fin 3 → Pt => v 2 := measurable_pi_apply 2
  have hr := measurable_euclidDist_comp h2 (measurable_const (a := ((0, 0) : Pt)))
  exact (measurableSet_lt (measurable_euclidDist_comp h0 measurable_const) hr).inter
    (measurableSet_lt (measurable_euclidDist_comp h1 measurable_const) hr)

/-- The shapes `(ξ₁, ξ₂)` of `farLast3`: both points in the open unit disk. -/
def ballPair : Set (Pt × Pt) :=
  {ξ | euclidDist ξ.1 (0, 0) < 1 ∧ euclidDist ξ.2 (0, 0) < 1}

/-- `ballPair` is measurable. -/
theorem measurableSet_ballPair : MeasurableSet ballPair :=
  (measurableSet_lt (measurable_euclidDist_comp measurable_fst measurable_const)
    measurable_const).inter
    (measurableSet_lt (measurable_euclidDist_comp measurable_snd measurable_const)
      measurable_const)

/-- The points `D R_ω ξ₁, D R_ω ξ₂, D e_ω` with `D > 0` lie in `farLast3` exactly when `ξ₁, ξ₂`
lie in the open unit disk. -/
theorem rotScale_mem_farLast3 {D : ℝ} (hD : 0 < D) (ω : ℝ) (ξ : Pt × Pt) :
    ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)] ∈ farLast3 ↔ ξ ∈ ballPair := by
  simp only [farLast3, ballPair, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    euclidDist_rotScale_zero hD.le, euclidDist_one_zero, mul_lt_mul_iff_right₀ hD]

/-- The open disk is the closed disk `cdisk` up to the null circle. -/
theorem ball_ae_eq_cdisk (a : Pt) (ρ : ℝ) :
    {z : Pt | euclidDist z a < ρ} =ᵐ[volume] cdisk a ρ := by
  have hsub : {z : Pt | euclidDist z a < ρ} ⊆ cdisk a ρ := fun z hz =>
    show euclidDist z a ≤ ρ from le_of_lt hz
  rw [ae_eq_set, sdiff_eq_empty.mpr hsub, measure_empty]
  refine ⟨rfl, measure_mono_null (fun z hz => ?_) (volume_euclidSphere a ρ)⟩
  simp only [cdisk, Set.mem_sdiff, mem_ofPred_eq, not_lt] at hz
  exact le_antisymm hz.1 hz.2

/-- The shapes `ballPair` of `farLast3` are the pairs of points of the closed unit disk of `MCell`
up to a null set. -/
theorem ballPair_ae_eq_cdisk :
    (ballPair : Set (Pt × Pt)) =ᵐ[volume] cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1 := by
  have hsub : ballPair ⊆ cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1 := fun ξ hξ =>
    ⟨show euclidDist ξ.1 (0, 0) ≤ 1 from hξ.1.le, show euclidDist ξ.2 (0, 0) ≤ 1 from hξ.2.le⟩
  rw [ae_eq_set, sdiff_eq_empty.mpr hsub, measure_empty]
  refine ⟨rfl, measure_mono_null (t := {p : Pt × Pt | euclidDist p.1 (0, 0) = 1} ∪
    {p : Pt × Pt | euclidDist p.2 (0, 0) = 1}) (fun ξ hξ => ?_)
    (measure_union_null (volume_fst_euclidSphere _ _) (volume_snd_euclidSphere _ _))⟩
  simp only [Set.mem_sdiff, mem_prod, cdisk, ballPair, mem_ofPred_eq, not_and, not_lt] at hξ
  simp only [mem_union, mem_ofPred_eq]
  rcases eq_or_lt_of_le hξ.1.1 with h1 | h1
  · exact Or.inl h1
  rcases eq_or_lt_of_le hξ.1.2 with h2 | h2
  · exact Or.inr h2
  exact absurd (hξ.2 h1) (not_le.mpr h2)

/-- **The three nearest points in the coordinates of Proposition 8.30** (before the integration
over the angle): `x₃ = D e_ω`, `x_j = D R_ω ξ_j`, Jacobian `D⁵`, the shapes `ξ_j` in the closed
unit disk (paper:2262-2263). -/
theorem setLIntegral_farLast3 (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ v in farLast3, φ v = ∫⁻ D in Ioi (0 : ℝ), ∫⁻ ω in Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1,
        ENNReal.ofReal (D ^ 5) * φ ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)] := by
  rw [← lintegral_indicator measurableSet_farLast3,
    lintegral_rotScale_three_last _ (hφ.indicator measurableSet_farLast3)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun D hD => lintegral_congr fun ω => ?_
  rw [← setLIntegral_congr ballPair_ae_eq_cdisk, ← lintegral_indicator measurableSet_ballPair]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ ballPair
  · rw [indicator_of_mem ((rotScale_mem_farLast3 hD ω ξ).mpr hξ), indicator_of_mem hξ]
  · rw [indicator_of_notMem (mt (rotScale_mem_farLast3 hD ω ξ).mp hξ), indicator_of_notMem hξ,
      mul_zero]

/-- **The three nearest points for a rotation-invariant integrand**: the angle gives the factor
`2π`, with `x₃ = D e₁` and `x_j = D ξ_j` (paper:2262-2265). -/
theorem setLIntegral_farLast3_rot (Φ : (Fin 3 → Pt) → ℝ≥0∞) (hΦ : Measurable Φ)
    (hrot : ∀ (ω : ℝ) (v : Fin 3 → Pt), Φ (fun j => rot ω (v j)) = Φ v) :
    ∫⁻ v in farLast3, Φ v = ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ D in Ioi (0 : ℝ),
        ENNReal.ofReal (D ^ 5) * Φ ![D • ξ.1, D • ξ.2, (D, 0)] := by
  rw [setLIntegral_farLast3 _ hΦ]
  have step : ∀ D : ℝ, (∫⁻ ω in Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1,
        ENNReal.ofReal (D ^ 5) * Φ ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)]) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1,
        ENNReal.ofReal (D ^ 5) * Φ ![D • ξ.1, D • ξ.2, (D, 0)] := by
    intro D
    have hin : ∀ ω : ℝ, (∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1,
        ENNReal.ofReal (D ^ 5) * Φ ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)]) =
        ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1,
          ENNReal.ofReal (D ^ 5) * Φ ![D • ξ.1, D • ξ.2, (D, 0)] := by
      intro ω
      refine lintegral_congr fun ξ => ?_
      rw [rotScale_config3, hrot]
    rw [lintegral_congr hin, setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
  rw [lintegral_congr step, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap]
  exact ((ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 5).comp measurable_fst)).mul
    (hΦ.comp measurable_config3)).aemeasurable

/-- **The step of Proposition 8.30 before the level**: with the factor `1/2` of the two
labellings of the three nearest points (8.18), a rotation-invariant function of the three points
has the integral `π ∫∫_{B(o,1)²} ∫_0^∞ D⁵ Φ(D ξ₁, D ξ₂, D e₁) dD dξ` (paper:2264-2266). -/
theorem lintegral_farLast3_shape (Φ : (Fin 3 → Pt) → ℝ≥0∞) (hΦ : Measurable Φ)
    (hrot : ∀ (ω : ℝ) (v : Fin 3 → Pt), Φ (fun j => rot ω (v j)) = Φ v) :
    ENNReal.ofReal (1 / 2) * ∫⁻ v in farLast3, Φ v =
      ENNReal.ofReal Real.pi * ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ D in Ioi (0 : ℝ),
        ENNReal.ofReal (D ^ 5) * Φ ![D • ξ.1, D • ξ.2, (D, 0)] := by
  rw [setLIntegral_farLast3_rot Φ hΦ hrot, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  congr 2
  ring

/-- **A lower bound by an angle-free minorant** of the integral over `farLast3`, in the order
size, then shape. The minorant `g` needs no measurability, and it is needed only for shapes in the
open unit disk, where the points lie in `farLast3`. -/
theorem le_setLIntegral_farLast3 (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ)
    (g : Pt × Pt → ℝ → ℝ≥0∞)
    (hg : ∀ D : ℝ, 0 < D → ∀ ω : ℝ, ∀ ξ : Pt × Pt, euclidDist ξ.1 (0, 0) < 1 →
      euclidDist ξ.2 (0, 0) < 1 →
        g ξ D ≤ φ ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)]) :
    ENNReal.ofReal (2 * Real.pi) * ∫⁻ D in Ioi (0 : ℝ),
        ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ENNReal.ofReal (D ^ 5) * g ξ D ≤
      ∫⁻ v in farLast3, φ v := by
  rw [setLIntegral_farLast3 φ hφ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun D hD => ?_
  calc ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ENNReal.ofReal (D ^ 5) * g ξ D
      = ∫⁻ ω in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ ξ in ballPair,
          ENNReal.ofReal (D ^ 5) * g ξ D := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm,
          setLIntegral_congr ballPair_ae_eq_cdisk]
    _ ≤ ∫⁻ ω in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ ξ in ballPair,
          ENNReal.ofReal (D ^ 5) * φ ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)] := by
        refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_ballPair fun ξ hξ => ?_
        gcongr
        exact hg D hD ω ξ hξ.1 hξ.2
    _ = _ := lintegral_congr fun ω => setLIntegral_congr ballPair_ae_eq_cdisk

/-- **A lower bound by an angle-free minorant, shape first** (the order of (8.23): the shape
outside, the size inside). The minorant `g` needs no measurability, and it is needed only for
shapes in the open unit disk. -/
theorem le_setLIntegral_farLast3_shape (φ : (Fin 3 → Pt) → ℝ≥0∞) (hφ : Measurable φ)
    (g : Pt × Pt → ℝ → ℝ≥0∞)
    (hg : ∀ ξ : Pt × Pt, euclidDist ξ.1 (0, 0) < 1 → euclidDist ξ.2 (0, 0) < 1 →
      ∀ ω : ℝ, ∀ D : ℝ, 0 < D →
        g ξ D ≤ φ ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)]) :
    ENNReal.ofReal (2 * Real.pi) * ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1,
        ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal (D ^ 5) * g ξ D ≤
      ∫⁻ v in farLast3, φ v := by
  have hF : Measurable fun q : ℝ × ℝ × (Pt × Pt) => ENNReal.ofReal (q.1 ^ 5) *
      φ ![q.1 • rot q.2.1 q.2.2.1, q.1 • rot q.2.1 q.2.2.2, q.1 • rot q.2.1 (1, 0)] :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 5).comp measurable_fst)).mul
      (hφ.comp measurable_config3_rot)
  rw [setLIntegral_farLast3 φ hφ, lintegral_swap3 (fun D ω ξ => ENNReal.ofReal (D ^ 5) *
    φ ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)]) hF,
    ← setLIntegral_congr ballPair_ae_eq_cdisk, ← setLIntegral_congr ballPair_ae_eq_cdisk,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_ballPair fun ξ hξ => ?_
  calc ENNReal.ofReal (2 * Real.pi) * ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal (D ^ 5) * g ξ D
      = ∫⁻ ω in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ D in Ioi (0 : ℝ),
          ENNReal.ofReal (D ^ 5) * g ξ D := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]
    _ ≤ _ := by
        refine lintegral_mono fun ω => setLIntegral_mono' measurableSet_Ioi fun D hD => ?_
        gcongr
        exact hg ξ hξ.1 hξ.2 ω D hD

/-- **Proposition 8.30 (`prop:Mformula`), (8.21), as a lower bound**: for a function `Φ v s` of
the three points and the level `s` of the layer-cake formula, the factor `1/4` (the two
labellings of (8.18) and `E[M] = (1/2) ∫ P(2M > s) ds`), the coordinates `x₃ = D e_ω`,
`x_j = D R_ω ξ_j` and the level `s = 2κDη` give `(πκ/2) ∫∫ dξ ∫ dη ∫ 2D⁶ g dD` for every
angle-free minorant `g` of `Φ`; the coordinates `(ξ, η, D)` are those of `MCell.region`. The
minorant needs no measurability, so it may use data chosen per point, and it is needed only for
shapes in the open unit disk. -/
theorem le_lintegral_farLast3_level {κ : ℝ} (hκ : 0 < κ) (Φ : (Fin 3 → Pt) → ℝ → ℝ≥0∞)
    (hΦ : Measurable (Function.uncurry Φ)) (g : Pt × Pt → ℝ → ℝ → ℝ≥0∞)
    (hg : ∀ ξ : Pt × Pt, euclidDist ξ.1 (0, 0) < 1 → euclidDist ξ.2 (0, 0) < 1 →
      ∀ η : ℝ, 0 < η → ∀ D : ℝ, 0 < D → ∀ ω : ℝ,
        g ξ η D ≤ Φ ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)] (2 * κ * D * η)) :
    ENNReal.ofReal (Real.pi * κ / 2) * ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1,
        ∫⁻ η in Ioi (0 : ℝ), ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal (2 * D ^ 6) * g ξ η D ≤
      ENNReal.ofReal (1 / 4) * ∫⁻ v in farLast3, ∫⁻ s in Ioi (0 : ℝ), Φ v s := by
  set φ : (Fin 3 → Pt) → ℝ≥0∞ := fun v => ∫⁻ s in Ioi (0 : ℝ), Φ v s with hφdef
  have hφ : Measurable φ := hΦ.lintegral_prod_right'
  set c : ℝ → ℝ → Pt × Pt → (Fin 3 → Pt) := fun D ω ξ =>
    ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)] with hc
  have hcm : Measurable fun q : ℝ × ℝ × (Pt × Pt) => c q.1 q.2.1 q.2.2 := measurable_config3_rot
  set F : ℝ → ℝ → Pt × Pt → ℝ≥0∞ := fun D ω ξ => ENNReal.ofReal (D ^ 5) * φ (c D ω ξ) with hF
  have hFm : Measurable fun q : ℝ × ℝ × (Pt × Pt) => F q.1 q.2.1 q.2.2 :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 5).comp measurable_fst)).mul
      (hφ.comp hcm)
  rw [setLIntegral_farLast3 φ hφ]
  change ENNReal.ofReal (Real.pi * κ / 2) * _ ≤ ENNReal.ofReal (1 / 4) *
    ∫⁻ D in Ioi (0 : ℝ), ∫⁻ ω in Ioo (0 : ℝ) (2 * Real.pi),
      ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, F D ω ξ
  rw [lintegral_swap3 F hFm, ← setLIntegral_congr ballPair_ae_eq_cdisk,
    ← setLIntegral_congr ballPair_ae_eq_cdisk]
  set G : Pt × Pt → ℝ≥0∞ := fun ξ =>
    ∫⁻ η in Ioi (0 : ℝ), ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal (2 * D ^ 6) * g ξ η D with hG
  have step : ∀ ξ ∈ ballPair, ∀ ω : ℝ,
      ENNReal.ofReal κ * G ξ ≤ ∫⁻ D in Ioi (0 : ℝ), F D ω ξ := by
    intro ξ hξ ω
    have hH : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (2 * κ * q.1 ^ 6) *
        Φ (c q.1 ω ξ) (2 * κ * q.1 * q.2) := by
      refine (ENNReal.measurable_ofReal.comp (by fun_prop)).mul ?_
      exact hΦ.comp ((hcm.comp (measurable_fst.prodMk
        (measurable_const.prodMk measurable_const))).prodMk (by fun_prop))
    have hF' : ∀ D ∈ Ioi (0 : ℝ), F D ω ξ = ∫⁻ η in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * κ * D ^ 6) * Φ (c D ω ξ) (2 * κ * D * η) := by
      intro D hD
      have hD0 : 0 < D := hD
      have ha : 0 < 2 * κ * D := by positivity
      have haff := lintegral_Ioi_affine ha 0 (fun s => Φ (c D ω ξ) s)
      simp only [neg_zero, zero_div, add_zero] at haff
      simp only [hF, hφdef]
      rw [haff, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      funext η
      congr 2
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hF', lintegral_lintegral_swap hH.aemeasurable,
      hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun η hη => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun D hD => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hκ.le]
    have h2 : κ * (2 * D ^ 6) = 2 * κ * D ^ 6 := by ring
    rw [h2]
    gcongr
    exact hg ξ hξ.1 hξ.2 η hη D hD ω
  have step2 : ∀ ξ ∈ ballPair, ENNReal.ofReal (2 * Real.pi * κ) * G ξ ≤
      ∫⁻ ω in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ D in Ioi (0 : ℝ), F D ω ξ := by
    intro ξ hξ
    calc ENNReal.ofReal (2 * Real.pi * κ) * G ξ
        = ∫⁻ _ω in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal κ * G ξ := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_mul (by positivity),
            mul_comm]
          ring
      _ ≤ _ := lintegral_mono fun ω => step ξ hξ ω
  calc ENNReal.ofReal (Real.pi * κ / 2) * ∫⁻ ξ in ballPair, G ξ
      = ENNReal.ofReal (1 / 4) * ∫⁻ ξ in ballPair, ENNReal.ofReal (2 * Real.pi * κ) * G ξ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
    _ ≤ _ := by
        gcongr ENNReal.ofReal (1 / 4) * ?_
        exact setLIntegral_mono' measurableSet_ballPair step2

/-! ## The size bins of `MCell` -/

/-- A bin without upper end is the half-line `(D_lo, ∞)`. -/
theorem setOf_bin_none (Dlo : ℝ) :
    {D : ℝ | Dlo < D ∧ ∀ D' ∈ (none : Option ℝ), D ≤ D'} = Ioi Dlo := by
  ext D
  simp

/-- A bin with the upper end `D₁` is the interval `(D_lo, D₁]`. -/
theorem setOf_bin_some (Dlo D1 : ℝ) :
    {D : ℝ | Dlo < D ∧ ∀ D' ∈ some D1, D ≤ D'} = Ioc Dlo D1 := by
  ext D
  simp

/-- The size component `{D | D_lo < D ≤ D_hi}` of `MCell.region` is measurable. -/
theorem measurableSet_setOf_bin (Dlo : ℝ) (Dhi : Option ℝ) :
    MeasurableSet {D : ℝ | Dlo < D ∧ ∀ D' ∈ Dhi, D ≤ D'} := by
  cases Dhi with
  | none => rw [setOf_bin_none]; exact measurableSet_Ioi
  | some D1 => rw [setOf_bin_some]; exact measurableSet_Ioc

/-- **The size integral over a bin** (paper:2308): `∫_{D_lo}^{D_hi} D^n e^{-D²U} dD` is
`IpBin (n + 1) U D_lo D_hi / 2`, with `D_hi = none` for `∞`. For the terms of `MDisks.Psi`,
`n = 2|m| + 6`. -/
theorem lintegral_IpBin (n : ℕ) {U Dlo : ℝ} (hU : 0 < U) (hlo : 0 ≤ Dlo) (Dhi : Option ℝ)
    (hhi : ∀ D ∈ Dhi, Dlo ≤ D) :
    ∫⁻ D in {D : ℝ | Dlo < D ∧ ∀ D' ∈ Dhi, D ≤ D'},
        ENNReal.ofReal (D ^ n * Real.exp (-(D ^ 2 * U))) =
      ENNReal.ofReal (IpBin (n + 1) U Dlo Dhi / 2) := by
  cases Dhi with
  | none => rw [setOf_bin_none, IpBin_none', lintegral_pow_mul_exp_eq_Ip n hU hlo]
  | some D1 =>
    have hD1 : Dlo ≤ D1 := hhi D1 rfl
    rw [setOf_bin_some, IpBin_some']
    have hsplit := lintegral_union (μ := volume)
      (f := fun D : ℝ => ENNReal.ofReal (D ^ n * Real.exp (-(D ^ 2 * U))))
      (measurableSet_Ioi (a := D1))
      (Set.disjoint_left.mpr fun x hx1 hx2 => absurd hx1.2 (not_le.mpr hx2))
      (A := Ioc Dlo D1)
    rw [Ioc_union_Ioi_eq_Ioi hD1, lintegral_pow_mul_exp_eq_Ip n hU hlo,
      lintegral_pow_mul_exp_eq_Ip n hU (hlo.trans hD1)] at hsplit
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsplit.symm, sub_div,
      ENNReal.ofReal_sub _ (div_nonneg (Ip_nonneg _ _ (hlo.trans hD1)) zero_le_two)]

/-- The integrand of the size integrals is integrable on every bin. -/
theorem integrableOn_setOf_bin (n : ℕ) {U : ℝ} (hU : 0 < U) (Dlo : ℝ) (Dhi : Option ℝ) :
    IntegrableOn (fun D : ℝ => D ^ n * Real.exp (-(D ^ 2 * U)))
      {D : ℝ | Dlo < D ∧ ∀ D' ∈ Dhi, D ≤ D'} :=
  (integrable_pow_mul_exp_neg_sq n hU).integrableOn

/-- The size integral over a bin as a Bochner integral. -/
theorem integral_IpBin (n : ℕ) {U Dlo : ℝ} (hU : 0 < U) (hlo : 0 ≤ Dlo) (Dhi : Option ℝ)
    (hhi : ∀ D ∈ Dhi, Dlo ≤ D) :
    ∫ D in {D : ℝ | Dlo < D ∧ ∀ D' ∈ Dhi, D ≤ D'}, D ^ n * Real.exp (-(D ^ 2 * U)) =
      IpBin (n + 1) U Dlo Dhi / 2 := by
  have hnn : 0 ≤ᵐ[volume.restrict {D : ℝ | Dlo < D ∧ ∀ D' ∈ Dhi, D ≤ D'}]
      fun D : ℝ => D ^ n * Real.exp (-(D ^ 2 * U)) := by
    filter_upwards [ae_restrict_mem (measurableSet_setOf_bin Dlo Dhi)] with D hD
    exact mul_nonneg (pow_nonneg (hlo.trans hD.1.le) _) (Real.exp_pos _).le
  have h := ofReal_integral_eq_lintegral_ofReal (integrableOn_setOf_bin n hU Dlo Dhi) hnn
  rw [lintegral_IpBin n hU hlo Dhi hhi] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn)
    (div_nonneg (IpBin_nonneg' _ hU hlo Dhi hhi) zero_le_two)).mp h

/-! ## The frozen four-point objects under rotations and scalings -/

/-- `U₄` (paper:2642-2647) scales with `r²` under `q ↦ r R_θ q`. -/
theorem U4_rotScale {r : ℝ} (hr : 0 < r) (θ : ℝ) (x : Fin 4 → Pt) :
    U4 (fun i => r • rot θ (x i)) = r ^ 2 * U4 x := by
  unfold U4
  have hrad : ∀ i, (Finset.univ.sup' Finset.univ_nonempty fun j =>
      euclidDist (r • rot θ (x i)) (r • rot θ (x j))) =
      r * Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist (x i) (x j) := by
    intro i
    simp only [euclidDist_rotScale hr.le]
    exact (Finset.mul₀_sup' hr.le _ _ _).symm
  simp only [hrad]
  exact area_iUnion_cdisk_rotScale θ hr x _

/-- `U₄` is invariant under rotations. -/
theorem U4_rot (θ : ℝ) (x : Fin 4 → Pt) : U4 (fun i => rot θ (x i)) = U4 x := by
  have h := U4_rotScale one_pos θ x
  simpa using h

/-- `U₄` scales with `r²` under `q ↦ r q`. -/
theorem U4_smul {r : ℝ} (hr : 0 < r) (x : Fin 4 → Pt) :
    U4 (fun i => r • x i) = r ^ 2 * U4 x := by
  have h := U4_rotScale hr 0 x
  simpa [rot_zero_angle] using h

/-- `U₄` of the group of size `r` with the shape `p` is `r² U₄(o, e₁, p.1, p.2)`, the exponent of
`W_def` (paper:2693). -/
theorem U4_config4 {r : ℝ} (hr : 0 < r) (p : Pt × Pt) :
    U4 ![(0, 0), (r, 0), r • p.1, r • p.2] = r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2] := by
  have h : (![(0, 0), (r, 0), r • p.1, r • p.2] : Fin 4 → Pt) =
      fun i => r • ![(0, 0), (1, 0), p.1, p.2] i := by
    funext i
    fin_cases i <;> simp
  rw [h, U4_smul hr]

/-- `U₄` is a measurable function of the four points. -/
theorem measurable_U4 : Measurable U4 := by
  set m : (Fin 4 → Pt) → Fin 4 → ℝ := fun x i =>
    Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist (x i) (x j) with hm
  have hmeas : ∀ i, Measurable fun x : Fin 4 → Pt => m x i := by
    intro i
    have : (fun x : Fin 4 → Pt => m x i) = Finset.univ.sup' Finset.univ_nonempty
        (fun j (x : Fin 4 → Pt) => euclidDist (x i) (x j)) := by
      funext x
      rw [Finset.sup'_apply]
    rw [this]
    refine Finset.measurable_sup' _ fun j _ => ?_
    exact measurable_euclidDist_comp (measurable_pi_apply i) (measurable_pi_apply j)
  set S : Set ((Fin 4 → Pt) × Pt) := {q | ∃ i, euclidDist q.2 (q.1 i) ≤ m q.1 i} with hS
  have hSm : MeasurableSet S := by
    have : S = ⋃ i, {q : (Fin 4 → Pt) × Pt | euclidDist q.2 (q.1 i) ≤ m q.1 i} := by
      ext q
      simp [hS]
    rw [this]
    refine MeasurableSet.iUnion fun i => measurableSet_le ?_ ((hmeas i).comp measurable_fst)
    exact measurable_euclidDist_comp measurable_snd ((measurable_pi_apply i).comp measurable_fst)
  have hsec : ∀ x : Fin 4 → Pt, Prod.mk x ⁻¹' S = ⋃ i, cdisk (x i) (m x i) := by
    intro x
    ext q
    simp [hS, cdisk]
  have h := (measurable_measure_prodMk_left (ν := (volume : Measure Pt)) hSm).ennreal_toReal
  have heq : U4 = fun x => (volume (Prod.mk x ⁻¹' S)).toReal := by
    funext x
    rw [hsec]
    rfl
  rw [heq]
  exact h

/-- The union of `U₄` for a shape contains `B(o, 1)`, so `U₄(o, e₁, p.1, p.2) ≥ π`. -/
theorem pi_le_U4 (p : Pt × Pt) : Real.pi ≤ U4 ![(0, 0), (1, 0), p.1, p.2] := by
  unfold U4
  have hsub : cdisk ((0, 0) : Pt) 1 ⊆ ⋃ i, cdisk (![(0, 0), (1, 0), p.1, p.2] i)
      (Finset.univ.sup' Finset.univ_nonempty fun j =>
        euclidDist (![(0, 0), (1, 0), p.1, p.2] i) (![(0, 0), (1, 0), p.1, p.2] j)) := by
    intro q hq
    refine mem_iUnion.mpr ⟨0, ?_⟩
    simp only [cdisk, mem_ofPred_eq, Matrix.cons_val_zero] at hq ⊢
    refine hq.trans ?_
    have h1 : euclidDist ((0, 0) : Pt) (1, 0) = 1 := by
      rw [BHHBounds.euclidDist_symm]; exact euclidDist_one_zero
    calc (1 : ℝ) = euclidDist (![(0, 0), (1, 0), p.1, p.2] 0)
          (![(0, 0), (1, 0), p.1, p.2] 1) := by simp [h1]
      _ ≤ _ := Finset.le_sup' (fun j => euclidDist (![(0, 0), (1, 0), p.1, p.2] 0)
          (![(0, 0), (1, 0), p.1, p.2] j)) (Finset.mem_univ 1)
  calc Real.pi = area (cdisk ((0, 0) : Pt) 1) := by rw [area_cdisk _ zero_le_one]; ring
    _ ≤ _ := ENNReal.toReal_mono (volume_iUnion_cdisk_ne_top _ _) (measure_mono hsub)

/-- `χ₄` depends on the four points only through their six distances. -/
theorem chi4_congr {κ c : ℝ} {x y : Fin 4 → Pt}
    (h : ∀ i j, euclidDist (x i) (x j) = euclidDist (y i) (y j)) :
    chi4 κ c x = chi4 κ c y := by
  have hd : (fun i j => euclidDist (x i) (x j)) = fun i j => euclidDist (y i) (y j) :=
    funext fun i => funext fun j => h i j
  simp only [chi4]
  rw [hd]

/-- `χ₄` is invariant under rotations (paper:2683). -/
theorem chi4_rot (κ c θ : ℝ) (x : Fin 4 → Pt) :
    chi4 κ c (fun i => rot θ (x i)) = chi4 κ c x :=
  chi4_congr fun i j => euclidDist_rot θ (x i) (x j)

/-- `Distinct6` depends on the four points only through their six distances. -/
theorem distinct6_congr {x y : Fin 4 → Pt}
    (h : ∀ i j, euclidDist (x i) (x j) = euclidDist (y i) (y j)) :
    Distinct6 x ↔ Distinct6 y := by
  simp only [Distinct6, h]

/-- `Distinct6` is invariant under rotations and scalings by `r > 0`. -/
theorem distinct6_rotScale {r : ℝ} (hr : 0 < r) (θ : ℝ) (x : Fin 4 → Pt) :
    Distinct6 (fun i => r • rot θ (x i)) ↔ Distinct6 x := by
  simp only [Distinct6, euclidDist_rotScale hr.le, ne_eq, mul_right_inj' hr.ne']

/-- The group of size `r` with the shape `p` has six different distances exactly when the shape
has. -/
theorem distinct6_config4 {r : ℝ} (hr : 0 < r) (p : Pt × Pt) :
    Distinct6 ![(0, 0), (r, 0), r • p.1, r • p.2] ↔ Distinct6 ![(0, 0), (1, 0), p.1, p.2] := by
  have h : (![(0, 0), (r, 0), r • p.1, r • p.2] : Fin 4 → Pt) =
      fun i => r • rot 0 (![(0, 0), (1, 0), p.1, p.2] i) := by
    funext i
    fin_cases i <;> simp [rot_zero_angle]
  rw [h, distinct6_rotScale hr]

/-- The configurations with six different distances form a measurable set. -/
theorem measurableSet_distinct6 : MeasurableSet {x : Fin 4 → Pt | Distinct6 x} := by
  refine measurableSet_setOfPred.2 ?_
  unfold Distinct6
  refine Measurable.forall fun i => Measurable.forall fun j => Measurable.forall fun k =>
    Measurable.forall fun l => ?_
  refine measurable_const.imp (measurable_const.imp (measurable_const.imp ?_))
  exact (measurableSet_setOfPred.1 (measurableSet_eq_fun
    (measurable_euclidDist_comp (measurable_pi_apply i) (measurable_pi_apply j))
    (measurable_euclidDist_comp (measurable_pi_apply k) (measurable_pi_apply l)))).not

/-- **The ties of the group term are null**: almost every shape `p` has six different distances
in `{o, e₁, p.1, p.2}`. Of the fifteen equations between two distances, each is a circle or a
line in one point for the other fixed (verify_math.md Section 5.2); `volume_not_distinct6` of
`Limit/GroupFacts` is `ae_iff.mp ae_distinct6_shape`. -/
theorem ae_distinct6_shape : ∀ᵐ p : Pt × Pt, Distinct6 ![(0, 0), (1, 0), p.1, p.2] := by
  rw [ae_iff]
  refine measure_mono_null (t := {p : Pt × Pt | euclidDist ((0, 0) : Pt) (1, 0) =
      euclidDist ((0, 0) : Pt) p.1} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) (1, 0) = euclidDist ((0, 0) : Pt) p.2} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) (1, 0) = euclidDist ((1, 0) : Pt) p.1} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) (1, 0) = euclidDist ((1, 0) : Pt) p.2} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) (1, 0) = euclidDist p.1 p.2} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) p.1 = euclidDist ((0, 0) : Pt) p.2} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) p.1 = euclidDist ((1, 0) : Pt) p.1} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) p.1 = euclidDist ((1, 0) : Pt) p.2} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) p.1 = euclidDist p.1 p.2} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) p.2 = euclidDist ((1, 0) : Pt) p.1} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) p.2 = euclidDist ((1, 0) : Pt) p.2} ∪
    {p : Pt × Pt | euclidDist ((0, 0) : Pt) p.2 = euclidDist p.1 p.2} ∪
    {p : Pt × Pt | euclidDist ((1, 0) : Pt) p.1 = euclidDist ((1, 0) : Pt) p.2} ∪
    {p : Pt × Pt | euclidDist ((1, 0) : Pt) p.1 = euclidDist p.1 p.2} ∪
    {p : Pt × Pt | euclidDist ((1, 0) : Pt) p.2 = euclidDist p.1 p.2}) ?_ ?_
  · intro p hp
    simp only [mem_ofPred_eq, Distinct6, not_forall] at hp
    obtain ⟨i, j, k, l, hij, hkl, hne, heq⟩ := hp
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
    all_goals simp at hij hkl hne heq
    all_goals simp only [mem_union, mem_ofPred_eq, heq, true_or, or_true]
  · have hfst : Measurable fun p : Pt × Pt => p.1 := measurable_fst
    have hsnd : Measurable fun p : Pt × Pt => p.2 := measurable_snd
    have hc : ∀ q : Pt, Measurable fun _ : Pt × Pt => q := fun q => measurable_const
    refine measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (measure_union_null ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_
    · exact null_fst (sphere' (0, 0) _)
    · exact null_snd (sphere' (0, 0) _)
    · exact null_fst (sphere' (1, 0) _)
    · exact null_snd (sphere' (1, 0) _)
    · exact null_of_snd_sections (measurableSet_eq_dist (hc (0, 0)) (hc (1, 0)) hfst hsnd)
        fun x => sphere' x _
    · refine null_of_snd_sections (measurableSet_eq_dist (hc (0, 0)) hfst (hc (0, 0)) hsnd)
        fun x => sphere_sub (0, 0) (euclidDist (0, 0) x) fun z hz => ?_
      simp only [mem_ofPred_eq] at hz
      rw [BHHBounds.euclidDist_symm z]
      exact hz.symm
    · refine null_fst (A := {x : Pt | euclidDist (0, 0) x = euclidDist (1, 0) x})
        (measure_mono_null (fun z hz => ?_) volume_equidist)
      simp only [mem_ofPred_eq] at hz ⊢
      rw [BHHBounds.euclidDist_symm z, BHHBounds.euclidDist_symm z]
      exact hz
    · refine null_of_snd_sections (measurableSet_eq_dist (hc (0, 0)) hfst (hc (1, 0)) hsnd)
        fun x => sphere_sub (1, 0) (euclidDist (0, 0) x) fun z hz => ?_
      simp only [mem_ofPred_eq] at hz
      rw [BHHBounds.euclidDist_symm z]
      exact hz.symm
    · refine null_of_snd_sections (measurableSet_eq_dist (hc (0, 0)) hfst hfst hsnd)
        fun x => sphere_sub x (euclidDist (0, 0) x) fun z hz => ?_
      simp only [mem_ofPred_eq] at hz
      rw [BHHBounds.euclidDist_symm z]
      exact hz.symm
    · refine null_of_snd_sections (measurableSet_eq_dist (hc (0, 0)) hsnd (hc (1, 0)) hfst)
        fun x => sphere_sub (0, 0) (euclidDist (1, 0) x) fun z hz => ?_
      simp only [mem_ofPred_eq] at hz
      rw [BHHBounds.euclidDist_symm z]
      exact hz
    · refine null_snd (A := {z : Pt | euclidDist (0, 0) z = euclidDist (1, 0) z})
        (measure_mono_null (fun z hz => ?_) volume_equidist)
      simp only [mem_ofPred_eq] at hz ⊢
      rw [BHHBounds.euclidDist_symm z, BHHBounds.euclidDist_symm z]
      exact hz
    · refine null_of_fst_sections (measurableSet_eq_dist (hc (0, 0)) hsnd hfst hsnd)
        fun z => sphere_sub z (euclidDist (0, 0) z) fun x hx => ?_
      simp only [mem_ofPred_eq] at hx
      exact hx.symm
    · refine null_of_snd_sections (measurableSet_eq_dist (hc (1, 0)) hfst (hc (1, 0)) hsnd)
        fun x => sphere_sub (1, 0) (euclidDist (1, 0) x) fun z hz => ?_
      simp only [mem_ofPred_eq] at hz
      rw [BHHBounds.euclidDist_symm z]
      exact hz.symm
    · refine null_of_snd_sections (measurableSet_eq_dist (hc (1, 0)) hfst hfst hsnd)
        fun x => sphere_sub x (euclidDist (1, 0) x) fun z hz => ?_
      simp only [mem_ofPred_eq] at hz
      rw [BHHBounds.euclidDist_symm z]
      exact hz.symm
    · refine null_of_fst_sections (measurableSet_eq_dist (hc (1, 0)) hsnd hfst hsnd)
        fun z => sphere_sub z (euclidDist (1, 0) z) fun x hx => ?_
      simp only [mem_ofPred_eq] at hx
      exact hx.symm

end

end TSPConstant
