/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Limit.Gap2
import TSPConstantL2.Overlap.Average
import TSPConstantL2.Overlap.Polar
import TSPConstantL2.Overlap.BoxDiscs
import TSPConstant.OKeefe.Geometry.DiskMeasure

/-!
# The `p₁` average as a finite mixture over the memberships `(a, i)`

Open item 2 of `RECORD_S1_overlap.md` (Lemma O2 of `gap2/overlap/DESIGN_OVERLAP.md`, Section 4.5 of
the proof note), stated against `Gap2.p1Avg`.

* `p1Avg_finite_mixture`: if `h p₁ = H (cl p₁)` for a class map `cl` into a finite type with
  measurable classes, then `p1Avg r₂ h = ∑_j w_j H_j` with `w_j = |B°(o, r₂) ∩ cl⁻¹{j}| / (π r₂²)`.
* `p1Avg_mixture`: the case `cl p₁ = (1{p₁ ∈ X}, (1{p₁ ∈ B₂}, 1{p₁ ∈ B₃}))`, with the weights
  `Pw r₂ X B₂ B₃ a i` (`P(a, i)` of Lemma O2); `Pw_nonneg` and `sum_Pw` (`∑ P(a, i) = 1` for `r₂ > 0`).
  With `H = PhiAI …` this is the left side of `p1_average_le`.
* `p1Avg_le_mixture`: the same with `h ≤ H ∘ cl` on the disc, for an integrable `h`.
* `polarPiece_subset_farSet`, `polarPiece_area_ge'`: the polar pieces of `Overlap/Polar.lean` lie
  in `{x : |p₃| < |x|}` (the region of `Gap2.farTerm`) when `u_q ≥ 0`, and the area bound in the
  `Gap2.nrm` notation.
-/

open MeasureTheory Set
open scoped ENNReal

namespace TSPConstantL2.Overlap

noncomputable section

open BHHBounds (Pt euclidDist)
open TSPConstantL2.Gap2
open Classical

theorem nrm_eq_ed (p : Pt) : nrm p = ed p (0, 0) := rfl

/-- The open disc `{q : |q| < r₂}` of `Gap2.p1Avg`. -/
abbrev D1 (r2 : ℝ) : Set Pt := {q : Pt | nrm q < r2}

theorem measurableSet_D1 (r2 : ℝ) : MeasurableSet (D1 r2) :=
  measurableSet_lt continuous_ed0.measurable measurable_const

theorem volume_D1_ne_top (r2 : ℝ) : volume (D1 r2) ≠ ∞ :=
  volume_ne_top_of_ed_le fun _ hq => le_of_lt hq

/-- The open disc has area `π r₂²`. -/
theorem volume_real_D1 {r2 : ℝ} (hr : 0 < r2) : volume.real (D1 r2) = Real.pi * r2 ^ 2 := by
  have e : D1 r2 = {z : Pt | BHHBounds.sqDist z (0, 0) < r2 ^ 2} := by
    ext q
    simp only [D1, mem_setOf_eq, nrm, euclidDist]
    exact Real.sqrt_lt' hr
  rw [measureReal_def, e, BHHBounds.Geometry.volume_openDisk (0, 0) hr.le,
    ENNReal.toReal_ofReal (by positivity)]

theorem eq_sum_indicator_cl {ι : Type*} [Fintype ι] (cl : Pt → ι) (H : ι → ℝ) :
    (fun p => H (cl p)) = fun p => ∑ j, (cl ⁻¹' {j}).indicator (fun _ => H j) p := by
  funext p
  rw [Finset.sum_eq_single (cl p)]
  · rw [indicator_of_mem (show p ∈ cl ⁻¹' {cl p} from rfl)]
  · intro j _ hj
    exact indicator_of_notMem (fun h => hj (mem_singleton_iff.1 (mem_preimage.1 h)).symm) _
  · intro h; exact absurd (Finset.mem_univ _) h

theorem integrableOn_comp_cl {ι : Type*} [Fintype ι] (r2 : ℝ) (cl : Pt → ι)
    (hcl : ∀ j, MeasurableSet (cl ⁻¹' {j})) (H : ι → ℝ) :
    IntegrableOn (fun p => H (cl p)) (D1 r2) := by
  have : IsFiniteMeasure (volume.restrict (D1 r2)) :=
    isFiniteMeasure_restrict.2 (volume_D1_ne_top r2)
  rw [eq_sum_indicator_cl cl H]
  exact integrable_finsetSum _ fun j _ => (integrable_const (H j)).indicator (hcl j)

/-- **Finite mixture**: `p1Avg r₂ (H ∘ cl) = ∑_j (π r₂²)⁻¹ |D ∩ cl⁻¹{j}| H_j`. -/
theorem p1Avg_finite_mixture {ι : Type*} [Fintype ι] (r2 : ℝ) (cl : Pt → ι)
    (hcl : ∀ j, MeasurableSet (cl ⁻¹' {j})) (H : ι → ℝ) :
    p1Avg r2 (fun p => H (cl p)) =
      ∑ j, (Real.pi * r2 ^ 2)⁻¹ * volume.real (D1 r2 ∩ cl ⁻¹' {j}) * H j := by
  have : IsFiniteMeasure (volume.restrict (D1 r2)) :=
    isFiniteMeasure_restrict.2 (volume_D1_ne_top r2)
  unfold p1Avg
  rw [eq_sum_indicator_cl cl H,
    integral_finsetSum _ fun j _ => (integrable_const (H j)).indicator (hcl j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (hcl j), measureReal_restrict_apply (hcl j), inter_comm,
    smul_eq_mul, mul_assoc]

/-- The cell of the memberships `(a, i)`. -/
def memOf (X B2 B3 : Set Pt) (p : Pt) : Bool × Pat :=
  (decide (p ∈ X), (decide (p ∈ B2), decide (p ∈ B3)))

theorem measurableSet_decide_eq {S : Set Pt} (hS : MeasurableSet S) (b : Bool) :
    MeasurableSet {p : Pt | decide (p ∈ S) = b} := by
  cases b
  · have e : {p : Pt | decide (p ∈ S) = false} = Sᶜ := by ext p; simp
    rw [e]; exact hS.compl
  · have e : {p : Pt | decide (p ∈ S) = true} = S := by ext p; simp
    rw [e]; exact hS

theorem measurableSet_memOf {X B2 B3 : Set Pt} (hX : MeasurableSet X) (hB2 : MeasurableSet B2)
    (hB3 : MeasurableSet B3) (j : Bool × Pat) : MeasurableSet (memOf X B2 B3 ⁻¹' {j}) := by
  have e : memOf X B2 B3 ⁻¹' {j} = {p : Pt | decide (p ∈ X) = j.1} ∩
      ({p : Pt | decide (p ∈ B2) = j.2.1} ∩ {p : Pt | decide (p ∈ B3) = j.2.2}) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, memOf, mem_inter_iff, mem_setOf_eq, Prod.ext_iff]
  rw [e]
  exact (measurableSet_decide_eq hX _).inter
    ((measurableSet_decide_eq hB2 _).inter (measurableSet_decide_eq hB3 _))

/-- The weight `P(a, i) = |{p₁ ∈ B°(o, r₂) : 1{p₁ ∈ X} = a, (1{p₁ ∈ B₂}, 1{p₁ ∈ B₃}) = i}| / (π r₂²)`. -/
def Pw (r2 : ℝ) (X B2 B3 : Set Pt) (a : Bool) (i : Pat) : ℝ :=
  (Real.pi * r2 ^ 2)⁻¹ * volume.real (D1 r2 ∩ memOf X B2 B3 ⁻¹' {(a, i)})

theorem Pw_nonneg (r2 : ℝ) (X B2 B3 : Set Pt) (a : Bool) (i : Pat) : 0 ≤ Pw r2 X B2 B3 a i :=
  mul_nonneg (inv_nonneg.2 (by positivity)) measureReal_nonneg

/-- **Lemma O2, the `p₁` average as a mixture**: if `h p₁` depends on `p₁` only through
`(a, i) = (1{p₁ ∈ X}, (1{p₁ ∈ B₂}, 1{p₁ ∈ B₃}))`, then `p1Avg r₂ h = ∑_{a,i} P(a, i) H(a, i)`. -/
theorem p1Avg_mixture (r2 : ℝ) {X B2 B3 : Set Pt} (hX : MeasurableSet X) (hB2 : MeasurableSet B2)
    (hB3 : MeasurableSet B3) (H : Bool → Pat → ℝ) :
    p1Avg r2 (fun p1 => H (decide (p1 ∈ X)) (decide (p1 ∈ B2), decide (p1 ∈ B3))) =
      ∑ a, ∑ i, Pw r2 X B2 B3 a i * H a i := by
  have h := p1Avg_finite_mixture r2 (memOf X B2 B3) (measurableSet_memOf hX hB2 hB3)
    (fun j => H j.1 j.2)
  simp only [memOf] at h
  rw [h, Fintype.sum_prod_type]
  rfl

/-- `∑_{a,i} P(a, i) = 1` for `r₂ > 0`. -/
theorem sum_Pw {r2 : ℝ} (hr : 0 < r2) {X B2 B3 : Set Pt} (hX : MeasurableSet X)
    (hB2 : MeasurableSet B2) (hB3 : MeasurableSet B3) :
    ∑ a, ∑ i, Pw r2 X B2 B3 a i = 1 := by
  have h := p1Avg_mixture r2 hX hB2 hB3 (fun _ _ => 1)
  simp only [mul_one] at h
  rw [← h]
  unfold p1Avg
  rw [setIntegral_const, smul_eq_mul, mul_one, volume_real_D1 hr]
  exact inv_mul_cancel₀ (by positivity)

/-- **Lemma O2, the bound form**: `h ≤ H(a, i)` on the disc and `h` integrable there give
`p1Avg r₂ h ≤ ∑_{a,i} P(a, i) H(a, i)`. -/
theorem p1Avg_le_mixture (r2 : ℝ) {X B2 B3 : Set Pt} (hX : MeasurableSet X)
    (hB2 : MeasurableSet B2) (hB3 : MeasurableSet B3) (H : Bool → Pat → ℝ) {h : Pt → ℝ}
    (hint : IntegrableOn h (D1 r2))
    (hle : ∀ p1 ∈ D1 r2, h p1 ≤ H (decide (p1 ∈ X)) (decide (p1 ∈ B2), decide (p1 ∈ B3))) :
    p1Avg r2 h ≤ ∑ a, ∑ i, Pw r2 X B2 B3 a i * H a i := by
  rw [← p1Avg_mixture r2 hX hB2 hB3 H]
  unfold p1Avg
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
  exact setIntegral_mono_on hint
    (integrableOn_comp_cl r2 (memOf X B2 B3) (measurableSet_memOf hX hB2 hB3) fun j => H j.1 j.2)
    (measurableSet_D1 r2) hle

/-- The polar pieces with `u_q ≥ 0` lie in the far region `{x : |p₃| < |x|}` of `Gap2.farTerm`. -/
theorem polarPiece_subset_farSet (p3 : Pt) {uq uq1 θ0 θ1 : ℝ} (hu : 0 ≤ uq) :
    polarPiece (nrm p3 + uq) (nrm p3 + uq1) θ0 θ1 ⊆ {x : Pt | nrm p3 < nrm x} :=
  fun _ hx => lt_of_le_of_lt (le_add_of_nonneg_right hu) hx.1

/-- Proposition O8, the area bound in the `Gap2.nrm` notation (`r₃ = |p₃|`). -/
theorem polarPiece_area_ge' (p3 : Pt) {r3lo uq uq1 θ0 θ1 : ℝ} (hr : r3lo ≤ nrm p3)
    (h0 : 0 ≤ r3lo + uq) (hu : uq ≤ uq1) (hθ0 : -Real.pi ≤ θ0) (hθ : θ0 ≤ θ1)
    (hθ1 : θ1 ≤ Real.pi) :
    (θ1 - θ0) * (uq1 - uq) * (r3lo + (uq + uq1) / 2) ≤
      volume.real (polarPiece (nrm p3 + uq) (nrm p3 + uq1) θ0 θ1) :=
  polarPiece_area_ge hr h0 hu hθ0 hθ hθ1

/-! ### The shares `f_i = P(1, i)` and their bounds `f_i^± ` (proof note Section 4.8) -/

/-- The true pattern region `H_i = {p : (1{p ∈ B₂}, 1{p ∈ B₃}) = i}`. -/
def patReg (B2 B3 : Set Pt) (i : Pat) : Set Pt :=
  {p | decide (p ∈ B2) = i.1 ∧ decide (p ∈ B3) = i.2}

/-- `H_i^in`: `B₂^in ∩ B₃^in`, `B₂^in \ B₃^out`, `B₃^in \ B₂^out`, `(B₂^out ∪ B₃^out)ᶜ`. -/
def patIn (B2in B2out B3in B3out : Set Pt) : Pat → Set Pt
  | (true, true) => B2in ∩ B3in
  | (true, false) => B2in \ B3out
  | (false, true) => B3in \ B2out
  | (false, false) => (B2out ∪ B3out)ᶜ

/-- `H_i^out`: `B₂^out ∩ B₃^out`, `B₂^out \ B₃^in`, `B₃^out \ B₂^in`, `(B₂^in ∪ B₃^in)ᶜ`. -/
def patOut (B2in B2out B3in B3out : Set Pt) : Pat → Set Pt
  | (true, true) => B2out ∩ B3out
  | (true, false) => B2out \ B3in
  | (false, true) => B3out \ B2in
  | (false, false) => (B2in ∪ B3in)ᶜ

section PatBounds

variable {B2in B2 B2out B3in B3 B3out : Set Pt} (h2 : B2in ⊆ B2) (h2' : B2 ⊆ B2out)
  (h3 : B3in ⊆ B3) (h3' : B3 ⊆ B3out)
include h2 h2' h3 h3'

theorem patIn_subset : ∀ i, patIn B2in B2out B3in B3out i ⊆ patReg B2 B3 i := by
  rintro ⟨_ | _, _ | _⟩ p hp <;>
    simp only [patIn, patReg, mem_setOf_eq, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_union,
      not_or, decide_eq_true_eq, decide_eq_false_iff_not] at hp ⊢
  · exact ⟨fun h => hp.1 (h2' h), fun h => hp.2 (h3' h)⟩
  · exact ⟨fun h => hp.2 (h2' h), h3 hp.1⟩
  · exact ⟨h2 hp.1, fun h => hp.2 (h3' h)⟩
  · exact ⟨h2 hp.1, h3 hp.2⟩

theorem patReg_subset : ∀ i, patReg B2 B3 i ⊆ patOut B2in B2out B3in B3out i := by
  rintro ⟨_ | _, _ | _⟩ p hp <;>
    simp only [patOut, patReg, mem_setOf_eq, mem_inter_iff, mem_sdiff, mem_compl_iff, mem_union,
      not_or, decide_eq_true_eq, decide_eq_false_iff_not] at hp ⊢
  · exact ⟨fun h => hp.1 (h2 h), fun h => hp.2 (h3 h)⟩
  · exact ⟨h3' hp.2, fun h => hp.1 (h2 h)⟩
  · exact ⟨h2' hp.1, fun h => hp.2 (h3 h)⟩
  · exact ⟨h2' hp.1, h3' hp.2⟩

omit h2 h2' h3 h3' in
theorem memOf_true_preimage (X : Set Pt) (i : Pat) :
    memOf X B2 B3 ⁻¹' {(true, i)} = X ∩ patReg B2 B3 i := by
  ext p
  simp only [mem_preimage, mem_singleton_iff, memOf, Prod.ext_iff, mem_inter_iff, patReg,
    mem_setOf_eq, decide_eq_true_eq]

/-- **The bounds `f_i^- ≤ f_i ≤ f_i^+`** (proof note Section 4.8): with `X_s ⊆ X ⊆ X_e`,
`B_j^in ⊆ B_j ⊆ B_j^out` and `0 < r₂^lo ≤ r₂ ≤ r₂^hi`,
`|X_s ∩ B°(o, r₂^lo) ∩ H_i^in| / (π (r₂^hi)²) ≤ P(1, i) ≤ |X_e ∩ B°(o, r₂^hi) ∩ H_i^out| / (π (r₂^lo)²)`. -/
theorem Pw_true_bounds {Xs X Xe : Set Pt} (hXs : Xs ⊆ X) (hXe : X ⊆ Xe) {r2lo r2 r2hi : ℝ}
    (hlo : 0 < r2lo) (hr1 : r2lo ≤ r2) (hr2 : r2 ≤ r2hi) (i : Pat) :
    (Real.pi * r2hi ^ 2)⁻¹ * volume.real (Xs ∩ D1 r2lo ∩ patIn B2in B2out B3in B3out i) ≤
        Pw r2 X B2 B3 true i ∧
      Pw r2 X B2 B3 true i ≤
        (Real.pi * r2lo ^ 2)⁻¹ * volume.real (Xe ∩ D1 r2hi ∩ patOut B2in B2out B3in B3out i) := by
  have hD : ∀ {a b : ℝ}, a ≤ b → D1 a ⊆ D1 b := fun h q hq => lt_of_lt_of_le hq h
  have hfin : ∀ (T : Set Pt), T ⊆ D1 r2hi → volume T ≠ ∞ := fun T hT =>
    ne_top_of_le_ne_top (volume_D1_ne_top r2hi) (measure_mono hT)
  have hpi : ∀ {a b : ℝ}, 0 < a → a ≤ b → (Real.pi * b ^ 2)⁻¹ ≤ (Real.pi * a ^ 2)⁻¹ :=
    fun ha hab => inv_anti₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 2) Real.pi_pos.le)
  have hr : 0 < r2 := lt_of_lt_of_le hlo hr1
  unfold Pw
  rw [memOf_true_preimage]
  constructor
  · refine mul_le_mul (hpi hr hr2) (measureReal_mono (fun p hp => ⟨hD hr1 hp.1.2, hXs hp.1.1,
      patIn_subset h2 h2' h3 h3' i hp.2⟩) (hfin _ fun p hp => hD hr2 hp.1)) measureReal_nonneg
      (inv_nonneg.2 (by positivity))
  · refine mul_le_mul (hpi hlo hr1) (measureReal_mono (fun p hp => ⟨⟨hXe hp.2.1, hD hr2 hp.1⟩,
      patReg_subset h2 h2' h3 h3' i hp.2.2⟩) (hfin _ fun p hp => hp.1.2)) measureReal_nonneg
      (inv_nonneg.2 (by positivity))

end PatBounds

/-! ### The discs of `Gap2` in the notation of Lemma O4(c) -/

theorem nrm_smulPt_ePt {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) : nrm (smulPt q (ePt θ)) = q := by
  rw [nrm_eq_ed, show ((0 : ℝ), (0 : ℝ)) = smulPt 0 (ePt θ) by simp [smulPt],
    ed_smulPt q 0 (ePt_norm θ), sub_zero, abs_of_nonneg hq]

theorem pt2_eq (r3 s φ : ℝ) : pt2 r3 s φ = smulPt (r3 - s) (ePt φ) := rfl

theorem pt3_eq (r3 : ℝ) : pt3 r3 = smulPt r3 (ePt 0) := by
  simp [pt3, smulPt, ePt]

/-- The disc `B(p, g_{r₃}(|p|))` of `Gap2` (`B₂`, `B₃`, `X`) at `p = q e(θ)`, `q ≥ 0`, is the disc
`B(q e(θ), g_{r₃}(q))` of Lemma O4(c). -/
theorem cdisk_wR_polar (κ c t r3 : ℝ) {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) :
    TSPConstant.cdisk (smulPt q (ePt θ)) (wR κ c t (nrm (smulPt q (ePt θ))) r3) =
      disc (smulPt q (ePt θ)) (gR κ c t r3 q) := by
  rw [nrm_smulPt_ePt hq]; rfl

end

end TSPConstantL2.Overlap
