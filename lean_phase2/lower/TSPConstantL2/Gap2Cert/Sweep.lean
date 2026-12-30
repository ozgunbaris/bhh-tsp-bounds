/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.Far
import TSPConstantL2.Overlap.Mixture
import TSPConstantL2.Overlap.Table

/-!
# G11, integration step: angular sweeps over one radial step (Lemma 3.11(a))

The far and bonus tables of `vp_tables.py` integrate, over each radial step
`ρ_a < |x| ≤ ρ_b`, a function of the angle that is constant between consecutive sorted
breakpoints `v₀ ≤ v₁ ≤ … ≤ v_n` (`_far_sweep`, `_bonus_sweep`). This file proves the two
integration rules for any measurable region `R` and any integrable `f ≥ 0` on `R`:

* `setIntegral_le_sweep` (upper tables `T₀₀⁺`, `IQ_ab⁺`): if `v₀ ≤ -π`, `π ≤ v_n` and `f ≤ c_i` at
  the points of `R` whose argument lies in the open interval `(v_i, v_{i+1})`, then
  `∫_R f ≤ ((ρ_b² - ρ_a²)/2) ∑_i c_i (v_{i+1} - v_i)`. The breakpoint rays are null sets
  (`volume_argPt_eq`), so the membership of the arcs at the breakpoints themselves does not enter;
  this is the rule of the sweep, which decides memberships on open intervals.
* `sweep_le_setIntegral` (lower tables `K_ab⁻`, `Ψ_X⁻`): if `-π ≤ v₀`, `v_n ≤ π`, and every
  interval with `l_i > 0` lies in `R` with `f ≥ l_i` there (for `ρ_a < |x| < ρ_b`), then
  `((ρ_b² - ρ_a²)/2) ∑_i l_i (v_{i+1} - v_i) ≤ ∫_R f`.

Areas: `polarPiece_area_le` (the area of a half-open polar piece is at most
`(θ₁ - θ₀)(ρ₁² - ρ₀²)/2`) follows from the lower bound `polarPiece_area` of
`Overlap/Polar.lean` and the area `π(ρ₁² - ρ₀²)` of the annulus, which is the union of three
pieces. Angles are `argPt x ∈ (-π, π]` of `Overlap/Polar.lean`, measured from the direction of
`p₃`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)
open TSPConstantL2.Overlap (argPt polarPiece openPiece polarPiece_area measurableSet_polarPiece
  measurableSet_openPiece volume_polarPiece_ne_top measurable_argPt volume_real_openPiece toC)

namespace Gap2

/-! ## Null rays and areas -/

theorem neg_pi_lt_argPt (x : Pt) : -Real.pi < argPt x := Complex.neg_pi_lt_arg _

theorem argPt_le_pi (x : Pt) : argPt x ≤ Real.pi := Complex.arg_le_pi _

/-- **A ray `{arg x = v}` is a null set** (it lies in a line, a strict affine subspace). -/
theorem volume_argPt_eq (v : ℝ) : volume {x : Pt | argPt x = v} = 0 := by
  let L : Pt →ₗ[ℝ] ℝ := Real.sin v • LinearMap.fst ℝ ℝ ℝ - Real.cos v • LinearMap.snd ℝ ℝ ℝ
  have hL : ∀ x : Pt, L x = Real.sin v * x.1 - Real.cos v * x.2 := fun x => by
    simp [L]
  let S : AffineSubspace ℝ Pt := (LinearMap.ker L).toAffineSubspace
  have hsub : {x : Pt | argPt x = v} ⊆ (S : Set Pt) := by
    intro x hx
    simp only [mem_setOf_eq] at hx
    show x ∈ ((LinearMap.ker L).toAffineSubspace : Set Pt)
    rw [Submodule.coe_toAffineSubspace]
    show L x = 0
    rw [hL]
    have h1 := Complex.norm_mul_cos_arg (toC x)
    have h2 := Complex.norm_mul_sin_arg (toC x)
    unfold argPt at hx
    rw [hx] at h1 h2
    have e1 : (toC x).re = x.1 := rfl
    have e2 : (toC x).im = x.2 := rfl
    rw [e1] at h1
    rw [e2] at h2
    rw [← h1, ← h2]
    ring
  have hne : S ≠ ⊤ := by
    intro h
    have hm : ((Real.sin v, -Real.cos v) : Pt) ∈ (S : Set Pt) := by rw [h]; trivial
    rw [Submodule.coe_toAffineSubspace] at hm
    have h0 : L (Real.sin v, -Real.cos v) = 0 := hm
    rw [hL] at h0
    have := Real.sin_sq_add_cos_sq v
    nlinarith
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume S hne)

theorem nrm_eq_ed' (p : Pt) : nrm p = Overlap.ed p (0, 0) := rfl

/-- The annulus `{ρ₀ < |x| ≤ ρ₁}` has the area `π (ρ₁² - ρ₀²)`. -/
theorem volume_real_annulus {ρ0 ρ1 : ℝ} (h0 : 0 ≤ ρ0) (h : ρ0 ≤ ρ1) :
    volume.real {x : Pt | ρ0 < nrm x ∧ nrm x ≤ ρ1} = Real.pi * (ρ1 ^ 2 - ρ0 ^ 2) := by
  have e : {x : Pt | ρ0 < nrm x ∧ nrm x ≤ ρ1} = cdisk (0, 0) ρ1 \ cdisk (0, 0) ρ0 := by
    ext x
    simp only [mem_setOf_eq, mem_diff, cdisk, not_le]
    exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b⟩⟩
  have hsub : cdisk (0, 0) ρ0 ⊆ cdisk (0, 0) ρ1 := fun x (hx : _ ≤ ρ0) =>
    show _ ≤ ρ1 from hx.trans h
  rw [e, measureReal_diff hsub (measurableSet_cdisk' _ _) (volume_cdisk_ne_top _ _),
    measureReal_def, measureReal_def, TSPConstant.volume_cdisk _ (h0.trans h),
    TSPConstant.volume_cdisk _ h0, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

/-- **Area of a half-open polar piece, upper bound**: `|P| ≤ (θ₁ - θ₀)(ρ₁² - ρ₀²)/2`. -/
theorem polarPiece_area_le {ρ0 ρ1 θ0 θ1 : ℝ} (hρ0 : 0 ≤ ρ0) (hρ : ρ0 ≤ ρ1)
    (hθ0 : -Real.pi ≤ θ0) (hθ : θ0 ≤ θ1) (hθ1 : θ1 ≤ Real.pi) :
    volume.real (polarPiece ρ0 ρ1 θ0 θ1) ≤ (θ1 - θ0) * ((ρ1 ^ 2 - ρ0 ^ 2) / 2) := by
  have hA : {x : Pt | ρ0 < nrm x ∧ nrm x ≤ ρ1} =
      polarPiece ρ0 ρ1 (-Real.pi) θ0 ∪ polarPiece ρ0 ρ1 θ0 θ1 ∪ polarPiece ρ0 ρ1 θ1 Real.pi := by
    ext x
    simp only [polarPiece, mem_setOf_eq, mem_union, ← nrm_eq_ed']
    have h1 := neg_pi_lt_argPt x
    have h2 := argPt_le_pi x
    constructor
    · rintro ⟨a, b⟩
      rcases le_or_gt (argPt x) θ0 with c | c
      · exact Or.inl (Or.inl ⟨a, b, h1, c⟩)
      rcases le_or_gt (argPt x) θ1 with d | d
      · exact Or.inl (Or.inr ⟨a, b, c, d⟩)
      · exact Or.inr ⟨a, b, d, h2⟩
    · rintro ((⟨a, b, _⟩ | ⟨a, b, _⟩) | ⟨a, b, _⟩) <;> exact ⟨a, b⟩
  have d1 : Disjoint (polarPiece ρ0 ρ1 (-Real.pi) θ0) (polarPiece ρ0 ρ1 θ0 θ1) :=
    Overlap.polarPiece_disjoint_ang le_rfl
  have d2 : Disjoint (polarPiece ρ0 ρ1 (-Real.pi) θ0 ∪ polarPiece ρ0 ρ1 θ0 θ1)
      (polarPiece ρ0 ρ1 θ1 Real.pi) :=
    Disjoint.union_left (Overlap.polarPiece_disjoint_ang hθ) (Overlap.polarPiece_disjoint_ang le_rfl)
  have hv := volume_real_annulus (ρ0 := ρ0) (ρ1 := ρ1) hρ0 hρ
  have f1 := volume_polarPiece_ne_top ρ0 ρ1 (-Real.pi) θ0
  have f2 := volume_polarPiece_ne_top ρ0 ρ1 θ0 θ1
  have f3 := volume_polarPiece_ne_top ρ0 ρ1 θ1 Real.pi
  have u1 : volume.real (polarPiece ρ0 ρ1 (-Real.pi) θ0 ∪ polarPiece ρ0 ρ1 θ0 θ1) =
      volume.real (polarPiece ρ0 ρ1 (-Real.pi) θ0) + volume.real (polarPiece ρ0 ρ1 θ0 θ1) :=
    measureReal_union d1 (measurableSet_polarPiece _ _ _ _) f1 f2
  have u2 : volume.real (polarPiece ρ0 ρ1 (-Real.pi) θ0 ∪ polarPiece ρ0 ρ1 θ0 θ1 ∪
      polarPiece ρ0 ρ1 θ1 Real.pi) =
      volume.real (polarPiece ρ0 ρ1 (-Real.pi) θ0 ∪ polarPiece ρ0 ρ1 θ0 θ1) +
        volume.real (polarPiece ρ0 ρ1 θ1 Real.pi) :=
    measureReal_union d2 (measurableSet_polarPiece _ _ _ _) (measure_union_ne_top f1 f2) f3
  rw [hA, u2, u1] at hv
  have l1' := polarPiece_area (θ0 := -Real.pi) (θ1 := θ0) hρ0 hρ le_rfl hθ0 (hθ.trans hθ1)
  have l3 := polarPiece_area (θ0 := θ1) (θ1 := Real.pi) hρ0 hρ (by linarith) hθ1 le_rfl
  nlinarith [l1', l3]

/-! ## Breakpoints -/

theorem mono_of_succ {n : ℕ} {v : ℕ → ℝ} (hv : ∀ i < n, v i ≤ v (i + 1)) :
    ∀ i j, i ≤ j → j ≤ n → v i ≤ v j := by
  intro i j hij hjn
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hv k (by omega))

/-- The open angular interval `(v_i, v_{i+1})`. -/
def angSet (v : ℕ → ℝ) (i : ℕ) : Set Pt := {x | v i < argPt x ∧ argPt x < v (i + 1)}

theorem measurableSet_angSet (v : ℕ → ℝ) (i : ℕ) : MeasurableSet (angSet v i) :=
  (measurableSet_lt measurable_const measurable_argPt).inter
    (measurableSet_lt measurable_argPt measurable_const)

theorem angSet_disjoint {n : ℕ} {v : ℕ → ℝ} (hv : ∀ i < n, v i ≤ v (i + 1)) {i j : ℕ}
    (hi : i < n) (hj : j < n) (hij : i ≠ j) : Disjoint (angSet v i) (angSet v j) := by
  rw [Set.disjoint_left]
  rintro x ⟨a1, a2⟩ ⟨b1, b2⟩
  rcases lt_or_gt_of_ne hij with h | h
  · have := mono_of_succ hv (i + 1) j h (by omega)
    linarith
  · have := mono_of_succ hv (j + 1) i h (by omega)
    linarith

/-- Off the breakpoint rays, every argument lies in one open interval. -/
theorem exists_angSet {n : ℕ} {v : ℕ → ℝ} (hv : ∀ i < n, v i ≤ v (i + 1))
    (h0 : v 0 ≤ -Real.pi) (hn : Real.pi ≤ v n) (x : Pt) (hx : ∀ i ≤ n, argPt x ≠ v i) :
    ∃ i < n, x ∈ angSet v i := by
  classical
  set a := argPt x
  have ha0 : v 0 < a := lt_of_le_of_lt h0 (neg_pi_lt_argPt x)
  have han : a < v n := lt_of_le_of_ne ((argPt_le_pi x).trans hn) (hx n le_rfl)
  have hP : ∃ j, a < v j ∧ j ≤ n := ⟨n, han, le_rfl⟩
  let j := Nat.find hP
  have hj : a < v j ∧ j ≤ n := Nat.find_spec hP
  have hj0 : j ≠ 0 := by
    intro h
    have : a < v 0 := h ▸ hj.1
    linarith
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hmin : ¬ (a < v i ∧ i ≤ n) := Nat.find_min hP (by omega)
  have hle : v i ≤ a := by
    by_contra h
    exact hmin ⟨lt_of_not_ge h, by omega⟩
  refine ⟨i, by omega, lt_of_le_of_ne hle (Ne.symm (hx i (by omega))), ?_⟩
  rw [← hi]; exact hj.1

/-! ## The two integration rules -/

/-- `∫_S f ≤ c |S|` for `f ≤ c` on `S`. -/
theorem setIntegral_le_const_mul {S : Set Pt} (hS : MeasurableSet S) (hfin : volume S ≠ ∞)
    {f : Pt → ℝ} (hf : IntegrableOn f S) {c : ℝ} (h : ∀ x ∈ S, f x ≤ c) :
    ∫ x in S, f x ≤ c * volume.real S := by
  have := setIntegral_mono_on hf (integrableOn_const hfin) hS h
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at this

/-- **Upper sweep** (Lemma 3.11(a), upper tables). -/
theorem setIntegral_le_sweep {R : Set Pt} (hR : MeasurableSet R) {f : Pt → ℝ}
    (hf : IntegrableOn f R) (hf0 : ∀ x ∈ R, 0 ≤ f x) {ρa ρb : ℝ} (hρa : 0 ≤ ρa) (hρ : ρa ≤ ρb)
    (hRsub : ∀ x ∈ R, ρa < nrm x ∧ nrm x ≤ ρb) {n : ℕ} (v : ℕ → ℝ)
    (hv : ∀ i < n, v i ≤ v (i + 1)) (h0 : v 0 ≤ -Real.pi) (hn : Real.pi ≤ v n) (cv : ℕ → ℝ)
    (hc0 : ∀ i < n, 0 ≤ cv i)
    (hc : ∀ i < n, ∀ x ∈ R, v i < argPt x → argPt x < v (i + 1) → f x ≤ cv i) :
    ∫ x in R, f x ≤ ((ρb ^ 2 - ρa ^ 2) / 2) * ∑ i ∈ Finset.range n, cv i * (v (i + 1) - v i) := by
  set N : Set Pt := ⋃ i ∈ Finset.range (n + 1), {x : Pt | argPt x = v i}
  have hN : volume N = 0 := (measure_biUnion_null_iff (Finset.range (n + 1)).countable_toSet).2
    fun i _ => volume_argPt_eq (v i)
  have hP : ∀ i, MeasurableSet (R ∩ angSet v i) := fun i => hR.inter (measurableSet_angSet v i)
  have hcov : R \ N ⊆ ⋃ i ∈ Finset.range n, R ∩ angSet v i := by
    rintro x ⟨hxR, hxN⟩
    have hx : ∀ i ≤ n, argPt x ≠ v i := fun i hi he =>
      hxN (mem_biUnion (Finset.mem_range.2 (by omega)) he)
    obtain ⟨i, hi, hxi⟩ := exists_angSet hv h0 hn x hx
    exact mem_biUnion (Finset.mem_range.2 hi) ⟨hxR, hxi⟩
  have hdisj : ((Finset.range n : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i => R ∩ angSet v i := by
    intro i hi j hj hij
    exact Disjoint.mono inter_subset_right inter_subset_right
      (angSet_disjoint hv (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij)
  have hU : (⋃ i ∈ Finset.range n, R ∩ angSet v i) ⊆ R :=
    iUnion₂_subset fun i _ => inter_subset_left
  have hfinR : ∀ i, volume (R ∩ angSet v i) ≠ ∞ := fun i => by
    refine ne_top_of_le_ne_top (volume_cdisk_ne_top (0, 0) ρb) (measure_mono fun x hx => ?_)
    exact show nrm x ≤ ρb from (hRsub x hx.1).2
  calc ∫ x in R, f x = ∫ x in R \ N, f x :=
        (setIntegral_congr_set (diff_null_ae_eq_self hN)).symm
    _ ≤ ∫ x in ⋃ i ∈ Finset.range n, R ∩ angSet v i, f x := by
        refine setIntegral_mono_set (hf.mono_set hU) ?_ (Filter.Eventually.of_forall hcov)
        exact (ae_restrict_iff' (Finset.measurableSet_biUnion _ fun i _ => hP i)).2
          (Filter.Eventually.of_forall fun x hx => hf0 x (hU hx))
    _ = ∑ i ∈ Finset.range n, ∫ x in R ∩ angSet v i, f x :=
        integral_biUnion_finset _ (fun i _ => hP i) hdisj fun i _ => hf.mono_set inter_subset_left
    _ ≤ ∑ i ∈ Finset.range n, cv i * ((v (i + 1) - v i) * ((ρb ^ 2 - ρa ^ 2) / 2)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        refine (setIntegral_le_const_mul (hP i) (hfinR i) (hf.mono_set inter_subset_left)
          fun x hx => hc i hi' x hx.1 hx.2.1 hx.2.2).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (hc0 i hi')
        -- the area of the piece
        by_cases hemp : v i < Real.pi ∧ -Real.pi < v (i + 1)
        · set θ0 := max (v i) (-Real.pi)
          set θ1 := min (v (i + 1)) Real.pi
          have hsub : R ∩ angSet v i ⊆ polarPiece ρa ρb θ0 θ1 := by
            rintro x ⟨hxR, h1, h2⟩
            refine ⟨(hRsub x hxR).1, (hRsub x hxR).2, max_lt h1 (neg_pi_lt_argPt x),
              le_min h2.le (argPt_le_pi x)⟩
          have hθ : θ0 ≤ θ1 := max_le (le_min (hv i hi') hemp.1.le) (le_min hemp.2.le
            (by linarith [Real.pi_pos]))
          have ha := polarPiece_area_le (ρ0 := ρa) (ρ1 := ρb) hρa hρ (le_max_right _ _) hθ
            (min_le_right _ _)
          have hm := measureReal_mono (μ := volume) hsub (volume_polarPiece_ne_top _ _ _ _)
          have hw : θ1 - θ0 ≤ v (i + 1) - v i := by
            have := min_le_left (v (i + 1)) Real.pi
            have := le_max_left (v i) (-Real.pi)
            linarith
          have hq : 0 ≤ (ρb ^ 2 - ρa ^ 2) / 2 := by nlinarith
          calc volume.real (R ∩ angSet v i) ≤ (θ1 - θ0) * ((ρb ^ 2 - ρa ^ 2) / 2) := hm.trans ha
            _ ≤ _ := mul_le_mul_of_nonneg_right hw hq
        · have he : R ∩ angSet v i = ∅ := by
            refine Set.eq_empty_of_forall_notMem fun x ⟨_, h1, h2⟩ => hemp ⟨?_, ?_⟩
            · linarith [argPt_le_pi x]
            · linarith [neg_pi_lt_argPt x]
          rw [he, measureReal_empty]
          exact mul_nonneg (sub_nonneg.2 (hv i hi')) (by nlinarith)
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- **Lower sweep** (Lemma 3.11(a), lower tables, and (c)). -/
theorem sweep_le_setIntegral {R : Set Pt} (hR : MeasurableSet R) {f : Pt → ℝ}
    (hf : IntegrableOn f R) (hf0 : ∀ x ∈ R, 0 ≤ f x) {ρa ρb : ℝ} (hρa : 0 ≤ ρa) (hρ : ρa ≤ ρb)
    {n : ℕ} (v : ℕ → ℝ) (hv : ∀ i < n, v i ≤ v (i + 1)) (h0 : -Real.pi ≤ v 0)
    (hn : v n ≤ Real.pi) (lv : ℕ → ℝ) (hl0 : ∀ i < n, 0 ≤ lv i)
    (hl : ∀ i < n, 0 < lv i → ∀ x : Pt, ρa < nrm x → nrm x < ρb → v i < argPt x →
      argPt x < v (i + 1) → x ∈ R ∧ lv i ≤ f x) :
    ((ρb ^ 2 - ρa ^ 2) / 2) * ∑ i ∈ Finset.range n, lv i * (v (i + 1) - v i) ≤
      ∫ x in R, f x := by
  classical
  set s := (Finset.range n).filter fun i => 0 < lv i
  have hP : ∀ i ∈ s, openPiece ρa ρb (v i) (v (i + 1)) ⊆ R := by
    intro i hi x hx
    have hi' := Finset.mem_filter.1 hi
    exact (hl i (Finset.mem_range.1 hi'.1) hi'.2 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).1
  have hdisj : (s : Set ℕ).PairwiseDisjoint fun i => openPiece ρa ρb (v i) (v (i + 1)) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have hs : ∀ k, openPiece ρa ρb (v k) (v (k + 1)) ⊆ angSet v k :=
      fun k x hx => ⟨hx.2.2.1, hx.2.2.2⟩
    exact Disjoint.mono (hs i) (hs j) (angSet_disjoint hv hi' hj' hij)
  have hge := Overlap.integral_ge_pieces s (fun i => openPiece ρa ρb (v i) (v (i + 1))) R f lv
    (fun i => (v (i + 1) - v i) * ((ρb ^ 2 - ρa ^ 2) / 2)) hR
    (fun i _ => measurableSet_openPiece _ _ _ _) hP hdisj hf0
    (fun i hi x hx => by
      have hi' := Finset.mem_filter.1 hi
      exact (hl i (Finset.mem_range.1 hi'.1) hi'.2 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).2)
    (fun i hi => (Finset.mem_filter.1 hi).2.le)
    (fun i hi => by
      have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      rw [volume_real_openPiece hρa hρ (h0.trans (mono_of_succ hv 0 i (by omega) (by omega)))
        (hv i hi') ((mono_of_succ hv (i + 1) n (by omega) le_rfl).trans hn)])
    (fun i _ => ne_top_of_le_ne_top (volume_polarPiece_ne_top ρa ρb (v i) (v (i + 1)))
      (measure_mono (Overlap.openPiece_subset _ _ _ _))) hf
  calc ((ρb ^ 2 - ρa ^ 2) / 2) * ∑ i ∈ Finset.range n, lv i * (v (i + 1) - v i)
      = ∑ i ∈ s, lv i * ((v (i + 1) - v i) * ((ρb ^ 2 - ρa ^ 2) / 2)) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        split_ifs with h
        · ring
        · have : lv i = 0 := le_antisymm (not_lt.1 h) (hl0 i (Finset.mem_range.1 hi))
          rw [this]; ring
    _ ≤ ∫ x in R, f x := hge

end Gap2

end

end TSPConstantL2
