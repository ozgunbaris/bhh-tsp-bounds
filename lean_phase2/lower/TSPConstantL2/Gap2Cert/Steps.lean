/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.Sweep

/-!
# G11, radial steps (Lemma 3.11(a), (b), (c))

The tables of `vp_tables.py` sum the angular sweeps of `Sweep.lean` over radial steps:
`u` steps `[u_a, u_b]` of the far tables (`far_tables`), the steps of the tail beyond `U_max`
(`tail_tau`), and the `r₁` steps of the bonus table (`bonus_tables`). This file proves the two
sums for any region `R` and integrable `f ≥ 0` on `R`, with radial breakpoints
`ρ₀ ≤ ρ₁ ≤ … ≤ ρ_m` and the half-open steps `S_k = {ρ_k < |x| ≤ ρ_{k+1}}`:

* `setIntegral_le_steps`: if `R ⊆ {ρ₀ < |x| ≤ ρ_m}` and `∫_{R ∩ S_k} f ≤ b_k`, then
  `∫_R f ≤ ∑_k b_k`;
* `steps_le_setIntegral`: if `l_k ≤ ∫_{R ∩ S_k} f`, then `∑_k l_k ≤ ∫_R f` (no cover needed);
* `setIntegral_annulus_le`: the tail rule of Lemma 3.11(b) for one step: if `f ≤ c` on
  `R ∩ S_k`, then `∫_{R ∩ S_k} f ≤ c π (ρ_{k+1}² - ρ_k²)` (the sweep with the single piece
  `[-π, π]`).

`radial_area_le` and `radial_area_ge` compare `(ρ_b² - ρ_a²)/2` with the factors
`(u_b - u_a)(r₃^{hi} + (u_a + u_b)/2)` and `(u_b - u_a)(r₃^{lo} + (u_a + u_b)/2)` of the code
(`fu`, `fl` in `far_tables`) for `ρ = r₃ + u`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- The radial step `{ρ_k < |x| ≤ ρ_{k+1}}`. -/
def radStep (ρ : ℕ → ℝ) (k : ℕ) : Set Pt := {x | ρ k < nrm x ∧ nrm x ≤ ρ (k + 1)}

theorem measurableSet_radStep (ρ : ℕ → ℝ) (k : ℕ) : MeasurableSet (radStep ρ k) :=
  (measurableSet_lt measurable_const continuous_nrm.measurable).inter
    (measurableSet_le continuous_nrm.measurable measurable_const)

theorem radStep_disjoint {m : ℕ} {ρ : ℕ → ℝ} (hρ : ∀ k < m, ρ k ≤ ρ (k + 1)) {i j : ℕ}
    (hi : i < m) (hj : j < m) (hij : i ≠ j) : Disjoint (radStep ρ i) (radStep ρ j) := by
  rw [Set.disjoint_left]
  rintro x ⟨a1, a2⟩ ⟨b1, b2⟩
  rcases lt_or_gt_of_ne hij with h | h
  · have := mono_of_succ hρ (i + 1) j h (by omega)
    linarith
  · have := mono_of_succ hρ (j + 1) i h (by omega)
    linarith

/-- Every radius in `(ρ₀, ρ_m]` lies in one step. -/
theorem exists_radStep {m : ℕ} {ρ : ℕ → ℝ} (hρ : ∀ k < m, ρ k ≤ ρ (k + 1)) (x : Pt)
    (h0 : ρ 0 < nrm x) (hm : nrm x ≤ ρ m) : ∃ k < m, x ∈ radStep ρ k := by
  classical
  have hP : ∃ j, nrm x ≤ ρ j ∧ j ≤ m := ⟨m, hm, le_rfl⟩
  let j := Nat.find hP
  have hj : nrm x ≤ ρ j ∧ j ≤ m := Nat.find_spec hP
  have hj0 : j ≠ 0 := by
    intro h
    have : nrm x ≤ ρ 0 := h ▸ hj.1
    linarith
  obtain ⟨k, hk⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hmin : ¬ (nrm x ≤ ρ k ∧ k ≤ m) := Nat.find_min hP (by omega)
  refine ⟨k, by omega, ?_, ?_⟩
  · by_contra h
    exact hmin ⟨not_lt.1 h, by omega⟩
  · rw [← hk]; exact hj.1

/-- **Sum over radial steps, upper form.** -/
theorem setIntegral_le_steps {R : Set Pt} (hR : MeasurableSet R) {f : Pt → ℝ}
    (hf : IntegrableOn f R) (hf0 : ∀ x ∈ R, 0 ≤ f x) {m : ℕ} {ρ : ℕ → ℝ}
    (hρ : ∀ k < m, ρ k ≤ ρ (k + 1)) (hRsub : ∀ x ∈ R, ρ 0 < nrm x ∧ nrm x ≤ ρ m) (b : ℕ → ℝ)
    (hb : ∀ k < m, ∫ x in R ∩ radStep ρ k, f x ≤ b k) :
    ∫ x in R, f x ≤ ∑ k ∈ Finset.range m, b k := by
  have hP : ∀ k, MeasurableSet (R ∩ radStep ρ k) := fun k => hR.inter (measurableSet_radStep ρ k)
  have hcov : R = ⋃ k ∈ Finset.range m, R ∩ radStep ρ k := by
    ext x
    simp only [mem_iUnion, Finset.mem_range, mem_inter_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨k, hk, hxk⟩ := exists_radStep hρ x (hRsub x hx).1 (hRsub x hx).2
      exact ⟨k, hk, hx, hxk⟩
    · rintro ⟨k, _, hx, _⟩; exact hx
  have hdisj : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint fun k => R ∩ radStep ρ k := by
    intro i hi j hj hij
    exact Disjoint.mono inter_subset_right inter_subset_right
      (radStep_disjoint hρ (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij)
  calc ∫ x in R, f x = ∫ x in ⋃ k ∈ Finset.range m, R ∩ radStep ρ k, f x := by
        rw [← hcov]
    _ = ∑ k ∈ Finset.range m, ∫ x in R ∩ radStep ρ k, f x :=
        integral_biUnion_finset _ (fun k _ => hP k) hdisj fun k _ => hf.mono_set inter_subset_left
    _ ≤ _ := Finset.sum_le_sum fun k hk => hb k (Finset.mem_range.1 hk)

/-- **Sum over radial steps, lower form.** -/
theorem steps_le_setIntegral {R : Set Pt} (hR : MeasurableSet R) {f : Pt → ℝ}
    (hf : IntegrableOn f R) (hf0 : ∀ x ∈ R, 0 ≤ f x) {m : ℕ} {ρ : ℕ → ℝ}
    (hρ : ∀ k < m, ρ k ≤ ρ (k + 1)) (l : ℕ → ℝ)
    (hl : ∀ k < m, l k ≤ ∫ x in R ∩ radStep ρ k, f x) :
    ∑ k ∈ Finset.range m, l k ≤ ∫ x in R, f x := by
  have hP : ∀ k, MeasurableSet (R ∩ radStep ρ k) := fun k => hR.inter (measurableSet_radStep ρ k)
  have hdisj : ((Finset.range m : Finset ℕ) : Set ℕ).PairwiseDisjoint fun k => R ∩ radStep ρ k := by
    intro i hi j hj hij
    exact Disjoint.mono inter_subset_right inter_subset_right
      (radStep_disjoint hρ (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij)
  have hU : (⋃ k ∈ Finset.range m, R ∩ radStep ρ k) ⊆ R := iUnion₂_subset fun k _ => inter_subset_left
  calc ∑ k ∈ Finset.range m, l k ≤ ∑ k ∈ Finset.range m, ∫ x in R ∩ radStep ρ k, f x :=
        Finset.sum_le_sum fun k hk => hl k (Finset.mem_range.1 hk)
    _ = ∫ x in ⋃ k ∈ Finset.range m, R ∩ radStep ρ k, f x :=
        (integral_biUnion_finset _ (fun k _ => hP k) hdisj
          fun k _ => hf.mono_set inter_subset_left).symm
    _ ≤ ∫ x in R, f x :=
        setIntegral_mono_set hf ((ae_restrict_iff' hR).2 (Filter.Eventually.of_forall hf0))
          (Filter.Eventually.of_forall hU)

/-- **One step of the tail rule** (Lemma 3.11(b)): `f ≤ c` on the step gives
`∫ ≤ c π (ρ_b² - ρ_a²)`. -/
theorem setIntegral_annulus_le {R : Set Pt} (hR : MeasurableSet R) {f : Pt → ℝ}
    (hf : IntegrableOn f R) (hf0 : ∀ x ∈ R, 0 ≤ f x) {ρa ρb : ℝ} (hρa : 0 ≤ ρa) (hρ : ρa ≤ ρb)
    (hRsub : ∀ x ∈ R, ρa < nrm x ∧ nrm x ≤ ρb) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ x ∈ R, f x ≤ c) :
    ∫ x in R, f x ≤ c * (Real.pi * (ρb ^ 2 - ρa ^ 2)) := by
  have h := setIntegral_le_sweep hR hf hf0 hρa hρ hRsub (n := 1) (fun i => if i = 0 then -Real.pi
    else Real.pi) (fun i hi => by
      obtain rfl : i = 0 := by omega
      simp; linarith [Real.pi_pos]) (by simp) (by simp) (fun _ => c)
    (fun _ _ => hc0) (fun i _ x hx _ _ => hc x hx)
  refine h.trans (le_of_eq ?_)
  simp
  ring

/-- `(ρ_b² - ρ_a²)/2 ≤ (u_b - u_a)(r₃^{hi} + (u_a + u_b)/2)` for `ρ = r₃ + u`, `r₃ ≤ r₃^{hi}`. -/
theorem radial_area_le {r3 r3hi ua ub : ℝ} (hr : r3 ≤ r3hi) (hu : ua ≤ ub) :
    ((r3 + ub) ^ 2 - (r3 + ua) ^ 2) / 2 ≤ (ub - ua) * (r3hi + (ua + ub) / 2) := by
  have e : ((r3 + ub) ^ 2 - (r3 + ua) ^ 2) / 2 = (ub - ua) * (r3 + (ua + ub) / 2) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- `(u_b - u_a)(r₃^{lo} + (u_a + u_b)/2) ≤ (ρ_b² - ρ_a²)/2` for `ρ = r₃ + u`, `r₃^{lo} ≤ r₃`. -/
theorem radial_area_ge {r3 r3lo ua ub : ℝ} (hr : r3lo ≤ r3) (hu : ua ≤ ub) :
    (ub - ua) * (r3lo + (ua + ub) / 2) ≤ ((r3 + ub) ^ 2 - (r3 + ua) ^ 2) / 2 := by
  have e : ((r3 + ub) ^ 2 - (r3 + ua) ^ 2) / 2 = (ub - ua) * (r3 + (ua + ub) / 2) := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

end Gap2

end

end TSPConstantL2
