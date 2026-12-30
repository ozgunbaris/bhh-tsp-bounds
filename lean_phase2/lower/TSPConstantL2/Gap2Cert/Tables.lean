/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.Arcs

/-!
# G11: the four table entries of one configuration from step tables (Lemma 3.11)

For one configuration `(p₂, p₃)` the tables of `vp_tables.py` give the entries that `TabC.Valid`
of `Subcell.lean` asks for. Each theorem below takes radial steps (`u_k` beyond `r₃`, or `r₁`
steps for `Ψ`), per step a sorted list of angular breakpoints `v_{k,i}` and per interval a constant,
and states the integral bound; the hypotheses are pointwise statements about the points of one
piece, which the arc rules of `Arcs.lean` discharge.

* `IQin_le_table`: `IQ_ab^in ≤ Σ_k (u_{k+1} - u_k)(r₃^{hi} + (u_k + u_{k+1})/2) Σ_i c_{k,i} Δv`
  when `Q(k₀, A_x) ≤ c_{k,i}` on the class points of the piece (`far_tables`, upper columns).
* `table_le_Kin`: the same sum with `r₃^{lo}` and lower constants `l_{k,i}` is at most `K_ab^in`
  when every point of a piece with `l_{k,i} > 0` is in the class with `l ≤ fc dQ_{k₀}(A_x)`.
* `tailQ_le_table`: `τ_U ≤ Σ_k c_k 2π (u_{k+1} - u_k)(r₃^{hi} + (u_k + u_{k+1})/2)` when the far
  points outside `R₂ ∪ R₃` end at `r₃ + u_m` and `Q(k₀, A_x) ≤ c_k` on step `k` (`tail_tau`);
  `baseOut_bounded` gives the end from the cover of the circle by `R₂`.
* `table_le_Psi`: `(π r₂^{hi 2})⁻¹ Σ_k ((ρ_{k+1}² - ρ_k²)/2) Σ_i l_{k,i} Δv ≤ Ψ_ab` for `r₁` steps
  inside `D₁` (`bonus_tables`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)
open TSPConstantL2.Overlap (argPt)

namespace Gap2

variable {κ c t : ℝ} {p2 p3 : Pt} {U : ℝ}

theorem u_nonneg {m : ℕ} {u : ℕ → ℝ} (hu0 : u 0 = 0) (hu : ∀ k < m, u k ≤ u (k + 1)) {k : ℕ}
    (hk : k ≤ m) : 0 ≤ u k := by
  have := mono_of_succ hu 0 k (Nat.zero_le _) hk
  rwa [hu0] at this

theorem sum_pieces_nonneg {n : ℕ} {v cv : ℕ → ℝ} (hv : ∀ i < n, v i ≤ v (i + 1))
    (hc0 : ∀ i < n, 0 ≤ cv i) : 0 ≤ ∑ i ∈ Finset.range n, cv i * (v (i + 1) - v i) :=
  Finset.sum_nonneg fun i hi =>
    mul_nonneg (hc0 i (Finset.mem_range.1 hi)) (sub_nonneg.2 (hv i (Finset.mem_range.1 hi)))

/-- **Upper table `IQ_ab⁺`** (Lemma 3.11(a)). -/
theorem IQin_le_table (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) {m : ℕ} (u : ℕ → ℝ)
    (hu0 : u 0 = 0) (huU : u m = U) (hu : ∀ k < m, u k ≤ u (k + 1)) {r3hi : ℝ}
    (hr3 : nrm p3 ≤ r3hi) (n : ℕ → ℕ) (v : ℕ → ℕ → ℝ)
    (hv : ∀ k < m, ∀ i < n k, v k i ≤ v k (i + 1)) (hv0 : ∀ k < m, v k 0 ≤ -Real.pi)
    (hvn : ∀ k < m, Real.pi ≤ v k (n k)) (cv : ℕ → ℕ → ℝ)
    (hc0 : ∀ k < m, ∀ i < n k, 0 ≤ cv k i)
    (hc : ∀ k < m, ∀ i < n k, ∀ x ∈ clsIn κ c t p2 p3 U a b, nrm p3 + u k < nrm x →
      nrm x ≤ nrm p3 + u (k + 1) → v k i < argPt x → argPt x < v k (i + 1) →
      Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) ≤ cv k i) :
    IQin κ c t p2 p3 U a b ≤ ∑ k ∈ Finset.range m, (u (k + 1) - u k) *
      (r3hi + (u k + u (k + 1)) / 2) * ∑ i ∈ Finset.range (n k), cv k i * (v k (i + 1) - v k i) := by
  set R := clsIn κ c t p2 p3 U a b
  have hR : MeasurableSet R := measurableSet_clsIn a b
  have hf : IntegrableOn (fun x => Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)) R :=
    integrableOn_Qx_sub hκ hκ1 a b inter_subset_left
  have hf0 : ∀ x ∈ R, 0 ≤ Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) := fun x _ => Qf_nonneg _ _
  let ρ : ℕ → ℝ := fun k => nrm p3 + u k
  have hρ : ∀ k < m, ρ k ≤ ρ (k + 1) := fun k hk => by
    show nrm p3 + u k ≤ nrm p3 + u (k + 1); linarith [hu k hk]
  have hRsub : ∀ x ∈ R, ρ 0 < nrm x ∧ nrm x ≤ ρ m := by
    intro x hx
    show nrm p3 + u 0 < nrm x ∧ nrm x ≤ nrm p3 + u m
    rw [hu0, huU, add_zero]
    exact ⟨hx.1.1, hx.2⟩
  unfold IQin
  refine setIntegral_le_steps hR hf hf0 hρ hRsub _ fun k hk => ?_
  have huk := u_nonneg hu0 hu hk.le
  have hstep := setIntegral_le_sweep (hR.inter (measurableSet_radStep ρ k))
    (hf.mono_set inter_subset_left) (fun x hx => hf0 x hx.1) (ρa := ρ k) (ρb := ρ (k + 1))
    (show 0 ≤ nrm p3 + u k by linarith [nrm_nonneg p3]) (hρ k hk) (fun x hx => hx.2) (v k)
    (hv k hk) (hv0 k hk) (hvn k hk) (cv k) (hc0 k hk)
    (fun i hi x hx h1 h2 => hc k hk i hi x hx.1 hx.2.1 hx.2.2 h1 h2)
  refine hstep.trans ?_
  exact mul_le_mul_of_nonneg_right (radial_area_le hr3 (hu k hk))
    (sum_pieces_nonneg (hv k hk) (hc0 k hk))

/-- **Lower table `K_ab⁻`** (Lemma 3.11(a)). -/
theorem table_le_Kin (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) {m : ℕ} (u : ℕ → ℝ)
    (hu0 : u 0 = 0) (huU : u m ≤ U) (hu : ∀ k < m, u k ≤ u (k + 1)) {r3lo : ℝ}
    (hr3 : r3lo ≤ nrm p3) (n : ℕ → ℕ) (v : ℕ → ℕ → ℝ)
    (hv : ∀ k < m, ∀ i < n k, v k i ≤ v k (i + 1)) (hv0 : ∀ k < m, -Real.pi ≤ v k 0)
    (hvn : ∀ k < m, v k (n k) ≤ Real.pi) (lv : ℕ → ℕ → ℝ)
    (hl0 : ∀ k < m, ∀ i < n k, 0 ≤ lv k i)
    (hl : ∀ k < m, ∀ i < n k, 0 < lv k i → ∀ x : Pt, nrm p3 + u k < nrm x →
      nrm x < nrm p3 + u (k + 1) → v k i < argPt x → argPt x < v k (i + 1) →
      x ∈ cls κ c t p2 p3 a b ∧
        lv k i ≤ fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)) :
    ∑ k ∈ Finset.range m, (u (k + 1) - u k) * (r3lo + (u k + u (k + 1)) / 2) *
        ∑ i ∈ Finset.range (n k), lv k i * (v k (i + 1) - v k i) ≤ Kin κ c t p2 p3 U a b := by
  set R := clsIn κ c t p2 p3 U a b
  have hR : MeasurableSet R := measurableSet_clsIn a b
  have hf : IntegrableOn
      (fun x => fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)) R :=
    integrableOn_fc_dQ_sub hκ hκ1 a b inter_subset_left
  have hf0 : ∀ x ∈ R, 0 ≤ fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) :=
    fun x _ => mul_nonneg (fcx_nonneg x) (dQf_nonneg _ _)
  let ρ : ℕ → ℝ := fun k => nrm p3 + u k
  have hρ : ∀ k < m, ρ k ≤ ρ (k + 1) := fun k hk => by
    show nrm p3 + u k ≤ nrm p3 + u (k + 1); linarith [hu k hk]
  unfold Kin
  refine steps_le_setIntegral hR hf hf0 hρ _ fun k hk => ?_
  have huk := u_nonneg hu0 hu hk.le
  have hum : u (k + 1) ≤ u m := mono_of_succ hu (k + 1) m hk le_rfl
  have hstep := sweep_le_setIntegral (hR.inter (measurableSet_radStep ρ k))
    (hf.mono_set inter_subset_left) (fun x hx => hf0 x hx.1) (ρa := ρ k) (ρb := ρ (k + 1))
    (show 0 ≤ nrm p3 + u k by linarith [nrm_nonneg p3]) (hρ k hk) (v k) (hv k hk) (hv0 k hk)
    (hvn k hk) (lv k) (hl0 k hk) (fun i hi hpos x h1 h2 h3 h4 => by
      obtain ⟨hcls, hle⟩ := hl k hk i hi hpos x h1 h2 h3 h4
      refine ⟨⟨⟨hcls, ?_⟩, h1, h2.le⟩, hle⟩
      show nrm x ≤ nrm p3 + U
      have : nrm x < nrm p3 + u (k + 1) := h2
      linarith)
  refine le_trans ?_ hstep
  exact mul_le_mul_of_nonneg_right (radial_area_ge hr3 (hu k hk))
    (sum_pieces_nonneg (hv k hk) (hl0 k hk))

/-- The far points outside `R₂` end where `R₂` covers the circle: if
`ρ_R + r₂ ≤ (ρ_R - r₂)/κ` at `ρ_R = r₃ + u_R`, then `|x| ≤ r₃ + u_R` on `baseOut`. -/
theorem baseOut_bounded (hκ : 0 < κ) (hκ1 : κ < 1) {uR : ℝ}
    (hcov : nrm p3 + uR + nrm p2 ≤ (nrm p3 + uR - nrm p2) / κ) :
    ∀ x ∈ baseOut κ p2 p3 U, nrm x ≤ nrm p3 + uR := by
  intro x hx
  by_contra h
  push Not at h
  refine hx.2.1 (mem_regR_of_norm_add_le ?_)
  -- `ρ ↦ (ρ - r₂)/κ - ρ - r₂` is increasing for `κ < 1`
  have hk : 1 ≤ 1 / κ := by rw [le_div_iff₀ hκ]; linarith
  have e1 : (nrm x - nrm p2) / κ = (nrm p3 + uR - nrm p2) / κ + (nrm x - (nrm p3 + uR)) / κ := by
    ring
  have e2 : nrm x - (nrm p3 + uR) ≤ (nrm x - (nrm p3 + uR)) / κ :=
    sub_le_sub_div hκ hκ1.le (by linarith)
  linarith

/-- **Tail `τ`** (Lemma 3.11(b), `tail_tau`). -/
theorem tailQ_le_table (hκ : 0 < κ) (hκ1 : κ < 1) (hU : 0 ≤ U) {m : ℕ} (u : ℕ → ℝ)
    (hu0 : u 0 = U) (hu : ∀ k < m, u k ≤ u (k + 1))
    (hend : ∀ x ∈ baseOut κ p2 p3 U, nrm x ≤ nrm p3 + u m) {r3hi : ℝ} (hr3 : nrm p3 ≤ r3hi)
    (cv : ℕ → ℝ) (hc0 : ∀ k < m, 0 ≤ cv k)
    (hc : ∀ k < m, ∀ x ∈ baseOut κ p2 p3 U, nrm p3 + u k < nrm x → nrm x ≤ nrm p3 + u (k + 1) →
      Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) ≤ cv k) :
    tailQ κ c t p2 p3 U ≤ ∑ k ∈ Finset.range m,
      cv k * (2 * Real.pi * ((u (k + 1) - u k) * (r3hi + (u k + u (k + 1)) / 2))) := by
  set R := baseOut κ p2 p3 U
  have hR : MeasurableSet R := measurableSet_baseOut
  have hf : IntegrableOn (fun x => Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)) R :=
    integrableOn_Qx_sub hκ hκ1 false false (baseOut_subset_cls hU)
  have hf0 : ∀ x ∈ R, 0 ≤ Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) := fun x _ => Qf_nonneg _ _
  let ρ : ℕ → ℝ := fun k => nrm p3 + u k
  have hρ : ∀ k < m, ρ k ≤ ρ (k + 1) := fun k hk => by
    show nrm p3 + u k ≤ nrm p3 + u (k + 1); linarith [hu k hk]
  have hRsub : ∀ x ∈ R, ρ 0 < nrm x ∧ nrm x ≤ ρ m := by
    intro x hx
    show nrm p3 + u 0 < nrm x ∧ nrm x ≤ nrm p3 + u m
    rw [hu0]
    exact ⟨hx.1, hend x hx⟩
  unfold tailQ
  refine setIntegral_le_steps hR hf hf0 hρ hRsub _ fun k hk => ?_
  have huk : U ≤ u k := by
    have := mono_of_succ hu 0 k (Nat.zero_le _) hk.le
    rwa [hu0] at this
  have hstep := setIntegral_annulus_le (hR.inter (measurableSet_radStep ρ k))
    (hf.mono_set inter_subset_left) (fun x hx => hf0 x hx.1) (ρa := ρ k) (ρb := ρ (k + 1))
    (show 0 ≤ nrm p3 + u k by linarith [nrm_nonneg p3]) (hρ k hk) (fun x hx => hx.2) (hc0 k hk)
    (fun x hx => hc k hk x hx.1 hx.2.1 hx.2.2)
  refine hstep.trans ?_
  have ha := radial_area_le (r3 := nrm p3) hr3 (hu k hk)
  have hpi := Real.pi_pos
  have : Real.pi * ((nrm p3 + u (k + 1)) ^ 2 - (nrm p3 + u k) ^ 2) ≤
      2 * Real.pi * ((u (k + 1) - u k) * (r3hi + (u k + u (k + 1)) / 2)) := by nlinarith
  exact mul_le_mul_of_nonneg_left this (hc0 k hk)

theorem measurable_patInd' (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) :
    Measurable (patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b) :=
  measurable_one.indicator
    (measurableSet_patSet (measurableSet_cdisk' _ _) (measurableSet_cdisk' _ _) a b)

/-- **Lower table `Ψ_X⁻`** (Lemma 3.11(c), `bonus_tables`). -/
theorem table_le_Psi (a b : Bool) {r2hi : ℝ} (hr2 : 0 < nrm p2) (hr2hi : nrm p2 ≤ r2hi) {m : ℕ}
    (ρ : ℕ → ℝ) (hρ0 : 0 ≤ ρ 0) (hρm : ρ m ≤ nrm p2) (hρ : ∀ k < m, ρ k ≤ ρ (k + 1))
    (n : ℕ → ℕ) (v : ℕ → ℕ → ℝ) (hv : ∀ k < m, ∀ i < n k, v k i ≤ v k (i + 1))
    (hv0 : ∀ k < m, -Real.pi ≤ v k 0) (hvn : ∀ k < m, v k (n k) ≤ Real.pi) (lv : ℕ → ℕ → ℝ)
    (hl0 : ∀ k < m, ∀ i < n k, 0 ≤ lv k i)
    (hl : ∀ k < m, ∀ i < n k, 0 < lv k i → ∀ x : Pt, ρ k < nrm x → nrm x < ρ (k + 1) →
      v k i < argPt x → argPt x < v k (i + 1) →
      lv k i ≤ PE1 κ c t x p2 p3 *
        patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b x) :
    (Real.pi * r2hi ^ 2)⁻¹ * ∑ k ∈ Finset.range m, ((ρ (k + 1) ^ 2 - ρ k ^ 2) / 2) *
        ∑ i ∈ Finset.range (n k), lv k i * (v k (i + 1) - v k i) ≤ Psi κ c t p2 p3 a b := by
  set R : Set Pt := {q | nrm q < nrm p2}
  have hR : MeasurableSet R := measurableSet_lt continuous_nrm.measurable measurable_const
  set f : Pt → ℝ := fun x => PE1 κ c t x p2 p3 *
    patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b x
  have hf : IntegrableOn f R := by
    refine integrableOn_of_bdd (volume_D1d_ne_top p2)
      ((measurable_PE1 κ c t p2 p3).mul (measurable_patInd' κ c t p2 p3 a b)) (C := 1) fun x => ?_
    rw [abs_mul, abs_of_nonneg (PE1_nonneg _ _ _ _ _ _),
      abs_of_nonneg (patInd_nonneg _ _ _ _ _)]
    exact mul_le_one₀ ((abs_le.1 (abs_PE1_le κ c t x p2 p3)).2) (patInd_nonneg _ _ _ _ _)
      (patInd_le_one _ _ _ _ _)
  have hf0 : ∀ x ∈ R, 0 ≤ f x := fun x _ =>
    mul_nonneg (PE1_nonneg _ _ _ _ _ _) (patInd_nonneg _ _ _ _ _)
  have hint : ∑ k ∈ Finset.range m, ((ρ (k + 1) ^ 2 - ρ k ^ 2) / 2) *
      ∑ i ∈ Finset.range (n k), lv k i * (v k (i + 1) - v k i) ≤ ∫ x in R, f x := by
    refine steps_le_setIntegral hR hf hf0 hρ _ fun k hk => ?_
    have hρk : 0 ≤ ρ k := hρ0.trans (mono_of_succ hρ 0 k (Nat.zero_le _) hk.le)
    have hρk1 : ρ (k + 1) ≤ nrm p2 := (mono_of_succ hρ (k + 1) m hk le_rfl).trans hρm
    exact sweep_le_setIntegral (hR.inter (measurableSet_radStep ρ k))
      (hf.mono_set inter_subset_left) (fun x hx => hf0 x hx.1) hρk (hρ k hk) (v k) (hv k hk)
      (hv0 k hk) (hvn k hk) (lv k) (hl0 k hk) (fun i hi hpos x h1 h2 h3 h4 =>
        ⟨⟨show nrm x < nrm p2 from lt_of_lt_of_le h2 hρk1, h1, h2.le⟩,
          hl k hk i hi hpos x h1 h2 h3 h4⟩)
  have hS : 0 ≤ ∑ k ∈ Finset.range m, ((ρ (k + 1) ^ 2 - ρ k ^ 2) / 2) *
      ∑ i ∈ Finset.range (n k), lv k i * (v k (i + 1) - v k i) := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    have hρk : 0 ≤ ρ k := hρ0.trans (mono_of_succ hρ 0 k (Nat.zero_le _) hk'.le)
    have := hρ k hk'
    exact mul_nonneg (by nlinarith) (sum_pieces_nonneg (hv k hk') (hl0 k hk'))
  have hpi := Real.pi_pos
  have hinv : (Real.pi * r2hi ^ 2)⁻¹ ≤ (Real.pi * nrm p2 ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by gcongr)
  unfold Psi p1Avg
  calc (Real.pi * r2hi ^ 2)⁻¹ * _ ≤ (Real.pi * nrm p2 ^ 2)⁻¹ * _ :=
        mul_le_mul_of_nonneg_right hinv hS
    _ ≤ (Real.pi * nrm p2 ^ 2)⁻¹ * ∫ x in R, f x :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.2 (by positivity))

end Gap2

end

end TSPConstantL2
