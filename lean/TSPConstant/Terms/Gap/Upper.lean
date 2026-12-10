/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Gap.Mean
import TSPConstant.Terms.Gap.Ring
import TSPConstant.Terms.Gap.Radial

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist euclidNorm)

namespace WP_T6

/-! ### Plane facts -/

theorem euclidNorm_smul (t : ℝ) (p : Pt) : euclidNorm (t • p) = |t| * euclidNorm p := by
  unfold euclidNorm
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (t * p.1) ^ 2 + (t * p.2) ^ 2 = t ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

theorem euclidDist_smul_self (t : ℝ) (p : Pt) :
    euclidDist p (t • p) = |1 - t| * euclidNorm p := by
  unfold euclidDist BHHBounds.sqDist euclidNorm
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (p.1 - t * p.1) ^ 2 + (p.2 - t * p.2) ^ 2 = (1 - t) ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem abs_fst_le_euclidNorm (p : Pt) : |p.1| ≤ euclidNorm p :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])

theorem abs_snd_le_euclidNorm (p : Pt) : |p.2| ≤ euclidNorm p :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])

theorem euclidNorm_nonneg (p : Pt) : 0 ≤ euclidNorm p := Real.sqrt_nonneg _

theorem measurable_euclidNorm : Measurable euclidNorm := by
  unfold euclidNorm
  fun_prop

theorem measurable_norm0 : Measurable fun v : Fin 1 → Pt => euclidNorm (v 0) :=
  measurable_euclidNorm.comp (measurable_pi_apply 0)

/-- The plane disk of radius `R` lies in `cubeQ (1 + m + 1)` for all large `m`. -/
theorem eventually_ball_sub_cubeQ (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ q : Pt, euclidNorm q ≤ R → q ∈ cubeQ (1 + m + 1) := by
  have hlim : Tendsto (fun m : ℕ => Real.sqrt ((1 + m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (WP_P5c.tendsto_size 1))
  filter_upwards [hlim.eventually_gt_atTop (2 * R)] with m hm q hq
  have h1 := abs_fst_le_euclidNorm q
  have h2 := abs_snd_le_euclidNorm q
  simp only [cubeQ, mem_prod, mem_Ioc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> cases abs_le.mp (h1.trans hq) <;>
    cases abs_le.mp (h2.trans hq) <;> linarith

/-! ### The data of the majorant -/

variable {κ c ξ : ℝ} {C : GapCell}

/-- The moved point `u_l` at distance `r` from the origin on the ray of `v 0`. -/
def moved (r : ℝ) (v : Fin 1 → Pt) : Fin 1 → Pt := fun _ => (r / euclidNorm (v 0)) • v 0

theorem measurable_moved (r : ℝ) : Measurable (moved r) := by
  refine measurable_pi_iff.mpr fun _ => ?_
  have h1 : Measurable fun v : Fin 1 → Pt => r / euclidNorm (v 0) :=
    measurable_const.div measurable_norm0
  exact (h1.mul (measurable_pi_apply 0).fst).prodMk (h1.mul (measurable_pi_apply 0).snd)

theorem euclidNorm_moved {r : ℝ} (hr : 0 ≤ r) {v : Fin 1 → Pt} (hv : 0 < euclidNorm (v 0)) :
    euclidNorm (moved r v 0) = r := by
  simp only [moved]
  rw [euclidNorm_smul, abs_of_nonneg (div_nonneg hr hv.le), div_mul_cancel₀ _ hv.ne']

theorem euclidDist_moved (r : ℝ) {v : Fin 1 → Pt} (hv : 0 < euclidNorm (v 0)) :
    euclidDist (v 0) (moved r v 0) = |euclidNorm (v 0) - r| := by
  simp only [moved]
  rw [euclidDist_smul_self]
  calc |1 - r / euclidNorm (v 0)| * euclidNorm (v 0)
      = |(1 - r / euclidNorm (v 0)) * euclidNorm (v 0)| := by rw [abs_mul, abs_of_pos hv]
    _ = |euclidNorm (v 0) - r| := by
        congr 1
        field_simp

/-- The functional of the event `C', d₃(t 1) > τ` at the moved point. -/
def Fu (C' : GapCell) (τ : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 1 n) : ℝ≥0∞ :=
  {x : Fin n → Tor | trip (Dn x) (t 0) ∈ C'.box ∧ τ < third (Dn x) (t 1)}.indicator 1 x

theorem measurableSet_cellTail (C' : GapCell) (τ : ℝ) {n : ℕ} (i j : Fin n) :
    MeasurableSet {x : Fin n → Tor | trip (Dn x) i ∈ C'.box ∧ τ < third (Dn x) j} :=
  (measurableSet_cell C' i).inter (measurableSet_lt measurable_const (measurable_third_Dn j))

theorem Fu_meas (C' : GapCell) (τ : ℝ) : ∀ n (t : Tuple 1 n), Measurable fun x => Fu C' τ n x t :=
  fun _ t => measurable_const.indicator (measurableSet_cellTail C' τ (t 0) (t 1))

theorem condInt_Fu (C' : GapCell) (τ : ℝ) (m : ℕ) (w : Fin 1 → Pt) :
    WP_P3.condInt 1 (Fu C' τ) m w = torPi m {z |
      trip (Dn (marked (1 + m + 1) w z)) (stdTuple 1 m 0) ∈ C'.box ∧
        τ < third (Dn (marked (1 + m + 1) w z)) (stdTuple 1 m 1)} :=
  lintegral_indicator_comp (torPi m) (WP_P6.measurable_marked (1 + m + 1) w)
    (measurableSet_cellTail C' τ _ _)

theorem lintegral_Ff (κ c ξ : ℝ) (C : GapCell) (m : ℕ) (v : Fin 1 → Pt) :
    ∫⁻ z, Ff κ c ξ C (1 + m + 1) (marked (1 + m + 1) v z) (stdTuple 1 m) ∂torPi m =
      torPi m {z | trip (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∈ C.box ∧
        gap (Dn (marked (1 + m + 1) v z)) (pot κ c (Dn (marked (1 + m + 1) v z)))
          (stdTuple 1 m 0) (stdTuple 1 m 1) < ξ} :=
  lintegral_indicator_comp (torPi m) (WP_P6.measurable_marked (1 + m + 1) v)
    (measurableSet_cellGap κ c ξ C _ _)

/-- The cell `C_i` of Proposition 8.24. -/
def cellI (N : NbarData κ c ξ C) (i : ℕ) : GapCell := { C with s := N.σ i, s' := N.σ (i + 1) }

/-- The function `g(ρ) = (ρ - c - ξ)/κ - s'` of Proposition 8.24. -/
def gfun (κ c ξ : ℝ) (C : GapCell) (r : ℝ) : ℝ := (r - c - ξ) / κ - C.s'

theorem measurable_gfun (κ c ξ : ℝ) (C : GapCell) : Measurable (gfun κ c ξ C) := by
  unfold gfun
  fun_prop

/-- The radii `a + l h`, `l ≤ L`, of the circles. -/
def circR (N : NbarData κ c ξ C) : Finset ℝ :=
  (Finset.range (N.L + 1)).image fun l : ℕ => C.a + l * N.h

def ringSet (N : NbarData κ c ξ C) (l : ℕ) : Set (Fin 1 → Pt) :=
  {v | euclidNorm (v 0) ∈ Ioo (C.a + l * N.h) (C.a + (l + 1) * N.h)}

def circSet (N : NbarData κ c ξ C) : Set (Fin 1 → Pt) :=
  {v | euclidNorm (v 0) ∈ (circR N : Set ℝ)}

def tailSet (N : NbarData κ c ξ C) : Set (Fin 1 → Pt) :=
  {v | euclidNorm (v 0) ∈ Ioi (C.a + N.L * N.h)}

theorem measurableSet_ringSet (N : NbarData κ c ξ C) (l : ℕ) : MeasurableSet (ringSet N l) :=
  measurable_norm0 measurableSet_Ioo

theorem measurableSet_circSet (N : NbarData κ c ξ C) : MeasurableSet (circSet N) :=
  measurable_norm0 (circR N).measurableSet

theorem measurableSet_tailSet (N : NbarData κ c ξ C) : MeasurableSet (tailSet N) :=
  measurable_norm0 measurableSet_Ioi

/-- The ring term of the majorant: the probabilities of `C_i, d₃(u_l) > τ_{l,i}`. -/
def ringVal (N : NbarData κ c ξ C) (l m : ℕ) (v : Fin 1 → Pt) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range N.m,
    WP_P3.condInt 1 (Fu (cellI N i) (N.τ l i)) m (moved (C.a + l * N.h + N.ε) v)

/-- The tail term of the majorant. -/
def tailVal (κ c ξ : ℝ) (C : GapCell) (m : ℕ) (v : Fin 1 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (binTail m (ballProb (1 + m + 1) (gfun κ c ξ C (euclidNorm (v 0)))))

/-- **The majorant `B_m`** of `limsup_tuples_le_of_dominated` for `E_n[N_ξ; C]`. -/
def Bm (N : NbarData κ c ξ C) (m : ℕ) (v : Fin 1 → Pt) : ℝ≥0∞ :=
  ∑ l ∈ Finset.range N.L, (ringSet N l).indicator (ringVal N l m) v +
    (circSet N).indicator 1 v + (tailSet N).indicator (tailVal κ c ξ C m) v

/-- The corner sums of the summands of (8.14). -/
def csum (N : NbarData κ c ξ C) (l i : ℕ) : ℝ :=
  cornerSum (cellI N i) fun r => Gu r (N.τ l i) (C.a + l * N.h + N.ε)

/-- The radial limit `ψ` of the majorants. -/
def psiR (N : NbarData κ c ξ C) (r : ℝ) : ℝ≥0∞ :=
  ∑ l ∈ Finset.range N.L, (Ioo (C.a + l * N.h) (C.a + (l + 1) * N.h)).indicator
      (fun _ => ∑ i ∈ Finset.range N.m, ENNReal.ofReal (csum N l i)) r +
    (circR N : Set ℝ).indicator 1 r +
    (Ioi (C.a + N.L * N.h)).indicator (fun r => ENNReal.ofReal (poiTail (gfun κ c ξ C r))) r

/-- The dominating function. -/
def Hdom (N : NbarData κ c ξ C) (v : Fin 1 → Pt) : ℝ≥0∞ :=
  {v : Fin 1 → Pt | euclidNorm (v 0) ≤ C.a + N.L * N.h}.indicator
      (fun _ => (N.L * N.m + 1 : ℝ≥0∞)) v +
    ENNReal.ofReal (tailG (gfun κ c ξ C (euclidNorm (v 0))))

/-! ### Facts on the cells `C_i` -/

theorem sigma_nonneg (N : NbarData κ c ξ C) (hs : 0 ≤ C.s) {i : ℕ} (hi : i ≤ N.m) :
    0 ≤ N.σ i := by
  have hmono : ∀ j ≤ i, N.σ 0 ≤ N.σ j := by
    intro j hj
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (N.σ_lt j (by omega)).le
  rw [← N.σ_zero] at hs
  exact hs.trans (hmono i le_rfl)

theorem cellI_ok (N : NbarData κ c ξ C)
    (hC : 0 ≤ C.a ∧ C.a < C.a' ∧ 0 ≤ C.b ∧ C.b < C.b' ∧ 0 ≤ C.s ∧ C.s < C.s') {i : ℕ}
    (hi : i < N.m) :
    0 ≤ (cellI N i).a ∧ (cellI N i).a ≤ (cellI N i).a' ∧ 0 ≤ (cellI N i).b ∧
      (cellI N i).b ≤ (cellI N i).b' ∧ 0 ≤ (cellI N i).s ∧ (cellI N i).s ≤ (cellI N i).s' :=
  ⟨hC.1, hC.2.1.le, hC.2.2.1, hC.2.2.2.1.le, sigma_nonneg N hC.2.2.2.2.1 hi.le,
    (N.σ_lt i hi).le⟩

theorem tendsto_condInt_Fu (N : NbarData κ c ξ C)
    (hC : 0 ≤ C.a ∧ C.a < C.a' ∧ 0 ≤ C.b ∧ C.b < C.b' ∧ 0 ≤ C.s ∧ C.s < C.s') {l i : ℕ}
    (hl : l < N.L) (hi : i < N.m) (w : Fin 1 → Pt) (hw : euclidNorm (w 0) = C.a + l * N.h + N.ε) :
    Tendsto (fun m => WP_P3.condInt 1 (Fu (cellI N i) (N.τ l i)) m w) atTop
      (𝓝 (ENNReal.ofReal (csum N l i))) := by
  have h := tendsto_torPi_cell_Gu (cellI N i) (cellI_ok N hC hi) (N.τ_le l hl i hi).1 w
  rw [hw] at h
  refine ((ENNReal.tendsto_ofReal h).congr fun m => ?_)
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), condInt_Fu]

theorem csum_nonneg (N : NbarData κ c ξ C)
    (hC : 0 ≤ C.a ∧ C.a < C.a' ∧ 0 ≤ C.b ∧ C.b < C.b' ∧ 0 ≤ C.s ∧ C.s < C.s') {l i : ℕ}
    (hl : l < N.L) (hi : i < N.m) : 0 ≤ csum N l i := by
  have hr : 0 ≤ C.a + l * N.h + N.ε := by
    have := mul_nonneg (Nat.cast_nonneg l) N.h_pos.le
    linarith [hC.1, N.ε_pos]
  have h := tendsto_torPi_cell_Gu (cellI N i) (cellI_ok N hC hi) (N.τ_le l hl i hi).1
    (fun _ => ((C.a + l * N.h + N.ε, 0) : Pt))
  have hn : euclidNorm ((C.a + l * N.h + N.ε, 0) : Pt) = C.a + l * N.h + N.ε := by
    have h2 : ((C.a + l * N.h + N.ε, 0) : Pt).1 ^ 2 + ((C.a + l * N.h + N.ε, 0) : Pt).2 ^ 2 =
        (C.a + l * N.h + N.ε) ^ 2 := by simp
    unfold euclidNorm
    rw [h2, Real.sqrt_sq hr]
  rw [hn] at h
  exact ge_of_tendsto' h fun m => ENNReal.toReal_nonneg

/-! ### The hypotheses of `limsup_tuples_le_of_dominated` -/

theorem measurable_Bm (N : NbarData κ c ξ C) (m : ℕ) : Measurable (Bm N m) := by
  unfold Bm
  refine (Measurable.add ?_ (measurable_one.indicator (measurableSet_circSet N))).add
    (Measurable.indicator ?_ (measurableSet_tailSet N))
  · refine Finset.measurable_sum _ fun l _ => Measurable.indicator ?_ (measurableSet_ringSet N l)
    exact Finset.measurable_sum _ fun i _ =>
      (WP_P3.measurable_condInt 1 _ (Fu_meas _ _) m).comp (measurable_moved _)
  · exact ENNReal.measurable_ofReal.comp ((measurable_binTail_ballProb m (1 + m + 1)).comp
      ((measurable_gfun κ c ξ C).comp measurable_norm0))

theorem condInt_le_one (C' : GapCell) (τ : ℝ) (m : ℕ) (w : Fin 1 → Pt) :
    WP_P3.condInt 1 (Fu C' τ) m w ≤ 1 := by
  rw [condInt_Fu]
  exact prob_le_one

theorem ringVal_le (N : NbarData κ c ξ C) (l m : ℕ) (v : Fin 1 → Pt) :
    ringVal N l m v ≤ N.m := by
  unfold ringVal
  calc ∑ i ∈ Finset.range N.m, WP_P3.condInt 1 (Fu (cellI N i) (N.τ l i)) m
        (moved (C.a + l * N.h + N.ε) v)
      ≤ ∑ _i ∈ Finset.range N.m, (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun i _ => condInt_le_one _ _ _ _
    _ = N.m := by simp

theorem gfun_pos (hκ : 0 < κ) (N : NbarData κ c ξ C) {r : ℝ} (hr : C.a + N.L * N.h ≤ r) :
    0 < gfun κ c ξ C r := by
  have hg := N.g_pos
  unfold gfun
  have := div_le_div_of_nonneg_right (by linarith : C.a + N.L * N.h - c - ξ ≤ r - c - ξ) hκ.le
  linarith

theorem eventually_Bm_le_Hdom (N : NbarData κ c ξ C) :
    ∀ᶠ m : ℕ in atTop, ∀ v, Bm N m v ≤ Hdom N v := by
  filter_upwards [eventually_binTail_ballProb_le_tailG 1] with m hm v
  unfold Bm Hdom
  by_cases hb : euclidNorm (v 0) ≤ C.a + N.L * N.h
  · have ht : v ∉ tailSet N := fun h => absurd hb (not_le.mpr h)
    rw [indicator_of_notMem ht, add_zero, indicator_of_mem (show v ∈ {v : Fin 1 → Pt |
      euclidNorm (v 0) ≤ C.a + N.L * N.h} from hb)]
    refine le_add_right (add_le_add ?_ ?_)
    · calc ∑ l ∈ Finset.range N.L, (ringSet N l).indicator (ringVal N l m) v
          ≤ ∑ _l ∈ Finset.range N.L, (N.m : ℝ≥0∞) :=
            Finset.sum_le_sum fun l _ => indicator_apply_le' (fun _ => ringVal_le N l m v)
              fun _ => zero_le
        _ = N.L * N.m := by simp
    · exact indicator_apply_le' (fun _ => le_rfl) fun _ => zero_le
  · push Not at hb
    have hr : ∀ l ∈ Finset.range N.L, v ∉ ringSet N l := by
      intro l hl h
      have h2 := h.2
      have hlL : (l : ℝ) + 1 ≤ N.L := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hl)
      have := mul_le_mul_of_nonneg_right hlL N.h_pos.le
      linarith
    have hc : v ∉ circSet N := by
      intro h
      have h' : euclidNorm (v 0) ∈ circR N := h
      obtain ⟨l, hl, hl'⟩ := Finset.mem_image.mp h'
      have hlL : (l : ℝ) ≤ N.L := by
        have := Finset.mem_range.mp hl
        exact_mod_cast (show l ≤ N.L by omega)
      have := mul_le_mul_of_nonneg_right hlL N.h_pos.le
      linarith
    rw [Finset.sum_eq_zero fun l hl => indicator_of_notMem (hr l hl) _, indicator_of_notMem hc,
      zero_add, zero_add, indicator_of_mem (show v ∈ tailSet N from hb)]
    rw [indicator_of_notMem (show v ∉ {v : Fin 1 → Pt | euclidNorm (v 0) ≤ C.a + N.L * N.h}
      from not_le.mpr hb), zero_add]
    exact ENNReal.ofReal_le_ofReal (hm _)

theorem lintegral_Hdom_ne_top (hκ : 0 < κ) (N : NbarData κ c ξ C) :
    ∫⁻ v, Hdom N v ≠ ∞ := by
  unfold Hdom
  have hs : MeasurableSet {v : Fin 1 → Pt | euclidNorm (v 0) ≤ C.a + N.L * N.h} :=
    measurable_norm0 measurableSet_Iic
  have hm1 : Measurable fun v : Fin 1 → Pt =>
      {v : Fin 1 → Pt | euclidNorm (v 0) ≤ C.a + N.L * N.h}.indicator
        (fun _ => (N.L * N.m + 1 : ℝ≥0∞)) v := measurable_const.indicator hs
  rw [lintegral_add_left hm1]
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · rw [lintegral_indicator_const hs]
    refine ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _), ENNReal.one_ne_top⟩) ?_
    have hmp := volume_preserving_funUnique (Fin 1) Pt
    have h1 : volume {v : Fin 1 → Pt | euclidNorm (v 0) ≤ C.a + N.L * N.h} =
        volume {p : Pt | euclidNorm p ≤ C.a + N.L * N.h} :=
      hmp.measure_preimage (measurable_euclidNorm measurableSet_Iic).nullMeasurableSet
    rw [h1]
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (t := BHHBounds.disk (0, 0)
      |C.a + N.L * N.h|) fun p hp => ?_) ?_)
    · simp only [mem_ofPred_eq] at hp
      simp only [BHHBounds.disk, BHHBounds.sqDist, mem_ofPred_eq, sub_zero, sq_abs]
      have h0 := euclidNorm_nonneg p
      have hsq : euclidNorm p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    · rw [BHHBounds.Geometry.volume_disk _ (abs_nonneg _)]
      exact ENNReal.ofReal_lt_top
  · have h := lintegral_tailG_affine_fin_one_ne_top (α := 1 / κ) (by positivity)
      (-(c + ξ) / κ - C.s')
    refine ne_of_eq_of_ne (lintegral_congr fun v => ?_) h
    congr 2
    unfold gfun
    field_simp
    ring

theorem eventually_le_Bm (hκ : 0 < κ) (hκ1 : κ ≤ 1) (N : NbarData κ c ξ C)
    (hC : 0 ≤ C.a ∧ C.a < C.a' ∧ 0 ≤ C.b ∧ C.b < C.b' ∧ 0 ≤ C.s ∧ C.s < C.s') :
    ∀ᶠ m : ℕ in atTop, ∀ v : Fin 1 → Pt, (∀ j, v j ∈ cubeQ (1 + m + 1)) →
      ∫⁻ z, Ff κ c ξ C (1 + m + 1) (marked (1 + m + 1) v z) (stdTuple 1 m) ∂torPi m ≤
        Bm N m v := by
  filter_upwards [eventually_ge_atTop 2, eventually_ball_sub_cubeQ (C.a + N.L * N.h + N.h)]
    with m hm hcube v hv
  have hv0 := hv 0
  have hh := N.h_pos
  rw [lintegral_Ff]
  by_cases hc : v ∈ circSet N
  · calc _ ≤ (1 : ℝ≥0∞) := prob_le_one
      _ = (circSet N).indicator 1 v := by rw [indicator_of_mem hc]; rfl
      _ ≤ Bm N m v := le_add_right le_add_self
  by_cases ha : euclidNorm (v 0) ≤ C.a
  · have hempty : {z : Fin m → Tor | trip (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∈ C.box ∧
        gap (Dn (marked (1 + m + 1) v z)) (pot κ c (Dn (marked (1 + m + 1) v z)))
          (stdTuple 1 m 0) (stdTuple 1 m 1) < ξ} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have h1 : kth (Dn (marked (1 + m + 1) v z)) 1 (stdTuple 1 m 0) ≤ euclidNorm (v 0) := by
        rw [kth_le_iff (n := 1 + m + 1) le_rfl (by omega)]
        exact Finset.card_pos.mpr ⟨stdTuple 1 m 1, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨(stdTuple_zero_ne_one m).symm, Finset.mem_univ _⟩,
            (WP_P6.Dn_marked_zero_one v hv0 z).le⟩⟩
      have hbox := hz.1
      simp only [trip, GapCell.box, mem_prod, mem_Ioc] at hbox
      linarith [hbox.1.1]
    rw [hempty, measure_empty]
    exact zero_le
  push Not at ha
  by_cases ht : C.a + N.L * N.h < euclidNorm (v 0)
  · calc _ ≤ torPi m {z | gfun κ c ξ C (euclidNorm (v 0)) <
          third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)} := by
          refine measure_mono fun z hz => ?_
          obtain ⟨hbox, hgap⟩ := hz
          have hgap' := lt_of_le_of_lt (le_max_left _ _) hgap
          simp only [pot, WP_P6.Dn_marked_zero_one v hv0 z] at hgap'
          simp only [trip, GapCell.box, mem_prod, mem_Ioc] at hbox
          have hs := hbox.2.2.2
          change gfun κ c ξ C (euclidNorm (v 0)) <
            third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)
          unfold gfun
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hκ]
          have := mul_le_mul_of_nonneg_left hs hκ.le
          linarith
      _ ≤ tailVal κ c ξ C m v := torPi_third_gt_le_binTail 1 m (by omega) v 1 _
      _ = (tailSet N).indicator (tailVal κ c ξ C m) v := (indicator_of_mem ht _).symm
      _ ≤ Bm N m v := le_add_self
  push Not at ht
  -- the ring that contains `v`
  have hx0 : 0 ≤ (euclidNorm (v 0) - C.a) / N.h := div_nonneg (by linarith) hh.le
  obtain ⟨l, hl⟩ : ∃ l, l = ⌊(euclidNorm (v 0) - C.a) / N.h⌋₊ := ⟨_, rfl⟩
  have hl1 : (l : ℝ) ≤ (euclidNorm (v 0) - C.a) / N.h := by rw [hl]; exact Nat.floor_le hx0
  have hl2 : (euclidNorm (v 0) - C.a) / N.h < l + 1 := by rw [hl]; exact Nat.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hl1
  rw [div_lt_iff₀ hh] at hl2
  have hxL : (euclidNorm (v 0) - C.a) / N.h ≤ N.L := by rw [div_le_iff₀ hh]; linarith
  have hlL1 : l ≤ N.L := by
    rw [hl]
    exact (Nat.floor_mono hxL).trans (Nat.floor_natCast N.L).le
  have hne : C.a + l * N.h ≠ euclidNorm (v 0) := by
    intro h
    exact hc (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨l, Finset.mem_range.mpr (by omega), h⟩))
  have hρ1 : C.a + l * N.h < euclidNorm (v 0) := lt_of_le_of_ne (by linarith) hne
  have hρ2 : euclidNorm (v 0) < C.a + (l + 1) * N.h := by linarith
  have hlL : l < N.L := by
    by_contra hge
    have hlv : l = N.L := by omega
    rw [hlv] at hρ1
    linarith
  have hρpos : 0 < euclidNorm (v 0) := by linarith [hC.1]
  have hr0 : 0 ≤ C.a + l * N.h + N.ε := by
    have := mul_nonneg (Nat.cast_nonneg l) hh.le
    linarith [hC.1, N.ε_pos]
  have hu0 := euclidNorm_moved hr0 hρpos
  have hlL' : (l : ℝ) + 1 ≤ N.L := by exact_mod_cast Nat.succ_le_of_lt hlL
  have hu : moved (C.a + l * N.h + N.ε) v 0 ∈ cubeQ (1 + m + 1) := by
    refine hcube _ ?_
    rw [hu0]
    have := mul_le_mul_of_nonneg_right hlL' hh.le
    linarith [N.ε_lt]
  have hdist : euclidDist (v 0) (moved (C.a + l * N.h + N.ε) v 0) =
      |euclidNorm (v 0) - euclidNorm (moved (C.a + l * N.h + N.ε) v 0)| := by
    rw [hu0]
    exact euclidDist_moved _ hρpos
  have hring : v ∈ ringSet N l := ⟨hρ1, hρ2⟩
  calc _ ≤ torPi m ((⋃ i ∈ Finset.range N.m, {z : Fin m → Tor |
          trip (Dn (marked (1 + m + 1) (moved (C.a + l * N.h + N.ε) v) z)) (stdTuple 1 m 0) ∈
            (cellI N i).box ∧ N.τ l i <
            third (Dn (marked (1 + m + 1) (moved (C.a + l * N.h + N.ε) v) z))
              (stdTuple 1 m 1)}) ∪
          {z | ∃ j, z j = iota (1 + m + 1) (moved (C.a + l * N.h + N.ε) v 0)}) := by
        refine measure_mono fun z hz => ?_
        by_cases hnull : ∃ j, z j = iota (1 + m + 1) (moved (C.a + l * N.h + N.ε) v 0)
        · exact Or.inr hnull
        · push Not at hnull
          obtain ⟨i, hi, hEu⟩ := ring_event hκ hκ1 N hC.1 hm hv0 hu hρ1 hρ2 hu0 hdist hlL z
            hnull hz
          exact Or.inl (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, hEu⟩)
    _ ≤ torPi m (⋃ i ∈ Finset.range N.m, {z : Fin m → Tor |
          trip (Dn (marked (1 + m + 1) (moved (C.a + l * N.h + N.ε) v) z)) (stdTuple 1 m 0) ∈
            (cellI N i).box ∧ N.τ l i <
            third (Dn (marked (1 + m + 1) (moved (C.a + l * N.h + N.ε) v) z))
              (stdTuple 1 m 1)}) +
          torPi m {z | ∃ j, z j = iota (1 + m + 1) (moved (C.a + l * N.h + N.ε) v 0)} :=
        measure_union_le _ _
    _ ≤ ringVal N l m v := by
        rw [torPi_exists_eq, add_zero]
        refine (measure_biUnion_finset_le _ _).trans (le_of_eq ?_)
        unfold ringVal
        exact Finset.sum_congr rfl fun i _ => (condInt_Fu _ _ m _).symm
    _ = (ringSet N l).indicator (ringVal N l m) v := (indicator_of_mem hring _).symm
    _ ≤ ∑ l' ∈ Finset.range N.L, (ringSet N l').indicator (ringVal N l' m) v :=
        Finset.single_le_sum (f := fun l' => (ringSet N l').indicator (ringVal N l' m) v)
          (fun _ _ => zero_le) (Finset.mem_range.mpr hlL)
    _ ≤ Bm N m v := le_add_right (le_add_right le_rfl)

theorem tendsto_Bm (hκ : 0 < κ) (N : NbarData κ c ξ C)
    (hC : 0 ≤ C.a ∧ C.a < C.a' ∧ 0 ≤ C.b ∧ C.b < C.b' ∧ 0 ≤ C.s ∧ C.s < C.s') (v : Fin 1 → Pt) :
    Tendsto (fun m => Bm N m v) atTop (𝓝 (psiR N (euclidNorm (v 0)))) := by
  unfold Bm psiR
  refine (Tendsto.add (tendsto_finsetSum _ fun l hl => ?_) ?_).add ?_
  · by_cases hv : v ∈ ringSet N l
    · have hv' : euclidNorm (v 0) ∈ Ioo (C.a + l * N.h) (C.a + (l + 1) * N.h) := hv
      simp only [indicator_of_mem hv, indicator_of_mem hv']
      unfold ringVal
      have hr0 : 0 ≤ C.a + l * N.h + N.ε := by
        have := mul_nonneg (Nat.cast_nonneg l) N.h_pos.le
        linarith [hC.1, N.ε_pos]
      have hρ : 0 < euclidNorm (v 0) := by
        have := mul_nonneg (Nat.cast_nonneg l) N.h_pos.le
        linarith [hv'.1, hC.1]
      exact tendsto_finsetSum _ fun i hi => tendsto_condInt_Fu N hC (Finset.mem_range.mp hl)
        (Finset.mem_range.mp hi) _ (euclidNorm_moved hr0 hρ)
    · have hv' : euclidNorm (v 0) ∉ Ioo (C.a + l * N.h) (C.a + (l + 1) * N.h) := hv
      simp only [indicator_of_notMem hv, indicator_of_notMem hv']
      exact tendsto_const_nhds
  · have : (circSet N).indicator (1 : (Fin 1 → Pt) → ℝ≥0∞) v =
        (circR N : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (euclidNorm (v 0)) := by
      by_cases h : v ∈ circSet N
      · rw [indicator_of_mem h, indicator_of_mem (show euclidNorm (v 0) ∈ (circR N : Set ℝ)
          from h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (show euclidNorm (v 0) ∉
          (circR N : Set ℝ) from h)]
    rw [this]
    exact tendsto_const_nhds
  · by_cases ht : v ∈ tailSet N
    · have ht' : euclidNorm (v 0) ∈ Ioi (C.a + N.L * N.h) := ht
      simp only [indicator_of_mem ht, indicator_of_mem ht']
      exact ENNReal.tendsto_ofReal (tendsto_binTail_ballProb 1 (gfun_pos hκ N (le_of_lt ht')).le)
    · have ht' : euclidNorm (v 0) ∉ Ioi (C.a + N.L * N.h) := ht
      simp only [indicator_of_notMem ht, indicator_of_notMem ht']
      exact tendsto_const_nhds

theorem measurable_two_pi_mul : Measurable fun r : ℝ => ENNReal.ofReal (2 * Real.pi * r) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)

theorem measurable_psiR (N : NbarData κ c ξ C) : Measurable (psiR N) := by
  unfold psiR
  refine (Measurable.add ?_ (measurable_one.indicator (circR N).measurableSet)).add
    (Measurable.indicator ?_ measurableSet_Ioi)
  · exact Finset.measurable_sum _ fun l _ => measurable_const.indicator measurableSet_Ioo
  · exact ENNReal.measurable_ofReal.comp (continuous_poiTail.measurable.comp
      (measurable_gfun κ c ξ C))

theorem area_nonneg (N : NbarData κ c ξ C) (ha : 0 ≤ C.a) (l : ℕ) :
    0 ≤ Real.pi * ((C.a + (l + 1) * N.h) ^ 2 - (C.a + l * N.h) ^ 2) := by
  have h1 := mul_nonneg (Nat.cast_nonneg l) N.h_pos.le
  have h3 : 0 ≤ C.a + l * N.h := by linarith
  have h4 : 0 ≤ (C.a + l * N.h) * N.h := mul_nonneg h3 N.h_pos.le
  have hA : 0 ≤ (C.a + (l + 1) * N.h) ^ 2 - (C.a + l * N.h) ^ 2 := by nlinarith [N.h_pos]
  exact mul_nonneg Real.pi_pos.le hA

/-- `N̄_ξ(C) ≥ 0`. -/
theorem Nbar_value_nonneg (hκ : 0 < κ) (N : NbarData κ c ξ C)
    (hC : 0 ≤ C.a ∧ C.a < C.a' ∧ 0 ≤ C.b ∧ C.b < C.b' ∧ 0 ≤ C.s ∧ C.s < C.s') :
    0 ≤ N.value := by
  dsimp only [NbarData.value]
  refine add_nonneg (Finset.sum_nonneg fun l hl => mul_nonneg (area_nonneg N hC.1 l)
    (Finset.sum_nonneg fun i hi =>
      csum_nonneg N hC (Finset.mem_range.mp hl) (Finset.mem_range.mp hi))) ?_
  have hmax : 0 < max κ ((C.a + N.L * N.h) / ((C.a + N.L * N.h - c - ξ) / κ - C.s')) :=
    lt_of_lt_of_le hκ (le_max_left _ _)
  positivity

theorem lintegral_mul_indicator {s : Set ℝ} (hs : MeasurableSet s) (f g : ℝ → ℝ≥0∞) :
    ∫⁻ r, f r * s.indicator g r = ∫⁻ r in s, f r * g r := by
  rw [← lintegral_indicator hs]
  exact lintegral_congr fun r => (indicator_mul_right s f g).symm

/-- `∫ ψ ≤ N̄_ξ(C)` (paper:2101-2108). -/
theorem lintegral_psi_le (hκ : 0 < κ) (N : NbarData κ c ξ C)
    (hC : 0 ≤ C.a ∧ C.a < C.a' ∧ 0 ≤ C.b ∧ C.b < C.b' ∧ 0 ≤ C.s ∧ C.s < C.s') :
    ∫⁻ v : Fin 1 → Pt, psiR N (euclidNorm (v 0)) ≤ ENNReal.ofReal N.value := by
  rw [show (∫⁻ v : Fin 1 → Pt, psiR N (euclidNorm (v 0))) = ∫⁻ p : Pt, psiR N (euclidNorm p)
      from WP_P6.lintegral_fin_one (f := fun p => psiR N (euclidNorm p)),
    BHHBounds.Geometry.lintegral_radial_eq (measurable_psiR N)]
  refine (setLIntegral_le_lintegral _ _).trans ?_
  have hS : ∀ l : ℕ, Measurable fun r : ℝ => ENNReal.ofReal (2 * Real.pi * r) *
      (Ioo (C.a + l * N.h) (C.a + (l + 1) * N.h)).indicator
        (fun _ => ∑ i ∈ Finset.range N.m, ENNReal.ofReal (csum N l i)) r := fun l =>
    measurable_two_pi_mul.mul (measurable_const.indicator measurableSet_Ioo)
  have hK : Measurable fun r : ℝ => ENNReal.ofReal (2 * Real.pi * r) *
      (circR N : Set ℝ).indicator 1 r :=
    measurable_two_pi_mul.mul (measurable_one.indicator (circR N).measurableSet)
  unfold psiR
  simp only [mul_add, Finset.mul_sum]
  have hm2 : Measurable fun r : ℝ => ∑ l ∈ Finset.range N.L, ENNReal.ofReal (2 * Real.pi * r) *
      (Ioo (C.a + l * N.h) (C.a + (l + 1) * N.h)).indicator
        (fun _ => ∑ i ∈ Finset.range N.m, ENNReal.ofReal (csum N l i)) r :=
    Finset.measurable_sum _ fun l _ => hS l
  have hm1 : Measurable fun r : ℝ => (∑ l ∈ Finset.range N.L, ENNReal.ofReal (2 * Real.pi * r) *
      (Ioo (C.a + l * N.h) (C.a + (l + 1) * N.h)).indicator
        (fun _ => ∑ i ∈ Finset.range N.m, ENNReal.ofReal (csum N l i)) r) +
      ENNReal.ofReal (2 * Real.pi * r) * (circR N : Set ℝ).indicator 1 r := hm2.add hK
  rw [lintegral_add_left hm1, lintegral_add_left hm2, lintegral_finsetSum _ fun l _ => hS l]
  -- the three parts
  have hring : ∀ l ∈ Finset.range N.L, ∫⁻ r, ENNReal.ofReal (2 * Real.pi * r) *
      (Ioo (C.a + l * N.h) (C.a + (l + 1) * N.h)).indicator
        (fun _ => ∑ i ∈ Finset.range N.m, ENNReal.ofReal (csum N l i)) r =
      ENNReal.ofReal (Real.pi * ((C.a + (l + 1) * N.h) ^ 2 - (C.a + l * N.h) ^ 2) *
        ∑ i ∈ Finset.range N.m, csum N l i) := by
    intro l hl
    have h0 : 0 ≤ C.a + l * N.h := by
      have := mul_nonneg (Nat.cast_nonneg l) N.h_pos.le
      linarith [hC.1]
    have h01 : C.a + l * N.h ≤ C.a + (l + 1) * N.h := by nlinarith [N.h_pos]
    rw [lintegral_mul_indicator measurableSet_Ioo,
      lintegral_mul_const _ measurable_two_pi_mul,
      lintegral_Ioo_two_pi_mul h0 h01, ← ENNReal.ofReal_sum_of_nonneg fun i hi =>
        csum_nonneg N hC (Finset.mem_range.mp hl) (Finset.mem_range.mp hi),
      ← ENNReal.ofReal_mul (area_nonneg N hC.1 l)]
  have hcirc : ∫⁻ r, ENNReal.ofReal (2 * Real.pi * r) * (circR N : Set ℝ).indicator 1 r = 0 := by
    rw [lintegral_mul_indicator (circR N).measurableSet]
    exact setLIntegral_measure_zero _ _ ((circR N).measure_zero _)
  have htail : ∫⁻ r, ENNReal.ofReal (2 * Real.pi * r) * (Ioi (C.a + N.L * N.h)).indicator
      (fun r => ENNReal.ofReal (poiTail (gfun κ c ξ C r))) r ≤
      ENNReal.ofReal (κ * max κ ((C.a + N.L * N.h) / ((C.a + N.L * N.h - c - ξ) / κ - C.s')) *
        Real.exp (-(Real.pi * ((C.a + N.L * N.h - c - ξ) / κ - C.s') ^ 2)) *
        (Real.pi ^ 2 * ((C.a + N.L * N.h - c - ξ) / κ - C.s') ^ 4 / 2 +
          2 * Real.pi * ((C.a + N.L * N.h - c - ξ) / κ - C.s') ^ 2 + 3)) := by
    rw [lintegral_mul_indicator measurableSet_Ioi]
    have h0 : 0 ≤ C.a + N.L * N.h := by
      have := mul_nonneg (Nat.cast_nonneg N.L) N.h_pos.le
      linarith [hC.1]
    exact lintegral_tail_le hκ h0 N.g_pos
  rw [Finset.sum_congr rfl hring, hcirc, add_zero]
  refine (add_le_add le_rfl htail).trans (le_of_eq ?_)
  have hR : 0 ≤ ∑ l ∈ Finset.range N.L, Real.pi * ((C.a + (l + 1) * N.h) ^ 2 -
      (C.a + l * N.h) ^ 2) * ∑ i ∈ Finset.range N.m, csum N l i :=
    Finset.sum_nonneg fun l hl => mul_nonneg (area_nonneg N hC.1 l)
      (Finset.sum_nonneg fun i hi =>
        csum_nonneg N hC (Finset.mem_range.mp hl) (Finset.mem_range.mp hi))
  have hT : 0 ≤ κ * max κ ((C.a + N.L * N.h) / ((C.a + N.L * N.h - c - ξ) / κ - C.s')) *
      Real.exp (-(Real.pi * ((C.a + N.L * N.h - c - ξ) / κ - C.s') ^ 2)) *
      (Real.pi ^ 2 * ((C.a + N.L * N.h - c - ξ) / κ - C.s') ^ 4 / 2 +
        2 * Real.pi * ((C.a + N.L * N.h - c - ξ) / κ - C.s') ^ 2 + 3) := by
    have hmax : 0 < max κ ((C.a + N.L * N.h) / ((C.a + N.L * N.h - c - ξ) / κ - C.s')) :=
      lt_of_lt_of_le hκ (le_max_left _ _)
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun l hl => mul_nonneg (area_nonneg N hC.1 l)
      (Finset.sum_nonneg fun i hi =>
        csum_nonneg N hC (Finset.mem_range.mp hl) (Finset.mem_range.mp hi)),
    ← ENNReal.ofReal_add hR hT]
  rfl

/-- **Proposition 8.24** (`prop:gapcells`) in the limit form: the upper limit of `E_n[N_ξ; C]` is
at most `N̄_ξ(C)` of (8.14). -/
theorem limsup_Qn_le (hκ : 0 < κ) (hκ1 : κ ≤ 1) (N : NbarData κ c ξ C)
    (hC : 0 ≤ C.a ∧ C.a < C.a' ∧ 0 ≤ C.b ∧ C.b < C.b' ∧ 0 ≤ C.s ∧ C.s < C.s') :
    limsup (Qn κ c ξ C) atTop ≤ ENNReal.ofReal N.value :=
  (limsup_tuples_le_of_dominated 1 (Ff κ c ξ C) (Ff_perm κ c ξ C) (Ff_trans κ c ξ C)
    (Ff_meas κ c ξ C) (fun v => psiR N (euclidNorm (v 0))) (Hdom N)
    (lintegral_Hdom_ne_top hκ N) (Bm N) (measurable_Bm N) (eventually_le_Bm hκ hκ1 N hC)
    (eventually_Bm_le_Hdom N) (tendsto_Bm hκ N hC)).trans (lintegral_psi_le hκ N hC)

end WP_T6

end

end TSPConstant
