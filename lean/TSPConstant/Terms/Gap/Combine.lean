/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.GapDeg
import TSPConstant.Prob.Tail

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist euclidNorm)

namespace WP_T6

/-! ### The combination of lower and upper limits -/

theorem ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) :=
  Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
    (fun _ _ => ENNReal.ofReal_add_le) s f

/-- If `∑ wᵢ Pᵢ(n) ≤ u(n) + ∑ (wᵢ/2) Qᵢ(n)` eventually, with lower limits of `Pᵢ` and upper limits
of `Qᵢ`, then `u` has lower limit at least `∑ wᵢ (pᵢ - qᵢ/2)` (the limit step of (8.15)). -/
theorem le_liminf_of_parts {ι : Type*} [Fintype ι] (u : ℕ → ℝ≥0∞) (w pl nb : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hnb : ∀ i, 0 ≤ nb i) (P Q : ι → ℕ → ℝ≥0∞)
    (hP : ∀ i, ENNReal.ofReal (pl i) ≤ liminf (P i) atTop)
    (hQ : ∀ i, limsup (Q i) atTop ≤ ENNReal.ofReal (nb i))
    (hineq : ∀ᶠ n in atTop, ∑ i, ENNReal.ofReal (w i) * P i n ≤
      u n + ∑ i, ENNReal.ofReal (w i / 2) * Q i n) :
    ENNReal.ofReal (∑ i, w i * (pl i - nb i / 2)) ≤ liminf u atTop := by
  set V := ∑ i, w i * (pl i - nb i / 2) with hV
  set K := ∑ i, w i with hK
  have key : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal (V - 3 / 2 * K * δ) ≤ liminf u atTop := by
    intro δ hδ
    have hP' : ∀ i, ∀ᶠ n in atTop, ENNReal.ofReal (pl i - δ) ≤ P i n := by
      intro i
      by_cases h : pl i - δ ≤ 0
      · exact Eventually.of_forall fun n => by
          rw [ENNReal.ofReal_of_nonpos h]
          exact zero_le
      · have h' : 0 < pl i - δ := lt_of_not_ge h
        have hlt : ENNReal.ofReal (pl i - δ) < liminf (P i) atTop :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) (hP i)
        exact (eventually_lt_of_lt_liminf hlt).mono fun n hn => hn.le
    have hQ' : ∀ i, ∀ᶠ n in atTop, Q i n ≤ ENNReal.ofReal (nb i + δ) := by
      intro i
      have hlt : limsup (Q i) atTop < ENNReal.ofReal (nb i + δ) :=
        lt_of_le_of_lt (hQ i)
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hnb i])).mpr (by linarith))
      exact (eventually_lt_of_limsup_lt hlt).mono fun n hn => hn.le
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hineq, eventually_all.mpr hP', eventually_all.mpr hQ'] with n hn hPn hQn
    have hL : ENNReal.ofReal (∑ i, w i * (pl i - δ)) ≤ ∑ i, ENNReal.ofReal (w i) * P i n := by
      refine (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [ENNReal.ofReal_mul (hw i)]
      exact mul_le_mul' le_rfl (hPn i)
    have hnn : ∀ i, 0 ≤ w i / 2 * (nb i + δ) := fun i =>
      mul_nonneg (by linarith [hw i]) (by linarith [hnb i])
    have hR : ∑ i, ENNReal.ofReal (w i / 2) * Q i n ≤
        ENNReal.ofReal (∑ i, w i / 2 * (nb i + δ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [ENNReal.ofReal_mul (by linarith [hw i])]
      exact mul_le_mul' le_rfl (hQn i)
    have h1 := hL.trans (hn.trans (add_le_add le_rfl hR))
    have hRnn : 0 ≤ ∑ i, w i / 2 * (nb i + δ) := Finset.sum_nonneg fun i _ => hnn i
    have heq : V - 3 / 2 * K * δ =
        ∑ i, w i * (pl i - δ) - ∑ i, w i / 2 * (nb i + δ) := by
      rw [← Finset.sum_sub_distrib, hV, hK, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq, ENNReal.ofReal_sub _ hRnn]
    exact tsub_le_iff_right.mpr h1
  have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal (V - 3 / 2 * K * δ)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal V)) := by
    have h0 : Tendsto (fun δ : ℝ => V - 3 / 2 * K * δ) (𝓝 0) (𝓝 (V - 3 / 2 * K * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
    rw [mul_zero, sub_zero] at h0
    exact (ENNReal.tendsto_ofReal h0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => key δ hδ)

/-! ### The pathwise inequality (Lemma 8.21(b), (c)) -/

open Classical in
/-- At most one of the disjoint boxes contains `q`, so a weighted sum of its indicators times `x`
is at most `Δ (x)₊` when every weight lies in `[0, Δ]` (paper:2022-2024). -/
theorem sum_box_le {L : ℕ} (box : Fin L → Set (ℝ × ℝ × ℝ))
    (hdisj : ∀ e e', e ≠ e' → Disjoint (box e) (box e')) (q : ℝ × ℝ × ℝ) (w : Fin L → ℝ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hw0 : ∀ e, 0 ≤ w e) (hwΔ : ∀ e, w e ≤ Δ) (x : ℝ) :
    ∑ e, w e * ((if q ∈ box e then 1 else 0) * x) ≤ Δ * max x 0 := by
  by_cases h : ∃ e0, q ∈ box e0
  · obtain ⟨e0, he0⟩ := h
    rw [Finset.sum_eq_single e0 (fun e _ he => by
      have : q ∉ box e := fun hq => Set.disjoint_left.mp (hdisj e e0 he) hq he0
      simp [this]) (fun h => absurd (Finset.mem_univ e0) h)]
    simp only [he0, ↓reduceIte, one_mul]
    rcases le_or_gt 0 x with hx | hx
    · rw [max_eq_left hx]
      exact mul_le_mul_of_nonneg_right (hwΔ e0) hx
    · rw [max_eq_right hx.le, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hw0 e0) hx.le
  · push Not at h
    simp only [h, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg hΔ (le_max_right _ _)

/-- The three nearest distances of a point. -/
abbrev trip {n : ℕ} (d : Fin n → Fin n → ℝ) (v : Fin n) : ℝ × ℝ × ℝ :=
  (kth d 1 v, kth d 2 v, third d v)

/-- The number `N_ξ(v)` of other points whose gap to `v` is below `ξ`. -/
def Ncount {n : ℕ} (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (ξ : ℝ) (v : Fin n) : ℝ :=
  ((Finset.univ.filter fun p => p ≠ v ∧ gap d y v p < ξ).card : ℝ)

/-- The level increment `ξ_j - ξ_{j-1}` of (8.15). -/
def dξ {nlev : ℕ} (ξ : Fin nlev → ℝ) (j : Fin nlev) : ℝ :=
  ξ j - (if h : (j : ℕ) = 0 then 0 else ξ ⟨j - 1, by omega⟩)

theorem dξ_pos {nlev : ℕ} {ξ : Fin nlev → ℝ} (hξ0 : ∀ j, 0 < ξ j) (hξ : StrictMono ξ)
    (j : Fin nlev) : 0 < dξ ξ j := by
  unfold dξ
  split_ifs with h
  · simpa using hξ0 j
  · have : (⟨j - 1, by omega⟩ : Fin nlev) < j := by
      change (j : ℕ) - 1 < (j : ℕ)
      omega
    linarith [hξ this]

open Classical in
/-- **Lemma 8.21(b) and (c) for one point of a finite sample**: for weights `0 ≤ w j e ≤ ξ_j -
ξ_{j-1}` and pairwise disjoint boxes, `∑ w 1_C ≤ A(v)/2 + ∑ (w/2) 1_C N_ξ(v)`. -/
theorem pathwise_point {n : ℕ} (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (v : Fin n)
    {nlev : ℕ} (ξ : Fin nlev → ℝ) (hξ0 : ∀ j, 0 < ξ j) (hξ : StrictMono ξ) {L : ℕ}
    (box : Fin L → Set (ℝ × ℝ × ℝ)) (hdisj : ∀ e e', e ≠ e' → Disjoint (box e) (box e'))
    (w : Fin nlev → Fin L → ℝ) (hw0 : ∀ j e, 0 ≤ w j e) (hwΔ : ∀ j e, w j e ≤ dξ ξ j) :
    ∑ j, ∑ e, w j e * (if trip d v ∈ box e then 1 else 0) ≤
      (1 / 2) * sampleA d y v +
        ∑ j, ∑ e, w j e / 2 * ((if trip d v ∈ box e then 1 else 0) * Ncount d y (ξ j) v) := by
  have hlev := levels_le_half_sampleA hn d y v ξ hξ0 hξ
  have hj : ∀ j, ∑ e, w j e * ((if trip d v ∈ box e then 1 else 0) * (1 - Ncount d y (ξ j) v / 2))
      ≤ dξ ξ j * max (1 - Ncount d y (ξ j) v / 2) 0 := fun j =>
    sum_box_le box hdisj _ (w j) (dξ_pos hξ0 hξ j).le (hw0 j) (hwΔ j) _
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  have hlev' : ∑ j, dξ ξ j * max (1 - Ncount d y (ξ j) v / 2) 0 ≤ (1 / 2) * sampleA d y v := by
    simpa only [dξ, Ncount] using hlev
  have hexp : ∀ j, ∑ e, w j e * ((if trip d v ∈ box e then 1 else 0) *
      (1 - Ncount d y (ξ j) v / 2)) =
      ∑ e, w j e * (if trip d v ∈ box e then 1 else 0) -
        ∑ e, w j e / 2 * ((if trip d v ∈ box e then 1 else 0) * Ncount d y (ξ j) v) := by
    intro j
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [hexp, Finset.sum_sub_distrib] at hsum
  linarith

end WP_T6

end

end TSPConstant
