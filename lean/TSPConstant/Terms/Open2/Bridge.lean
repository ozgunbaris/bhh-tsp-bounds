/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Open1

/-!
# The event `Q_k` at the marked points

Helper module of `Terms/Open2` (package WP-T45). For the sample `marked (2 + m + 1) v w` and large
`m`:

* `eventually_open3_core`: no free point within `R_e` of `v_e` and within `R_f` of `v_f`, at least
  two outside points within `μ_k` of `v_k` and a lower bound `T` of `d₃(v_k)` give the event `Q_k`
  (paper:1553) with the level conditions (8.9) (paper:1556-1559);
* `eventually_high_bin`, `eventually_low_bin`: the bin events `F` and `F'` of Lemma 8.13(e), (f)
  (paper:1571-1581) give `N_k(m_k) ≥ 2` and the lower bounds of `t_k = d₃(v_k)` (WP-P5b's pathwise
  lemmas);
* `eventually_core3_subset`: the same for the triangle `r R_θ (triV z)` with the thresholds
  `A_e(ϑ)`, `A_f(ϑ)` of (8.10) (proof of Proposition 8.15, paper:1731-1738).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T45

theorem std_eq_triple (m : ℕ) (k : Fin 3) :
    Finset.univ.map (stdTuple 2 m) =
      {stdTuple 2 m k, stdTuple 2 m (nearV k), stdTuple 2 m (farV k)} := by
  ext p
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases fin3_cover k a with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

/-- **Inclusion for the event `Q_k`** (paper:1553-1559): for the sorted triangle `vert v`, radii
`R_e ≥ m_e`, `R_f ≥ m_f`, a lower bound `T` of `d₃(v_k)` and at least two free points within
`μ_k` of `v_k` on the events `Z m`, and a level `y` below the three bounds of (8.9), every
configuration of `Z m` with no free point in `B(v_e, R_e)` and in `B(v_f, R_f)` lies in the joint
event of `Q_k` at the level `y`, for large `m`. -/
theorem eventually_open3_core {κ c : ℝ} (hκ : 0 < κ) {v : Fin 2 → Pt} (hv : v ∈ sorted3)
    (k : Fin 3) {y Re Rf M T : ℝ}
    (hM : euclidDist (WP_T3.vert v k) (WP_T3.vert v (farV k)) = M)
    (hmax : euclidDist (WP_T3.vert v k) (WP_T3.vert v (nearV k)) ≤ M)
    (he1 : euclidDist (WP_T3.vert v (nearV k)) (WP_T3.vert v k) ≤ Re)
    (he2 : euclidDist (WP_T3.vert v (nearV k)) (WP_T3.vert v (farV k)) ≤ Re)
    (hf1 : euclidDist (WP_T3.vert v (farV k)) (WP_T3.vert v k) ≤ Rf)
    (hf2 : euclidDist (WP_T3.vert v (farV k)) (WP_T3.vert v (nearV k)) ≤ Rf)
    (hy1 : y ≤ κ * (Re + Rf) + c - euclidDist (WP_T3.vert v (nearV k)) (WP_T3.vert v (farV k)))
    (hy2 : y ≤ κ * (Rf + T) + c - M)
    (hy3 : y ≤ κ * (Re + T) + c - euclidDist (WP_T3.vert v k) (WP_T3.vert v (nearV k)))
    (Z : ∀ m : ℕ, Set (Fin m → Tor))
    (hZ : ∀ᶠ m : ℕ in atTop, ∀ w ∈ Z m,
      2 ≤ countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) M)) ∧
        T ≤ third (Dn (marked (2 + m + 1) v w)) (stdTuple 2 m k)) :
    ∀ᶠ m : ℕ in atTop,
      {w : Fin m → Tor | countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (nearV k)) Re)) = 0 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v (farV k)) Rf)) = 0} ∩ Z m ⊆
      {w | (marked (2 + m + 1) v w, y) ∈ evEv (openSet3 k) κ c (2 + m + 1) (stdTuple 2 m)} := by
  filter_upwards [WP_T3.eventually_Dn_std v,
    WP_T3.eventually_lt_Dn_free v (nearV k) Re, WP_T3.eventually_lt_Dn_free v (farV k) Rf,
    eventually_card_near v k M, eventually_ge_atTop 1, hZ] with m hD hFe hFf hN hm hZm w hw
  obtain ⟨⟨hw1, hw2⟩, hwZ⟩ := hw
  obtain ⟨hw3, hT⟩ := hZm w hwZ
  set x := marked (2 + m + 1) v w with hx
  set S := Finset.univ.map (stdTuple 2 m) with hS
  have hcard : S.card = 3 := WP_T3.card_std m
  have hmem : ∀ a, stdTuple 2 m a ∈ S := fun a => Finset.mem_map_of_mem _ (Finset.mem_univ a)
  have hfe : ∀ i, Re < Dn x (stdTuple 2 m (nearV k)) (WP_T3.freeIdx m i) := fun i =>
    hFe w i ((countIn_eq_zero_iff w _).mp hw1 i)
  have hff : ∀ i, Rf < Dn x (stdTuple 2 m (farV k)) (WP_T3.freeIdx m i) := fun i =>
    hFf w i ((countIn_eq_zero_iff w _).mp hw2 i)
  have hsv : ∀ (a : Fin 3) (R : ℝ),
      (∀ b, b ≠ a → euclidDist (WP_T3.vert v a) (WP_T3.vert v b) ≤ R) →
      (∀ i, R < Dn x (stdTuple 2 m a) (WP_T3.freeIdx m i)) →
      strictVertex (Dn x) S (stdTuple 2 m a) := by
    intro a R hR hfree u hu hua q hq
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨i, rfl⟩ := WP_T3.exists_freeIdx hq
    have hba : b ≠ a := fun h => hua (by rw [h])
    rw [hD w a b]
    exact (hR b hba).trans_lt (hfree i)
  have hsve : strictVertex (Dn x) S (stdTuple 2 m (nearV k)) := by
    refine hsv (nearV k) Re (fun b hb => ?_) hfe
    rcases fin3_cover k b with rfl | rfl | rfl
    · exact he1
    · exact absurd rfl hb
    · exact he2
  have hsvf : strictVertex (Dn x) S (stdTuple 2 m (farV k)) := by
    refine hsv (farV k) Rf (fun b hb => ?_) hff
    rcases fin3_cover k b with rfl | rfl | rfl
    · exact hf1
    · exact hf2
    · exact absurd rfl hb
  have hdk : ∀ b, Dn x (stdTuple 2 m k) (stdTuple 2 m b) ≤ M := by
    intro b
    rw [hD w k b]
    rcases fin3_cover k b with rfl | rfl | rfl
    · rw [BHHBounds.euclidDist_self]
      exact (BHHBounds.euclidDist_nonneg _ _).trans hmax
    · exact hmax
    · exact hM.le
  have hopen : 2 ≤ openCount (Dn x) S (stdTuple 2 m k) := by
    refine le_of_le_of_eq hw3 ?_
    rw [← hN w]
    unfold openCount
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => ⟨fun hp => ?_, fun ⟨u, hu, _, hpu⟩ => ?_⟩
    · refine ⟨stdTuple 2 m (farV k), hmem _, (stdTuple 2 m).injective.ne (farV_ne k), ?_⟩
      rw [hD w k (farV k), hM]
      exact hp
    · obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hu
      exact hpu.trans (hdk b)
  have hQ : strictQ (Dn x) S (stdTuple 2 m k) := by
    refine ⟨fun u hu huk => ?_, hopen⟩
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hu
    have hbk : b ≠ k := fun h => huk (by rw [h])
    rcases fin3_cover k b with rfl | rfl | rfl
    · exact absurd rfl hbk
    · exact hsve
    · exact hsvf
  have hte : Re < third (Dn x) (stdTuple 2 m (nearV k)) := by
    rw [third_eq_of_strictVertex (by omega) hcard (hmem _) hsve]
    exact lt_minOn_free hm hfe
  have htf : Rf < third (Dn x) (stdTuple 2 m (farV k)) := by
    rw [third_eq_of_strictVertex (by omega) hcard (hmem _) hsvf]
    exact lt_minOn_free hm hff
  refine ⟨⟨?_, hQ⟩, ?_⟩
  · unfold WP_T3.SortedT
    rw [hD w 0 2, hD w 1 2, hD w 0 1, WP_T3.vert_zero, WP_T3.vert_one, WP_T3.vert_two]
    obtain ⟨h1, h2⟩ := hv
    rw [BHHBounds.euclidDist_symm (v 1) (0, 0)] at h1
    rw [BHHBounds.euclidDist_symm (v 0) (0, 0)] at h2
    exact ⟨h1, h2⟩
  · refine lt_minExcess_of (pairs_of (pairOK_symm (Dn_symm x) κ c _ _) k ?_ ?_ ?_)
    · unfold pairOK
      rw [hD w]
      have := mul_lt_mul_of_pos_left (add_lt_add hte htf) hκ
      linarith
    · unfold pairOK
      rw [hD w, BHHBounds.euclidDist_symm, hM]
      have := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le htf hT) hκ
      linarith
    · unfold pairOK
      rw [hD w, BHHBounds.euclidDist_symm]
      have := mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hte hT) hκ
      linarith

/-! ### The bins of Lemma 8.13(e), (f) -/

/-- **Lemma 8.13(e) at the marked points**: on `F = {N_k(ρ') = 2, N_k(ρ) ≤ 1}` with
`n_k ≤ ρ' ≤ m_k` and `ρ < m_k`, at least two free points lie within `m_k` of `v_k`, and
`max(n_k, ρ) ≤ t_k`, for large `m`. -/
theorem eventually_high_bin (v : Fin 2 → Pt) (k : Fin 3) {M ρ ρ' : ℝ}
    (hM : euclidDist (WP_T3.vert v k) (WP_T3.vert v (farV k)) = M)
    (hmax : euclidDist (WP_T3.vert v k) (WP_T3.vert v (nearV k)) ≤ ρ')
    (hρ'M : ρ' ≤ M) (hρM : ρ < M) :
    ∀ᶠ m : ℕ in atTop, ∀ w ∈ {w : Fin m → Tor |
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) ρ')) = 2 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) ρ)) ≤ 1},
      2 ≤ countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) M)) ∧
        max (euclidDist (WP_T3.vert v k) (WP_T3.vert v (nearV k))) ρ ≤
          third (Dn (marked (2 + m + 1) v w)) (stdTuple 2 m k) := by
  filter_upwards [WP_T3.eventually_Dn_std v, eventually_card_near v k ρ',
    eventually_card_near v k ρ, eventually_ge_atTop 1] with m hD hN' hN hm w hw
  obtain ⟨h1, h2⟩ := hw
  have hS := std_eq_triple m k
  have hqe : stdTuple 2 m k ≠ stdTuple 2 m (nearV k) :=
    (stdTuple 2 m).injective.ne (nearV_ne k).symm
  have hqf : stdTuple 2 m k ≠ stdTuple 2 m (farV k) :=
    (stdTuple 2 m).injective.ne (farV_ne k).symm
  have hef : stdTuple 2 m (nearV k) ≠ stdTuple 2 m (farV k) :=
    (stdTuple 2 m).injective.ne (nearV_ne_farV k)
  have hdf := hD w k (farV k)
  have hde := hD w k (nearV k)
  refine ⟨?_, max_le ?_ ?_⟩
  · exact h1.symm.le.trans (WP_P5b.countIn_torImage_mono _ w (WP_P5b.cdisk_mono _ hρ'M))
  · rw [← hde]
    refine WP_P5b.le_third_of_high_bin (ρ' := ρ') (by omega) hS hqe hqf hef ?_ ?_ ?_
    · rw [hde, hdf, hM]
      exact hmax.trans hρ'M
    · rw [hde]
      exact hmax
    · rw [hN' w, h1]
  · refine (WP_P5b.lt_third_of_high_bin (by omega) hS hqe hqf hef ?_ ?_).le
    · rw [hdf, hM]
      exact hρM
    · rw [hN w]
      exact h2

/-- **Lemma 8.13(f) at the marked points**: on `F' = {N_k(ρ) ≤ 2, N_k(ρ') = 3}` with
`ρ < n_k` and `ρ' ≤ m_k`, at least two free points lie within `m_k` of `v_k`, and `ρ < t_k`, for
large `m`. -/
theorem eventually_low_bin (v : Fin 2 → Pt) (k : Fin 3) {M ρ ρ' : ℝ}
    (hM : euclidDist (WP_T3.vert v k) (WP_T3.vert v (farV k)) = M)
    (hmax : euclidDist (WP_T3.vert v k) (WP_T3.vert v (nearV k)) ≤ M)
    (hρ'M : ρ' ≤ M) (hρ : ρ < euclidDist (WP_T3.vert v k) (WP_T3.vert v (nearV k))) :
    ∀ᶠ m : ℕ in atTop, ∀ w ∈ {w : Fin m → Tor |
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) ρ)) ≤ 2 ∧
        countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) ρ')) = 3},
      2 ≤ countIn w (torImage (2 + m + 1) (cdisk (WP_T3.vert v k) M)) ∧
        ρ ≤ third (Dn (marked (2 + m + 1) v w)) (stdTuple 2 m k) := by
  filter_upwards [WP_T3.eventually_Dn_std v, eventually_card_near v k ρ,
    eventually_ge_atTop 1] with m hD hN hm w hw
  obtain ⟨h1, h2⟩ := hw
  have hS := std_eq_triple m k
  have hqe : stdTuple 2 m k ≠ stdTuple 2 m (nearV k) :=
    (stdTuple 2 m).injective.ne (nearV_ne k).symm
  have hqf : stdTuple 2 m k ≠ stdTuple 2 m (farV k) :=
    (stdTuple 2 m).injective.ne (farV_ne k).symm
  have hef : stdTuple 2 m (nearV k) ≠ stdTuple 2 m (farV k) :=
    (stdTuple 2 m).injective.ne (nearV_ne_farV k)
  refine ⟨?_, ?_⟩
  · have h3 := WP_P5b.countIn_torImage_mono (2 + m + 1) w (WP_P5b.cdisk_mono
      (WP_T3.vert v k) hρ'M)
    omega
  · refine (WP_P5b.lt_third_of_low_bin (by omega) hS hqe hqf hef ?_ ?_ ?_).le
    · rw [hD w k (nearV k)]
      exact hρ
    · rw [hD w k (farV k), hM]
      exact hρ.trans_le hmax
    · rw [hN w]
      exact h1

/-! ### The thresholds of (8.10) at the marked triangle -/

variable {κ c : ℝ}

/-- **Inclusion of the bins** (proof of Proposition 8.15, paper:1731-1738): for thresholds
`Ā_e ≥ A_e(ϑ)`, `Ā_f ≥ A_f(ϑ)`, radii `s ≥ Ā_e`, `b ≥ Ā_f` with `s + b ≥ ā`, and events `Z m` on
which `N_k(r μ_k) ≥ 2` and `t_k ≥ r ϑ`, the configurations of `Z m` with no free point within
`r s` of `v_e` and within `r b` of `v_f` lie in the joint event of `Q_k` at the level
`2κrζ + c`, for large `m`. -/
theorem eventually_core3_subset (hκ : 0 < κ) {r θ ζ : ℝ} (hr : 0 < r) {z : Pt}
    (hz : z ∈ shapeS) {k : Fin 3} {abar Ae Af ϑ s b : ℝ}
    (hab : 2 * ζ + side (z.1, |z.2|) (nearV k) (farV k) / κ ≤ abar)
    (hAe : AeFun κ ζ (z.1, |z.2|) k ϑ ≤ Ae) (hAf : AfFun κ ζ (z.1, |z.2|) k ϑ ≤ Af)
    (hs : Ae ≤ s) (hb : Af ≤ b) (hsb : abar ≤ s + b)
    (Z : ∀ m : ℕ, Set (Fin m → Tor))
    (hZ : ∀ᶠ m : ℕ in atTop, ∀ w ∈ Z m,
      2 ≤ countIn w (torImage (2 + m + 1)
        (cdisk (WP_T3.vert (WP_T3.V r θ z) k) (r * longSide (z.1, |z.2|) k))) ∧
        r * ϑ ≤ third (Dn (marked (2 + m + 1) (WP_T3.V r θ z) w)) (stdTuple 2 m k)) :
    ∀ᶠ m : ℕ in atTop,
      {w : Fin m → Tor | countIn w (torImage (2 + m + 1)
          (cdisk (WP_T3.vert (WP_T3.V r θ z) (nearV k)) (r * s))) = 0 ∧
        countIn w (torImage (2 + m + 1)
          (cdisk (WP_T3.vert (WP_T3.V r θ z) (farV k)) (r * b))) = 0} ∩ Z m ⊆
      {w | (marked (2 + m + 1) (WP_T3.V r θ z) w, 2 * κ * r * ζ + c) ∈
        evEv (openSet3 k) κ c (2 + m + 1) (stdTuple 2 m)} := by
  have hzD : ((z.1, |z.2|) : Pt) ∈ shapeD := shapeD_abs hz
  have hv : WP_T3.V r θ z ∈ sorted3 := (rotScale_mem_sorted3 hr θ z).mpr hz
  have hfar := side_far_eq hzD k
  have hnear := side_near_le hzD k
  have hse := WP_T3.side_le_longSide (z.1, |z.2|) (nearV_ne k)
  have hse2 := WP_T3.side_le_longSide (z.1, |z.2|) (nearV_ne_farV k)
  have hsf := WP_T3.side_le_longSide (z.1, |z.2|) (farV_ne k)
  have hsf2 := WP_T3.side_le_longSide (z.1, |z.2|) (nearV_ne_farV k).symm
  have h1 := le_max_left (longSide (z.1, |z.2|) (nearV k))
    (2 * ζ + side (z.1, |z.2|) (nearV k) k / κ - ϑ)
  have h2 := le_max_right (longSide (z.1, |z.2|) (nearV k))
    (2 * ζ + side (z.1, |z.2|) (nearV k) k / κ - ϑ)
  have h3 := le_max_left (longSide (z.1, |z.2|) (farV k))
    (2 * ζ + longSide (z.1, |z.2|) k / κ - ϑ)
  have h4 := le_max_right (longSide (z.1, |z.2|) (farV k))
    (2 * ζ + longSide (z.1, |z.2|) k / κ - ϑ)
  have hAe' : max (longSide (z.1, |z.2|) (nearV k))
      (2 * ζ + side (z.1, |z.2|) (nearV k) k / κ - ϑ) ≤ Ae := hAe
  have hAf' : max (longSide (z.1, |z.2|) (farV k))
      (2 * ζ + longSide (z.1, |z.2|) k / κ - ϑ) ≤ Af := hAf
  have hsk : side (z.1, |z.2|) k (nearV k) = side (z.1, |z.2|) (nearV k) k :=
    WP_T3.side_symm _ _ _
  have e1 : κ * (2 * ζ + side (z.1, |z.2|) (nearV k) (farV k) / κ) =
      2 * κ * ζ + side (z.1, |z.2|) (nearV k) (farV k) := by field_simp
  have e2 : κ * (2 * ζ + longSide (z.1, |z.2|) k / κ - ϑ) =
      2 * κ * ζ + longSide (z.1, |z.2|) k - κ * ϑ := by field_simp
  have e3 : κ * (2 * ζ + side (z.1, |z.2|) (nearV k) k / κ - ϑ) =
      2 * κ * ζ + side (z.1, |z.2|) (nearV k) k - κ * ϑ := by field_simp
  have k1 : 2 * κ * ζ + side (z.1, |z.2|) (nearV k) (farV k) ≤ κ * (s + b) := by
    rw [← e1]; exact mul_le_mul_of_nonneg_left (hab.trans hsb) hκ.le
  have k2 : 2 * κ * ζ + longSide (z.1, |z.2|) k - κ * ϑ ≤ κ * b := by
    rw [← e2]; exact mul_le_mul_of_nonneg_left (h4.trans (hAf'.trans hb)) hκ.le
  have k3 : 2 * κ * ζ + side (z.1, |z.2|) (nearV k) k - κ * ϑ ≤ κ * s := by
    rw [← e3]; exact mul_le_mul_of_nonneg_left (h2.trans (hAe'.trans hs)) hκ.le
  have hr0 := hr.le
  have m1 := mul_le_mul_of_nonneg_left k1 hr0
  have m2 := mul_le_mul_of_nonneg_left k2 hr0
  have m3 := mul_le_mul_of_nonneg_left k3 hr0
  refine eventually_open3_core hκ hv k (Re := r * s) (Rf := r * b)
    (M := r * longSide (z.1, |z.2|) k) (T := r * ϑ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ Z hZ
  · rw [dist_V hr, hfar]
  · rw [dist_V hr, ← hfar]; exact mul_le_mul_of_nonneg_left hnear hr0
  · rw [dist_V hr]
    exact mul_le_mul_of_nonneg_left (hse.trans (h1.trans (hAe'.trans hs))) hr0
  · rw [dist_V hr]
    exact mul_le_mul_of_nonneg_left (hse2.trans (h1.trans (hAe'.trans hs))) hr0
  · rw [dist_V hr]
    exact mul_le_mul_of_nonneg_left (hsf.trans (h3.trans (hAf'.trans hb))) hr0
  · rw [dist_V hr]
    exact mul_le_mul_of_nonneg_left (hsf2.trans (h3.trans (hAf'.trans hb))) hr0
  · rw [dist_V hr]; linear_combination m1
  · linear_combination m2
  · rw [dist_V hr, hsk]; linear_combination m3

end WP_T45

end

end TSPConstant
