/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Gap.Combine

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist euclidNorm)

namespace WP_T6

/-! ### Torus facts -/

theorem torDist_pos {a b : Tor} (h : a ≠ b) : 0 < torDist a b := by
  rcases (torDist_nonneg a b).lt_or_eq with h' | h'
  · exact h'
  · exfalso
    apply h
    have h0 : ‖a.1 - b.1‖ ^ 2 + ‖a.2 - b.2‖ ^ 2 = 0 := by
      have h'' := h'.symm
      unfold torDist at h''
      rwa [Real.sqrt_eq_zero (by positivity)] at h''
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp h0
    exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)))
      (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)))

theorem volume_singleton_circle (x : UnitAddCircle) : volume ({x} : Set UnitAddCircle) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  calc volume ({x} : Set UnitAddCircle)
      ≤ volume (Metric.closedBall x ((ε : ℝ) / 2)) :=
        measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by positivity)))
    _ = ENNReal.ofReal (min 1 (2 * ((ε : ℝ) / 2))) := AddCircle.volume_closedBall 1 _
    _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal (by
        rw [mul_div_cancel₀ _ (two_ne_zero)]
        exact min_le_right _ _)
    _ = 0 + (ε : ℝ≥0∞) := by rw [zero_add, ENNReal.ofReal_coe_nnreal]

theorem volume_singleton_tor (w : Tor) : volume ({w} : Set Tor) = 0 := by
  rw [show ({w} : Set Tor) = {w.1} ×ˢ {w.2} from Set.singleton_prod_singleton.symm,
    Measure.volume_eq_prod, Measure.prod_prod, volume_singleton_circle, zero_mul]

/-- The free points avoid a given torus point almost surely. -/
theorem torPi_exists_eq (m : ℕ) (w : Tor) : torPi m {z | ∃ j, z j = w} = 0 := by
  have : {z : Fin m → Tor | ∃ j, z j = w} = ⋃ j, {z : Fin m → Tor | z j = w} := by
    ext z
    simp
  rw [this]
  refine measure_iUnion_null fun j => ?_
  exact Measure.pi_eval_preimage_null (μ := fun _ : Fin m => (volume : Measure Tor))
    (volume_singleton_tor w)

/-! ### The marked sample with one marked point -/

theorem marked_eq_of_ne {m : ℕ} (n : ℕ) (v u : Fin 1 → Pt) (z : Fin m → Tor)
    {q : Fin (1 + m + 1)} (hq : q ≠ stdTuple 1 m 1) : marked n v z q = marked n u z q := by
  induction q using Fin.cases with
  | zero => rfl
  | succ q' =>
    induction q' using Fin.addCases with
    | left j => exact (hq (by rw [Subsingleton.elim j 0]; rfl)).elim
    | right j => rw [WP_P3.marked_natAdd_succ, WP_P3.marked_natAdd_succ]

theorem marked_free {m : ℕ} (n : ℕ) (v : Fin 1 → Pt) (z : Fin m → Tor) {p : Fin (1 + m + 1)}
    (h0 : p ≠ stdTuple 1 m 0) (h1 : p ≠ stdTuple 1 m 1) : ∃ j, marked n v z p = z j := by
  induction p using Fin.cases with
  | zero => exact (h0 rfl).elim
  | succ q' =>
    induction q' using Fin.addCases with
    | left j => exact (h1 (by rw [Subsingleton.elim j 0]; rfl)).elim
    | right j => exact ⟨j, WP_P3.marked_natAdd_succ n v z j⟩

theorem marked_one {m : ℕ} (n : ℕ) (v : Fin 1 → Pt) (z : Fin m → Tor) :
    marked n v z (stdTuple 1 m 1) = iota n (v 0) :=
  WP_P3.marked_stdTuple_succ n v z 0

theorem stdTuple_zero_ne_one (m : ℕ) : stdTuple 1 m 0 ≠ stdTuple 1 m 1 :=
  (stdTuple 1 m).injective.ne (by decide)

theorem Dn_row_zero_eq {m : ℕ} (v u : Fin 1 → Pt) (z : Fin m → Tor) {p : Fin (1 + m + 1)}
    (hp : p ≠ stdTuple 1 m 1) :
    Dn (marked (1 + m + 1) v z) (stdTuple 1 m 0) p =
      Dn (marked (1 + m + 1) u z) (stdTuple 1 m 0) p := by
  simp only [Dn]
  rw [marked_eq_of_ne _ v u z (stdTuple_zero_ne_one m), marked_eq_of_ne _ v u z hp]

theorem Dn_row_one_le {m : ℕ} (v u : Fin 1 → Pt) (z : Fin m → Tor) {p : Fin (1 + m + 1)}
    (hp : p ≠ stdTuple 1 m 1) :
    Dn (marked (1 + m + 1) v z) (stdTuple 1 m 1) p ≤
      Dn (marked (1 + m + 1) u z) (stdTuple 1 m 1) p + euclidDist (v 0) (u 0) := by
  simp only [Dn]
  rw [marked_one, marked_one, marked_eq_of_ne _ v u z hp]
  have htri := torDist_triangle (iota (1 + m + 1) (v 0)) (iota (1 + m + 1) (u 0))
    (marked (1 + m + 1) u z p)
  have hio := torDist_iota_le (1 + m + 1) (v 0) (u 0)
  have hs : 0 ≤ Real.sqrt ((1 + m + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left htri hs
  rw [mul_add] at this
  linarith

theorem Dn_one_zero {m : ℕ} (v : Fin 1 → Pt) (hv : v 0 ∈ cubeQ (1 + m + 1)) (z : Fin m → Tor) :
    Dn (marked (1 + m + 1) v z) (stdTuple 1 m 1) (stdTuple 1 m 0) = euclidNorm (v 0) := by
  rw [Dn_symm]
  exact WP_P6.Dn_marked_zero_one v hv z

/-! ### Multiples of `h` -/

theorem le_mult_iff {h a ρ : ℝ} (hh : 0 < h) {k0 : ℤ} (ha : a = k0 * h) {l : ℕ}
    (hρ1 : a + l * h < ρ) (hρ2 : ρ < a + (l + 1) * h) (k : ℤ) :
    ρ ≤ k * h ↔ k0 + l + 1 ≤ k := by
  constructor
  · intro hk
    by_contra hlt
    have h1 : k ≤ k0 + l := by omega
    have h2 : (k : ℝ) ≤ k0 + l := by exact_mod_cast h1
    have h3 : (k : ℝ) * h ≤ (k0 + l) * h := mul_le_mul_of_nonneg_right h2 hh.le
    nlinarith
  · intro hk
    have h2 : ((k0 + l + 1 : ℤ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h2
    have h3 : ((k0 : ℝ) + l + 1) * h ≤ k * h := mul_le_mul_of_nonneg_right h2 hh.le
    nlinarith

theorem le_mult_congr {h a ρ ρ' : ℝ} (hh : 0 < h) {k0 : ℤ} (ha : a = k0 * h) {l : ℕ}
    (hρ1 : a + l * h < ρ) (hρ2 : ρ < a + (l + 1) * h)
    (hρ1' : a + l * h < ρ') (hρ2' : ρ' < a + (l + 1) * h) {r : ℝ} (hr : ∃ k : ℤ, r = k * h) :
    ρ ≤ r ↔ ρ' ≤ r := by
  obtain ⟨k, rfl⟩ := hr
  rw [le_mult_iff hh ha hρ1 hρ2, le_mult_iff hh ha hρ1' hρ2']

/-- The least bin `(σ_i, σ_{i+1}]` that contains `x`. -/
theorem exists_bin {σ : ℕ → ℝ} {m : ℕ} {x : ℝ} (h0 : σ 0 < x) (hm : x ≤ σ m) :
    ∃ i < m, σ i < x ∧ x ≤ σ (i + 1) := by
  classical
  have hex : ∃ j, x ≤ σ j ∧ j ≤ m := ⟨m, hm, le_rfl⟩
  obtain ⟨j, hj, hmin⟩ : ∃ j, (x ≤ σ j ∧ j ≤ m) ∧ ∀ k < j, ¬ (x ≤ σ k ∧ k ≤ m) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    linarith [hj.1]
  refine ⟨j - 1, by omega, ?_, ?_⟩
  · have := hmin (j - 1) (by omega)
    by_contra hle
    exact this ⟨le_of_not_gt hle, by omega⟩
  · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
    exact hj.1

/-- `kth` at `i` only depends on the comparisons of the row of `i` with `r`. -/
theorem kth_le_congr_row {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {d d' : Fin n → Fin n → ℝ}
    {i : Fin n} {r : ℝ} (h : ∀ p, p ≠ i → (d i p ≤ r ↔ d' i p ≤ r)) :
    kth d k i ≤ r ↔ kth d' k i ≤ r := by
  rw [kth_le_iff hk hkn, kth_le_iff hk hkn,
    Finset.filter_congr fun p hp => h p (Finset.ne_of_mem_erase hp)]

theorem mem_box_of_congr (C' : GapCell) {t t' : ℝ × ℝ × ℝ}
    (h1 : ∀ r, r = C'.a ∨ r = C'.a' → (t.1 ≤ r ↔ t'.1 ≤ r))
    (h2 : ∀ r, r = C'.b ∨ r = C'.b' → (t.2.1 ≤ r ↔ t'.2.1 ≤ r))
    (h3 : ∀ r, r = C'.s ∨ r = C'.s' → (t.2.2 ≤ r ↔ t'.2.2 ≤ r)) (ht : t ∈ C'.box) :
    t' ∈ C'.box := by
  simp only [GapCell.box, mem_prod, mem_Ioc] at ht ⊢
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨s1, s2⟩⟩ := ht
  refine ⟨⟨lt_of_not_ge fun h => (not_le.mpr a1) ((h1 _ (Or.inl rfl)).mpr h),
    (h1 _ (Or.inr rfl)).mp a2⟩, ⟨lt_of_not_ge fun h => (not_le.mpr b1) ((h2 _ (Or.inl rfl)).mpr h),
    (h2 _ (Or.inr rfl)).mp b2⟩, ⟨lt_of_not_ge fun h => (not_le.mpr s1) ((h3 _ (Or.inl rfl)).mpr h),
    (h3 _ (Or.inr rfl)).mp s2⟩⟩

/-! ### The ray coupling of Proposition 8.24 -/

/-- The real inequality of the proof of Proposition 8.24 (paper:2096-2100). -/
theorem tau_lt_of {κ c ξ ℓ ε ρ ρ' σ d3o d3q T τ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hρ : ℓ < ρ) (hρ' : ρ' = ℓ + ε) (hε : 0 < ε) (hd3o : d3o ≤ σ)
    (hgap : ρ - κ * d3o - κ * d3q - c < ξ) (hT : d3q ≤ T + |ρ - ρ'|) (hT0 : 0 < T)
    (hτ : τ ≤ max 0 ((ℓ - c - ξ) / κ - ε - σ)) : τ < T := by
  have hY : (ρ - c - ξ) / κ < d3o + d3q := by
    rw [div_lt_iff₀ hκ]
    linarith
  have hYX : ρ - ℓ ≤ (ρ - c - ξ) / κ - (ℓ - c - ξ) / κ := by
    rw [show (ρ - c - ξ) / κ - (ℓ - c - ξ) / κ = (ρ - ℓ) / κ by ring]
    exact le_div_self (by linarith) hκ hκ1
  have hX : (ℓ - c - ξ) / κ - ε - σ < T := by
    rcases le_total ρ' ρ with h | h
    · rw [abs_of_nonneg (by linarith)] at hT
      linarith
    · rw [abs_of_nonpos (by linarith)] at hT
      linarith
  rcases le_total ((ℓ - c - ξ) / κ - ε - σ) 0 with h | h
  · rw [max_eq_left h] at hτ
    linarith
  · rw [max_eq_right h] at hτ
    linarith

/-- **The ray coupling** (proof of Proposition 8.24, paper:2091-2100): on the ring
`l h < |v| - a < (l + 1) h`, the event `C, z(o, v) < ξ` at the marked point `v` implies one of the
events `C_i, d₃(u_l) > τ_{l,i}` at the moved point `u_l` with `|u_l| = a + l h + ε`, unless a free
point sits at `u_l`. -/
theorem ring_event {κ c ξ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {C : GapCell}
    (N : NbarData κ c ξ C) (ha : 0 ≤ C.a) {l m : ℕ} (hm : 2 ≤ m) {v u : Fin 1 → Pt}
    (hv : v 0 ∈ cubeQ (1 + m + 1)) (hu : u 0 ∈ cubeQ (1 + m + 1))
    (hρ1 : C.a + l * N.h < euclidNorm (v 0)) (hρ2 : euclidNorm (v 0) < C.a + (l + 1) * N.h)
    (hu0 : euclidNorm (u 0) = C.a + l * N.h + N.ε)
    (hdist : euclidDist (v 0) (u 0) = |euclidNorm (v 0) - euclidNorm (u 0)|)
    (hl : l < N.L) (z : Fin m → Tor) (hz : ∀ j, z j ≠ iota (1 + m + 1) (u 0))
    (hE : trip (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∈ C.box ∧
      gap (Dn (marked (1 + m + 1) v z)) (pot κ c (Dn (marked (1 + m + 1) v z)))
        (stdTuple 1 m 0) (stdTuple 1 m 1) < ξ) :
    ∃ i < N.m, trip (Dn (marked (1 + m + 1) u z)) (stdTuple 1 m 0) ∈
        ({ C with s := N.σ i, s' := N.σ (i + 1) } : GapCell).box ∧
      N.τ l i < third (Dn (marked (1 + m + 1) u z)) (stdTuple 1 m 1) := by
  have hoq : (stdTuple 1 m 0) ≠ (stdTuple 1 m 1) := stdTuple_zero_ne_one m
  have hρv : Dn (marked (1 + m + 1) v z) (stdTuple 1 m 0) (stdTuple 1 m 1) = euclidNorm (v 0) :=
    WP_P6.Dn_marked_zero_one v hv z
  have hρu : Dn (marked (1 + m + 1) u z) (stdTuple 1 m 0) (stdTuple 1 m 1) = euclidNorm (u 0) :=
    WP_P6.Dn_marked_zero_one u hu z
  obtain ⟨k, hka, hka', hkb, hkb', hks, hks'⟩ := N.edges_mult
  have hρ1' : C.a + l * N.h < euclidNorm (u 0) := by rw [hu0]; linarith [N.ε_pos]
  have hρ2' : euclidNorm (u 0) < C.a + (l + 1) * N.h := by rw [hu0]; linarith [N.ε_lt]
  have hcong : ∀ r : ℝ, (∃ k' : ℤ, r = k' * N.h) →
      (euclidNorm (v 0) ≤ r ↔ euclidNorm (u 0) ≤ r) := fun r hr =>
    le_mult_congr N.h_pos hka hρ1 hρ2 hρ1' hρ2' hr
  -- the row of `(stdTuple 1 m 0)` compares with every multiple of `h` in the same way
  have hrow : ∀ (K : ℕ), 1 ≤ K → K < 1 + m + 1 → ∀ r : ℝ, (∃ k' : ℤ, r = k' * N.h) →
      (kth (Dn (marked (1 + m + 1) v z)) K (stdTuple 1 m 0) ≤ r ↔
        kth (Dn (marked (1 + m + 1) u z)) K (stdTuple 1 m 0) ≤ r) := by
    intro K hK hKn r hr
    refine kth_le_congr_row hK hKn fun p hp => ?_
    by_cases hpq : p = (stdTuple 1 m 1)
    · rw [hpq, hρv, hρu]
      exact hcong r hr
    · rw [Dn_row_zero_eq v u z hpq]
  obtain ⟨hbox, hgap⟩ := hE
  have hbox' := hbox
  simp only [trip, GapCell.box, mem_prod, mem_Ioc] at hbox'
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨s1, s2⟩⟩ := hbox'
  obtain ⟨i, hi, hσi, hσi1⟩ := exists_bin (σ := N.σ) (m := N.m)
    (x := third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0))
    (by rw [N.σ_zero]; exact s1) (by rw [N.σ_last]; exact s2)
  refine ⟨i, hi, ?_, ?_⟩
  · -- the cell `C_i` at the moved point
    have hmem : trip (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∈
        ({ C with s := N.σ i, s' := N.σ (i + 1) } : GapCell).box := by
      simp only [trip, GapCell.box, mem_prod, mem_Ioc]
      exact ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨hσi, hσi1⟩⟩
    refine mem_box_of_congr _ ?_ ?_ ?_ hmem
    · rintro r (rfl | rfl)
      · exact hrow 1 le_rfl (by omega) _ ⟨k 0, hka⟩
      · exact hrow 1 le_rfl (by omega) _ ⟨k 1, hka'⟩
    · rintro r (rfl | rfl)
      · exact hrow 2 (by norm_num) (by omega) _ ⟨k 2, hkb⟩
      · exact hrow 2 (by norm_num) (by omega) _ ⟨k 3, hkb'⟩
    · rintro r (rfl | rfl)
      · exact hrow 3 (by norm_num) (by omega) _ (N.σ_mult i hi.le)
      · exact hrow 3 (by norm_num) (by omega) _ (N.σ_mult (i + 1) hi)
  · -- the threshold at the moved point
    have hgap' : Dn (marked (1 + m + 1) v z) (stdTuple 1 m 0) (stdTuple 1 m 1) -
        pot κ c (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) -
        pot κ c (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) < ξ :=
      lt_of_le_of_lt (le_max_left _ _) hgap
    simp only [pot, hρv] at hgap'
    have hT : third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) ≤
        third (Dn (marked (1 + m + 1) u z)) (stdTuple 1 m 1) + euclidDist (v 0) (u 0) := by
      have := kth_le_kth_add (k := 3) (by norm_num) (by omega) (d := Dn (marked (1 + m + 1) v z))
        (d' := Dn (marked (1 + m + 1) u z)) (i := (stdTuple 1 m 1))
        (ε := euclidDist (v 0) (u 0)) fun p hp => Dn_row_one_le v u z hp
      simpa only [kth_three] using this
    have hT0 : 0 < third (Dn (marked (1 + m + 1) u z)) (stdTuple 1 m 1) := by
      by_contra hle
      have hle' : kth (Dn (marked (1 + m + 1) u z)) 3 (stdTuple 1 m 1) ≤ 0 := le_of_not_gt hle
      rw [kth_le_iff (n := 1 + m + 1) (by norm_num) (by omega)] at hle'
      have hempty : ((Finset.univ.erase (stdTuple 1 m 1)).filter fun p =>
          Dn (marked (1 + m + 1) u z) (stdTuple 1 m 1) p ≤ 0) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun p hp => not_le.mpr ?_
        have hpq := Finset.ne_of_mem_erase hp
        by_cases hpo : p = (stdTuple 1 m 0)
        · rw [hpo, Dn_one_zero u hu z, hu0]
          have : (0 : ℝ) ≤ (l : ℝ) * N.h := mul_nonneg (Nat.cast_nonneg _) N.h_pos.le
          linarith [N.ε_pos]
        · obtain ⟨j, hj⟩ := marked_free (1 + m + 1) u z hpo hpq
          simp only [Dn, marked_one, hj]
          exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (torDist_pos (hz j).symm)
      rw [hempty, Finset.card_empty] at hle'
      omega
    rw [hdist] at hT
    exact tau_lt_of (ℓ := C.a + l * N.h) (ρ' := euclidNorm (u 0)) hκ hκ1 hρ1 hu0 N.ε_pos hσi1
      (by linarith) hT hT0 (N.τ_le l hl i hi).2

end WP_T6

end

end TSPConstant
