/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Claim.Level
import TSPConstantL2.Claim.Basic
import TSPConstant.Terms.Degree.Event

/-!
# The event of a box gives the class and level conditions (step 6 of Proposition 5.12)

For fixed `ξ₁, ξ₂` in the open unit disk with `ξ₁, ξ₂ ≠ 0`, a size `D > 0`, an angle `ω` and a box
`b` admissible at `(ξ₁, ξ₂, η, D)`, the event `E'` of the disks of the box (the phase-1 event
`WP_T7.eventE`: no free point in `B(o, D)`, the lower and upper counts) gives for all large
samples, at every sample of the event:

* the conditions `BoxFacts` on the third distances `T_j = d₃(x_j)` of the marked points
  `x_j = D R_ω ξ_j` (`eventually_boxFacts`): the lower counts give `T_j > D L_j`
  (`eventually_lt_third_low`), the upper counts give `T_j ≤ D H` (`eventually_third_le_up`), and
  `T_j < D H` for class `A` (`eventually_third_lt_upA`, with the open disk of `up_ok`); for class
  `B` the two counts give `T₃ = D` (`eventually_le_third_B`);
* the setting `Quad` of `le_claimTerm_box` once the quadruple has no ties (`eventually_quad`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace ClaimS4

open WP_T7 (vPt xPt eventE)

/-! ### Plane facts -/

theorem eq_of_euclidDist_eq_zero {p q : Pt} (h : euclidDist p q = 0) : p = q := by
  have h0 := Real.sqrt_eq_zero'.mp h
  unfold BHHBounds.sqDist at h0
  have h1 : (p.1 - q.1) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (p.2 - q.2)]) (sq_nonneg _)
  have h2 : (p.2 - q.2) ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (p.1 - q.1)]) (sq_nonneg _)
  exact Prod.ext (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1))
    (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))

/-- On `Distinct6` the points `ξ₁`, `ξ₂` differ from `o`, so every `ρ_j` is positive. -/
theorem rho_pos_of_distinct6 {ξ1 ξ2 : Pt} (hd : Distinct6 ![(0, 0), (1, 0), ξ1, ξ2]) (j : Fin 3) :
    0 < ClaimBox.rhoC ξ1 ξ2 j := by
  have hnn : 0 ≤ ClaimBox.rhoC ξ1 ξ2 j := Real.sqrt_nonneg _
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have e := eq_of_euclidDist_eq_zero h0.symm
  fin_cases j
  · have := hd 0 1 1 2 (by decide) (by decide) (by decide)
    change euclidDist ((0, 0) : Pt) (1, 0) ≠ euclidDist ((1, 0) : Pt) ξ1 at this
    change ξ1 = (0, 0) at e
    rw [e, BHHBounds.euclidDist_symm] at this
    exact this rfl
  · have := hd 0 1 1 3 (by decide) (by decide) (by decide)
    change euclidDist ((0, 0) : Pt) (1, 0) ≠ euclidDist ((1, 0) : Pt) ξ2 at this
    change ξ2 = (0, 0) at e
    rw [e, BHHBounds.euclidDist_symm] at this
    exact this rfl
  · have := rhoC_two ξ1 ξ2
    change 0 = ClaimBox.rhoC ξ1 ξ2 2 at h0
    rw [this] at h0
    exact zero_ne_one h0

theorem rho_le_muC (ξ1 ξ2 : Pt) (j : Fin 3) : ClaimBox.rhoC ξ1 ξ2 j ≤ ClaimBox.muC ξ1 ξ2 j :=
  le_min (le_max_left _ _) (le_max_left _ _)

/-- A closed disk of radius `r ≥ 0` inside an open disk: `|a - p| + r < H`. -/
theorem dist_add_lt_of_subset {a p : Pt} {r H : ℝ} (hr : 0 ≤ r)
    (h : cdisk a r ⊆ ClaimBox.odisk p H) : euclidDist a p + r < H := by
  have key : ∃ q : Pt, euclidDist q a ≤ r ∧ euclidDist q p = euclidDist a p + r := by
    by_cases hap : euclidDist a p = 0
    · have e := eq_of_euclidDist_eq_zero hap
      refine ⟨(a.1 + r, a.2), ?_, ?_⟩
      · have : euclidDist ((a.1 + r, a.2) : Pt) a = r := by
          unfold BHHBounds.euclidDist BHHBounds.sqDist
          rw [show (a.1 + r - a.1) ^ 2 + (a.2 - a.2) ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr]
        exact this.le
      · rw [hap, zero_add, ← e]
        unfold BHHBounds.euclidDist BHHBounds.sqDist
        rw [show (a.1 + r - a.1) ^ 2 + (a.2 - a.2) ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr]
    · have hδ : 0 < euclidDist a p := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hap)
      set δ := euclidDist a p with hδdef
      set t := r / δ with ht
      have ht0 : 0 ≤ t := div_nonneg hr hδ.le
      have hS : BHHBounds.sqDist a p = δ ^ 2 := by
        rw [hδdef]
        unfold BHHBounds.euclidDist
        rw [Real.sq_sqrt (by unfold BHHBounds.sqDist; positivity)]
      refine ⟨(a.1 + t * (a.1 - p.1), a.2 + t * (a.2 - p.2)), ?_, ?_⟩
      · have : euclidDist ((a.1 + t * (a.1 - p.1), a.2 + t * (a.2 - p.2)) : Pt) a = r := by
          unfold BHHBounds.euclidDist
          have e : BHHBounds.sqDist ((a.1 + t * (a.1 - p.1), a.2 + t * (a.2 - p.2)) : Pt) a =
              (t * δ) ^ 2 := by
            rw [mul_pow, ← hS]
            unfold BHHBounds.sqDist
            ring
          rw [e, Real.sqrt_sq (mul_nonneg ht0 hδ.le), ht, div_mul_cancel₀ _ hδ.ne']
        exact this.le
      · unfold BHHBounds.euclidDist
        have e : BHHBounds.sqDist ((a.1 + t * (a.1 - p.1), a.2 + t * (a.2 - p.2)) : Pt) p =
            ((1 + t) * δ) ^ 2 := by
          rw [mul_pow, ← hS]
          unfold BHHBounds.sqDist
          ring
        rw [e, Real.sqrt_sq (mul_nonneg (by linarith) hδ.le), add_mul, one_mul, ht,
          div_mul_cancel₀ _ hδ.ne']
  obtain ⟨q, hqa, hqp⟩ := key
  have hlt : euclidDist q p < H := h hqa
  rw [hqp] at hlt
  exact hlt

/-- **A closed radius below `H` for class `A`**: the closed disk of the box and the known points
strictly within `H` lie within some `r' < H`. -/
theorem exists_radius {a p : Pt} {r H : ℝ} (hr : 0 ≤ r) (h : cdisk a r ⊆ ClaimBox.odisk p H)
    (e : Fin 3 → ℝ) : ∃ r', r' < H ∧ cdisk a r ⊆ cdisk p r' ∧ ∀ i, e i < H → e i ≤ r' := by
  have hδ := dist_add_lt_of_subset hr h
  set δ := euclidDist a p + r with hδdef
  set f : Fin 3 → ℝ := fun i => if e i < H then e i else δ with hf
  have hfH : ∀ i, f i < H := by
    intro i
    simp only [hf]
    split_ifs with hi
    · exact hi
    · exact hδ
  refine ⟨max δ (max (f 0) (max (f 1) (f 2))),
    max_lt hδ (max_lt (hfH 0) (max_lt (hfH 1) (hfH 2))), ?_, ?_⟩
  · intro w hw
    have hw' : euclidDist w a ≤ r := hw
    show euclidDist w p ≤ _
    have := BHHBounds.euclidDist_triangle w a p
    exact (by linarith : euclidDist w p ≤ δ).trans (le_max_left _ _)
  · intro i hi
    have hei : e i = f i := by simp only [hf, if_pos hi]
    rw [hei]
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

theorem nLt_le_nLe {ξ1 ξ2 : Pt} {j : Fin 3} {H r' : ℝ}
    (h : ∀ i, euclidDist (ClaimBox.others ξ1 ξ2 j i) (ClaimBox.pos ξ1 ξ2 j) < H →
      euclidDist (ClaimBox.others ξ1 ξ2 j i) (ClaimBox.pos ξ1 ξ2 j) ≤ r') :
    ClaimBox.nLt ξ1 ξ2 j H ≤ ClaimBox.nLe ξ1 ξ2 j r' := by
  unfold ClaimBox.nLt ClaimBox.nLe
  exact Finset.card_le_card fun i hi => by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, h i hi.2⟩

/-- `n₃(1) = #{i ≤ 1 : λ_i3 < 1} + 1` when no star point is at distance exactly `1` from `ξ₃`
(the origin is at distance `1`). -/
theorem nLe_two_one {ξ1 ξ2 : Pt} (hlam : ∀ i : Fin 3, i ≠ 2 → ClaimBox.lamC ξ1 ξ2 i 2 ≠ 1) :
    ClaimBox.nLe ξ1 ξ2 2 1 = ClaimBox.nLt ξ1 ξ2 2 1 + 1 := by
  have e0 : euclidDist ((0, 0) : Pt) (1, 0) = 1 := by
    rw [BHHBounds.euclidDist_symm]; exact euclidDist_one_zero
  have h0 : euclidDist ξ1 (1, 0) ≠ 1 := hlam 0 (by decide)
  have h1 : euclidDist ξ2 (1, 0) ≠ 1 := hlam 1 (by decide)
  unfold ClaimBox.nLe ClaimBox.nLt
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_three, Fin.sum_univ_three]
  have o0 : ClaimBox.others ξ1 ξ2 2 0 = (0, 0) := rfl
  have o1 : ClaimBox.others ξ1 ξ2 2 1 = ξ1 := rfl
  have o2 : ClaimBox.others ξ1 ξ2 2 2 = ξ2 := rfl
  have p2 : ClaimBox.pos ξ1 ξ2 2 = (1, 0) := rfl
  rw [o0, o1, o2, p2, e0]
  rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b <;>
    simp [a, b, a.le, b.le, not_le.mpr, not_lt.mpr, a.not_ge, b.not_ge, a.not_gt, b.not_gt]

/-- The marked points other than `j` strictly within `D r` of `x_j`: `n_j^<(r)`. -/
theorem card_filter_vPt_lt (j : Fin 3) {D : ℝ} (hD : 0 < D) (ω r : ℝ) (ξ1 ξ2 : Pt) :
    ((Finset.univ.erase j.succ).filter fun p : Fin 4 =>
        euclidDist ((Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) j.succ)
          ((Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) p) < D * r).card =
      ClaimBox.nLt ξ1 ξ2 j r := by
  unfold ClaimBox.nLt
  rw [← WP_T7.card_erase_filter j (fun q => euclidDist q (xPt ξ1 ξ2 j) < r) (xPt ξ1 ξ2)]
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  rw [WP_T7.cons_vPt, WP_T7.cons_vPt, euclidDist_rotScale hD.le, mul_lt_mul_iff_right₀ hD,
    Fin.cons_succ, BHHBounds.euclidDist_symm]

/-! ### The counts of the event and the third distances -/

/-- The third distance `T_j = d₃(x_j)` of the marked sample. -/
abbrev Tm (D ω : ℝ) (ξ1 ξ2 : Pt) (m : ℕ) (z : Fin m → Tor) (j : Fin 3) : ℝ :=
  third (Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z)) (stdTuple 3 m j.succ)

theorem cons_vPt_succ (D ω : ℝ) (ξ1 ξ2 : Pt) (j : Fin 3) :
    (Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) j.succ =
      D • rot ω (xPt ξ1 ξ2 j) := by
  rw [Fin.cons_succ]; exact WP_T7.vPt_apply D ω ξ1 ξ2 j

/-- **The lower count** (Lemma 8.28 of the phase-1 paper): `T_j > D r₀`. -/
theorem eventually_lt_third_low {ξ1 ξ2 : Pt} {D : ℝ} (hD : 0 < D) (ω : ℝ) {Dm : MDisks}
    (j : Fin 3) {r0 : ℝ} (hsub : cdisk (ClaimBox.pos ξ1 ξ2 j) r0 ⊆ cdisk (Dm.a j) (Dm.rLow j))
    (hcnt : ClaimBox.nLe ξ1 ξ2 j r0 + Dm.kLow j ≤ 2) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ eventE m Dm D ω, D * r0 < Tm D ω ξ1 ξ2 m z j := by
  filter_upwards [eventually_lt_kth_marked_iff 3 3 (by norm_num) (vPt D ω ξ1 ξ2) j.succ (D * r0),
    WP_P5c.eventually_torBall_eq 3 (D • rot ω (Dm.a j)) (D * Dm.rLow j)] with m hiff hbl z hz
  obtain ⟨-, hcl, -⟩ := hz
  refine (hiff z).mpr ?_
  rw [WP_T7.card_filter_vPt j hD ω r0 ξ1 ξ2, cons_vPt_succ]
  have hc : countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (xPt ξ1 ξ2 j)) (D * r0)) ≤
      Dm.kLow j := by
    calc countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (xPt ξ1 ξ2 j)) (D * r0))
        ≤ countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (Dm.a j)) (D * Dm.rLow j)) :=
          WP_P5c.countIn_le_of_subset z (preimage_mono (WP_T7.cdisk_rotScale_subset hD ω hsub))
      _ = _ := by rw [← hbl]
      _ ≤ Dm.kLow j := hcl j
  have hcnt' : (Finset.univ.filter fun i : Fin 3 =>
      euclidDist ((![(0, 0), xPt ξ1 ξ2 (j + 1), xPt ξ1 ξ2 (j + 2)] : Fin 3 → Pt) i)
        (xPt ξ1 ξ2 j) ≤ r0).card + Dm.kLow j ≤ 2 := hcnt
  omega

/-- **The upper count**: `T_j ≤ D r₀`. -/
theorem eventually_third_le_up {ξ1 ξ2 : Pt} {D : ℝ} (hD : 0 < D) (ω : ℝ) {Dm : MDisks}
    (j : Fin 3) {r0 : ℝ} (hsub : cdisk (Dm.a j) (Dm.rUp j) ⊆ cdisk (ClaimBox.pos ξ1 ξ2 j) r0)
    (hcnt : 2 ≤ (ClaimBox.nLe ξ1 ξ2 j r0 : ℤ) + Dm.kUp j) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ eventE m Dm D ω, Tm D ω ξ1 ξ2 m z j ≤ D * r0 := by
  filter_upwards [eventually_lt_kth_marked_iff 3 3 (by norm_num) (vPt D ω ξ1 ξ2) j.succ (D * r0),
    WP_P5c.eventually_torBall_eq 3 (D • rot ω (Dm.a j)) (D * Dm.rUp j)] with m hiff hbu z hz
  obtain ⟨-, -, hcu⟩ := hz
  by_contra hlt
  have h3 := (hiff z).mp (not_le.mp hlt)
  rw [WP_T7.card_filter_vPt j hD ω r0 ξ1 ξ2, cons_vPt_succ] at h3
  have hc : (Dm.kUp j : ℤ) <
      countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (xPt ξ1 ξ2 j)) (D * r0)) := by
    calc (Dm.kUp j : ℤ)
        < countIn z {w | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
            torDist (iota (3 + m + 1) (D • rot ω (Dm.a j))) w ≤ D * Dm.rUp j} := hcu j
      _ = countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (Dm.a j)) (D * Dm.rUp j)) := by
          rw [hbu]
      _ ≤ countIn z (torLift (3 + m + 1) ⁻¹' cdisk (D • rot ω (xPt ξ1 ξ2 j)) (D * r0)) := by
          exact_mod_cast
            WP_P5c.countIn_le_of_subset z (preimage_mono (WP_T7.cdisk_rotScale_subset hD ω hsub))
  have hcnt' : 2 ≤ ((Finset.univ.filter fun i : Fin 3 =>
      euclidDist ((![(0, 0), xPt ξ1 ξ2 (j + 1), xPt ξ1 ξ2 (j + 2)] : Fin 3 → Pt) i)
        (xPt ξ1 ξ2 j) ≤ r0).card : ℤ) + Dm.kUp j := hcnt
  omega

/-- **The upper count of class `A`** (open disk, points counted strictly inside): `T_j < D H`. -/
theorem eventually_third_lt_upA {ξ1 ξ2 : Pt} {D : ℝ} (hD : 0 < D) (ω : ℝ) {Dm : MDisks}
    (j : Fin 3) {H : ℝ} (hr : 0 ≤ Dm.rUp j)
    (hsub : cdisk (Dm.a j) (Dm.rUp j) ⊆ ClaimBox.odisk (ClaimBox.pos ξ1 ξ2 j) H)
    (hcnt : 2 ≤ (ClaimBox.nLt ξ1 ξ2 j H : ℤ) + Dm.kUp j) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ eventE m Dm D ω, Tm D ω ξ1 ξ2 m z j < D * H := by
  obtain ⟨r', hr'H, hsub', hknown⟩ := exists_radius hr hsub
    (fun i => euclidDist (ClaimBox.others ξ1 ξ2 j i) (ClaimBox.pos ξ1 ξ2 j))
  have hle := nLt_le_nLe (ξ1 := ξ1) (ξ2 := ξ2) (j := j) hknown
  have hc : 2 ≤ (ClaimBox.nLe ξ1 ξ2 j r' : ℤ) + Dm.kUp j := by omega
  filter_upwards [eventually_third_le_up hD ω j hsub' hc] with m hm z hz
  exact (hm z hz).trans_lt ((mul_lt_mul_iff_right₀ hD).mpr hr'H)

/-- **Class `B`, the lower side**: no three points strictly within `D` of `x₃`, so `T₃ ≥ D`. -/
theorem eventually_le_third_B {ξ1 ξ2 : Pt} {D : ℝ} (hD : 0 < D) (ω : ℝ) {Dm : MDisks}
    (ha : Dm.a 2 = (1, 0)) (hrl : Dm.rLow 2 = 1)
    (hk : (Dm.kLow 2 : ℤ) = 2 - (ClaimBox.nLt ξ1 ξ2 2 1 : ℤ)) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ eventE m Dm D ω, D ≤ Tm D ω ξ1 ξ2 m z 2 := by
  filter_upwards [WP_T7.eventually_Dn_marked (vPt D ω ξ1 ξ2)] with m hDn z hz
  obtain ⟨-, hcl, -⟩ := hz
  by_contra hlt
  push Not at hlt
  have hiff := lt_kth_marked_iff (K := 3) (by norm_num) (by omega) (vPt D ω ξ1 ξ2) z
    (2 : Fin 3).succ (Tm D ω ξ1 ξ2 m z 2)
  have hnot : ¬ (Tm D ω ξ1 ξ2 m z 2 <
      kth (Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z)) 3 (stdTuple 3 m (2 : Fin 3).succ)) :=
    lt_irrefl _
  rw [hiff] at hnot
  have hknown : ((Finset.univ.erase (2 : Fin 3).succ).filter fun p : Fin (3 + 1) =>
      Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
        torDist (WP_P5c.markedPts (3 + m + 1) (vPt D ω ξ1 ξ2) (2 : Fin 3).succ)
          (WP_P5c.markedPts (3 + m + 1) (vPt D ω ξ1 ξ2) p) ≤ Tm D ω ξ1 ξ2 m z 2).card ≤
      ClaimBox.nLt ξ1 ξ2 2 1 := by
    rw [← card_filter_vPt_lt 2 hD ω 1 ξ1 ξ2]
    refine Finset.card_le_card fun p hp => ?_
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have e : Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
        torDist (WP_P5c.markedPts (3 + m + 1) (vPt D ω ξ1 ξ2) (2 : Fin 3).succ)
          (WP_P5c.markedPts (3 + m + 1) (vPt D ω ξ1 ξ2) p) =
        Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z) (stdTuple 3 m (2 : Fin 3).succ)
          (stdTuple 3 m p) := by
      simp only [Dn_apply, WP_P6.marked_stdTuple]
    have hp2 := hp.2
    rw [e, hDn z] at hp2
    rw [mul_one]
    exact lt_of_le_of_lt hp2 hlt
  have hfree : countIn z {w : Tor | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
      torDist (WP_P5c.markedPts (3 + m + 1) (vPt D ω ξ1 ξ2) (2 : Fin 3).succ) w ≤
        Tm D ω ξ1 ξ2 m z 2} ≤ Dm.kLow 2 := by
    refine (WP_P5c.countIn_le_of_subset z ?_).trans (hcl 2)
    intro w hw
    have hw' : Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
        torDist (iota (3 + m + 1) (D • rot ω (1, 0))) w ≤ Tm D ω ξ1 ξ2 m z 2 := hw
    show Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
        torDist (iota (3 + m + 1) (D • rot ω (Dm.a 2))) w ≤ D * Dm.rLow 2
    rw [ha, hrl, mul_one]
    exact hw'.trans hlt.le
  omega

/-! ### The facts at one centre and the facts of a box -/

theorem sigma_le_lowEnd (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η D : ℝ) (j : Fin 3) :
    ClaimBox.sigma κ c b ξ1 ξ2 η D j ≤ ClaimBox.lowEnd κ c b ξ1 ξ2 η D j := by
  unfold ClaimBox.lowEnd
  split
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_max_left _ _

theorem rho_le_lowEnd (κ c : ℝ) {b : ClaimBox} (ξ1 ξ2 : Pt) (η D : ℝ) {j : Fin 3}
    (hA : b.cls j ≠ .A) : ClaimBox.rhoC ξ1 ξ2 j ≤ ClaimBox.lowEnd κ c b ξ1 ξ2 η D j := by
  unfold ClaimBox.lowEnd
  split
  · rename_i h; exact absurd h hA
  · exact (rho_le_muC ξ1 ξ2 j).trans (le_max_right _ _)
  · exact le_max_right _ _

theorem mu_le_lowEnd (κ c : ℝ) {b : ClaimBox} (ξ1 ξ2 : Pt) (η D : ℝ) {j : Fin 3}
    (hCl : b.cls j = .Cl) : ClaimBox.muC ξ1 ξ2 j ≤ ClaimBox.lowEnd κ c b ξ1 ξ2 η D j := by
  unfold ClaimBox.lowEnd
  rw [hCl]
  exact le_max_right _ _

/-- The facts at one centre `j`. -/
def JF (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η D : ℝ) (T : Fin 3 → ℝ) (j : Fin 3) : Prop :=
  D * ClaimBox.sigma κ c b ξ1 ξ2 η D j ≤ T j ∧
    (∀ i, b.IsPartner i j → T j ≤ D * ClaimBox.uPart κ b ξ1 ξ2 η i j) ∧
    (b.cls j = .A → T j < D * ClaimBox.rhoC ξ1 ξ2 j) ∧
    (b.cls j = .B → T j = D) ∧
    (b.cls j ≠ .A → b.cls j ≠ .B → D * ClaimBox.rhoC ξ1 ξ2 j < T j) ∧
    (b.cls j = .O → T j ≤ D * ClaimBox.muC ξ1 ξ2 j) ∧
    (b.cls j = .Cl → D * ClaimBox.muC ξ1 ξ2 j < T j)

theorem boxFacts_of_JF {κ c : ℝ} {b : ClaimBox} {ξ1 ξ2 : Pt} {η D : ℝ} {T : Fin 3 → ℝ}
    (h : ∀ j, JF κ c b ξ1 ξ2 η D T j) : BoxFacts κ c b ξ1 ξ2 η D T :=
  ⟨fun j => (h j).1, fun i j hp => (h j).2.1 i hp, fun j => (h j).2.2.1, fun j => (h j).2.2.2.1,
    fun j => (h j).2.2.2.2.1, fun j => (h j).2.2.2.2.2.1, fun j => (h j).2.2.2.2.2.2⟩

/-- **The facts at one centre** for all large samples, on the event of the box. -/
theorem eventually_JF {κ c η : ℝ} {ξ1 ξ2 : Pt} {D : ℝ} (hD : 0 < D) (ω : ℝ) {b : ClaimBox}
    (hρ : ∀ j, 0 < ClaimBox.rhoC ξ1 ξ2 j) (hadm : ClaimBox.Admissible κ c b ξ1 ξ2 η D)
    (j : Fin 3) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ eventE m b.D D ω, JF κ c b ξ1 ξ2 η D (Tm D ω ξ1 ξ2 m z) j := by
  by_cases hB : b.cls j = .B
  · obtain ⟨hj2, hrl, hru, hlam, hkl, hku, hσ, hU⟩ := hadm.classB_ok j hB
    subst hj2
    have hlo := eventually_le_third_B (ξ1 := ξ1) (ξ2 := ξ2) hD ω hadm.centre3 hrl hkl
    have hsub : cdisk (b.D.a 2) (b.D.rUp 2) ⊆ cdisk (ClaimBox.pos ξ1 ξ2 2) 1 := by
      rw [hadm.centre3, hru]
      intro w hw
      exact hw
    have hcnt : 2 ≤ (ClaimBox.nLe ξ1 ξ2 2 1 : ℤ) + b.D.kUp 2 := by
      rw [nLe_two_one hlam, hku]
      push_cast
      omega
    have hup := eventually_third_le_up hD ω 2 hsub hcnt
    filter_upwards [hlo, hup] with m h1 h2 z hz
    have hT : Tm D ω ξ1 ξ2 m z 2 = D := le_antisymm ((h2 z hz).trans (by rw [mul_one])) (h1 z hz)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT]
      have := mul_le_mul_of_nonneg_left hσ.le hD.le
      linarith
    · intro i hi
      rw [hT]
      have := mul_le_mul_of_nonneg_left (hU i hi) hD.le
      linarith
    · intro hA
      rw [hB] at hA
      cases hA
    · intro _
      exact hT
    · intro _ hB'
      exact absurd hB hB'
    · intro hO
      rw [hB] at hO
      cases hO
    · intro hCl
      rw [hB] at hCl
      cases hCl
  · obtain ⟨hlo1, hlo2⟩ := hadm.low_ok j hB
    obtain ⟨H, hHp, hHA, hHO, hHN⟩ := hadm.up_ok j hB
    have hlow : ∀ᶠ m : ℕ in atTop, ∀ z ∈ eventE m b.D D ω,
        D * ClaimBox.lowEnd κ c b ξ1 ξ2 η D j < Tm D ω ξ1 ξ2 m z j ∨
          ClaimBox.lowEnd κ c b ξ1 ξ2 η D j ≤ 0 := by
      rcases le_or_gt (b.D.rLow j) 0 with hr | hr
      · exact Eventually.of_forall fun m z _ => Or.inr (hlo1 hr).1
      · exact (eventually_lt_third_low hD ω j (hlo2 hr).1 (hlo2 hr).2).mono
          fun m hm z hz => Or.inl (hm z hz)
    have hup : ∀ᶠ m : ℕ in atTop, ∀ z ∈ eventE m b.D D ω,
        Tm D ω ξ1 ξ2 m z j ≤ D * H ∧ (b.cls j = .A → Tm D ω ξ1 ξ2 m z j < D * H) := by
      by_cases hA : b.cls j = .A
      · obtain ⟨-, hs, hc⟩ := hHA hA
        exact (eventually_third_lt_upA hD ω j (hadm.nested j).2.2.2.le hs hc).mono
          fun m hm z hz => ⟨(hm z hz).le, fun _ => hm z hz⟩
      · obtain ⟨hs, hc⟩ := hHN hA
        exact (eventually_third_le_up hD ω j hs hc).mono
          fun m hm z hz => ⟨hm z hz, fun h => absurd h hA⟩
    filter_upwards [hlow, hup] with m hl hu z hz
    obtain ⟨hu1, hu2⟩ := hu z hz
    have hT0 : 0 ≤ Tm D ω ξ1 ξ2 m z j := third_Dn_nonneg _ _
    have hσL := sigma_le_lowEnd κ c b ξ1 ξ2 η D j
    have hρj := hρ j
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hσL hD.le
      rcases hl z hz with h | h
      · linarith
      · have := mul_nonpos_of_nonneg_of_nonpos hD.le h
        linarith
    · intro i hi
      have := mul_le_mul_of_nonneg_left (hHp i hi) hD.le
      linarith
    · intro hA
      have := mul_le_mul_of_nonneg_left (hHA hA).1 hD.le
      linarith [hu2 hA]
    · intro h
      exact absurd h hB
    · intro hA _
      have hρL := rho_le_lowEnd κ c ξ1 ξ2 η D hA
      rcases hl z hz with h | h
      · have := mul_le_mul_of_nonneg_left hρL hD.le
        linarith
      · linarith
    · intro hO
      have := mul_le_mul_of_nonneg_left (hHO hO) hD.le
      linarith
    · intro hCl
      have hμL := mu_le_lowEnd κ c ξ1 ξ2 η D hCl
      have hρμ := rho_le_muC ξ1 ξ2 j
      rcases hl z hz with h | h
      · have := mul_le_mul_of_nonneg_left hμL hD.le
        linarith
      · linarith

/-- **The facts of a box** for all large samples, on the event of the box. -/
theorem eventually_boxFacts {κ c η : ℝ} {ξ1 ξ2 : Pt} {D : ℝ} (hD : 0 < D) (ω : ℝ)
    {b : ClaimBox} (hρ : ∀ j, 0 < ClaimBox.rhoC ξ1 ξ2 j)
    (hadm : ClaimBox.Admissible κ c b ξ1 ξ2 η D) :
    ∀ᶠ m : ℕ in atTop, ∀ z ∈ eventE m b.D D ω,
      BoxFacts κ c b ξ1 ξ2 η D (Tm D ω ξ1 ξ2 m z) := by
  filter_upwards [eventually_all.mpr fun j => eventually_JF hD ω hρ hadm j] with m hm z hz
  exact boxFacts_of_JF fun j => hm j z hz

/-- **The setting of `le_claimTerm_box`** for all large samples: no free point in `B(o, D)` gives
`DegE`, and the marked distances are `D` times those of `0, ξ₁, ξ₂, (1, 0)`. -/
theorem eventually_quad {ξ1 ξ2 : Pt} {D : ℝ} (hD : 0 < D) (ω : ℝ)
    (h1 : euclidDist ξ1 (0, 0) < 1) (h2 : euclidDist ξ2 (0, 0) < 1) :
    ∀ᶠ m : ℕ in atTop, ∀ z : Fin m → Tor,
      (∀ i, D < Real.sqrt ((3 + m + 1 : ℕ) : ℝ) * torDist 0 (z i)) →
      QNT (Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z)) (stdTuple 3 m) →
      Quad (Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z)) (stdTuple 3 m) ξ1 ξ2 D := by
  filter_upwards [WP_T7.eventually_Dn_marked (vPt D ω ξ1 ξ2)] with m hDn z hfree hq
  set d := Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z) with hd
  set t := stdTuple 3 m with ht
  set x := xPt ξ1 ξ2 with hx
  have hyv : ∀ i : Fin 3,
      (Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) i.succ = D • rot ω (x i) :=
    fun i => cons_vPt_succ D ω ξ1 ξ2 i
  have hd0 : ∀ i : Fin 3, d (t 0) (t i.succ) = D * euclidDist (x i) (0, 0) := by
    intro i
    rw [hd, ht, hDn z 0 i.succ, Fin.cons_zero, hyv, BHHBounds.euclidDist_symm,
      euclidDist_rotScale_zero hD.le]
  have hdij : ∀ i j : Fin 3, d (t i.succ) (t j.succ) = D * euclidDist (x i) (x j) := by
    intro i j
    rw [hd, ht, hDn z i.succ j.succ, hyv, hyv, euclidDist_rotScale hD.le]
  have hx2 : euclidDist (x 2) (0, 0) = 1 := euclidDist_one_zero
  have hdeg : WP_T7.DegE d t := by
    refine ⟨?_, ?_, fun q hq => ?_⟩
    · rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hd0, hd0, hx2]
      exact (mul_lt_mul_iff_right₀ hD).mpr (by exact h1)
    · rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
        show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hd0, hd0, hx2]
      exact (mul_lt_mul_iff_right₀ hD).mpr (by exact h2)
    · obtain ⟨i, rfl⟩ := WP_T7.exists_freeIdx hq
      rw [show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hd0, hx2, mul_one, hd, ht, Dn_apply,
        WP_P6.marked_freeIdx, WP_P3.marked_stdTuple_zero]
      exact hfree i
  exact ⟨Dn_symm _, hdeg, hq, hD, fun j => (Dn_symm _ _ _).trans (hd0 j), hdij⟩

/-! ### Different boxes have disjoint events -/

/-- The condition on the third distance `t` of one centre in a class. -/
def classFact (D ρ μ t : ℝ) : CClass → Prop
  | .A => t < D * ρ
  | .B => t = D * ρ
  | .O => D * ρ < t ∧ t ≤ D * μ
  | .Cl => D * ρ < t ∧ D * μ < t
  | .M => D * ρ < t

theorem classFact_of_boxFacts {κ c : ℝ} {b : ClaimBox} {ξ1 ξ2 : Pt} {η D : ℝ} {T : Fin 3 → ℝ}
    (hF : BoxFacts κ c b ξ1 ξ2 η D T) (hB2 : ∀ j, b.cls j = .B → j = 2) (j : Fin 3) :
    classFact D (ClaimBox.rhoC ξ1 ξ2 j) (ClaimBox.muC ξ1 ξ2 j) (T j) (b.cls j) := by
  rcases hc : b.cls j with _ | _ | _ | _ | _
  · exact hF.clsA j hc
  · have hj := hB2 j hc
    subst hj
    show T 2 = D * ClaimBox.rhoC ξ1 ξ2 2
    rw [rhoC_two, mul_one]
    exact hF.clsB 2 hc
  · exact ⟨hF.clsN j (by rw [hc]; decide) (by rw [hc]; decide), hF.clsO j hc⟩
  · exact ⟨hF.clsN j (by rw [hc]; decide) (by rw [hc]; decide), hF.clsCl j hc⟩
  · exact hF.clsN j (by rw [hc]; decide) (by rw [hc]; decide)

theorem classFact_unique {D ρ μ t : ℝ} {c1 c2 : CClass} (h1 : classFact D ρ μ t c1)
    (h2 : classFact D ρ μ t c2) (e1 : ¬ (c1 = .M ∧ (c2 = .O ∨ c2 = .Cl)))
    (e2 : ¬ (c2 = .M ∧ (c1 = .O ∨ c1 = .Cl))) : c1 = c2 := by
  cases c1 <;> cases c2 <;> simp only [classFact] at h1 h2 <;>
    first
    | rfl
    | (exfalso; exact e1 ⟨rfl, Or.inl rfl⟩)
    | (exfalso; exact e1 ⟨rfl, Or.inr rfl⟩)
    | (exfalso; exact e2 ⟨rfl, Or.inl rfl⟩)
    | (exfalso; exact e2 ⟨rfl, Or.inr rfl⟩)
    | (exfalso; linarith)
    | (exfalso; obtain ⟨_, _⟩ := h1; linarith)
    | (exfalso; obtain ⟨_, _⟩ := h2; linarith)
    | (exfalso; obtain ⟨_, _⟩ := h1; obtain ⟨_, _⟩ := h2; linarith)

/-- **Two boxes whose facts hold at the same sample have the same classes** (the classes of a
centre are exclusive up to the pairs `M`, `O` and `M`, `Cl`, which `Exclusive` forbids). -/
theorem cls_eq_of_boxFacts {κ c : ℝ} {b b' : ClaimBox} {ξ1 ξ2 : Pt} {η D : ℝ} {T : Fin 3 → ℝ}
    (hF : BoxFacts κ c b ξ1 ξ2 η D T) (hF' : BoxFacts κ c b' ξ1 ξ2 η D T)
    (hB2 : ∀ j, b.cls j = .B → j = 2) (hB2' : ∀ j, b'.cls j = .B → j = 2)
    (hex : ∀ j, ¬ (b.cls j = .M ∧ (b'.cls j = .O ∨ b'.cls j = .Cl)) ∧
      ¬ (b'.cls j = .M ∧ (b.cls j = .O ∨ b.cls j = .Cl))) : b.cls = b'.cls := by
  funext j
  exact classFact_unique (classFact_of_boxFacts hF hB2 j) (classFact_of_boxFacts hF' hB2' j)
    (hex j).1 (hex j).2

end ClaimS4

end

end TSPConstantL2
