/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Claim.Event
import TSPConstant.Terms.Degree.Cells

/-!
# The probability of the boxes of a cell point (step 6 of Proposition 5.12)

For `ξ₁, ξ₂` in the open unit disk with `Distinct6 (0, (1, 0), ξ₁, ξ₂)`, a level `η ≥ 0`, a size
`D > 0`, an angle `ω` and a list of boxes that is `Exclusive` and admissible at `(ξ₁, ξ₂, η, D)`:

* `eventually_torPi_not_QNT`: for all large samples the marked quadruple has a tie with
  probability zero (ties among the four marked points are excluded by `Distinct6`; a tie with a
  free point puts that point on a circle, `volume_torCircle`);
* `eventually_subset_claimEv`: on the event of a box and `QNT`, the marked quadruple satisfies
  `ClaimE` and `2κDη ≤ 2 C(o)` (`le_claimTerm_box`);
* `sum_probE_le_claimLam`: the sum over the boxes of the probabilities `P_D(E')` is at most the
  lower limit `claimLam` at the level `2κDη`, since the events of different boxes are disjoint on
  `QNT` (`cls_eq_of_boxFacts`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace ClaimS4

open WP_T7 (vPt xPt eventE)

/-! ### Ties have probability zero -/

/-- The four marked points have no ties (`Distinct6` of the shape, scaled and rotated). -/
theorem ties_vPt {ξ1 ξ2 : Pt} (hd : Distinct6 ![(0, 0), (1, 0), ξ1, ξ2]) {D : ℝ} (hD : 0 < D)
    (ω : ℝ) (i j k : Fin 4) (hji : j ≠ i) (hki : k ≠ i) (hjk : j ≠ k) :
    euclidDist ((Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) i)
        ((Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) j) ≠
      euclidDist ((Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) i)
        ((Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) : Fin 4 → Pt) k) := by
  rw [WP_T7.cons_vPt, WP_T7.cons_vPt, WP_T7.cons_vPt, euclidDist_rotScale hD.le,
    euclidDist_rotScale hD.le]
  intro h
  have h' := mul_left_cancel₀ hD.ne' h
  have hs : ∀ p : Fin 4, (Fin.cons ((0 : ℝ), (0 : ℝ)) (xPt ξ1 ξ2) : Fin 4 → Pt) p =
      (![(0, 0), (1, 0), ξ1, ξ2] : Fin 4 → Pt) ((![0, 2, 3, 1] : Fin 4 → Fin 4) p) := by
    intro p
    fin_cases p <;> rfl
  have hπ : ∀ a b : Fin 4, a ≠ b →
      (![0, 2, 3, 1] : Fin 4 → Fin 4) a ≠ (![0, 2, 3, 1] : Fin 4 → Fin 4) b := by decide
  rw [hs, hs, hs] at h'
  exact ties_of_Distinct6 hd _ _ _ (hπ _ _ hji) (hπ _ _ hki) (hπ _ _ hjk) h'

/-- A circle around a fixed point has torus measure zero in the planar regime. -/
theorem volume_torCircle {n : ℕ} (hn : n ≠ 0) {p : Pt} {R : ℝ}
    (h1 : |p.1| + R < Real.sqrt n / 2) (h2 : |p.2| + R < Real.sqrt n / 2) :
    volume {w : Tor | Real.sqrt n * torDist (iota n p) w = R} = 0 := by
  have hsub : {w : Tor | Real.sqrt n * torDist (iota n p) w = R} ⊆
      torLift n ⁻¹' {q : Pt | euclidDist q p = R} := by
    intro w hw
    have hw' : Real.sqrt n * torDist (iota n p) w = R := hw
    have e := sqrt_mul_torDist_iota_eq_of_le hn h1 h2 (Or.inl hw'.le)
    show euclidDist (torLift n w) p = R
    rw [← e, hw']
  have hS : MeasurableSet {q : Pt | euclidDist q p = R} :=
    measurableSet_eq_fun
      (BHHBounds.continuous_euclidDist.comp (continuous_id.prodMk continuous_const)).measurable
      measurable_const
  have hv := volume_torLift_preimage hn hS
  have h0 : volume ({q : Pt | euclidDist q p = R} ∩ cubeQ n) = 0 :=
    measure_mono_null inter_subset_left (volume_euclidSphere p R)
  rw [h0] at hv
  have hpre : volume (torLift n ⁻¹' {q : Pt | euclidDist q p = R}) = 0 := by
    rcases mul_eq_zero.mp hv with h | h
    · exact absurd h (by exact_mod_cast hn)
    · exact h
  exact measure_mono_null hsub hpre

/-- **Ties have probability zero** at the marked quadruple, for all large samples. -/
theorem eventually_torPi_not_QNT {ξ1 ξ2 : Pt} (hd : Distinct6 ![(0, 0), (1, 0), ξ1, ξ2])
    {D : ℝ} (hD : 0 < D) (ω : ℝ) :
    ∀ᶠ m : ℕ in atTop, torPi m
      {z | ¬ QNT (Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z)) (stdTuple 3 m)} = 0 := by
  set y : Fin 4 → Pt := Fin.cons ((0 : ℝ), (0 : ℝ)) (vPt D ω ξ1 ξ2) with hy
  have hlim : Tendsto (fun m : ℕ => Real.sqrt ((3 + m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (WP_P5c.tendsto_size 3))
  have hpl : ∀ i j : Fin 4, ∀ᶠ m : ℕ in atTop,
      |(y i).1| + euclidDist (y i) (y j) < Real.sqrt ((3 + m + 1 : ℕ) : ℝ) / 2 ∧
        |(y i).2| + euclidDist (y i) (y j) < Real.sqrt ((3 + m + 1 : ℕ) : ℝ) / 2 := by
    intro i j
    filter_upwards [hlim.eventually_gt_atTop
      (2 * (|(y i).1| + |(y i).2| + euclidDist (y i) (y j)))] with m hm
    have a1 := abs_nonneg (y i).1
    have a2 := abs_nonneg (y i).2
    have a3 : 0 ≤ euclidDist (y i) (y j) := Real.sqrt_nonneg _
    constructor <;> linarith
  filter_upwards [WP_T7.eventually_Dn_marked (vPt D ω ξ1 ξ2),
    eventually_all.mpr fun i => eventually_all.mpr fun j => hpl i j] with m hDn hm
  have hN : (3 + m + 1 : ℕ) ≠ 0 := by omega
  have hC0 : ∀ i j : Fin 4, volume {w : Tor | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
      torDist (iota (3 + m + 1) (y i)) w = euclidDist (y i) (y j)} = 0 :=
    fun i j => volume_torCircle hN (hm i j).1 (hm i j).2
  have hsub : {z : Fin m → Tor | ¬ QNT (Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z))
      (stdTuple 3 m)} ⊆ ⋃ i : Fin 4, ⋃ j : Fin 4, ⋃ l : Fin m, Function.eval l ⁻¹'
        {w : Tor | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
          torDist (iota (3 + m + 1) (y i)) w = euclidDist (y i) (y j)} := by
    intro z hz
    change ¬ QNT _ _ at hz
    unfold QNT NoTieAt at hz
    push Not at hz
    obtain ⟨i, j, hij, r, hri, hrj, hdr⟩ := hz
    by_cases hr : r ∈ Finset.univ.map (stdTuple 3 m)
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hr
      have hki : k ≠ i := fun e => hri (by rw [e])
      have hkj : k ≠ j := fun e => hrj (by rw [e])
      rw [hDn z i k, hDn z i j] at hdr
      exact absurd hdr (ties_vPt hd hD ω i k j hki hij.symm hkj)
    · obtain ⟨l, rfl⟩ := WP_T7.exists_freeIdx hr
      have e1 : Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z) (stdTuple 3 m i)
          (WP_P6.freeIdx 3 m l) =
          Real.sqrt ((3 + m + 1 : ℕ) : ℝ) * torDist (iota (3 + m + 1) (y i)) (z l) := by
        rw [Dn_apply, WP_P6.marked_stdTuple, WP_P6.marked_freeIdx]
        change Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
          torDist (WP_P5c.markedPts (3 + m + 1) (vPt D ω ξ1 ξ2) i) (z l) = _
        rw [WP_P5c.markedPts_eq]
      simp only [mem_iUnion, mem_preimage, Function.eval]
      refine ⟨i, j, l, ?_⟩
      show Real.sqrt ((3 + m + 1 : ℕ) : ℝ) * torDist (iota (3 + m + 1) (y i)) (z l) =
        euclidDist (y i) (y j)
      rw [← e1, hdr, hDn z i j]
  refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun j =>
    measure_iUnion_null fun l => ?_)
  show (Measure.pi fun _ => (volume : Measure Tor)) (Function.eval l ⁻¹' _) = 0
  exact Measure.pi_eval_preimage_null _ (hC0 i j)

/-! ### Measurability -/

theorem measurableSet_eventE (m : ℕ) (Dm : MDisks) (D ω : ℝ) :
    MeasurableSet (eventE m Dm D ω) := by
  have hball : ∀ (p : Pt) (r : ℝ), MeasurableSet {w : Tor | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
      torDist (iota (3 + m + 1) p) w ≤ r} :=
    fun p r => measurableSet_le ((measurable_torDist_left _).const_mul _) measurable_const
  have e : eventE m Dm D ω =
      (⋂ i : Fin m, {z : Fin m → Tor | D < Real.sqrt ((3 + m + 1 : ℕ) : ℝ) * torDist 0 (z i)}) ∩
      ((⋂ j : Fin 3, (fun z : Fin m → Tor => countIn z {w | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
          torDist (iota (3 + m + 1) (D • rot ω (Dm.a j))) w ≤ D * Dm.rLow j}) ⁻¹'
            {k | k ≤ Dm.kLow j}) ∩
        (⋂ j : Fin 3, (fun z : Fin m → Tor => countIn z {w | Real.sqrt ((3 + m + 1 : ℕ) : ℝ) *
          torDist (iota (3 + m + 1) (D • rot ω (Dm.a j))) w ≤ D * Dm.rUp j}) ⁻¹'
            {k : ℕ | Dm.kUp j < (k : ℤ)})) := by
    ext z
    simp only [eventE, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [e]
  refine (MeasurableSet.iInter fun i => ?_).inter
    ((MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun j => ?_))
  · exact measurableSet_lt measurable_const
      (((measurable_torDist_left 0).comp (measurable_pi_apply i)).const_mul _)
  · exact measurable_countIn (hball _ _) MeasurableSet.of_discrete
  · exact measurable_countIn (hball _ _) MeasurableSet.of_discrete

/-! ### The event of a box lies in the level event -/

/-- **The event of a box and `QNT` give `ClaimE` and `2κDη ≤ 2 C(o)`**, for all large samples. -/
theorem eventually_subset_claimEv {κ c η : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η) {ξ1 ξ2 : Pt} {D : ℝ}
    (hD : 0 < D) (ω : ℝ) (h1 : euclidDist ξ1 (0, 0) < 1) (h2 : euclidDist ξ2 (0, 0) < 1)
    (hρ : ∀ j, 0 < ClaimBox.rhoC ξ1 ξ2 j) {b : ClaimBox}
    (hadm : ClaimBox.Admissible κ c b ξ1 ξ2 η D) :
    ∀ᶠ m : ℕ in atTop, eventE m b.D D ω ∩
        {z | QNT (Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z)) (stdTuple 3 m)} ⊆
      {z | (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z, 2 * κ * D * η) ∈
        claimEv κ c (3 + m + 1) (stdTuple 3 m)} := by
  filter_upwards [eventually_quad hD ω h1 h2, eventually_boxFacts hD ω hρ hadm] with m hq hf z hz
  obtain ⟨hzE, hzQ⟩ := hz
  have hQ := hq z hzE.1 hzQ
  have hle := le_claimTerm_box hκ hη hQ (fun j => rfl) (hf z hzE) hadm
  refine ⟨⟨hQ.deg, hzQ⟩, ?_⟩
  show 2 * κ * D * η ≤ 2 * claimAt κ c (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z) (stdTuple 3 m 0)
  unfold claimAt
  linarith

/-- The hypotheses of `tendsto_torPi_MDisks` and `lintegral_bin_probE` from `Admissible`. -/
theorem limits_of_claimAdm {κ c η D : ℝ} {b : ClaimBox} {ξ1 ξ2 : Pt}
    (h : ClaimBox.Admissible κ c b ξ1 ξ2 η D) :
    (∀ j, b.D.rLow j ≤ b.D.rUp j) ∧ (∀ j, b.D.kUp j ≤ (b.D.kLow j : ℤ)) ∧
      ∀ j, b.D.kLow j ≤ 2 := by
  refine ⟨fun j => (h.nested j).1, fun j => (h.nested j).2.1, fun j => ?_⟩
  by_cases hB : b.cls j = .B
  · obtain ⟨hj2, -, -, -, hkl, -⟩ := h.classB_ok j hB
    subst hj2
    omega
  · obtain ⟨h1, h2⟩ := h.low_ok j hB
    rcases le_or_gt (b.D.rLow j) 0 with hr | hr
    · exact (h1 hr).2.le
    · have := (h2 hr).2
      omega

/-- **The sum over the boxes of `P_D(E')` is at most `claimLam`** at the level `2κDη`. -/
theorem sum_probE_le_claimLam {κ c η : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η) {ξ1 ξ2 : Pt} {D : ℝ}
    (hD : 0 < D) (ω : ℝ) (h1 : euclidDist ξ1 (0, 0) < 1) (h2 : euclidDist ξ2 (0, 0) < 1)
    (hd : Distinct6 ![(0, 0), (1, 0), ξ1, ξ2]) {bs : List ClaimBox}
    (hex : ClaimBox.Exclusive bs) (hadm : ∀ b ∈ bs, ClaimBox.Admissible κ c b ξ1 ξ2 η D) :
    (bs.map fun b => ENNReal.ofReal (b.D.probE D)).sum ≤
      claimLam κ c (vPt D ω ξ1 ξ2) (2 * κ * D * η) := by
  classical
  have hρ := rho_pos_of_distinct6 hd
  have hlim : ∀ b ∈ bs, Tendsto (fun m => torPi m (eventE m b.D D ω)) atTop
      (𝓝 (ENNReal.ofReal (b.D.probE D))) := by
    intro b hb
    obtain ⟨hr, hk, hk2⟩ := limits_of_claimAdm (hadm b hb)
    exact tendsto_torPi_MDisks 3 b.D hD ω hr hk hk2
  have hsum := tendsto_list_sum bs hlim
  rw [← hsum.liminf_eq]
  unfold claimLam claimP
  refine liminf_le_liminf ?_
  have hne : bs.Pairwise fun b b' => b.cls ≠ b'.cls := List.pairwise_map.mp hex.1
  have hexj : ∀ b ∈ bs, ∀ b' ∈ bs, ∀ j, ¬ (b.cls j = .M ∧ (b'.cls j = .O ∨ b'.cls j = .Cl)) ∧
      ¬ (b'.cls j = .M ∧ (b.cls j = .O ∨ b.cls j = .Cl)) := by
    intro b hb b' hb' j
    refine ⟨fun ⟨hM, hO⟩ => ?_, fun ⟨hM, hO⟩ => ?_⟩
    · rcases hex.2 j with h | h
      · exact h b hb hM
      · rcases hO with e | e
        · exact (h b' hb').1 e
        · exact (h b' hb').2 e
    · rcases hex.2 j with h | h
      · exact h b' hb' hM
      · rcases hO with e | e
        · exact (h b hb).1 e
        · exact (h b hb).2 e
  filter_upwards [eventually_torPi_not_QNT hd hD ω,
    (Filter.eventually_all_finset bs.toFinset).mpr fun b hb =>
      eventually_subset_claimEv (c := c) hκ hη hD ω h1 h2 hρ (hadm b (List.mem_toFinset.mp hb)),
    (Filter.eventually_all_finset bs.toFinset).mpr fun b hb =>
      eventually_boxFacts (κ := κ) (c := c) (η := η) hD ω hρ (hadm b (List.mem_toFinset.mp hb))]
    with m hnull hsub hfacts
  set Q : Set (Fin m → Tor) :=
    {z | QNT (Dn (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z)) (stdTuple 3 m)} with hQ
  set tgt : Set (Fin m → Tor) := {z | (marked (3 + m + 1) (vPt D ω ξ1 ξ2) z, 2 * κ * D * η) ∈
    claimEv κ c (3 + m + 1) (stdTuple 3 m)} with htgt
  have htm : MeasurableSet tgt :=
    ((WP_T7.measurable_marked_left m (vPt D ω ξ1 ξ2)).prodMk measurable_const)
      (measurableSet_claimEv κ c _ _)
  have hdisj : bs.Pairwise fun b b' => Disjoint (eventE m b.D D ω ∩ Q) (eventE m b'.D D ω ∩ Q) := by
    refine hne.imp_of_mem fun {b b'} hb hb' hcls => Set.disjoint_left.mpr fun z hz hz' => hcls ?_
    exact cls_eq_of_boxFacts (hfacts b (List.mem_toFinset.mpr hb) z hz.1)
      (hfacts b' (List.mem_toFinset.mpr hb') z hz'.1)
      (fun j h => ((hadm b hb).classB_ok j h).1) (fun j h => ((hadm b' hb').classB_ok j h).1)
      (hexj b hb b' hb')
  have hae : ∀ᵐ z ∂torPi m, z ∈ Q := by
    rw [ae_iff]
    exact hnull
  calc (bs.map fun b => torPi m (eventE m b.D D ω)).sum
      = (bs.map fun b => ∫⁻ z, (eventE m b.D D ω).indicator 1 z ∂torPi m).sum := by
        congr 1
        exact List.map_congr_left fun b _ =>
          (lintegral_indicator_one (measurableSet_eventE m b.D D ω)).symm
    _ ≤ ∫⁻ z, (bs.map fun b => (eventE m b.D D ω).indicator 1 z).sum ∂torPi m :=
        WP_T7.list_sum_le_lintegral _ bs _
    _ ≤ ∫⁻ z, tgt.indicator 1 z ∂torPi m := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with z hz
        have hrw : (bs.map fun b => (eventE m b.D D ω).indicator (1 : (Fin m → Tor) → ℝ≥0∞) z) =
            bs.map fun b => (eventE m b.D D ω ∩ Q).indicator 1 z := by
          refine List.map_congr_left fun b _ => ?_
          by_cases h : z ∈ eventE m b.D D ω
          · rw [indicator_of_mem h, indicator_of_mem (show z ∈ eventE m b.D D ω ∩ Q from ⟨h, hz⟩)]
          · rw [indicator_of_notMem h,
              indicator_of_notMem fun (h' : z ∈ eventE m b.D D ω ∩ Q) => h h'.1]
        rw [hrw]
        exact WP_T7.list_sum_indicator_le bs (fun b => eventE m b.D D ω ∩ Q) (fun _ => 1) hdisj z _
          fun b hb hzb => le_of_eq (indicator_of_mem (hsub b (List.mem_toFinset.mpr hb) hzb) _).symm
    _ = torPi m tgt := lintegral_indicator_one htm

end ClaimS4

end

end TSPConstantL2
