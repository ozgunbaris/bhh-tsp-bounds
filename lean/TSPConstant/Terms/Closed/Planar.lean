/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Closed.Basic
import TSPConstant.Prob.Counts
import TSPConstant.Prob.Plane.Polar

/-!
# The marked triple in the planar regime

Helper module of `Terms/Closed` (package WP-T3). For fixed plane positions `v` of the two marked
points, the sample `marked (2 + m + 1) v w` of `le_liminf_tuples` (`k = 2`) is planar for large
`m` (`arch_probability.md` Section 1.3):

* the rescaled distances among the origin and the marked points are their plane distances
  (`eventually_Dn_std`);
* a free point outside the torus image of a plane disk around a vertex is farther than the radius
  from that vertex (`eventually_lt_Dn_free`), and a free point inside it is not
  (`eventually_Dn_free_le`);
* the void probability of the torus image of a bounded plane set `U` tends to `e^{-|U|}`
  (`tendsto_voidT`, the count property of paper:384 with (6.1), paper:720);
* `eventually_voidT_subset`: if radii `β` satisfy `β_i ≥ ℓ_ij` and
  `κ (β_i + β_j) + c - ℓ_ij ≥ x` for all pairs, then for large `m` every configuration with no free
  point in the union of the disks `B(v_i, β_i)` lies in the joint event of the closed term at the
  level `x`; this is the inclusion step of Lemma 6.1 (`lem:pieces`, paper:758-764) with
  `t_i > β_i`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T3

/-! ### Positions and indices of the marked sample -/

/-- The plane positions of the three marked points: the origin, `v 0` and `v 1`. -/
def vert (v : Fin 2 → Pt) : Fin 3 → Pt := ![(0, 0), v 0, v 1]

theorem vert_zero (v : Fin 2 → Pt) : vert v 0 = (0, 0) := rfl

theorem vert_one (v : Fin 2 → Pt) : vert v 1 = v 0 := rfl

theorem vert_two (v : Fin 2 → Pt) : vert v 2 = v 1 := rfl

/-- The marked points of the sample are the torus images of `vert v`. -/
theorem marked_std (n m : ℕ) (v : Fin 2 → Pt) (w : Fin m → Tor) (a : Fin 3) :
    marked n v w (stdTuple 2 m a) = iota n (vert v a) := by
  fin_cases a
  · rw [show (vert v ((fun i => i) ⟨0, by decide⟩)) = 0 from rfl, iota_zero]
    exact WP_P3.marked_stdTuple_zero n v w
  · exact WP_P3.marked_stdTuple_succ n v w 0
  · exact WP_P3.marked_stdTuple_succ n v w 1

/-- The index of the free point `i` in the sample of `2 + m + 1` points. -/
def freeIdx (m : ℕ) (i : Fin m) : Fin (2 + m + 1) := (Fin.natAdd 2 i).succ

theorem marked_freeIdx (n m : ℕ) (v : Fin 2 → Pt) (w : Fin m → Tor) (i : Fin m) :
    marked n v w (freeIdx m i) = w i :=
  WP_P3.marked_natAdd_succ n v w i

theorem val_freeIdx (m : ℕ) (i : Fin m) : (freeIdx m i).val = i.val + 3 := by
  simp only [freeIdx, Fin.val_succ, Fin.val_natAdd]
  omega

theorem freeIdx_notMem (m : ℕ) (i : Fin m) : freeIdx m i ∉ Finset.univ.map (stdTuple 2 m) := by
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_map.mp h
  have h1 : (stdTuple 2 m a).val = a.val := rfl
  have h2 := congrArg Fin.val ha
  rw [h1, val_freeIdx] at h2
  have := a.isLt
  omega

/-- Every index outside the marked triple is a free point. -/
theorem exists_freeIdx {m : ℕ} {q : Fin (2 + m + 1)}
    (hq : q ∉ Finset.univ.map (stdTuple 2 m)) : ∃ i, q = freeIdx m i := by
  have h3 : 3 ≤ q.val := by
    by_contra h
    exact hq (Finset.mem_map.mpr ⟨⟨q.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  refine ⟨⟨q.val - 3, by omega⟩, Fin.ext ?_⟩
  rw [val_freeIdx]
  simp only
  omega

theorem card_std (m : ℕ) : (Finset.univ.map (stdTuple 2 m)).card = 3 := by
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! ### The planar regime -/

/-- `√(2 + m + 1)/2` exceeds every constant for large `m`. -/
theorem eventually_le_sqrt (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C < Real.sqrt ((2 + m + 1 : ℕ) : ℝ) / 2 := by
  have hlim : Tendsto (fun m : ℕ => Real.sqrt ((2 + m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩))
  filter_upwards [hlim.eventually_gt_atTop (2 * C)] with m hm
  linarith

/-- The rescaled distances among the marked points are their plane distances for large `m`. -/
theorem eventually_Dn_std (v : Fin 2 → Pt) :
    ∀ᶠ m : ℕ in atTop, ∀ (w : Fin m → Tor) (a b : Fin 3),
      Dn (marked (2 + m + 1) v w) (stdTuple 2 m a) (stdTuple 2 m b) =
        euclidDist (vert v a) (vert v b) := by
  have h : ∀ a b : Fin 3, ∀ᶠ m : ℕ in atTop,
      |(vert v a).1 - (vert v b).1| + |(vert v a).2 - (vert v b).2| <
        Real.sqrt ((2 + m + 1 : ℕ) : ℝ) / 2 := fun a b => eventually_le_sqrt _
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun b => h a b] with m hm w a b
  have h1 := abs_nonneg ((vert v a).1 - (vert v b).1)
  have h2 := abs_nonneg ((vert v a).2 - (vert v b).2)
  rw [Dn_apply, marked_std, marked_std]
  exact torDist_iota_eq (by linarith [hm a b]) (by linarith [hm a b])

/-- A free point outside the torus image of the disk `B(v_a, R)` is farther than `R` from the
vertex `a`, for large `m`. -/
theorem eventually_lt_Dn_free (v : Fin 2 → Pt) (a : Fin 3) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (w : Fin m → Tor) (i : Fin m),
      w i ∉ torImage (2 + m + 1) (cdisk (vert v a) R) →
        R < Dn (marked (2 + m + 1) v w) (stdTuple 2 m a) (freeIdx m i) := by
  filter_upwards [eventually_le_sqrt (|(vert v a).1| + |(vert v a).2| + |R|)] with m hm w i hw
  have hn : (2 + m + 1 : ℕ) ≠ 0 := by omega
  have hR := le_abs_self R
  have e1 := abs_nonneg (vert v a).1
  have e2 := abs_nonneg (vert v a).2
  have h1 : |(vert v a).1| + R < Real.sqrt ((2 + m + 1 : ℕ) : ℝ) / 2 := by linarith
  have h2 : |(vert v a).2| + R < Real.sqrt ((2 + m + 1 : ℕ) : ℝ) / 2 := by linarith
  rw [Dn_apply, marked_std, marked_freeIdx]
  by_contra hle
  have hle' := not_lt.mp hle
  have heq := sqrt_mul_torDist_iota_eq_of_le hn h1 h2 (Or.inl hle')
  rw [heq] at hle'
  exact hw ⟨torLift (2 + m + 1) (w i), hle', iota_torLift hn (w i)⟩

/-- A free point in the torus image of the disk `B(v_a, R)` is at distance at most `R` from the
vertex `a`, for large `m` (the converse of `eventually_lt_Dn_free`, for count events such as the
events `O_k` of Section 8.3). -/
theorem eventually_Dn_free_le (v : Fin 2 → Pt) (a : Fin 3) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (w : Fin m → Tor) (i : Fin m),
      w i ∈ torImage (2 + m + 1) (cdisk (vert v a) R) →
        Dn (marked (2 + m + 1) v w) (stdTuple 2 m a) (freeIdx m i) ≤ R := by
  filter_upwards [eventually_le_sqrt |R|] with m hm w i hw
  obtain ⟨p, hp, hpw⟩ := hw
  have hp' : euclidDist p (vert v a) ≤ R := hp
  have hR := le_abs_self R
  have h1 := (WP_P1.abs_fst_sub_le_euclidDist (vert v a) p).trans
    ((BHHBounds.euclidDist_symm (vert v a) p).le.trans hp')
  have h2 := (WP_P1.abs_snd_sub_le_euclidDist (vert v a) p).trans
    ((BHHBounds.euclidDist_symm (vert v a) p).le.trans hp')
  rw [Dn_apply, marked_std, marked_freeIdx, ← hpw,
    torDist_iota_eq (by linarith) (by linarith), BHHBounds.euclidDist_symm]
  exact hp'

/-! ### Void events of torus images -/

/-- The configurations of `m` free points with no point in the torus image of `U`. -/
def voidT (n m : ℕ) (U : Set Pt) : Set (Fin m → Tor) := {w | ∀ i, w i ∉ torImage n U}

theorem voidT_anti {n m : ℕ} {U U' : Set Pt} (h : U ⊆ U') : voidT n m U' ⊆ voidT n m U :=
  fun _ hw i hi => hw i (image_mono h hi)

theorem measurableSet_cdisk (p : Pt) (r : ℝ) : MeasurableSet (cdisk p r) :=
  measurableSet_le
    (BHHBounds.continuous_euclidDist.comp (continuous_id.prodMk continuous_const)).measurable
    measurable_const

theorem isBounded_cdisk (p : Pt) (r : ℝ) : Bornology.IsBounded (cdisk p r) := by
  refine (Metric.isBounded_closedBall (x := p) (r := r)).subset fun q hq => ?_
  have hq' : euclidDist q p ≤ r := hq
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le ((WP_P1.abs_fst_sub_le_euclidDist q p).trans hq')
    ((WP_P1.abs_snd_sub_le_euclidDist q p).trans hq')

theorem measurableSet_iUnion_cdisk (P : Fin 3 → Pt) (ρ : Fin 3 → ℝ) :
    MeasurableSet (⋃ a, cdisk (P a) (ρ a)) :=
  MeasurableSet.iUnion fun a => measurableSet_cdisk (P a) (ρ a)

theorem isBounded_iUnion_cdisk (P : Fin 3 → Pt) (ρ : Fin 3 → ℝ) :
    Bornology.IsBounded (⋃ a, cdisk (P a) (ρ a)) :=
  Bornology.isBounded_iUnion.mpr fun a => isBounded_cdisk (P a) (ρ a)

/-- A bounded plane set lies in `cubeQ n` for large `n`. -/
theorem eventually_subset_cubeQ {R : Set Pt} (hb : Bornology.IsBounded R) :
    ∀ᶠ n : ℕ in atTop, R ⊆ cubeQ n := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Pt)).mp hb
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_gt_atTop (2 * C)] with n hn
  intro p hp
  have hp' := hC hp
  rw [mem_closedBall_zero_iff] at hp'
  have h1 : |p.1| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le p).trans hp'
  have h2 : |p.2| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le p).trans hp'
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1
  obtain ⟨h2a, h2b⟩ := abs_le.mp h2
  simp only [cubeQ, mem_prod, mem_Ioc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem measurableSet_voidT {n m : ℕ} (hn : n ≠ 0) {U : Set Pt} (hU : MeasurableSet U)
    (hUQ : U ⊆ cubeQ n) : MeasurableSet (voidT n m U) := by
  have h := measurableSet_torImage hn hU hUQ
  rw [show voidT n m U = ⋂ i, (fun w : Fin m → Tor => w i) ⁻¹' (torImage n U)ᶜ by
    ext w
    simp [voidT]]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i h.compl

theorem eventually_measurableSet_voidT {U : Set Pt} (hU : MeasurableSet U)
    (hb : Bornology.IsBounded U) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet (voidT (2 + m + 1) m U) := by
  have hk : Tendsto (fun m : ℕ => 2 + m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  filter_upwards [hk.eventually (eventually_subset_cubeQ hb)] with m hm
  exact measurableSet_voidT (by omega) hU hm

/-- **Void probabilities** (paper:720, the count property of paper:384): no free point in the torus
image of a bounded measurable set `U` has probability tending to `e^{-|U|}`. -/
theorem tendsto_voidT {U : Set Pt} (hU : MeasurableSet U) (hb : Bornology.IsBounded U) :
    Tendsto (fun m : ℕ => torPi m (voidT (2 + m + 1) m U)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area U)))) := by
  have hA : ∀ᶠ n : ℕ in atTop, MeasurableSet (torImage n U) := by
    filter_upwards [eventually_subset_cubeQ hb, eventually_ne_atTop 0] with n hn hn0
    exact measurableSet_torImage hn0 hU hn
  have harea : ∀ᶠ n : ℕ in atTop,
      (n : ℝ≥0∞) * volume (torImage n U) = ((volume U).toNNReal : ℝ≥0∞) := by
    filter_upwards [volume_torImage hU hb] with n hn
    rw [hn, ENNReal.coe_toNNReal hb.measure_lt_top.ne]
  have h := tendsto_torPi_void_free 2 ((volume U).toNNReal) (fun n => torImage n U) hA harea
  rwa [ENNReal.coe_toNNReal_eq_toReal] at h

/-! ### The inclusion step of Lemma 6.1 -/

/-- **Inclusion** (Lemma 6.1, paper:758-764): for radii `β` with `β_a ≥ ℓ_ab` and
`κ (β_a + β_b) + c - ℓ_ab ≥ y` for all pairs of vertices of the sorted triangle `vert v`, every
configuration with no free point in the union of the disks `B(v_a, β_a)` lies in the joint event
of the closed term at the level `y`, for large `m`. -/
theorem eventually_voidT_subset {κ c : ℝ} (hκ : 0 < κ) {v : Fin 2 → Pt} (hv : v ∈ sorted3)
    {y : ℝ} {β : Fin 3 → ℝ}
    (hβ1 : ∀ a b : Fin 3, a ≠ b → euclidDist (vert v a) (vert v b) ≤ β a)
    (hβ2 : ∀ a b : Fin 3, a ≠ b → y ≤ κ * (β a + β b) + c - euclidDist (vert v a) (vert v b)) :
    ∀ᶠ m : ℕ in atTop, voidT (2 + m + 1) m (⋃ a, cdisk (vert v a) (β a)) ⊆
      {w | (marked (2 + m + 1) v w, y) ∈ closedEv κ c (2 + m + 1) (stdTuple 2 m)} := by
  filter_upwards [eventually_Dn_std v,
    eventually_all.mpr fun a => eventually_lt_Dn_free v a (β a), eventually_ge_atTop 1]
    with m hD hF hm w hw
  set x := marked (2 + m + 1) v w with hx
  set S := Finset.univ.map (stdTuple 2 m) with hS
  have hfree : ∀ a i, β a < Dn x (stdTuple 2 m a) (freeIdx m i) := fun a i =>
    hF a w i fun h => hw i (image_mono (subset_iUnion (fun a => cdisk (vert v a) (β a)) a) h)
  have hC : strictC (Dn x) S := by
    intro a' ha' b' hb' hba q hq
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp ha'
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hb'
    obtain ⟨i, rfl⟩ := exists_freeIdx hq
    have hab : a ≠ b := fun h => hba (by rw [h])
    rw [hD w a b]
    exact (hβ1 a b hab).trans_lt (hfree a i)
  have hthird : ∀ a, β a < third (Dn x) (stdTuple 2 m a) := by
    intro a
    rw [(closed_of_strict (by omega) (card_std m) hC).2 _
      (Finset.mem_map_of_mem _ (Finset.mem_univ a))]
    have hT : (Finset.univ.filter fun q => q ∉ S).Nonempty :=
      ⟨freeIdx m ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, freeIdx_notMem m _⟩⟩
    unfold minOn
    split_ifs with h
    · refine (Finset.lt_inf'_iff h).mpr fun q hq => ?_
      obtain ⟨i, rfl⟩ := exists_freeIdx (Finset.mem_filter.mp hq).2
      exact hfree a i
    · exact absurd hT h
  refine ⟨⟨?_, hC⟩, ?_⟩
  · unfold SortedT
    rw [hD w 0 2, hD w 1 2, hD w 0 1, vert_zero, vert_one, vert_two]
    obtain ⟨h1, h2⟩ := hv
    rw [BHHBounds.euclidDist_symm (v 1) (0, 0)] at h1
    rw [BHHBounds.euclidDist_symm (v 0) (0, 0)] at h2
    exact ⟨h1, h2⟩
  · have hne : S.offDiag.Nonempty := by
      refine ⟨(stdTuple 2 m 0, stdTuple 2 m 1), Finset.mem_offDiag.mpr ⟨?_, ?_, ?_⟩⟩
      · exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
      · exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
      · exact (stdTuple 2 m).injective.ne (by decide)
    unfold minExcess
    split_ifs with h
    swap
    · exact absurd hne h
    refine (Finset.lt_inf'_iff h).mpr fun p hp => ?_
    obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hp1
    obtain ⟨b, -, hb⟩ := Finset.mem_map.mp hp2
    have hab : a ≠ b := fun h => hp12 (by rw [← ha, ← hb, h])
    unfold excess
    refine lt_max_of_lt_left ?_
    rw [← ha, ← hb, hD w a b]
    unfold pot
    have h1 := hβ2 a b hab
    have h2 := mul_lt_mul_of_pos_left (hthird a) hκ
    have h3 := mul_lt_mul_of_pos_left (hthird b) hκ
    linarith

end WP_T3

end

end TSPConstant
