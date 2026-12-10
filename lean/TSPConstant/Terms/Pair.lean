/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Sample
import TSPConstant.Prob.Tail
import TSPConstant.Prob.Counts
import TSPConstant.Limit.PairFacts

/-!
# The pair term

Frozen statement (BLUEPRINT.md Section 5.4, AP:896-900), owned by WP-T2: Proposition 5.1
(`prop:Jformula`), the upper limit of the mean excess of the pairs per point is at most `J/2`. The
facts `Ew_le_tail` and `integrableOn_Ew` of the same package are in the torus-free
`Limit/PairFacts`.

The proof shows that the pair term per point converges to `J/2` (`WP_T2.tendsto_perPoint_pair`);
the route is `arch_probability.md` Section 5.3 and `paper_prob.md` Section 2.3.

1. The sum over the unordered pairs is half the sum over the ordered tuples of two indices
   (`WP_T2.ofReal_pairSum_eq`), so `tendsto_tuples_of_dominated` (WP-P3) applies with `k = 1` and
   the dominating function `pairDom` of WP-P6.
2. At a marked point `v 0` in `cubeQ (m + 2)` the excess of the pair is `κ (V + V' - a)₊` with
   `V = d₃(o)`, `V' = d₃(u)` and `a = a(|v 0|)` (`WP_T2.wPair_marked_eq`, paper:618-619). By
   `posPart_add_eq` (paper:632) and Tonelli the conditional mean is
   `κ [∫_a^∞ P(V > s) ds + ∫_a^∞ P(V' > s) ds + ∫_0^a P(V > s, V' > a - s) ds]`
   (`WP_T2.condMean_eq`).
3. The two marginal terms tend to `Θ(a)` of (5.2) by dominated convergence with `tailG`, from the
   law of `d₃` at the two marked indices (`WP_T2.tendsto_lintegral_Ioi_third`, WP-P6's
   `torPi_third_marked_one_gt` and `tendsto_binCdf_one_ballProb`).
4. The joint event is a count event of the free points in three disjoint regions: the ball of
   radius `s` around the origin without the ball of radius `t` around the marked point, their
   intersection, and the second ball without the first (`WP_T2.setOf_joint_eq`, paper:621-626).
   For large `n` the regions are torus images of plane regions (`WP_T2.eventually_area_regions`),
   so the joint probability tends to the trinomial Poisson law (`tendsto_torPi_countVec_free`,
   WP-P4), which is `G(s, t; ρ)` of (5.1) (`WP_T2.poiVec_planeArea`); the lens area of the two
   disks does not depend on the direction of the marked point (O'Keefe's `volume_disk_inter`,
   `WP_T2.volume_cdisk_inter`). Bounded convergence gives the joint term
   (`WP_T2.tendsto_lintegral_joint`), and together the limit `E^{o,u}[w(o,u)]` of (5.3)
   (`WP_T2.tendsto_condMean`).
5. The plane integral of the limit is `J` in the polar form (5.4) (`WP_T2.lintegral_ofReal_Ew`,
   with O'Keefe's `lintegral_radial_eq` and `integrableOn_Ew`).

The helpers are in the namespace `TSPConstant.WP_T2`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist euclidNorm)

namespace WP_T2

/-! ### The events `{d₃ > s}` at the two marked points as count events -/

/-- With one marked point `v 0` at distance `|v 0|` from the origin, the third nearest distance at
the marked index `i` exceeds `s` exactly when at most `2 - [|v 0| ≤ s]` free points lie in the
rescaled ball of radius `s` around the point of that index. -/
theorem lt_third_marked_one_iff {m : ℕ} (hm : 2 ≤ m) (v : Fin 1 → Pt)
    (i o : Fin (1 + 1)) (hio : i ≠ o) (a : Tor)
    (ha : ∀ z : Fin m → Tor, marked (1 + m + 1) v z (stdTuple 1 m i) = a)
    (hD : ∀ z : Fin m → Tor,
      Dn (marked (1 + m + 1) v z) (stdTuple 1 m i) (stdTuple 1 m o) = euclidNorm (v 0))
    (s : ℝ) (z : Fin m → Tor) :
    s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m i) ↔
      countIn z {w : Tor | Real.sqrt ((1 + m + 1 : ℕ) : ℝ) * torDist a w ≤ s} ≤
        (if euclidNorm (v 0) ≤ s then 1 else 2) := by
  have hN : 4 ≤ 1 + m + 1 := by omega
  have hcount := WP_P6.card_filter_erase_eq (marked (1 + m + 1) v z) (stdTuple 1 m i)
    (WP_P6.freeIdx 1 m) (WP_P6.freeIdx_injective 1 m) (fun j => WP_P6.freeIdx_ne_stdTuple 1 m j i)
    {stdTuple 1 m o} (WP_P6.mem_singleton_iff_marked_one i o hio) s
  have hr : (({stdTuple 1 m o} : Finset (Fin (1 + m + 1))).filter fun p =>
      Dn (marked (1 + m + 1) v z) (stdTuple 1 m i) p ≤ s).card =
      if euclidNorm (v 0) ≤ s then 1 else 0 := by
    rw [Finset.filter_singleton, hD z]
    split_ifs <;> simp
  have hfree : (Finset.univ.filter fun j =>
      Dn (marked (1 + m + 1) v z) (stdTuple 1 m i) (WP_P6.freeIdx 1 m j) ≤ s).card =
      countIn z {w : Tor | Real.sqrt ((1 + m + 1 : ℕ) : ℝ) * torDist a w ≤ s} := by
    unfold countIn
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    rw [Dn_apply, ha z, WP_P6.marked_freeIdx]
  rw [← not_le, third_le_iff hN, hcount, hr, hfree]
  split_ifs <;> omega

/-- The marked point of a sample with one marked point. -/
theorem marked_stdTuple_one {m : ℕ} (n : ℕ) (v : Fin 1 → Pt) (z : Fin m → Tor) :
    marked n v z (stdTuple 1 m 1) = iota n (v 0) :=
  WP_P3.marked_stdTuple_succ n v z 0

/-- The rescaled distance from the marked point to the origin. -/
theorem Dn_marked_one_zero {m : ℕ} (v : Fin 1 → Pt) (hv : v 0 ∈ cubeQ (1 + m + 1))
    (z : Fin m → Tor) :
    Dn (marked (1 + m + 1) v z) (stdTuple 1 m 1) (stdTuple 1 m 0) = euclidNorm (v 0) := by
  rw [Dn_symm]
  exact WP_P6.Dn_marked_zero_one v hv z

/-- Counting the points of `S` by the parts outside and inside `T`. -/
theorem countIn_diff_add_inter {m : ℕ} (z : Fin m → Tor) (S T : Set Tor) :
    countIn z (S \ T) + countIn z (S ∩ T) = countIn z S := by
  unfold countIn
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : z j ∈ S <;> by_cases h2 : z j ∈ T <;> simp [h1, h2]

/-- The rescaled ball of radius `s` around a torus point. -/
def tball (n : ℕ) (a : Tor) (s : ℝ) : Set Tor := {w | Real.sqrt n * torDist a w ≤ s}

/-- Rescaled torus balls are measurable. -/
theorem measurableSet_tball (n : ℕ) (a : Tor) (s : ℝ) : MeasurableSet (tball n a s) :=
  measurableSet_le ((measurable_torDist_left a).const_mul _) measurable_const

/-- The three regions of the trinomial law of Proposition 5.1: the ball around the origin without
the ball around the marked point, their intersection, and the ball around the marked point
without the first. -/
def regions (n : ℕ) (p : Pt) (s t : ℝ) : Fin 3 → Set Tor :=
  ![tball n 0 s \ tball n (iota n p) t, tball n 0 s ∩ tball n (iota n p) t,
    tball n (iota n p) t \ tball n 0 s]

/-- The first region: the ball around the origin without the ball around the marked point. -/
theorem regions_zero (n : ℕ) (p : Pt) (s t : ℝ) :
    regions n p s t 0 = tball n 0 s \ tball n (iota n p) t := rfl

/-- The second region: the intersection of the two balls. -/
theorem regions_one (n : ℕ) (p : Pt) (s t : ℝ) :
    regions n p s t 1 = tball n 0 s ∩ tball n (iota n p) t := rfl

/-- The third region: the ball around the marked point without the ball around the origin. -/
theorem regions_two (n : ℕ) (p : Pt) (s t : ℝ) :
    regions n p s t 2 = tball n (iota n p) t \ tball n 0 s := rfl

/-- The three regions are measurable. -/
theorem measurableSet_regions (n : ℕ) (p : Pt) (s t : ℝ) (I : Fin 3) :
    MeasurableSet (regions n p s t I) := by
  have h0 := measurableSet_tball n 0 s
  have h1 := measurableSet_tball n (iota n p) t
  fin_cases I
  · exact h0.diff h1
  · exact h0.inter h1
  · exact h1.diff h0

/-- The three regions are pairwise disjoint. -/
theorem pairwise_disjoint_regions (n : ℕ) (p : Pt) (s t : ℝ) :
    Pairwise (Function.onFun Disjoint (regions n p s t)) := by
  intro I J hIJ
  simp only [Function.onFun]
  rw [Set.disjoint_left]
  fin_cases I <;> fin_cases J <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hIJ ⊢ <;>
    intro w h1 h2 <;>
    simp only [regions_zero, regions_one, regions_two, Set.mem_sdiff, mem_inter_iff] at h1 h2 <;>
    tauto

/-- The count vectors of the joint event `{d₃(o) > s, d₃(u) > t}`. -/
def jointSet (n1 n2 : ℕ) : Set (Fin 3 → ℕ) := {c | c 0 + c 1 ≤ n1 ∧ c 2 + c 1 ≤ n2}

/-- **The joint event as a count event** (proof of Proposition 5.1, paper:621-626): for a marked
point in `cubeQ (m + 2)`, `d₃(o) > s` and `d₃(u) > t` hold exactly when the counts `N₁`, `N₁₂`,
`N₂` of the free points in the three regions satisfy `N₁ + N₁₂ ≤ 2 - [ρ ≤ s]` and
`N₂ + N₁₂ ≤ 2 - [ρ ≤ t]`. -/
theorem setOf_joint_eq {m : ℕ} (hm : 2 ≤ m) (v : Fin 1 → Pt) (hv : v 0 ∈ cubeQ (1 + m + 1))
    (s t : ℝ) :
    {z : Fin m → Tor | s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∧
        t < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)} =
      {z | countVec z (regions (1 + m + 1) (v 0) s t) ∈
        jointSet (if euclidNorm (v 0) ≤ s then 1 else 2)
          (if euclidNorm (v 0) ≤ t then 1 else 2)} := by
  ext z
  have h0 := lt_third_marked_one_iff hm v 0 1 (by decide) 0
    (fun z => WP_P3.marked_stdTuple_zero _ v z) (fun z => WP_P6.Dn_marked_zero_one v hv z) s z
  have h1 := lt_third_marked_one_iff hm v 1 0 (by decide) (iota (1 + m + 1) (v 0))
    (fun z => marked_stdTuple_one _ v z) (fun z => Dn_marked_one_zero v hv z) t z
  have e1 := countIn_diff_add_inter z (tball (1 + m + 1) 0 s)
    (tball (1 + m + 1) (iota (1 + m + 1) (v 0)) t)
  have e2 := countIn_diff_add_inter z (tball (1 + m + 1) (iota (1 + m + 1) (v 0)) t)
    (tball (1 + m + 1) 0 s)
  rw [inter_comm] at e2
  simp only [mem_ofPred_eq]
  rw [h0, h1]
  change _ ↔ countIn z (regions (1 + m + 1) (v 0) s t 0) +
      countIn z (regions (1 + m + 1) (v 0) s t 1) ≤ _ ∧
    countIn z (regions (1 + m + 1) (v 0) s t 2) +
      countIn z (regions (1 + m + 1) (v 0) s t 1) ≤ _
  rw [regions_zero, regions_one, regions_two, e1, e2]
  rfl


/-! ### The areas of the regions -/

/-- The plane regions behind `regions`: the disk of radius `s` around the origin without the disk
of radius `t` around `p`, their intersection (the lens), and the second disk without the first. -/
def planeRegions (p : Pt) (s t : ℝ) : Fin 3 → Set Pt :=
  ![cdisk (0, 0) s \ cdisk p t, cdisk (0, 0) s ∩ cdisk p t, cdisk p t \ cdisk (0, 0) s]

/-- The areas of the plane regions, the Poisson means of the trinomial law. -/
def planeArea (p : Pt) (s t : ℝ) (I : Fin 3) : ℝ≥0 := (volume (planeRegions p s t I)).toNNReal

/-- Disks are measurable. -/
theorem measurableSet_cdisk (p : Pt) (r : ℝ) : MeasurableSet (cdisk p r) :=
  measurableSet_le
    (BHHBounds.continuous_euclidDist.comp (continuous_id.prodMk continuous_const)).measurable
    measurable_const

/-- The plane regions have finite area. -/
theorem volume_planeRegions_ne_top (p : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (I : Fin 3) :
    volume (planeRegions p s t I) ≠ ∞ := by
  have h0 : volume (cdisk (0, 0) s) ≠ ∞ := by
    rw [volume_cdisk _ hs]
    exact ENNReal.ofReal_ne_top
  have h1 : volume (cdisk p t) ≠ ∞ := by
    rw [volume_cdisk _ ht]
    exact ENNReal.ofReal_ne_top
  fin_cases I
  · exact ne_top_of_le_ne_top h0 (measure_mono sdiff_subset)
  · exact ne_top_of_le_ne_top h0 (measure_mono inter_subset_left)
  · exact ne_top_of_le_ne_top h1 (measure_mono sdiff_subset)

/-- **The torus regions have the plane areas divided by `n`** for large `n`: the balls are the
torus images of the plane disks (`torBall_eq_torImage`). -/
theorem eventually_area_regions (p : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (regions n p s t I) = planeArea p s t I := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_gt_atTop (2 * (s + |p.1| + |p.2| + t)),
    eventually_ne_atTop 0] with n hn hn0
  have a1 := abs_nonneg p.1
  have a2 := abs_nonneg p.2
  have hs1 : |(0 : Pt).1| + s < Real.sqrt n / 2 := by
    rw [Prod.fst_zero, abs_zero]
    linarith
  have hs2 : |(0 : Pt).2| + s < Real.sqrt n / 2 := by
    rw [Prod.snd_zero, abs_zero]
    linarith
  have ht1 : |p.1| + t < Real.sqrt n / 2 := by linarith
  have ht2 : |p.2| + t < Real.sqrt n / 2 := by linarith
  have hsub0 : cdisk (0, 0) s ⊆ cubeQ n := disk_subset_cubeQ hs1 hs2
  have hsub1 : cdisk p t ⊆ cubeQ n := disk_subset_cubeQ ht1 ht2
  have hB0 : tball n 0 s = torLift n ⁻¹' cdisk (0, 0) s := by
    have h := torBall_eq_torImage hn0 hs1 hs2
    rw [iota_zero] at h
    rw [tball, h, torImage_eq_preimage hn0 (disk_subset_cubeQ hs1 hs2)]
    rfl
  have hB1 : tball n (iota n p) t = torLift n ⁻¹' cdisk p t := by
    rw [tball, torBall_eq_torImage hn0 ht1 ht2,
      torImage_eq_preimage hn0 (disk_subset_cubeQ ht1 ht2)]
    rfl
  have hR : ∀ R : Set Pt, MeasurableSet R → R ⊆ cubeQ n →
      (n : ℝ≥0∞) * volume (torLift n ⁻¹' R) = volume R := by
    intro R hR hRQ
    rw [volume_torLift_preimage hn0 hR, inter_eq_left.mpr hRQ]
  have hm0 := measurableSet_cdisk (0, 0) s
  have hm1 := measurableSet_cdisk p t
  intro I
  rw [planeArea, ENNReal.coe_toNNReal (volume_planeRegions_ne_top p hs ht I)]
  fin_cases I
  · change (n : ℝ≥0∞) * volume (regions n p s t 0) = volume (cdisk (0, 0) s \ cdisk p t)
    rw [regions_zero, hB0, hB1, ← preimage_sdiff]
    exact hR _ (hm0.diff hm1) (sdiff_subset.trans hsub0)
  · change (n : ℝ≥0∞) * volume (regions n p s t 1) = volume (cdisk (0, 0) s ∩ cdisk p t)
    rw [regions_one, hB0, hB1, ← preimage_inter]
    exact hR _ (hm0.inter hm1) (inter_subset_left.trans hsub0)
  · change (n : ℝ≥0∞) * volume (regions n p s t 2) = volume (cdisk p t \ cdisk (0, 0) s)
    rw [regions_two, hB0, hB1, ← preimage_sdiff]
    exact hR _ (hm1.diff hm0) (sdiff_subset.trans hsub1)

/-- The distance from the origin is the Euclidean norm. -/
theorem euclidDist_zero_left (p : Pt) : euclidDist (0, 0) p = euclidNorm p := by
  unfold euclidDist BHHBounds.sqDist euclidNorm
  congr 1
  ring

/-- The distance from the origin to `(r, 0)` is `r` for `r ≥ 0`. -/
theorem euclidDist_zero_axis {r : ℝ} (hr : 0 ≤ r) : euclidDist (0, 0) (r, 0) = r := by
  rw [euclidDist_zero_left]
  unfold euclidNorm
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq hr

/-- **The lens area does not depend on the direction of the second centre** (O'Keefe's
`volume_disk_inter`): `|B(o, s) ∩ B(p, t)| = Λ(s, t, |p|)`. -/
theorem volume_cdisk_inter (p : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    volume (cdisk (0, 0) s ∩ cdisk p t) = ENNReal.ofReal (lens s t (euclidNorm p)) := by
  have hρ : 0 ≤ euclidNorm p := Real.sqrt_nonneg _
  unfold lens area
  rw [cdisk_eq_disk _ hs, cdisk_eq_disk _ ht, cdisk_eq_disk _ ht,
    BHHBounds.Geometry.volume_disk_inter _ _ hs ht,
    BHHBounds.Geometry.volume_disk_inter _ _ hs ht,
    ENNReal.toReal_ofReal (BHHBounds.Geometry.diskInterArea_nonneg _ _ _),
    euclidDist_zero_left, euclidDist_zero_axis hρ]

/-- The mean of the count in the lens is `Λ(s, t, ρ)` (paper:625). -/
theorem planeArea_one (p : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (planeArea p s t 1 : ℝ) = lens s t (euclidNorm p) := by
  rw [planeArea, ENNReal.coe_toNNReal_eq_toReal]
  change (volume (cdisk (0, 0) s ∩ cdisk p t)).toReal = _
  rw [volume_cdisk_inter p hs ht, ENNReal.toReal_ofReal (lens_nonneg _ _ _)]

/-- The mean of the count in the first disk without the second is `π s² - Λ` (paper:625). -/
theorem planeArea_zero (p : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (planeArea p s t 0 : ℝ) = Real.pi * s ^ 2 - lens s t (euclidNorm p) := by
  rw [planeArea, ENNReal.coe_toNNReal_eq_toReal]
  change (volume (cdisk (0, 0) s \ cdisk p t)).toReal = _
  have hm := (measurableSet_cdisk (0, 0) s).inter (measurableSet_cdisk p t)
  have hfin : volume (cdisk (0, 0) s ∩ cdisk p t) ≠ ∞ := by
    rw [volume_cdisk_inter p hs ht]
    exact ENNReal.ofReal_ne_top
  rw [← sdiff_self_inter, measure_sdiff inter_subset_left hm.nullMeasurableSet hfin,
    volume_cdisk _ hs, volume_cdisk_inter p hs ht,
    ← ENNReal.ofReal_sub _ (lens_nonneg _ _ _),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lens_le_left hs t _))]

/-- The mean of the count in the second disk without the first is `π t² - Λ` (paper:625). -/
theorem planeArea_two (p : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (planeArea p s t 2 : ℝ) = Real.pi * t ^ 2 - lens s t (euclidNorm p) := by
  rw [planeArea, ENNReal.coe_toNNReal_eq_toReal]
  change (volume (cdisk p t \ cdisk (0, 0) s)).toReal = _
  have hm := (measurableSet_cdisk p t).inter (measurableSet_cdisk (0, 0) s)
  have hfin : volume (cdisk p t ∩ cdisk (0, 0) s) ≠ ∞ := by
    rw [inter_comm, volume_cdisk_inter p hs ht]
    exact ENNReal.ofReal_ne_top
  rw [← sdiff_self_inter, measure_sdiff inter_subset_left hm.nullMeasurableSet hfin,
    volume_cdisk _ ht, inter_comm, volume_cdisk_inter p hs ht,
    ← ENNReal.ofReal_sub _ (lens_nonneg _ _ _),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lens_le_right s ht _))]

/-! ### The trinomial law -/

/-- `P(Poi(r) + m ≤ K) = Q(K - m, r)`. -/
theorem poissonMeasure_le_eq (r : ℝ≥0) (K m : ℕ) :
    ProbabilityTheory.poissonMeasure r {j : ℕ | j + m ≤ K} =
      ENNReal.ofReal (poiCdf ((K : ℤ) - m) r) := by
  have hset : {j : ℕ | j + m ≤ K} = ↑(Finset.range ((K : ℤ) - m + 1).toNat) := by
    ext j
    simp only [mem_ofPred_eq, Finset.coe_range, mem_Iio, Int.lt_toNat]
    omega
  rw [hset, ← MeasureTheory.sum_measure_singleton]
  simp only [ProbabilityTheory.poissonMeasure_singleton]
  rw [poiCdf, ENNReal.ofReal_sum_of_nonneg (fun j _ => pw_nonneg (NNReal.coe_nonneg r) j)]
  rfl

/-- The count vectors with `c 1 = m` of the joint event. -/
def jointBox (n1 n2 m : ℕ) : Set (Fin 3 → ℕ) :=
  Set.univ.pi (![{j | j + m ≤ n1}, {m}, {j | j + m ≤ n2}] : Fin 3 → Set ℕ)

/-- Membership in `jointBox`. -/
theorem mem_jointBox {n1 n2 m : ℕ} {c : Fin 3 → ℕ} :
    c ∈ jointBox n1 n2 m ↔ c 0 + m ≤ n1 ∧ c 1 = m ∧ c 2 + m ≤ n2 := by
  rw [jointBox, mem_univ_pi]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The joint event is the disjoint union over the count `m ≤ 2` of the lens. -/
theorem jointSet_eq {n1 n2 : ℕ} (hn1 : n1 ≤ 2) :
    jointSet n1 n2 = ⋃ m ∈ Finset.range 3, jointBox n1 n2 m := by
  ext c
  simp only [jointSet, mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨c 1, by omega, mem_jointBox.mpr ⟨h1, rfl, h2⟩⟩
  · rintro ⟨m, -, hm⟩
    obtain ⟨h0, h1, h2⟩ := mem_jointBox.mp hm
    rw [h1]
    exact ⟨h0, h2⟩

/-- The Poisson probability of one box: independent counts in the three regions. -/
theorem poiVec_jointBox (a : Fin 3 → ℝ≥0) (n1 n2 m : ℕ) :
    poiVec a (jointBox n1 n2 m) = ENNReal.ofReal
      (pw (a 1) m * poiCdf ((n1 : ℤ) - m) (a 0) * poiCdf ((n2 : ℤ) - m) (a 2)) := by
  unfold poiVec jointBox
  rw [Measure.pi_pi, Fin.prod_univ_three]
  change ProbabilityTheory.poissonMeasure (a 0) {j | j + m ≤ n1} *
      ProbabilityTheory.poissonMeasure (a 1) {m} *
      ProbabilityTheory.poissonMeasure (a 2) {j | j + m ≤ n2} = _
  rw [poissonMeasure_le_eq, poissonMeasure_le_eq, ProbabilityTheory.poissonMeasure_singleton,
    ← ENNReal.ofReal_mul (poiCdf_nonneg (NNReal.coe_nonneg (a 0)) _),
    ← ENNReal.ofReal_mul (mul_nonneg (poiCdf_nonneg (NNReal.coe_nonneg (a 0)) _)
      (by positivity))]
  congr 1
  unfold pw
  ring

/-- The Poisson probability of the joint event: the sum over the count of the lens
(paper:626). -/
theorem poiVec_jointSet (a : Fin 3 → ℝ≥0) {n1 n2 : ℕ} (hn1 : n1 ≤ 2) :
    poiVec a (jointSet n1 n2) = ENNReal.ofReal (∑ m ∈ Finset.range 3,
      pw (a 1) m * poiCdf ((n1 : ℤ) - m) (a 0) * poiCdf ((n2 : ℤ) - m) (a 2)) := by
  have hd : (↑(Finset.range 3) : Set ℕ).PairwiseDisjoint (jointBox n1 n2) := by
    intro m _ m' _ hmm'
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro c h h'
    exact hmm' ((mem_jointBox.mp h).2.1.symm.trans (mem_jointBox.mp h').2.1)
  have hmeas : ∀ m ∈ Finset.range 3, MeasurableSet (jointBox n1 n2 m) :=
    fun m _ => MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete
  have hnn : ∀ m ∈ Finset.range 3,
      0 ≤ pw (a 1) m * poiCdf ((n1 : ℤ) - m) (a 0) * poiCdf ((n2 : ℤ) - m) (a 2) :=
    fun m _ => mul_nonneg (mul_nonneg (pw_nonneg (a 1).2 m) (poiCdf_nonneg (a 0).2 _))
      (poiCdf_nonneg (a 2).2 _)
  rw [jointSet_eq hn1, measure_biUnion_finset hd hmeas, ENNReal.ofReal_sum_of_nonneg hnn]
  exact Finset.sum_congr rfl fun m _ => poiVec_jointBox a n1 n2 m

/-- The limits of (5.1) as natural numbers and as integers. -/
theorem cast_ite_one_two (p : Prop) [Decidable p] :
    ((if p then 1 else 2 : ℕ) : ℤ) = if p then 1 else 2 := by
  split_ifs <;> rfl

/-- **The trinomial law of Proposition 5.1** (paper:625-626): with Poisson means the areas of the
three regions, the probability of the joint event is `G(s, t; |p|)` of (5.1). -/
theorem poiVec_planeArea (p : Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    poiVec (planeArea p s t) (jointSet (if euclidNorm p ≤ s then 1 else 2)
      (if euclidNorm p ≤ t then 1 else 2)) = ENNReal.ofReal (GJ s t (euclidNorm p)) := by
  rw [poiVec_jointSet _ (by split_ifs <;> norm_num), planeArea_zero p hs ht,
    planeArea_one p hs ht, planeArea_two p hs ht, GJ_eq, cast_ite_one_two, cast_ite_one_two]

/-- **The limit of the joint law** (proof of Proposition 5.1, paper:621-626): for fixed radii the
probability that `d₃` exceeds `s` at the origin and `t` at the marked point tends to
`G(s, t; |v 0|)`. -/
theorem tendsto_torPi_joint (v : Fin 1 → Pt) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun m : ℕ => torPi m {z : Fin m → Tor |
        s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∧
        t < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)}) atTop
      (𝓝 (ENNReal.ofReal (GJ s t (euclidNorm (v 0))))) := by
  have hlim := tendsto_torPi_countVec_free 1 (planeArea (v 0) s t)
    (fun n => regions n (v 0) s t)
    (Eventually.of_forall fun n I => measurableSet_regions n (v 0) s t I)
    (Eventually.of_forall fun n => pairwise_disjoint_regions n (v 0) s t)
    (eventually_area_regions (v 0) hs ht)
    (jointSet (if euclidNorm (v 0) ≤ s then 1 else 2) (if euclidNorm (v 0) ≤ t then 1 else 2))
  rw [poiVec_planeArea (v 0) hs ht] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, WP_P3.eventually_mem_cubePi 1 v] with m hm hv
  rw [setOf_joint_eq hm v (mem_univ_pi.mp hv 0) s t]


/-! ### The conditional mean as integrals over the level -/

/-- `ofReal (max x 0) = ofReal x`. -/
theorem ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- `E[(V - a)₊] = ∫_a^∞ P(V > s) ds` (Tonelli). -/
theorem lintegral_posPart_sub_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {V : α → ℝ} (hV : Measurable V) (a : ℝ) :
    ∫⁻ z, ENNReal.ofReal (max (V z - a) 0) ∂μ = ∫⁻ s in Ioi a, μ {z | s < V z} := by
  have hS : MeasurableSet {p : α × ℝ | p.2 < V p.1} :=
    measurableSet_lt measurable_snd (hV.comp measurable_fst)
  have h := (Measure.prod_apply (μ := μ) (ν := volume.restrict (Ioi a)) hS).symm.trans
    (Measure.prod_apply_symm (μ := μ) (ν := volume.restrict (Ioi a)) hS)
  refine (lintegral_congr fun z => ?_).trans h
  have hslice : Prod.mk z ⁻¹' {p : α × ℝ | p.2 < V p.1} = Iio (V z) := rfl
  rw [hslice, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi, Real.volume_Ioo,
    ofReal_max_zero]

/-- The joint term of (5.3): `E[∫_0^a 1{V > s} 1{V' > a - s} ds] = ∫_0^a P(V > s, V' > a - s) ds`
(Tonelli). -/
theorem lintegral_joint_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    {V V' : α → ℝ} (hV : Measurable V) (hV' : Measurable V') {a : ℝ} (ha : 0 < a) :
    ∫⁻ z, ENNReal.ofReal (∫ s in (0 : ℝ)..a,
        (if s < V z then (1 : ℝ) else 0) * (if a - s < V' z then (1 : ℝ) else 0)) ∂μ =
      ∫⁻ s in Ioc 0 a, μ {z | s < V z ∧ a - s < V' z} := by
  have hS : MeasurableSet {p : α × ℝ | p.2 < V p.1 ∧ a - p.2 < V' p.1} := by
    rw [Set.ofPred_and]
    exact (measurableSet_lt measurable_snd (hV.comp measurable_fst)).inter
      (measurableSet_lt (measurable_const.sub measurable_snd) (hV'.comp measurable_fst))
  have h := (Measure.prod_apply (μ := μ) (ν := volume.restrict (Ioc 0 a)) hS).symm.trans
    (Measure.prod_apply_symm (μ := μ) (ν := volume.restrict (Ioc 0 a)) hS)
  refine (lintegral_congr fun z => ?_).trans h
  have hslice : Prod.mk z ⁻¹' {p : α × ℝ | p.2 < V p.1 ∧ a - p.2 < V' p.1} =
      {s : ℝ | s < V z ∧ a - s < V' z} := rfl
  have hT : MeasurableSet {s : ℝ | s < V z ∧ a - s < V' z} := by
    rw [Set.ofPred_and]
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_lt (measurable_const.sub measurable_id) measurable_const)
  have hind : (fun s : ℝ => (if s < V z then (1 : ℝ) else 0) *
      (if a - s < V' z then (1 : ℝ) else 0)) = {s : ℝ | s < V z ∧ a - s < V' z}.indicator 1 := by
    funext s
    by_cases h1 : s < V z <;> by_cases h2 : a - s < V' z <;> simp [h1, h2, indicator]
  have hfin : (volume.restrict (Ioc 0 a)) {s : ℝ | s < V z ∧ a - s < V' z} ≠ ∞ := by
    rw [Measure.restrict_apply hT]
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  rw [hslice, intervalIntegral.integral_of_le ha.le, hind, integral_indicator_one hT,
    measureReal_def, ENNReal.ofReal_toReal hfin]

/-- The marked sample is a measurable function of the free points, and so is `d₃` at index `i`. -/
theorem measurable_third_marked (m : ℕ) (v : Fin 1 → Pt) (i : Fin (1 + 1)) :
    Measurable fun z : Fin m → Tor => third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m i) :=
  (measurable_third_Dn _).comp (WP_P6.measurable_marked (1 + m + 1) v)

/-- For `v` in `cubeQ (m + 2)` the excess of the pair (origin, marked point) is
`κ (V + V' - a)₊` with `a = a(|v 0|)` (proof of Proposition 5.1, paper:618-619). -/
theorem wPair_marked_eq {κ c : ℝ} (hκ : 0 < κ) {m : ℕ} (v : Fin 1 → Pt)
    (hv : v 0 ∈ cubeQ (1 + m + 1)) (z : Fin m → Tor) :
    wPair κ c (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) (stdTuple 1 m 1) =
      κ * max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) +
        third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) - aJ κ c (euclidNorm (v 0))) 0 := by
  unfold wPair excess pot
  rw [WP_P6.Dn_marked_zero_one v hv z, mul_max_of_nonneg _ _ hκ.le, mul_zero]
  congr 1
  unfold aJ
  field_simp
  ring

/-- **The conditional mean of the excess of the pair** (5.3) at finite `n`: with
`a = a(|v 0|)`, it is `κ [∫_a^∞ P(V > s) ds + ∫_a^∞ P(V' > s) ds + ∫_0^a P(V > s, V' > a - s) ds]`
(proof of Proposition 5.1, paper:629-637). -/
theorem condMean_eq {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) {m : ℕ} (v : Fin 1 → Pt)
    (hv : v 0 ∈ cubeQ (1 + m + 1)) :
    ∫⁻ z, ENNReal.ofReal (wPair κ c (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0)
      (stdTuple 1 m 1)) ∂torPi m =
    ENNReal.ofReal κ * ((∫⁻ s in Ioi (aJ κ c (euclidNorm (v 0))),
        torPi m {z | s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0)}) +
      (∫⁻ s in Ioi (aJ κ c (euclidNorm (v 0))),
        torPi m {z | s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)}) +
      ∫⁻ s in Ioc 0 (aJ κ c (euclidNorm (v 0))),
        torPi m {z | s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∧
          aJ κ c (euclidNorm (v 0)) - s <
            third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)}) := by
  have ha : 0 < aJ κ c (euclidNorm (v 0)) := aJ_pos hκ hc (Real.sqrt_nonneg _)
  have hV0 := measurable_third_marked m v 0
  have hV1 := measurable_third_marked m v 1
  have hpt : ∀ z : Fin m → Tor, ENNReal.ofReal (wPair κ c (Dn (marked (1 + m + 1) v z))
      (stdTuple 1 m 0) (stdTuple 1 m 1)) = ENNReal.ofReal κ * (
        ENNReal.ofReal (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) -
          aJ κ c (euclidNorm (v 0))) 0) +
        ENNReal.ofReal (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) -
          aJ κ c (euclidNorm (v 0))) 0) +
        ENNReal.ofReal (∫ s in (0 : ℝ)..aJ κ c (euclidNorm (v 0)),
          (if s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) then (1 : ℝ) else 0) *
          (if aJ κ c (euclidNorm (v 0)) - s <
            third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) then (1 : ℝ) else 0))) := by
    intro z
    have hI : 0 ≤ ∫ s in (0 : ℝ)..aJ κ c (euclidNorm (v 0)),
        (if s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) then (1 : ℝ) else 0) *
        (if aJ κ c (euclidNorm (v 0)) - s <
          third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) then (1 : ℝ) else 0) :=
      intervalIntegral.integral_nonneg ha.le fun s _ => by positivity
    rw [wPair_marked_eq hκ v hv z, posPart_add_eq (third_Dn_nonneg _ _) (third_Dn_nonneg _ _) ha,
      ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_add (by positivity) hI,
      ENNReal.ofReal_add (by positivity) (by positivity)]
  have hA : Measurable fun z : Fin m → Tor => ENNReal.ofReal
      (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) - aJ κ c (euclidNorm (v 0))) 0) :=
    ENNReal.measurable_ofReal.comp ((hV0.sub_const _).max measurable_const)
  have hB : Measurable fun z : Fin m → Tor => ENNReal.ofReal
      (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) - aJ κ c (euclidNorm (v 0))) 0) :=
    ENNReal.measurable_ofReal.comp ((hV1.sub_const _).max measurable_const)
  have hAB : Measurable fun z : Fin m → Tor => ENNReal.ofReal
      (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) - aJ κ c (euclidNorm (v 0))) 0) +
      ENNReal.ofReal
      (max (third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1) - aJ κ c (euclidNorm (v 0))) 0) :=
    hA.add hB
  rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left hAB, lintegral_add_left hA, lintegral_posPart_sub_eq _ hV0,
    lintegral_posPart_sub_eq _ hV1, lintegral_joint_eq _ hV0 hV1 ha]

/-! ### The limit of the conditional mean -/

/-- **The marginal terms** `κ Θ(a)` of (5.3): for `a > |v 0|`, `∫_a^∞ P(d₃ > s) ds` at the origin
or at the marked point tends to `Θ(a)`, by dominated convergence with `tailG`. -/
theorem tendsto_lintegral_Ioi_third (v : Fin 1 → Pt) (i : Fin (1 + 1)) {a : ℝ}
    (ha : euclidNorm (v 0) < a) :
    Tendsto (fun m : ℕ => ∫⁻ s in Ioi a,
      torPi m {z : Fin m → Tor | s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m i)})
      atTop (𝓝 (ENNReal.ofReal (Theta a))) := by
  have hρ : 0 ≤ euclidNorm (v 0) := Real.sqrt_nonneg _
  rw [Theta_eq, ofReal_integral_eq_lintegral_ofReal integrable_tail1.integrableOn
    (ae_of_all _ fun s => tail1_nonneg s)]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun s => ENNReal.ofReal (tailG s))
    (Eventually.of_forall fun m => Antitone.measurable fun s s' hss' =>
      measure_mono fun z (hz : s' < _) => lt_of_le_of_lt hss' hz) ?_
    (integrableOn_tailG a).lintegral_lt_top.ne ?_
  · filter_upwards [eventually_ge_atTop 4] with m hm
    exact ae_of_all _ fun s => torPi_third_gt_le_tailG hm (by omega) v i s
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : a < s := hs
    have hρs : euclidNorm (v 0) ≤ s := by linarith
    have hlim := ENNReal.tendsto_ofReal (tendsto_binCdf_one_ballProb 1 (by linarith : 0 ≤ s))
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, WP_P3.eventually_mem_cubePi 1 v] with m hm hv
    rw [torPi_third_marked_one_gt hm v (mem_univ_pi.mp hv 0) i s]
    simp only [hρs, ↓reduceIte]

/-- **The joint term** `κ ∫_0^a G(s, a - s; ρ) ds` of (5.3), by bounded convergence. -/
theorem tendsto_lintegral_joint (v : Fin 1 → Pt) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ => ∫⁻ s in Ioc 0 a, torPi m {z : Fin m → Tor |
        s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∧
        a - s < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)}) atTop
      (𝓝 (ENNReal.ofReal (∫ s in (0 : ℝ)..a, GJ s (a - s) (euclidNorm (v 0))))) := by
  rw [intervalIntegral.integral_of_le ha.le, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp (intervalIntegrable_GJ ha.le _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact GJ_nonneg hs.1.le (by linarith [hs.2]) _)]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) ?_
    (Eventually.of_forall fun m => ae_of_all _ fun s => prob_le_one) ?_ ?_
  · refine Eventually.of_forall fun m => ?_
    have hV0 := measurable_third_marked m v 0
    have hV1 := measurable_third_marked m v 1
    have hS : MeasurableSet {p : (Fin m → Tor) × ℝ |
        p.2 < third (Dn (marked (1 + m + 1) v p.1)) (stdTuple 1 m 0) ∧
        a - p.2 < third (Dn (marked (1 + m + 1) v p.1)) (stdTuple 1 m 1)} := by
      rw [Set.ofPred_and]
      exact (measurableSet_lt measurable_snd (hV0.comp measurable_fst)).inter
        (measurableSet_lt (measurable_const.sub measurable_snd) (hV1.comp measurable_fst))
    exact measurable_measure_prodMk_right hS
  · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
      one_mul]
    exact ENNReal.ofReal_ne_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact tendsto_torPi_joint v hs.1.le (by linarith [hs.2])

/-- **The pointwise limit of the conditional mean** (Proposition 5.1, (5.3)): the conditional mean
of the excess of the pair (origin, marked point `v 0`) tends to `E^{o,u}[w(o,u)]` with
`|u| = |v 0|`. -/
theorem tendsto_condMean {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (v : Fin 1 → Pt) :
    Tendsto (fun m : ℕ => ∫⁻ z, ENNReal.ofReal (wPair κ c (Dn (marked (1 + m + 1) v z))
      (stdTuple 1 m 0) (stdTuple 1 m 1)) ∂torPi m) atTop
      (𝓝 (ENNReal.ofReal (Ew κ c (euclidNorm (v 0))))) := by
  have hρ : 0 ≤ euclidNorm (v 0) := Real.sqrt_nonneg _
  have ha := aJ_pos hκ hc hρ
  have hρa := lt_aJ hκ hκ1 hc hρ
  have h1 := tendsto_lintegral_Ioi_third v 0 hρa
  have h2 := tendsto_lintegral_Ioi_third v 1 hρa
  have h3 := tendsto_lintegral_joint v ha
  have hsum := ENNReal.Tendsto.const_mul ((h1.add h2).add h3)
    (Or.inr (ENNReal.ofReal_ne_top (r := κ)))
  have hI : 0 ≤ ∫ s in (0 : ℝ)..aJ κ c (euclidNorm (v 0)),
      GJ s (aJ κ c (euclidNorm (v 0)) - s) (euclidNorm (v 0)) :=
    intervalIntegral.integral_nonneg ha.le fun u hu => GJ_nonneg hu.1 (by linarith [hu.2]) _
  have hT := Theta_nonneg (aJ κ c (euclidNorm (v 0)))
  have hval : ENNReal.ofReal κ * (ENNReal.ofReal (Theta (aJ κ c (euclidNorm (v 0)))) +
      ENNReal.ofReal (Theta (aJ κ c (euclidNorm (v 0)))) +
      ENNReal.ofReal (∫ s in (0 : ℝ)..aJ κ c (euclidNorm (v 0)),
        GJ s (aJ κ c (euclidNorm (v 0)) - s) (euclidNorm (v 0)))) =
      ENNReal.ofReal (Ew κ c (euclidNorm (v 0))) := by
    rw [Ew_eq, ← ENNReal.ofReal_add hT hT, ← ENNReal.ofReal_add (by positivity) hI,
      ← ENNReal.ofReal_mul hκ.le]
    congr 1
    ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [WP_P3.eventually_mem_cubePi 1 v] with m hv
  exact (condMean_eq hκ hc v (mem_univ_pi.mp hv 0)).symm

/-! ### The integral over the marked point and the sum over pairs -/

/-- The plane integral of the limit is `J` in the polar form of (5.4) (paper:640). -/
theorem lintegral_ofReal_Ew {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    ∫⁻ v : Fin 1 → Pt, ENNReal.ofReal (Ew κ c (euclidNorm (v 0))) =
      ENNReal.ofReal (J_def κ c) := by
  rw [WP_P6.lintegral_fin_one (f := fun p => ENNReal.ofReal (Ew κ c (euclidNorm p))),
    BHHBounds.Geometry.lintegral_radial_eq (h := fun r => ENNReal.ofReal (Ew κ c r))
      (ENNReal.measurable_ofReal.comp (measurable_Ew κ c)),
    J_def, ofReal_integral_eq_lintegral_ofReal (integrableOn_Ew hκ hκ1 hc)]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := hr
    rw [← ENNReal.ofReal_mul (by positivity)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    exact mul_nonneg (by positivity) (Ew_nonneg hκ hc hr0.le)

/-- The ordered pair `(p.1, p.2)` of different indices as an ordered tuple. -/
def tupleOfPair {n : ℕ} (p : Fin n × Fin n) (h : p.1 ≠ p.2) : Tuple 1 n :=
  ⟨![p.1, p.2], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The sum over the ordered tuples of two indices is the sum over the ordered pairs of different
indices. -/
theorem sum_tuple_one {n : ℕ} (f : Fin n → Fin n → ℝ≥0∞) :
    ∑ t : Tuple 1 n, f (t 0) (t 1) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, f p.1 p.2 := by
  refine Finset.sum_bij' (fun t _ => (t 0, t 1))
    (fun p hp => tupleOfPair p (Finset.mem_offDiag.mp hp).2.2) ?_ ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      fun h => absurd (t.injective h) (by decide)⟩
  · intro p _
    exact Finset.mem_univ _
  · intro t _
    ext i
    fin_cases i <;> rfl
  · intro p _
    rfl
  · intro t _
    rfl

/-- The pair term in the form of the tuple tools: `w` summed over the unordered pairs is half the
sum over the ordered tuples of two indices. -/
theorem ofReal_pairSum_eq {n : ℕ} {w : Fin n → Fin n → ℝ} (hw : ∀ u v, w u v = w v u)
    (hw0 : ∀ u v, 0 ≤ w u v) :
    ENNReal.ofReal (pairSum w) = 2⁻¹ * ∑ t : Tuple 1 n, ENNReal.ofReal (w (t 0) (t 1)) := by
  rw [sum_tuple_one (fun u v => ENNReal.ofReal (w u v)),
    ← ENNReal.ofReal_sum_of_nonneg (fun p _ => hw0 p.1 p.2), ← two_mul_pairSum w hw,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Proposition 5.1 as a limit**: the pair term per point tends to `J/2`. -/
theorem tendsto_perPoint_pair {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    Tendsto (fun n => perPoint n fun x => pairSum (wPair κ c (Dn x))) atTop
      (𝓝 (ENNReal.ofReal (J_def κ c / 2))) := by
  have hT := tendsto_tuples_of_dominated 1
    (fun n x t => ENNReal.ofReal (wPair κ c (Dn x) (t 0) (t 1)))
    (fun n x σ t => by
      simp only [wPair_Dn_comp_perm, Function.Embedding.trans_apply, Equiv.toEmbedding_apply])
    (fun n x a t => by simp only [wPair_Dn_add_const])
    (fun n t => ENNReal.measurable_ofReal.comp (measurable_wPair_Dn κ c (t 0) (t 1)))
    (fun v => ENNReal.ofReal (Ew κ c (euclidNorm (v 0)))) (pairDom κ)
    (lintegral_pairDom_ne_top hκ) (eventually_lintegral_wPair_marked_le hκ hc.le)
    (fun v => tendsto_condMean hκ hκ1 hc v)
  rw [lintegral_ofReal_Ew hκ hκ1 hc] at hT
  have h2 := ENNReal.Tendsto.const_mul hT (Or.inr (ENNReal.inv_ne_top.mpr two_ne_zero))
  have hval : (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (J_def κ c) = ENNReal.ofReal (J_def κ c / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]
  rw [hval] at h2
  refine h2.congr fun n => ?_
  unfold perPoint
  rw [← mul_div_assoc, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero)]
  congr 2
  funext x
  exact (ofReal_pairSum_eq (wPair_Dn_symm κ c x) (fun u v => excess_nonneg _ _ u v)).symm

end WP_T2

variable {κ c : ℝ}

/-- Proposition 5.1 (`prop:Jformula`): the pair term per point has upper limit at most `J/2`. -/
theorem limsup_pair_le (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    limsup (fun n => perPoint n fun x => pairSum (wPair κ c (Dn x))) atTop ≤
      ENNReal.ofReal (J_def κ c / 2) :=
  (WP_T2.tendsto_perPoint_pair hκ hκ1 hc).limsup_eq.le

end

end TSPConstant
