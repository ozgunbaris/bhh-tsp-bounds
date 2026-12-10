/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.GapDeg.Count
import TSPConstant.Prob.SampleExt
import TSPConstant.Prob.Tail

/-!
# Counts of the free points of a marked sample

Helper module of `Prob/Poisson/GapDeg` (package WP-P5c). In a sample `marked (k + m + 1) v z`
of the origin, `k` marked plane points and `m` free torus points (`Prob/Marked`), the `K`-th
nearest distance at a marked index exceeds `r` exactly when fewer than `K` of the other points lie
within `r`: the marked ones are counted by their distances, the free ones by their number in the
rescaled torus ball (`lt_kth_marked_iff`). This is the counting step of Lemma 8.23 (`lem:Gform`,
paper:2067-2069) and Lemma 8.28 (`lem:counts`, paper:2215-2222) at finite `n`. The special cases
with no marked point and with one marked point (`lt_kth_marked_zero_iff`,
`lt_kth_marked_one_origin_iff`, `lt_kth_marked_one_point_iff`) write the free counts through the
representatives `torLift n` of the free points, for which `Prob/Poisson/GapDeg/Count` gives the
Poisson limit; `WP_P5c.eventually_torBall_eq` identifies a torus ball around a marked point with
the representatives in the plane disk for all large samples.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist euclidNorm)

namespace WP_P5c

/-! ### Counts -/

/-- Counting the points of `S` by the parts inside and outside `T`. -/
theorem countIn_inter_add_sdiff {m : ℕ} (z : Fin m → Tor) (S T : Set Tor) :
    countIn z (S ∩ T) + countIn z (S \ T) = countIn z S := by
  classical
  unfold countIn
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : z j ∈ S <;> by_cases h2 : z j ∈ T <;> simp [h1, h2]

/-- Counting the points of `S ⊇ T` by `T` and `S \ T`. -/
theorem countIn_add_sdiff_of_subset {m : ℕ} (z : Fin m → Tor) {S T : Set Tor} (h : T ⊆ S) :
    countIn z T + countIn z (S \ T) = countIn z S := by
  have := countIn_inter_add_sdiff z S T
  rwa [inter_eq_right.mpr h] at this

/-- Counts grow with the set. -/
theorem countIn_le_of_subset {m : ℕ} (z : Fin m → Tor) {S T : Set Tor} (h : S ⊆ T) :
    countIn z S ≤ countIn z T := by
  have := countIn_add_sdiff_of_subset z h
  omega

/-- The marked points of a sample with `k` marked plane points: the origin and `iota n (v l)`. -/
abbrev markedPts {k : ℕ} (n : ℕ) (v : Fin k → Pt) : Fin (k + 1) → Tor :=
  Fin.cons (0 : Tor) fun l => iota n (v l)

/-- The other indices of a marked sample: the marked indices `stdTuple k m p`, `p ≠ i`. -/
theorem mem_map_erase_iff {k m : ℕ} (i : Fin (k + 1)) (p : Fin (k + m + 1)) :
    p ∈ (Finset.univ.erase i).map (stdTuple k m) ↔
      p ≠ stdTuple k m i ∧ ∀ j, WP_P6.freeIdx k m j ≠ p := by
  have hstd : ∀ q : Fin (k + 1), (stdTuple k m q : ℕ) = q := fun q => rfl
  have hfree : ∀ j : Fin m, (WP_P6.freeIdx k m j : ℕ) = k + j + 1 := by
    intro j
    simp [WP_P6.freeIdx, Fin.val_succ, Fin.val_natAdd]
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    have hqi : q ≠ i := (Finset.mem_erase.mp hq).1
    refine ⟨fun h => hqi ((stdTuple k m).injective h), fun j h => ?_⟩
    have := congrArg Fin.val h
    rw [hfree, hstd] at this
    have := q.isLt
    omega
  · rintro ⟨h1, h2⟩
    have hp : (p : ℕ) < k + 1 := by
      by_contra hcon
      push Not at hcon
      exact h2 ⟨p - k - 1, by have := p.isLt; omega⟩ (Fin.ext (by rw [hfree]; simp; omega))
    refine Finset.mem_map.mpr ⟨⟨p, hp⟩, Finset.mem_erase.mpr ⟨fun h => h1 ?_, Finset.mem_univ _⟩,
      Fin.ext (by rw [hstd])⟩
    rw [← h]
    exact Fin.ext (by rw [hstd])

end WP_P5c

/-- **The `K`-th nearest distance at a marked point as a count** (the finite-n form of the count
argument of Lemma 8.23 `lem:Gform` and of Lemma 8.28 `lem:counts`, paper:2067-2069,
:2215-2222): in a sample of `k + m + 1` points with the origin, `k` marked plane points `v l` and
`m` free points `z`, the `K`-th nearest distance at the marked index `i` exceeds `r` exactly when
the marked points other than `i` within distance `r` of it and the free points within distance
`r` of it are together fewer than `K`. -/
theorem lt_kth_marked_iff {k m K : ℕ} (hK : 1 ≤ K) (hKN : K < k + m + 1) (v : Fin k → Pt)
    (z : Fin m → Tor) (i : Fin (k + 1)) (r : ℝ) :
    r < kth (Dn (marked (k + m + 1) v z)) K (stdTuple k m i) ↔
      ((Finset.univ.erase i).filter fun p : Fin (k + 1) =>
          Real.sqrt ((k + m + 1 : ℕ) : ℝ) *
            torDist (WP_P5c.markedPts (k + m + 1) v i)
              (WP_P5c.markedPts (k + m + 1) v p) ≤ r).card +
        countIn z {w : Tor | Real.sqrt ((k + m + 1 : ℕ) : ℝ) *
          torDist (WP_P5c.markedPts (k + m + 1) v i) w ≤ r} < K := by
  rw [← not_le, kth_le_iff hK hKN, not_le]
  rw [WP_P6.card_filter_erase_eq (marked (k + m + 1) v z) (stdTuple k m i) (WP_P6.freeIdx k m)
    (WP_P6.freeIdx_injective k m) (fun j => WP_P6.freeIdx_ne_stdTuple k m j i)
    ((Finset.univ.erase i).map (stdTuple k m)) (WP_P5c.mem_map_erase_iff i) r]
  have h1 : (((Finset.univ.erase i).map (stdTuple k m)).filter fun p =>
      Dn (marked (k + m + 1) v z) (stdTuple k m i) p ≤ r).card =
      ((Finset.univ.erase i).filter fun p : Fin (k + 1) =>
        Real.sqrt ((k + m + 1 : ℕ) : ℝ) *
          torDist (WP_P5c.markedPts (k + m + 1) v i)
            (WP_P5c.markedPts (k + m + 1) v p) ≤ r).card := by
    rw [Finset.filter_map, Finset.card_map]
    congr 1
    refine Finset.filter_congr fun p _ => ?_
    simp only [Function.comp_apply, Dn_apply, WP_P6.marked_stdTuple]
  have h2 : (Finset.univ.filter fun j =>
      Dn (marked (k + m + 1) v z) (stdTuple k m i) (WP_P6.freeIdx k m j) ≤ r).card =
      countIn z {w : Tor | Real.sqrt ((k + m + 1 : ℕ) : ℝ) *
        torDist (WP_P5c.markedPts (k + m + 1) v i) w ≤ r} := by
    unfold countIn
    congr 1
    refine Finset.filter_congr fun j _ => ?_
    simp only [Dn_apply, WP_P6.marked_stdTuple, WP_P6.marked_freeIdx, mem_ofPred_eq]
  rw [h1, h2]

namespace WP_P5c

/-- The plane distance from the origin is the Euclidean norm. -/
theorem euclidDist_origin (p : Pt) : euclidDist p (0, 0) = euclidNorm p := by
  unfold euclidDist BHHBounds.sqDist euclidNorm
  congr 1
  ring

/-- The rescaled torus ball around the origin is the set of torus points whose representative
lies in the plane disk (exact for every `n ≠ 0`). -/
theorem torBall_zero_eq {n : ℕ} (hn : n ≠ 0) (r : ℝ) :
    {w : Tor | Real.sqrt n * torDist 0 w ≤ r} = torLift n ⁻¹' cdisk (0, 0) r := by
  ext w
  simp only [mem_ofPred_eq, mem_preimage, cdisk, sqrt_mul_torDist_zero hn w]

/-- In the planar regime the rescaled torus ball around `iota n p` is the set of torus points whose
representative lies in the plane disk around `p`. -/
theorem torBall_eq_preimage {n : ℕ} (hn : n ≠ 0) {p : Pt} {r : ℝ}
    (h1 : |p.1| + r < Real.sqrt n / 2) (h2 : |p.2| + r < Real.sqrt n / 2) :
    {w : Tor | Real.sqrt n * torDist (iota n p) w ≤ r} = torLift n ⁻¹' cdisk p r := by
  rw [torBall_eq_torImage hn h1 h2, torImage_eq_preimage hn (disk_subset_cubeQ h1 h2)]
  rfl

/-- The sample size `k + m + 1` tends to infinity with `m`. -/
theorem tendsto_size (k : ℕ) : Tendsto (fun m : ℕ => k + m + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩

/-- For fixed `p` and `r` the planar regime holds for all large samples. -/
theorem eventually_torBall_eq (k : ℕ) (p : Pt) (r : ℝ) :
    ∀ᶠ m : ℕ in atTop, {w : Tor | Real.sqrt ((k + m + 1 : ℕ) : ℝ) *
        torDist (iota (k + m + 1) p) w ≤ r} = torLift (k + m + 1) ⁻¹' cdisk p r := by
  have hlim : Tendsto (fun m : ℕ => Real.sqrt ((k + m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_size k))
  filter_upwards [hlim.eventually_gt_atTop (2 * (|p.1| + |p.2| + |r|))] with m hm
  have a1 := abs_nonneg p.1
  have a2 := abs_nonneg p.2
  have a3 := le_abs_self r
  exact torBall_eq_preimage (by omega) (by linarith) (by linarith)

/-- A fixed plane point lies in `cubeQ` of all large samples. -/
theorem eventually_mem_cubeQ_size (k : ℕ) (p : Pt) :
    ∀ᶠ m : ℕ in atTop, p ∈ cubeQ (k + m + 1) :=
  (tendsto_size k).eventually (WP_P3.eventually_mem_cubeQ p)

end WP_P5c

/-- **`d_K` at the origin with one marked point, as a count**: if the marked point `v 0` lies in
`cubeQ`, then `d_K(o) > r` exactly when the free points whose representatives lie in the plane disk
of radius `r` around the origin, together with the marked point when `|v 0| ≤ r`, are fewer than
`K` (the event `d_k(o) > r` of the proof of Lemma 8.23 `lem:Gform`, paper:2067). -/
theorem lt_kth_marked_one_origin_iff {m K : ℕ} (hK : 1 ≤ K) (hKN : K < 1 + m + 1)
    (v : Fin 1 → Pt) (hv : v 0 ∈ cubeQ (1 + m + 1)) (z : Fin m → Tor) (r : ℝ) :
    r < kth (Dn (marked (1 + m + 1) v z)) K (stdTuple 1 m 0) ↔
      countIn z (torLift (1 + m + 1) ⁻¹' cdisk (0, 0) r) +
        (if euclidNorm (v 0) ≤ r then 1 else 0) < K := by
  have hn : 1 + m + 1 ≠ 0 := by omega
  rw [lt_kth_marked_iff hK hKN v z 0 r]
  have herase : (Finset.univ.erase (0 : Fin (1 + 1))) = {1} := by decide
  have hd : Real.sqrt ((1 + m + 1 : ℕ) : ℝ) * torDist (WP_P5c.markedPts (1 + m + 1) v 0)
      (WP_P5c.markedPts (1 + m + 1) v 1) = euclidNorm (v 0) := by
    change Real.sqrt ((1 + m + 1 : ℕ) : ℝ) * torDist 0 (iota (1 + m + 1) (v 0)) = _
    rw [sqrt_mul_torDist_zero hn, torLift_iota hn hv, WP_P5c.euclidDist_origin]
  have hc : WP_P5c.markedPts (1 + m + 1) v 0 = 0 := rfl
  rw [herase, Finset.filter_singleton, hd, hc, WP_P5c.torBall_zero_eq hn r, add_comm]
  split_ifs <;> simp

/-- **`d_K` at the marked point, as a count**: if `v 0` lies in `cubeQ`, then `d_K(u) > r` for
`u = iota (v 0)` exactly when the free points in the rescaled torus ball of radius `r` around `u`,
together with the origin when `|v 0| ≤ r`, are fewer than `K` (paper:2068). -/
theorem lt_kth_marked_one_point_iff {m K : ℕ} (hK : 1 ≤ K) (hKN : K < 1 + m + 1)
    (v : Fin 1 → Pt) (hv : v 0 ∈ cubeQ (1 + m + 1)) (z : Fin m → Tor) (r : ℝ) :
    r < kth (Dn (marked (1 + m + 1) v z)) K (stdTuple 1 m 1) ↔
      countIn z {w : Tor | Real.sqrt ((1 + m + 1 : ℕ) : ℝ) *
          torDist (iota (1 + m + 1) (v 0)) w ≤ r} +
        (if euclidNorm (v 0) ≤ r then 1 else 0) < K := by
  have hn : 1 + m + 1 ≠ 0 := by omega
  rw [lt_kth_marked_iff hK hKN v z 1 r]
  have herase : (Finset.univ.erase (1 : Fin (1 + 1))) = {0} := by decide
  have hd : Real.sqrt ((1 + m + 1 : ℕ) : ℝ) * torDist (WP_P5c.markedPts (1 + m + 1) v 1)
      (WP_P5c.markedPts (1 + m + 1) v 0) = euclidNorm (v 0) := by
    change Real.sqrt ((1 + m + 1 : ℕ) : ℝ) * torDist (iota (1 + m + 1) (v 0)) 0 = _
    rw [torDist_comm, sqrt_mul_torDist_zero hn, torLift_iota hn hv, WP_P5c.euclidDist_origin]
  have hc : WP_P5c.markedPts (1 + m + 1) v 1 = iota (1 + m + 1) (v 0) := rfl
  rw [herase, Finset.filter_singleton, hd, hc, add_comm]
  split_ifs <;> simp

/-- **`d_K` at the origin without marked points, as a count**: `d_K(o) > r` exactly when fewer than
`K` free points have their representatives in the plane disk of radius `r` around the origin. -/
theorem lt_kth_marked_zero_iff {m K : ℕ} (hK : 1 ≤ K) (hKN : K < 0 + m + 1) (v : Fin 0 → Pt)
    (z : Fin m → Tor) (r : ℝ) :
    r < kth (Dn (marked (0 + m + 1) v z)) K (stdTuple 0 m 0) ↔
      countIn z (torLift (0 + m + 1) ⁻¹' cdisk (0, 0) r) < K := by
  have hn : 0 + m + 1 ≠ 0 := by omega
  rw [lt_kth_marked_iff hK hKN v z 0 r]
  have herase : (Finset.univ.erase (0 : Fin (0 + 1))) = ∅ := by decide
  have hc : WP_P5c.markedPts (0 + m + 1) v 0 = 0 := rfl
  rw [herase, Finset.filter_empty, Finset.card_empty, zero_add, hc, WP_P5c.torBall_zero_eq hn r]

end

end TSPConstant
