/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Counts
import TSPConstant.Prob.Tail
import TSPConstant.Limit.Pair

/-!
# Void probabilities of disks on the torus

Helper module of WP-T1 (BLUEPRINT.md Section 5.4; `arch_probability.md` Sections 1.3, 3.4 and
5.4) for the term packages. A sample of `m` free points on the torus avoids the rescaled torus
ball of radius `s` with probability `(1 - ballProb n s)^m`; along the marked samples of
`k + m + 1` points this tends to the Poisson void probability `e^{-πs²}`. In the planar regime a
torus ball around a marked point is the torus image of a plane disk, so the count events of the
paper's propositions on fixed plane regions have the Poisson limits of `Prob/Counts`:

* `torPi_void_torBall`, `tendsto_torPi_void_torBall`: one ball around any centre, with the
  Poisson void probability `e^{-πs²}` of a disk of radius `s`;
* `eventually_torBall_eq_torImage`: the ball around `iota n p` is `torImage n (cdisk p r)` for all
  large `n`;
* `torPi_void_torImage`, `tendsto_torPi_void_torImage`: the void probability of the torus image of
  a bounded measurable plane set, exact and in the limit `e^{-area}`;
* `tendsto_torPi_void_disks`: no free point within rescaled distance `ρ j` of the points
  `iota n (p j)`, with limit `e^{-|⋃ⱼ B(pⱼ, ρⱼ)|}` (the factor `e^{-U(τ⁺)}` of the set `A` in
  `eq:pieces` of Lemma 6.1 `lem:pieces`, paper:747-749);
* `tendsto_torPi_countVec_torImage`: the Poisson limit of every count event on the torus images of
  finitely many disjoint bounded plane sets (the factors `e^{-U_{i,n}}(1 - e^{-Δ_{i,n}})` of the
  sets `F_{i,n}` in `eq:pieces`, and the trinomial law behind `G(s, t; ρ)` in (5.1) of
  Proposition 5.1, paper:596-599 and :697).

All declarations are in the namespace `TSPConstant.WP_T1`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T1

/-! ### Plane disks and bounded sets in the rescaled torus -/

theorem measurableSet_cdisk (p : Pt) (r : ℝ) : MeasurableSet (cdisk p r) :=
  measurableSet_le
    (BHHBounds.continuous_euclidDist.comp (continuous_id.prodMk continuous_const)).measurable
    measurable_const

/-- A plane disk is bounded: it lies in the square of half side `r` around its centre. -/
theorem isBounded_cdisk (p : Pt) (r : ℝ) : Bornology.IsBounded (cdisk p r) := by
  refine (Metric.isBounded_closedBall (x := p) (r := r)).subset fun q hq => ?_
  have hq' : euclidDist q p ≤ r := hq
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le ((WP_P1.abs_fst_sub_le_euclidDist q p).trans hq')
    ((WP_P1.abs_snd_sub_le_euclidDist q p).trans hq')

/-- A bounded plane set lies in the rescaled square `cubeQ n` for all large `n`. -/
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

/-- **Torus balls around marked points in the planar regime**: for all large `n` the rescaled
torus ball of radius `r` around `iota n p` is the torus image of the plane disk `cdisk p r`. -/
theorem eventually_torBall_eq_torImage (p : Pt) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      {y : Tor | Real.sqrt n * torDist (iota n p) y ≤ r} = torImage n (cdisk p r) := by
  have hlim : Tendsto (fun n : ℕ => Real.sqrt n / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  filter_upwards [hlim.eventually_gt_atTop (|p.1| + r), hlim.eventually_gt_atTop (|p.2| + r),
    eventually_ne_atTop 0] with n h1 h2 hn
  exact torBall_eq_torImage hn h1 h2

/-- The sample sizes `k + m + 1` of the marked samples tend to infinity with `m`. -/
theorem tendsto_add_add_one (k : ℕ) : Tendsto (fun m : ℕ => k + m + 1) atTop atTop :=
  tendsto_atTop_mono (fun m => Nat.le_succ_of_le (Nat.le_add_left m k)) tendsto_id

/-! ### Void probabilities -/

theorem measurableSet_torBall (n : ℕ) (a : Tor) (s : ℝ) :
    MeasurableSet {y : Tor | Real.sqrt n * torDist a y ≤ s} :=
  measurableSet_le ((measurable_torDist_left a).const_mul _) measurable_const

/-- **Void probability of a torus ball**: no point of a uniform sample of `m` points lies within
rescaled distance `s` of `a` with probability `(1 - ballProb n s)^m`, for every centre `a`. -/
theorem torPi_void_torBall (n m : ℕ) (a : Tor) (s : ℝ) :
    torPi m {z | ∀ i, s < Real.sqrt n * torDist a (z i)} =
      ENNReal.ofReal ((1 - ballProb n s) ^ m) := by
  have hset : {z : Fin m → Tor | ∀ i, s < Real.sqrt n * torDist a (z i)} =
      {z | ∀ i, z i ∉ {y : Tor | Real.sqrt n * torDist a y ≤ s}} := by
    ext z
    simp only [mem_ofPred_eq, not_le]
  rw [hset, torPi_void m _ (measurableSet_torBall n a s), volume_torBall_eq_ballProb,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (ballProb_nonneg n s),
    ← ENNReal.ofReal_pow (sub_nonneg.mpr (ballProb_le_one n s))]

/-- **Poisson limit of the void probability of a torus ball** along the marked samples of
`k + m + 1` points: no free point within rescaled distance `s ≥ 0` of `a m`, with limit
`e^{-πs²}`. The centre may depend on `m`, for example a marked point `iota (k + m + 1) p`. -/
theorem tendsto_torPi_void_torBall (k : ℕ) (a : ℕ → Tor) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m : ℕ => torPi m {z | ∀ i,
        s < Real.sqrt ((k + m + 1 : ℕ) : ℝ) * torDist (a m) (z i)}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(Real.pi * s ^ 2))))) := by
  simp_rw [torPi_void_torBall]
  refine ENNReal.tendsto_ofReal ?_
  have h := tendsto_binCdf_ballProb 0 k hs
  simp only [binCdf, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, Nat.factorial_zero, div_one, mul_one] at h
  exact h

/-- **Void probability of a torus image**: for a measurable plane set `R` inside `cubeQ n`, no
point of a uniform sample of `m` points lies in `torImage n R` with probability
`(1 - |R|/n)^m`. -/
theorem torPi_void_torImage {n : ℕ} (hn : n ≠ 0) (m : ℕ) {R : Set Pt} (hR : MeasurableSet R)
    (hRQ : R ⊆ cubeQ n) :
    torPi m {z | ∀ i, z i ∉ torImage n R} = (1 - volume R / n) ^ m := by
  have hvol : volume (torImage n R) = volume R / n := by
    rw [ENNReal.eq_div_iff (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)]
    exact volume_torImage_of_subset hn hR hRQ
  rw [torPi_void m _ (measurableSet_torImage hn hR hRQ), hvol]

/-- **Poisson limit of the void probability of a torus image** along the marked samples of
`k + m + 1` points: for a bounded measurable plane set `R`, no free point in
`torImage (k + m + 1) R`, with limit `e^{-|R|}`. -/
theorem tendsto_torPi_void_torImage (k : ℕ) {R : Set Pt} (hR : MeasurableSet R)
    (hb : Bornology.IsBounded R) :
    Tendsto (fun m : ℕ => torPi m {z | ∀ i, z i ∉ torImage (k + m + 1) R}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area R)))) := by
  have hA : ∀ᶠ n : ℕ in atTop, MeasurableSet (torImage n R) := by
    filter_upwards [eventually_subset_cubeQ hb, eventually_ne_atTop 0] with n hn hn0
    exact measurableSet_torImage hn0 hR hn
  have harea : ∀ᶠ n : ℕ in atTop,
      (n : ℝ≥0∞) * volume (torImage n R) = ((volume R).toNNReal : ℝ≥0∞) := by
    filter_upwards [volume_torImage hR hb] with n hn
    rw [hn, ENNReal.coe_toNNReal hb.measure_lt_top.ne]
  exact tendsto_torPi_void_free k (volume R).toNNReal (fun n => torImage n R) hA harea

/-- **Poisson limit of count events on torus images**: for pairwise disjoint bounded measurable
plane sets `R I` and any set `E` of count vectors, the probability that the counts of the free
points in the sets `torImage (k + m + 1) (R I)` lie in `E` tends to the probability of `E` under
independent Poisson counts with means `|R I|`. -/
theorem tendsto_torPi_countVec_torImage {q : ℕ} (k : ℕ) (R : Fin q → Set Pt)
    (hR : ∀ I, MeasurableSet (R I)) (hb : ∀ I, Bornology.IsBounded (R I))
    (hdisj : Pairwise (Function.onFun Disjoint R)) (E : Set (Fin q → ℕ)) :
    Tendsto (fun m : ℕ => torPi m {z | countVec z (fun I => torImage (k + m + 1) (R I)) ∈ E})
      atTop (𝓝 (poiVec (fun I => (volume (R I)).toNNReal) E)) := by
  have hsub : ∀ᶠ n : ℕ in atTop, ∀ I, R I ⊆ cubeQ n :=
    eventually_all.mpr fun I => eventually_subset_cubeQ (hb I)
  refine tendsto_torPi_countVec_free k (fun I => (volume (R I)).toNNReal)
    (fun n I => torImage n (R I)) ?_ ?_ ?_ E
  · filter_upwards [hsub, eventually_ne_atTop 0] with n hn hn0 I
    exact measurableSet_torImage hn0 (hR I) (hn I)
  · filter_upwards [hsub, eventually_ne_atTop 0] with n hn hn0 I J hIJ
    exact (hdisj hIJ).image (injOn_iota hn0) (hn I) (hn J)
  · filter_upwards [eventually_all.mpr fun I => volume_torImage (hR I) (hb I)] with n hn I
    rw [hn I, ENNReal.coe_toNNReal (hb I).measure_lt_top.ne]

/-- **Void probability of a union of disks around marked points**: along the marked samples of
`k + m + 1` points, the probability that no free point lies within rescaled distance `ρ j` of
`iota (k + m + 1) (p j)` for any `j` tends to `e^{-|⋃ⱼ B(pⱼ, ρⱼ)|}`. The origin of a marked sample
is the centre `p j = 0` (`iota_zero`). -/
theorem tendsto_torPi_void_disks {ι : Type*} [Finite ι] (k : ℕ) (p : ι → Pt) (ρ : ι → ℝ) :
    Tendsto (fun m : ℕ => torPi m {z | ∀ i, ∀ j, ρ j <
        Real.sqrt ((k + m + 1 : ℕ) : ℝ) * torDist (iota (k + m + 1) (p j)) (z i)}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (⋃ j, cdisk (p j) (ρ j)))))) := by
  have hU : MeasurableSet (⋃ j, cdisk (p j) (ρ j)) :=
    MeasurableSet.iUnion fun j => measurableSet_cdisk (p j) (ρ j)
  have hb : Bornology.IsBounded (⋃ j, cdisk (p j) (ρ j)) :=
    Bornology.isBounded_iUnion.mpr fun j => isBounded_cdisk (p j) (ρ j)
  refine (tendsto_torPi_void_torImage k hU hb).congr' ?_
  have hev : ∀ᶠ n : ℕ in atTop, ∀ j,
      {y : Tor | Real.sqrt n * torDist (iota n (p j)) y ≤ ρ j} = torImage n (cdisk (p j) (ρ j)) :=
    eventually_all.mpr fun j => eventually_torBall_eq_torImage (p j) (ρ j)
  filter_upwards [(tendsto_add_add_one k).eventually hev] with m hm
  have hunion : torImage (k + m + 1) (⋃ j, cdisk (p j) (ρ j)) =
      ⋃ j, torImage (k + m + 1) (cdisk (p j) (ρ j)) := image_iUnion
  rw [hunion]
  simp only [← hm, mem_iUnion, mem_ofPred_eq, not_exists, not_le]

end WP_T1

end

end TSPConstant
