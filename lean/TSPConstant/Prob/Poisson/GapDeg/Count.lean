/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.Basic

/-!
# Counts in finite families of sets: Poisson limits and inclusion and exclusion

Helper module of `Prob/Poisson/GapDeg` (package WP-P5c). It holds the general tools behind the
laws of Lemma 8.23 (`lem:Gform`), Lemma 8.29 (`lem:threedisks`) and the inclusion and exclusion
formulas (8.12) and (8.22) (`eq:corners`, `eq:pformula`):

* `tendsto_torPi_countFun_free`, `tendsto_torPi_countFun`: the Poisson limit of WP-P4
  (`tendsto_torPi_countVec_free`, `tendsto_torPi_countVec`) for pairwise disjoint torus sets
  indexed by an arbitrary finite type, with the limit written as a finite sum of products of
  Poisson weights; the index types of the frozen sums `Gu` (`Fin 4 ⊕ Fin 3`) and `MDisks.Psi`
  (the nonempty subsets of `Fin 3`) need no expansion into `Fin q`.
* `tendsto_torPi_torLift_free`: the same limit for the torus sets of the points whose
  representative in `cubeQ n` lies in fixed bounded plane sets; the means are the plane areas, and
  measurability, disjointness and areas are checked once here.
* `toReal_inter_iInter_sdiff`: inclusion and exclusion over three differences `X j \ Y j` with
  `Y j ⊆ X j`, the finite-n form of the corner sum (8.12) and of the sum over the sign patterns
  `ε ∈ {0,1}³` in Propositions 8.30 and 8.32.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open ProbabilityTheory
open BHHBounds (Pt euclidDist)

namespace WP_P5c

/-- Reindexing the finite Poisson sum along an equivalence of the index types. -/
theorem sum_pw_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (N : ℕ) (a : ι → ℝ≥0)
    (E : Set (ι → ℕ)) [DecidablePred (· ∈ E)]
    [DecidablePred (· ∈ {c : κ → ℕ | (fun I => c (e I)) ∈ E})] :
    (∑ c : κ → Fin N, if (fun J => (c J : ℕ)) ∈ {c : κ → ℕ | (fun I => c (e I)) ∈ E}
        then ∏ J, pw (a (e.symm J)) (c J) else 0) =
      ∑ c : ι → Fin N, if (fun I => (c I : ℕ)) ∈ E then ∏ I, pw (a I) (c I) else 0 := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin N))).symm _ _ fun c => ?_
  have hc : ∀ I, (Equiv.arrowCongr e (Equiv.refl (Fin N))).symm c I = c (e I) := by
    intro I
    simp [Equiv.arrowCongr]
  have hprod : ∏ J, pw (a (e.symm J)) (c J) = ∏ I, pw (a I) (c (e I)) := by
    refine (Fintype.prod_equiv e (fun I => pw (a I) (c (e I)))
      (fun J => pw (a (e.symm J)) (c J)) fun I => ?_).symm
    simp
  simp only [mem_ofPred_eq, hc, hprod]

end WP_P5c

/-- **Poisson limit for a finite index type** (`tendsto_torPi_countVec_free` of WP-P4 for an
arbitrary finite index type instead of `Fin q`): for pairwise disjoint torus sets with areas
`a I / n`, the probability that the counts of the `m` free points of a sample of `k + m + 1`
points lie in a set `E` of count vectors with entries below `N` tends to the finite sum of the
products of Poisson weights over `E`. -/
theorem tendsto_torPi_countFun_free {ι : Type*} [Fintype ι] [DecidableEq ι] (k N : ℕ) (a : ι → ℝ≥0)
    (A : ℕ → ι → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I)
    (E : Set (ι → ℕ)) [DecidablePred (· ∈ E)] (hE : ∀ c ∈ E, ∀ I, c I < N) :
    Tendsto (fun m : ℕ => torPi m {z | (fun I => countIn z (A (k + m + 1) I)) ∈ E}) atTop
      (𝓝 (ENNReal.ofReal (∑ c : ι → Fin N,
        if (fun I => (c I : ℕ)) ∈ E then ∏ I, pw (a I) (c I) else 0))) := by
  classical
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  set E' : Set (Fin (Fintype.card ι) → ℕ) := {c | (fun I => c (e I)) ∈ E} with hE'def
  have hA' : ∀ᶠ n : ℕ in atTop, ∀ J, MeasurableSet (A n (e.symm J)) :=
    hA.mono fun n h J => h _
  have hdisj' : ∀ᶠ n : ℕ in atTop,
      Pairwise (Function.onFun Disjoint fun J => A n (e.symm J)) :=
    hdisj.mono fun n h J J' hJJ' => h (e.symm.injective.ne hJJ')
  have harea' : ∀ᶠ n : ℕ in atTop,
      ∀ J, (n : ℝ≥0∞) * volume (A n (e.symm J)) = (fun J => a (e.symm J)) J :=
    harea.mono fun n h J => h _
  have hlim := tendsto_torPi_countVec_free k (fun J => a (e.symm J))
    (fun n J => A n (e.symm J)) hA' hdisj' harea' E'
  have hE' : ∀ c ∈ E', ∀ J, c J < N := by
    intro c hc J
    have := hE _ hc (e.symm J)
    simpa using this
  rw [poiVec_eq_sum_of_lt _ N hE', WP_P5c.sum_pw_equiv e N a E] at hlim
  refine hlim.congr fun m => ?_
  congr 1
  ext z
  simp only [mem_ofPred_eq, hE'def, countVec, Equiv.symm_apply_apply]

/-- The same limit along the `n - k` unmarked points of a sample of `n` points
(`tendsto_torPi_countVec` of WP-P4 for an arbitrary finite index type). -/
theorem tendsto_torPi_countFun {ι : Type*} [Fintype ι] [DecidableEq ι] (k N : ℕ) (a : ι → ℝ≥0)
    (A : ℕ → ι → Set Tor)
    (hA : ∀ᶠ n : ℕ in atTop, ∀ I, MeasurableSet (A n I))
    (hdisj : ∀ᶠ n : ℕ in atTop, Pairwise (Function.onFun Disjoint (A n)))
    (harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (A n I) = a I)
    (E : Set (ι → ℕ)) [DecidablePred (· ∈ E)] (hE : ∀ c ∈ E, ∀ I, c I < N) :
    Tendsto (fun n : ℕ => torPi (n - k) {z | (fun I => countIn z (A n I)) ∈ E}) atTop
      (𝓝 (ENNReal.ofReal (∑ c : ι → Fin N,
        if (fun I => (c I : ℕ)) ∈ E then ∏ I, pw (a I) (c I) else 0))) := by
  classical
  set e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι with he
  set E' : Set (Fin (Fintype.card ι) → ℕ) := {c | (fun I => c (e I)) ∈ E} with hE'def
  have hA' : ∀ᶠ n : ℕ in atTop, ∀ J, MeasurableSet (A n (e.symm J)) :=
    hA.mono fun n h J => h _
  have hdisj' : ∀ᶠ n : ℕ in atTop,
      Pairwise (Function.onFun Disjoint fun J => A n (e.symm J)) :=
    hdisj.mono fun n h J J' hJJ' => h (e.symm.injective.ne hJJ')
  have harea' : ∀ᶠ n : ℕ in atTop,
      ∀ J, (n : ℝ≥0∞) * volume (A n (e.symm J)) = (fun J => a (e.symm J)) J :=
    harea.mono fun n h J => h _
  have hlim := tendsto_torPi_countVec k (fun J => a (e.symm J))
    (fun n J => A n (e.symm J)) hA' hdisj' harea' E'
  have hE' : ∀ c ∈ E', ∀ J, c J < N := by
    intro c hc J
    have := hE _ hc (e.symm J)
    simpa using this
  rw [poiVec_eq_sum_of_lt _ N hE', WP_P5c.sum_pw_equiv e N a E] at hlim
  refine hlim.congr fun n => ?_
  congr 1
  ext z
  simp only [mem_ofPred_eq, hE'def, countVec, Equiv.symm_apply_apply]


/-! ### Plane sets and their torus representatives -/

namespace WP_P5c

/-- A bounded plane set lies in `cubeQ n` for all large `n`. -/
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

end WP_P5c

/-- **Poisson limit for fixed plane sets**: let `P I` be pairwise disjoint bounded measurable
plane sets. The probability that the numbers of the `m` free points of a sample of `k + m + 1`
points whose representatives (`torLift`) lie in the sets `P I` form a count vector of `E` tends to
the finite sum of the products of the Poisson weights with the means `area (P I)`. -/
theorem tendsto_torPi_torLift_free {ι : Type*} [Fintype ι] [DecidableEq ι] (k N : ℕ)
    (P : ι → Set Pt) (hP : ∀ I, MeasurableSet (P I)) (hb : ∀ I, Bornology.IsBounded (P I))
    (hdisj : Pairwise (Function.onFun Disjoint P))
    (E : Set (ι → ℕ)) [DecidablePred (· ∈ E)] (hE : ∀ c ∈ E, ∀ I, c I < N) :
    Tendsto (fun m : ℕ => torPi m
        {z | (fun I => countIn z (torLift (k + m + 1) ⁻¹' P I)) ∈ E}) atTop
      (𝓝 (ENNReal.ofReal (∑ c : ι → Fin N,
        if (fun I => (c I : ℕ)) ∈ E then ∏ I, pw (area (P I)) (c I) else 0))) := by
  have hfin : ∀ I, volume (P I) ≠ ∞ := fun I => (hb I).measure_lt_top.ne
  have harea : ∀ᶠ n : ℕ in atTop, ∀ I, (n : ℝ≥0∞) * volume (torLift n ⁻¹' P I) =
      ((volume (P I)).toNNReal : ℝ≥0∞) := by
    have h := Filter.eventually_all.mpr fun I => WP_P5c.eventually_subset_cubeQ (hb I)
    filter_upwards [h, eventually_ne_atTop 0] with n hn hn0 I
    rw [volume_torLift_preimage hn0 (hP I), inter_eq_left.mpr (hn I),
      ENNReal.coe_toNNReal (hfin I)]
  have h := tendsto_torPi_countFun_free k N (fun I => (volume (P I)).toNNReal)
    (fun n I => torLift n ⁻¹' P I) (Eventually.of_forall fun n I => measurable_torLift n (hP I))
    (Eventually.of_forall fun n I J hIJ => (hdisj hIJ).preimage _) harea E hE
  have hval : ∀ I, ((volume (P I)).toNNReal : ℝ) = area (P I) := fun I => rfl
  simp only [hval] at h
  exact h

/-! ### Inclusion and exclusion over three coordinates -/

namespace WP_P5c

/-- One step of inclusion and exclusion: `μ(T ∩ (X \ Y)) = μ(T ∩ X) - μ(T ∩ Y)` for `Y ⊆ X`. -/
theorem toReal_inter_sdiff {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (T : Set α) {X Y : Set α} (hY : MeasurableSet Y) (hYX : Y ⊆ X) :
    (μ (T ∩ (X \ Y))).toReal = (μ (T ∩ X)).toReal - (μ (T ∩ Y)).toReal := by
  have h := measure_inter_add_sdiff (μ := μ) (T ∩ X) hY
  have h1 : T ∩ X ∩ Y = T ∩ Y := by
    ext p
    simp only [mem_inter_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hYX h.2⟩, h.2⟩⟩
  have h2 : (T ∩ X) \ Y = T ∩ (X \ Y) := by
    ext p
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [h1, h2] at h
  rw [← h, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  ring

/-- `S ∩ ⋂ j : Fin 3, f j` as three intersections. -/
theorem inter_iInter_fin_three {α : Type*} (S : Set α) (f : Fin 3 → Set α) :
    S ∩ ⋂ j, f j = S ∩ f 0 ∩ f 1 ∩ f 2 := by
  ext p
  simp only [mem_inter_iff, mem_iInter, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  tauto

/-- Inclusion and exclusion in the first of three conditions. -/
theorem toReal_slot0 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (S A B : Set α) {X Y : Set α} (hY : MeasurableSet Y) (hYX : Y ⊆ X) :
    (μ (S ∩ (X \ Y) ∩ A ∩ B)).toReal =
      (μ (S ∩ X ∩ A ∩ B)).toReal - (μ (S ∩ Y ∩ A ∩ B)).toReal := by
  have e : ∀ W : Set α, S ∩ W ∩ A ∩ B = (S ∩ A ∩ B) ∩ W := fun W => by
    ext p
    simp only [mem_inter_iff]
    tauto
  rw [e, e, e]
  exact toReal_inter_sdiff μ _ hY hYX

/-- Inclusion and exclusion in the second of three conditions. -/
theorem toReal_slot1 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (S A B : Set α) {X Y : Set α} (hY : MeasurableSet Y) (hYX : Y ⊆ X) :
    (μ (S ∩ A ∩ (X \ Y) ∩ B)).toReal =
      (μ (S ∩ A ∩ X ∩ B)).toReal - (μ (S ∩ A ∩ Y ∩ B)).toReal := by
  have e : ∀ W : Set α, S ∩ A ∩ W ∩ B = (S ∩ A ∩ B) ∩ W := fun W => by
    ext p
    simp only [mem_inter_iff]
    tauto
  rw [e, e, e]
  exact toReal_inter_sdiff μ _ hY hYX

end WP_P5c

/-- **Inclusion and exclusion over three differences**: for `Y j ⊆ X j`, the probability of
`S ∩ ⋂ j (X j \ Y j)` is the alternating sum over the eight sign patterns `e` of the
probabilities of `S ∩ ⋂ j (Y j if e j, else X j)`. This is the finite-n form of the corner sum
(8.12) (paper:2050-2052) and of the inclusion and exclusion over the three upper conditions in the
proofs of Propositions 8.30 and 8.32 (paper:2272-2276, :2363-2366). -/
theorem toReal_inter_iInter_sdiff {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (S : Set α) (X Y : Fin 3 → Set α) (hY : ∀ j, MeasurableSet (Y j))
    (hYX : ∀ j, Y j ⊆ X j) :
    (μ (S ∩ ⋂ j, (X j \ Y j))).toReal =
      ∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
        (μ (S ∩ ⋂ j, if e j then Y j else X j)).toReal := by
  simp only [WP_P5c.inter_iInter_fin_three]
  rw [WP_P5c.toReal_inter_sdiff μ _ (hY 2) (hYX 2), WP_P5c.toReal_slot1 μ _ _ _ (hY 1) (hYX 1),
    WP_P5c.toReal_slot1 μ _ _ _ (hY 1) (hYX 1), WP_P5c.toReal_slot0 μ _ _ _ (hY 0) (hYX 0),
    WP_P5c.toReal_slot0 μ _ _ _ (hY 0) (hYX 0), WP_P5c.toReal_slot0 μ _ _ _ (hY 0) (hYX 0),
    WP_P5c.toReal_slot0 μ _ _ _ (hY 0) (hYX 0)]
  simp only [Finset.card_filter, Fin.sum_univ_three]
  simp only [sum_pi_fin_succ, Fintype.sum_bool, Fintype.sum_unique]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ite_true, ite_false, Bool.false_eq_true]
  norm_num
  ring

end

end TSPConstant
