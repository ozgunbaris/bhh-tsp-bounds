/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt
import TSPConstant.Prob.Marked
import TSPConstant.Prob.Counts
import TSPConstant.Prob.Plane.Four
import TSPConstant.Terms.Closed.Planar
import TSPConstant.Limit.GroupFacts

/-!
# The closed groups: functional, pathwise bound, pointwise limit and change of variables

Helper module of `Terms/Group` (package WP-T8), for Lemma 8.41 (`lem:shape4`) and (8.29):

* `groupF`: a quarter of the group term of an ordered quadruple `t` of indices on the condition
  `groupSet` (the event `Ecg` of `t`, no ties among the distances from each of its points, the
  pair `t 0, t 1` strictly the longest); `groupF_perm`, `groupF_trans`, `measurable_groupF` are
  the hypotheses of `le_liminf_tuples` with `k = 3`;
* `sum_groupF_le`: the pathwise bound by the sum of the group terms (paper:2689: four orderings
  of each group put its longest pair first);
* `groupPhi_le_liminf`: for sorted marked points with six different distances (`Distinct6`), the
  void event of the union of the four disks `B(x_i, m_i)` lies in the condition for large `m`, the
  group term there is `χ₄` of the four positions (paper:2645-2647), and the void probability tends
  to `e^{-U₄}`;
* `ofReal_W_def_le`: `W ≤ ∫ φ` by the change of variables of Lemma 8.41 (`lintegral_sorted4_shape`
  of WP-P7b) and the null set of shapes without six different distances.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T8

/-! ### The marked group in the planar regime -/

/-- The plane positions of the four marked points: the origin, `v 0`, `v 1` and `v 2`. -/
def vert4 (v : Fin 3 → Pt) : Fin 4 → Pt := ![(0, 0), v 0, v 1, v 2]

/-- The marked points of the sample are the torus images of `vert4 v`. -/
theorem marked_std4 (n m : ℕ) (v : Fin 3 → Pt) (w : Fin m → Tor) (a : Fin 4) :
    marked n v w (stdTuple 3 m a) = iota n (vert4 v a) := by
  fin_cases a
  · rw [show (vert4 v ((fun i => i) ⟨0, by decide⟩)) = 0 from rfl, iota_zero]
    exact WP_P3.marked_stdTuple_zero n v w
  · exact WP_P3.marked_stdTuple_succ n v w 0
  · exact WP_P3.marked_stdTuple_succ n v w 1
  · exact WP_P3.marked_stdTuple_succ n v w 2

/-- The index of the free point `i` in the sample of `3 + m + 1` points. -/
def freeIdx4 (m : ℕ) (i : Fin m) : Fin (3 + m + 1) := (Fin.natAdd 3 i).succ

theorem marked_freeIdx4 (n m : ℕ) (v : Fin 3 → Pt) (w : Fin m → Tor) (i : Fin m) :
    marked n v w (freeIdx4 m i) = w i :=
  WP_P3.marked_natAdd_succ n v w i

theorem val_freeIdx4 (m : ℕ) (i : Fin m) : (freeIdx4 m i).val = i.val + 4 := by
  simp only [freeIdx4, Fin.val_succ, Fin.val_natAdd]
  omega

/-- Every index outside the marked group is a free point. -/
theorem exists_freeIdx4 {m : ℕ} {q : Fin (3 + m + 1)}
    (hq : q ∉ Finset.univ.map (stdTuple 3 m)) : ∃ i, q = freeIdx4 m i := by
  have h4 : 4 ≤ q.val := by
    by_contra h
    exact hq (Finset.mem_map.mpr ⟨⟨q.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  refine ⟨⟨q.val - 4, by omega⟩, Fin.ext ?_⟩
  rw [val_freeIdx4]
  simp only
  omega

/-- `√(3 + m + 1)/2` exceeds every constant for large `m`. -/
theorem eventually_lt_sqrt4 (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, C < Real.sqrt ((3 + m + 1 : ℕ) : ℝ) / 2 := by
  have hlim : Tendsto (fun m : ℕ => Real.sqrt ((3 + m + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩))
  filter_upwards [hlim.eventually_gt_atTop (2 * C)] with m hm
  linarith

/-- The rescaled distances among the marked points are their plane distances for large `m`. -/
theorem eventually_Dn_std4 (v : Fin 3 → Pt) :
    ∀ᶠ m : ℕ in atTop, ∀ (w : Fin m → Tor) (a b : Fin 4),
      Dn (marked (3 + m + 1) v w) (stdTuple 3 m a) (stdTuple 3 m b) =
        euclidDist (vert4 v a) (vert4 v b) := by
  have h : ∀ a b : Fin 4, ∀ᶠ m : ℕ in atTop,
      |(vert4 v a).1 - (vert4 v b).1| + |(vert4 v a).2 - (vert4 v b).2| <
        Real.sqrt ((3 + m + 1 : ℕ) : ℝ) / 2 := fun a b => eventually_lt_sqrt4 _
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun b => h a b] with m hm w a b
  have h1 := abs_nonneg ((vert4 v a).1 - (vert4 v b).1)
  have h2 := abs_nonneg ((vert4 v a).2 - (vert4 v b).2)
  rw [Dn_apply, marked_std4, marked_std4]
  exact torDist_iota_eq (by linarith [hm a b]) (by linarith [hm a b])

/-- A free point outside the torus image of the disk `B(v_a, R)` is farther than `R` from the
marked point `a`, for large `m`. -/
theorem eventually_lt_Dn_free4 (v : Fin 3 → Pt) (a : Fin 4) (R : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (w : Fin m → Tor) (i : Fin m),
      w i ∉ torImage (3 + m + 1) (cdisk (vert4 v a) R) →
        R < Dn (marked (3 + m + 1) v w) (stdTuple 3 m a) (freeIdx4 m i) := by
  filter_upwards [eventually_lt_sqrt4 (|(vert4 v a).1| + |(vert4 v a).2| + |R|)] with m hm w i hw
  have hn : (3 + m + 1 : ℕ) ≠ 0 := by omega
  have hR := le_abs_self R
  have e1 := abs_nonneg (vert4 v a).1
  have e2 := abs_nonneg (vert4 v a).2
  have h1 : |(vert4 v a).1| + R < Real.sqrt ((3 + m + 1 : ℕ) : ℝ) / 2 := by linarith
  have h2 : |(vert4 v a).2| + R < Real.sqrt ((3 + m + 1 : ℕ) : ℝ) / 2 := by linarith
  rw [Dn_apply, marked_std4, marked_freeIdx4]
  by_contra hle
  have hle' := not_lt.mp hle
  have heq := sqrt_mul_torDist_iota_eq_of_le hn h1 h2 (Or.inl hle')
  rw [heq] at hle'
  exact hw ⟨torLift (3 + m + 1) (w i), hle', iota_torLift hn (w i)⟩

theorem eventually_measurableSet_voidT4 {U : Set Pt} (hU : MeasurableSet U)
    (hb : Bornology.IsBounded U) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet (WP_T3.voidT (3 + m + 1) m U) := by
  have hk : Tendsto (fun m : ℕ => 3 + m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  filter_upwards [hk.eventually (WP_T3.eventually_subset_cubeQ hb)] with m hm
  exact WP_T3.measurableSet_voidT (by omega) hU hm

/-- Void probabilities with three marked points besides the origin: no free point in the torus
image of a bounded measurable set `U` has probability tending to `e^{-|U|}`. -/
theorem tendsto_voidT4 {U : Set Pt} (hU : MeasurableSet U) (hb : Bornology.IsBounded U) :
    Tendsto (fun m : ℕ => torPi m (WP_T3.voidT (3 + m + 1) m U)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area U)))) := by
  have hA : ∀ᶠ n : ℕ in atTop, MeasurableSet (torImage n U) := by
    filter_upwards [WP_T3.eventually_subset_cubeQ hb, eventually_ne_atTop 0] with n hn hn0
    exact measurableSet_torImage hn0 hU hn
  have harea : ∀ᶠ n : ℕ in atTop,
      (n : ℝ≥0∞) * volume (torImage n U) = ((volume U).toNNReal : ℝ≥0∞) := by
    filter_upwards [volume_torImage hU hb] with n hn
    rw [hn, ENNReal.coe_toNNReal hb.measure_lt_top.ne]
  have h := tendsto_torPi_void_free 3 ((volume U).toNNReal) (fun n => torImage n U) hA harea
  rwa [ENNReal.coe_toNNReal_eq_toReal] at h

/-! ### The functional of ordered quadruples -/

/-- The condition of `sum_groupEvent_le_groupSum` for the tuple `t`: the event `Ecg`, no ties
among the distances from each point of the group, and the pair of the entries `0, 1` strictly
the longest. -/
def groupSet (n : ℕ) (t : Tuple 3 n) : Set (Fin n → Tor) :=
  {x | strictC (Dn x) (Finset.univ.map t) ∧
    (∀ i j k, j ≠ i → k ≠ i → j ≠ k → Dn x (t i) (t j) ≠ Dn x (t i) (t k)) ∧
    ∀ i j : Fin (3 + 1), i < j → (i, j) ≠ (0, 1) → Dn x (t i) (t j) < Dn x (t 0) (t 1)}

/-- A quarter of the group term of the quadruple `t` on the condition `groupSet`. -/
def groupF (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 3 n) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 4) * Set.indicator (groupSet n t)
    (fun x => ENNReal.ofReal (groupTerm κ c (fun i j => Dn x (t i) (t j)) Finset.univ)) x

theorem groupF_perm (κ c : ℝ) : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple 3 n),
    groupF κ c n (x ∘ σ) t = groupF κ c n x (t.trans σ.toEmbedding) := by
  intro n x σ t
  have hS : (Finset.univ.map t).map σ.toEmbedding = Finset.univ.map (t.trans σ.toEmbedding) :=
    Finset.map_map _ _ _
  have hmem : x ∘ σ ∈ groupSet n t ↔ x ∈ groupSet n (t.trans σ.toEmbedding) := by
    simp only [groupSet, Set.mem_ofPred_eq, Dn_comp_perm, strictC_comp_perm, hS]
    exact Iff.rfl
  unfold groupF
  refine congrArg (ENNReal.ofReal (1 / 4) * ·) ?_
  by_cases h : x ∈ groupSet n (t.trans σ.toEmbedding)
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), Dn_comp_perm]
    rfl
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]

theorem groupF_trans (κ c : ℝ) : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple 3 n),
    groupF κ c n (fun i => x i + a) t = groupF κ c n x t := by
  intro n x a t
  have hmem : (fun i => x i + a) ∈ groupSet n t ↔ x ∈ groupSet n t := by
    simp only [groupSet, Set.mem_ofPred_eq, Dn_add_const]
  unfold groupF
  refine congrArg (ENNReal.ofReal (1 / 4) * ·) ?_
  by_cases h : x ∈ groupSet n t
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), Dn_add_const]
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]

theorem measurableSet_groupSet (n : ℕ) (t : Tuple 3 n) : MeasurableSet (groupSet n t) := by
  have hne : ∀ p q r s : Fin n, MeasurableSet {x : Fin n → Tor | Dn x p q ≠ Dn x r s} :=
    fun p q r s => (measurableSet_eq_fun (measurable_Dn_apply p q) (measurable_Dn_apply r s)).compl
  have hlt : ∀ p q r s : Fin n, MeasurableSet {x : Fin n → Tor | Dn x p q < Dn x r s} :=
    fun p q r s => measurableSet_lt (measurable_Dn_apply p q) (measurable_Dn_apply r s)
  unfold groupSet
  simp only [Set.ofPred_and]
  refine (measurableSet_strictC_Dn _).inter (MeasurableSet.inter ?_ ?_)
  · refine measurableSet_setOfPred.2 (Measurable.forall fun i => Measurable.forall fun j =>
      Measurable.forall fun k => Measurable.imp measurable_const <| Measurable.imp
        measurable_const <| Measurable.imp measurable_const ?_)
    exact measurableSet_setOfPred.1 (hne _ _ _ _)
  · refine measurableSet_setOfPred.2 (Measurable.forall fun i => Measurable.forall fun j =>
      Measurable.imp measurable_const <| Measurable.imp measurable_const ?_)
    exact measurableSet_setOfPred.1 (hlt _ _ _ _)

theorem measurable_groupF (κ c : ℝ) :
    ∀ n (t : Tuple 3 n), Measurable fun x => groupF κ c n x t := fun n t =>
  ((measurable_groupTerm_restrict_Dn κ c t).ennreal_ofReal.indicator
    (measurableSet_groupSet n t)).const_mul _

/-- On the condition, the group term of the quadruple is nonnegative. -/
theorem groupTerm_nonneg_of_groupSet (κ c : ℝ) {n : ℕ} {x : Fin n → Tor} {t : Tuple 3 n}
    (h : x ∈ groupSet n t) :
    0 ≤ groupTerm κ c (fun i j => Dn x (t i) (t j)) Finset.univ := by
  rw [← groupTerm_eq_of_strictC κ c (by norm_num) t h.1 h.2.1]
  exact groupTerm_nonneg_of_mem κ c (Dn_symm x)
    (mem_groups_of_strictC (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]) h.1)

/-- **Pathwise bound** (Lemma 8.41, paper:2689): a closed group with six different distances has
four orderings with its longest pair first, so the sum of `groupF` over the ordered quadruples
is at most the sum of the group terms. -/
theorem sum_groupF_le (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) :
    ∑ t : Tuple 3 n, groupF κ c n x t ≤ ENNReal.ofReal (groupSum κ c (Dn x)) := by
  classical
  have hval : ∀ t : Tuple 3 n, groupF κ c n x t = ENNReal.ofReal (1 / 4) *
      ENNReal.ofReal (if x ∈ groupSet n t then
        groupTerm κ c (fun i j => Dn x (t i) (t j)) Finset.univ else 0) := by
    intro t
    unfold groupF
    by_cases h : x ∈ groupSet n t
    · simp only [Set.indicator_of_mem h, h, ↓reduceIte]
    · simp only [Set.indicator_of_notMem h, h, ↓reduceIte, ENNReal.ofReal_zero]
  have hnn : ∀ t ∈ (Finset.univ : Finset (Tuple 3 n)), 0 ≤ (if x ∈ groupSet n t then
      groupTerm κ c (fun i j => Dn x (t i) (t j)) Finset.univ else 0) := by
    intro t _
    split_ifs with h
    · exact groupTerm_nonneg_of_groupSet κ c h
    · exact le_rfl
  rw [Finset.sum_congr rfl fun t _ => hval t, ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg hnn,
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : ∑ t : Tuple 3 n, (if x ∈ groupSet n t then
      groupTerm κ c (fun i j => Dn x (t i) (t j)) Finset.univ else 0) ≤
      4 * groupSum κ c (Dn x) :=
    sum_groupEvent_le_groupSum κ c (Dn_symm x) (fun t => x ∈ groupSet n t) fun t ht => ht
  linarith

/-! ### The limit integrand -/

/-- The W integrand `χ₄ e^{-U₄}` of four plane points with six different distances. -/
def groupPhi0 (κ c : ℝ) (y : Fin 4 → Pt) : ℝ≥0∞ :=
  {y : Fin 4 → Pt | Distinct6 y}.indicator
    (fun y => ENNReal.ofReal (chi4 κ c y * Real.exp (-U4 y))) y

/-- The function `φ` of `le_liminf_tuples`: a quarter of the W integrand on the sorted region. -/
def groupPhi (κ c : ℝ) (v : Fin 3 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 4) * sorted4.indicator (fun v => groupPhi0 κ c (vert4 v)) v

theorem measurable_groupPhi0 (κ c : ℝ) : Measurable (groupPhi0 κ c) :=
  (ENNReal.measurable_ofReal.comp ((measurable_chi4 κ c).mul
    (Real.measurable_exp.comp measurable_U4.neg))).indicator measurableSet_distinct6

theorem groupPhi0_rot (κ c θ : ℝ) (y : Fin 4 → Pt) :
    groupPhi0 κ c (fun i => rot θ (y i)) = groupPhi0 κ c y := by
  have h := distinct6_congr (x := fun i => rot θ (y i)) (y := y)
    fun i j => euclidDist_rot θ (y i) (y j)
  unfold groupPhi0
  by_cases hy : Distinct6 y
  · rw [Set.indicator_of_mem (show (fun i => rot θ (y i)) ∈ {y : Fin 4 → Pt | Distinct6 y}
      from h.mpr hy), Set.indicator_of_mem (show y ∈ {y : Fin 4 → Pt | Distinct6 y} from hy),
      chi4_rot, U4_rot]
  · rw [Set.indicator_of_notMem (show (fun i => rot θ (y i)) ∉ {y : Fin 4 → Pt | Distinct6 y}
      from fun h' => hy (h.mp h')),
      Set.indicator_of_notMem (show y ∉ {y : Fin 4 → Pt | Distinct6 y} from hy)]

/-- On the sorted region the pair of the entries `0, 1` is strictly the longest. -/
theorem longest_of_sorted4 {v : Fin 3 → Pt} (hv : v ∈ sorted4) (i j : Fin (3 + 1)) (hij : i < j)
    (hne : (i, j) ≠ (0, 1)) :
    euclidDist (vert4 v i) (vert4 v j) < euclidDist (vert4 v 0) (vert4 v 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hv
  have s0 := BHHBounds.euclidDist_symm ((0, 0) : Pt) (v 0)
  have s1 := BHHBounds.euclidDist_symm ((0, 0) : Pt) (v 1)
  have s2 := BHHBounds.euclidDist_symm ((0, 0) : Pt) (v 2)
  have s3 := BHHBounds.euclidDist_symm (v 0) (v 1)
  have s4 := BHHBounds.euclidDist_symm (v 0) (v 2)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | exact absurd rfl hne
    | (simp [vert4]; linarith)

/-- **The pointwise limit** (`hφ` of `le_liminf_tuples` with `k = 3`): for sorted marked
points with six different distances, the event `Ecg` contains the void event of the union of the
four disks `B(x_i, m_i)` for large `m`, on which the group term is `χ₄` of the four points; its
probability tends to `e^{-U₄}` (paper:2645-2647, :2689). -/
theorem groupPhi_le_liminf {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) (v : Fin 3 → Pt) :
    groupPhi κ c v ≤ liminf (fun m : ℕ =>
      ∫⁻ z, groupF κ c (3 + m + 1) (marked (3 + m + 1) v z) (stdTuple 3 m) ∂torPi m) atTop := by
  by_cases hv : v ∈ sorted4 ∧ Distinct6 (vert4 v)
  swap
  · have h0 : groupPhi κ c v = 0 := by
      unfold groupPhi groupPhi0
      by_cases h1 : v ∈ sorted4
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem
          (show vert4 v ∉ {y : Fin 4 → Pt | Distinct6 y} from fun h => hv ⟨h1, h⟩), mul_zero]
      · rw [Set.indicator_of_notMem h1, mul_zero]
    rw [h0]
    exact zero_le
  obtain ⟨hs, hd6⟩ := hv
  set y := vert4 v with hy
  set M : Fin 4 → ℝ := fun a =>
    Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist (y a) (y j) with hM
  set U := ⋃ a, cdisk (y a) (M a) with hU
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun a => WP_T3.measurableSet_cdisk _ _
  have hUb : Bornology.IsBounded U :=
    Bornology.isBounded_iUnion.mpr fun a => WP_T3.isBounded_cdisk _ _
  have harea : area U = U4 y := rfl
  set C := ENNReal.ofReal (1 / 4) * ENNReal.ofReal (chi4 κ c y) with hC
  have hphi : groupPhi κ c v = C * ENNReal.ofReal (Real.exp (-U4 y)) := by
    unfold groupPhi groupPhi0
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem
      (show y ∈ {y : Fin 4 → Pt | Distinct6 y} from hd6),
      ENNReal.ofReal_mul (chi4_nonneg hκ hκ1 hc y), hC, mul_assoc]
  have hlim : Tendsto (fun m : ℕ => C * torPi m (WP_T3.voidT (3 + m + 1) m U)) atTop
      (𝓝 (C * ENNReal.ofReal (Real.exp (-U4 y)))) := by
    rw [← harea]
    exact ENNReal.Tendsto.const_mul (tendsto_voidT4 hUm hUb)
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  rw [hphi, ← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_Dn_std4 v,
    eventually_all.mpr fun a => eventually_lt_Dn_free4 v a (M a),
    eventually_measurableSet_voidT4 hUm hUb] with m hD hF hmeas
  rw [← lintegral_indicator_const hmeas]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ WP_T3.voidT (3 + m + 1) m U
  swap
  · rw [Set.indicator_of_notMem hw]
    exact zero_le
  rw [Set.indicator_of_mem hw]
  have hfree : ∀ a i, M a < Dn (marked (3 + m + 1) v w) (stdTuple 3 m a) (freeIdx4 m i) :=
    fun a i => hF a w i fun h => hw i (image_mono (subset_iUnion (fun a => cdisk (y a) (M a)) a) h)
  have hmat : (fun i j => Dn (marked (3 + m + 1) v w) (stdTuple 3 m i) (stdTuple 3 m j)) =
      fun i j => euclidDist (y i) (y j) := funext fun i => funext fun j => hD w i j
  have hG : marked (3 + m + 1) v w ∈ groupSet (3 + m + 1) (stdTuple 3 m) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a' ha' b' hb' _ q hq
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hb'
      obtain ⟨i, rfl⟩ := exists_freeIdx4 hq
      rw [hD w a b]
      exact (Finset.le_sup' (fun j => euclidDist (y a) (y j)) (Finset.mem_univ b)).trans_lt
        (hfree a i)
    · intro i j k hji hki hjk
      rw [hD w i j, hD w i k]
      exact ties_of_Distinct6 hd6 i j k hji hki hjk
    · intro i j hij hne
      rw [hD w i j, hD w 0 1]
      exact longest_of_sorted4 hs i j hij hne
  unfold groupF
  rw [Set.indicator_of_mem hG]
  simp only [hmat]
  rw [hC, chi4_eq_groupTerm]

/-! ### The change of variables -/

theorem lintegral_groupPhi (κ c : ℝ) :
    ∫⁻ v, groupPhi κ c v = ENNReal.ofReal (Real.pi / 2) *
      ∫⁻ p in shapeD4, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 5) * groupPhi0 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] := by
  unfold groupPhi
  have hm : Measurable (sorted4.indicator fun v => groupPhi0 κ c (vert4 v)) :=
    ((measurable_groupPhi0 κ c).comp measurable_cons_origin).indicator measurableSet_sorted4
  rw [lintegral_const_mul _ hm, lintegral_indicator measurableSet_sorted4]
  exact lintegral_sorted4_shape (groupPhi0 κ c) (measurable_groupPhi0 κ c)
    fun θ y => groupPhi0_rot κ c θ y

/-- `W` is at most the integral of `φ` (Lemma 8.41, (8.29)); the indicator of `Distinct6` drops
out on a null set of shapes. -/
theorem ofReal_W_def_le {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) :
    ENNReal.ofReal (W_def κ c) ≤ ∫⁻ v, groupPhi κ c v := by
  rw [lintegral_groupPhi]
  unfold W_def
  rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ Real.pi / 2 by positivity)]
  gcongr
  have hf0 : ∀ p : Pt × Pt, ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r ^ 5 *
      chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := fun p r hr =>
    mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr) 5) (chi4_nonneg hκ hκ1 hc _))
      (Real.exp_pos _).le
  have hG0 : ∀ p : Pt × Pt, 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ 5 *
      chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := fun p =>
    setIntegral_nonneg measurableSet_Ioi (hf0 p)
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_W_shape hκ hκ1 hc)
    (Eventually.of_forall hG0)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_shapeD4,
    ae_restrict_of_ae ae_distinct6_shape] with p hp hd
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_W_size hκ hκ1 hc hp)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => hf0 p r hr)]
  refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
  have hr0 : 0 < r := hr
  unfold groupPhi0
  rw [Set.indicator_of_mem (show ![(0, 0), (r, 0), r • p.1, r • p.2] ∈
    {y : Fin 4 → Pt | Distinct6 y} from (distinct6_config4 hr0 p).mpr hd)]
  simp only [U4_config4 hr0]
  rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le 5), mul_assoc]

end WP_T8

end

end TSPConstant
