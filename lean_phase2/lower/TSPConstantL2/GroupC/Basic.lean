/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.GroupC.Restrict

/-!
# The group term of the claims: functional, pointwise limit and change of variables (W4)

The phase-1 group term (`TSPConstant/Terms/Group/Basic.lean`, Lemma 8.41) with `groupTermC` and
`chi4C` in place of `groupTerm` and `chi4`:

* `groupFC`: a quarter of the group term of the claims of an ordered quadruple `t` on the phase-1
  condition `WP_T8.groupSet` (the event `Ecg` of `t`, no ties among the distances from each of
  its points, the pair `t 0, t 1` strictly the longest); `groupFC_perm`, `groupFC_trans`,
  `measurable_groupFC` are the hypotheses of `le_liminf_tuples`;
* `sum_groupFC_le`: the pathwise bound by `groupSumC`;
* `groupPhiC_le_liminf`: the pointwise limit through the void probability `e^{-U₄}`;
* `ofReal_WC_def_le`: `W_C ≤ ∫ φ` by the change of variables of Lemma 8.41.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace GroupCS4

open WP_T8 (groupSet vert4)

/-! ### The functional of ordered quadruples -/

/-- A quarter of the group term of the claims of the quadruple `t` on the condition `groupSet`. -/
def groupFC (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 3 n) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 4) * Set.indicator (groupSet n t)
    (fun x => ENNReal.ofReal (groupTermC κ c (fun i j => Dn x (t i) (t j)) Finset.univ)) x

theorem groupFC_perm (κ c : ℝ) : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple 3 n),
    groupFC κ c n (x ∘ σ) t = groupFC κ c n x (t.trans σ.toEmbedding) := by
  intro n x σ t
  have hS : (Finset.univ.map t).map σ.toEmbedding = Finset.univ.map (t.trans σ.toEmbedding) :=
    Finset.map_map _ _ _
  have hmem : x ∘ σ ∈ groupSet n t ↔ x ∈ groupSet n (t.trans σ.toEmbedding) := by
    simp only [groupSet, Set.mem_ofPred_eq, Dn_comp_perm, strictC_comp_perm, hS]
    exact Iff.rfl
  unfold groupFC
  refine congrArg (ENNReal.ofReal (1 / 4) * ·) ?_
  by_cases h : x ∈ groupSet n (t.trans σ.toEmbedding)
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), Dn_comp_perm]
    rfl
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]

theorem groupFC_trans (κ c : ℝ) : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple 3 n),
    groupFC κ c n (fun i => x i + a) t = groupFC κ c n x t := by
  intro n x a t
  have hmem : (fun i => x i + a) ∈ groupSet n t ↔ x ∈ groupSet n t := by
    simp only [groupSet, Set.mem_ofPred_eq, Dn_add_const]
  unfold groupFC
  refine congrArg (ENNReal.ofReal (1 / 4) * ·) ?_
  by_cases h : x ∈ groupSet n t
  · simp only [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), Dn_add_const]
  · simp only [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]

theorem measurable_groupFC (κ c : ℝ) :
    ∀ n (t : Tuple 3 n), Measurable fun x => groupFC κ c n x t := fun n t =>
  ((measurable_groupTermC_restrict_Dn κ c t).ennreal_ofReal.indicator
    (WP_T8.measurableSet_groupSet n t)).const_mul _

/-- On the condition, the group term of the claims of the quadruple is nonnegative. -/
theorem groupTermC_nonneg_of_groupSet (κ c : ℝ) {n : ℕ} {x : Fin n → Tor} {t : Tuple 3 n}
    (h : x ∈ groupSet n t) :
    0 ≤ groupTermC κ c (fun i j => Dn x (t i) (t j)) Finset.univ := by
  rw [← groupTermC_eq_of_strictC κ c (by norm_num) t h.1 h.2.1]
  exact groupTermC_nonneg_of_mem κ c (Dn_symm x)
    (mem_groups_of_strictC (by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]) h.1)

/-- **Pathwise bound**: the sum of `groupFC` over the ordered quadruples is at most the group sum
of the claims. -/
theorem sum_groupFC_le (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) :
    ∑ t : Tuple 3 n, groupFC κ c n x t ≤ ENNReal.ofReal (groupSumC κ c (Dn x)) := by
  classical
  have hval : ∀ t : Tuple 3 n, groupFC κ c n x t = ENNReal.ofReal (1 / 4) *
      ENNReal.ofReal (if x ∈ groupSet n t then
        groupTermC κ c (fun i j => Dn x (t i) (t j)) Finset.univ else 0) := by
    intro t
    unfold groupFC
    by_cases h : x ∈ groupSet n t
    · simp only [Set.indicator_of_mem h, h, ↓reduceIte]
    · simp only [Set.indicator_of_notMem h, h, ↓reduceIte, ENNReal.ofReal_zero]
  have hnn : ∀ t ∈ (Finset.univ : Finset (Tuple 3 n)), 0 ≤ (if x ∈ groupSet n t then
      groupTermC κ c (fun i j => Dn x (t i) (t j)) Finset.univ else 0) := by
    intro t _
    split_ifs with h
    · exact groupTermC_nonneg_of_groupSet κ c h
    · exact le_rfl
  rw [Finset.sum_congr rfl fun t _ => hval t, ← Finset.mul_sum,
    ← ENNReal.ofReal_sum_of_nonneg hnn,
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h : ∑ t : Tuple 3 n, (if x ∈ groupSet n t then
      groupTermC κ c (fun i j => Dn x (t i) (t j)) Finset.univ else 0) ≤
      4 * groupSumC κ c (Dn x) :=
    sum_groupEventC_le_groupSumC κ c (Dn_symm x) (fun t => x ∈ groupSet n t) fun t ht => ht
  linarith

/-! ### The limit integrand -/

/-- The integrand `χ₄^C e^{-U₄}` of four plane points with six different distances. -/
def groupPhiC0 (κ c : ℝ) (y : Fin 4 → Pt) : ℝ≥0∞ :=
  {y : Fin 4 → Pt | Distinct6 y}.indicator
    (fun y => ENNReal.ofReal (chi4C κ c y * Real.exp (-U4 y))) y

/-- The function `φ` of `le_liminf_tuples`: a quarter of the integrand on the sorted region. -/
def groupPhiC (κ c : ℝ) (v : Fin 3 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 4) * sorted4.indicator (fun v => groupPhiC0 κ c (vert4 v)) v

theorem measurable_groupPhiC0 (κ c : ℝ) : Measurable (groupPhiC0 κ c) :=
  (ENNReal.measurable_ofReal.comp ((measurable_chi4C κ c).mul
    (Real.measurable_exp.comp measurable_U4.neg))).indicator measurableSet_distinct6

theorem groupPhiC0_rot (κ c θ : ℝ) (y : Fin 4 → Pt) :
    groupPhiC0 κ c (fun i => rot θ (y i)) = groupPhiC0 κ c y := by
  have h := distinct6_congr (x := fun i => rot θ (y i)) (y := y)
    fun i j => euclidDist_rot θ (y i) (y j)
  unfold groupPhiC0
  by_cases hy : Distinct6 y
  · rw [Set.indicator_of_mem (show (fun i => rot θ (y i)) ∈ {y : Fin 4 → Pt | Distinct6 y}
      from h.mpr hy), Set.indicator_of_mem (show y ∈ {y : Fin 4 → Pt | Distinct6 y} from hy),
      chi4C_rot, U4_rot]
  · rw [Set.indicator_of_notMem (show (fun i => rot θ (y i)) ∉ {y : Fin 4 → Pt | Distinct6 y}
      from fun h' => hy (h.mp h')),
      Set.indicator_of_notMem (show y ∉ {y : Fin 4 → Pt | Distinct6 y} from hy)]

/-- **The pointwise limit** (`hφ` of `le_liminf_tuples`): for sorted marked points with six
different distances, the void event of the union of the four disks `B(x_i, m_i)` lies in the
condition for large `m`; there the group term of the claims is `χ₄^C` of the four points
(Lemma 5.13), and the void probability tends to `e^{-U₄}`. -/
theorem groupPhiC_le_liminf {κ c : ℝ} (v : Fin 3 → Pt) :
    groupPhiC κ c v ≤ liminf (fun m : ℕ =>
      ∫⁻ z, groupFC κ c (3 + m + 1) (marked (3 + m + 1) v z) (stdTuple 3 m) ∂torPi m) atTop := by
  by_cases hv : v ∈ sorted4 ∧ Distinct6 (vert4 v)
  swap
  · have h0 : groupPhiC κ c v = 0 := by
      unfold groupPhiC groupPhiC0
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
  set C := ENNReal.ofReal (1 / 4) * ENNReal.ofReal (chi4C κ c y) with hC
  have hphi : groupPhiC κ c v = C * ENNReal.ofReal (Real.exp (-U4 y)) := by
    unfold groupPhiC groupPhiC0
    rw [Set.indicator_of_mem hs, Set.indicator_of_mem
      (show y ∈ {y : Fin 4 → Pt | Distinct6 y} from hd6),
      ENNReal.ofReal_mul (chi4C_nonneg κ c y), hC, mul_assoc]
  have hlim : Tendsto (fun m : ℕ => C * torPi m (WP_T3.voidT (3 + m + 1) m U)) atTop
      (𝓝 (C * ENNReal.ofReal (Real.exp (-U4 y)))) := by
    rw [← harea]
    exact ENNReal.Tendsto.const_mul (WP_T8.tendsto_voidT4 hUm hUb)
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  rw [hphi, ← hlim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [WP_T8.eventually_Dn_std4 v,
    eventually_all.mpr fun a => WP_T8.eventually_lt_Dn_free4 v a (M a),
    WP_T8.eventually_measurableSet_voidT4 hUm hUb] with m hD hF hmeas
  rw [← lintegral_indicator_const hmeas]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ WP_T3.voidT (3 + m + 1) m U
  swap
  · rw [Set.indicator_of_notMem hw]
    exact zero_le
  rw [Set.indicator_of_mem hw]
  have hfree : ∀ a i, M a < Dn (marked (3 + m + 1) v w) (stdTuple 3 m a) (WP_T8.freeIdx4 m i) :=
    fun a i => hF a w i fun h => hw i (image_mono (subset_iUnion (fun a => cdisk (y a) (M a)) a) h)
  have hmat : (fun i j => Dn (marked (3 + m + 1) v w) (stdTuple 3 m i) (stdTuple 3 m j)) =
      fun i j => euclidDist (y i) (y j) := funext fun i => funext fun j => hD w i j
  have hG : marked (3 + m + 1) v w ∈ groupSet (3 + m + 1) (stdTuple 3 m) := by
    refine ⟨?_, ?_, ?_⟩
    · intro a' ha' b' hb' _ q hq
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp ha'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hb'
      obtain ⟨i, rfl⟩ := WP_T8.exists_freeIdx4 hq
      rw [hD w a b]
      exact (Finset.le_sup' (fun j => euclidDist (y a) (y j)) (Finset.mem_univ b)).trans_lt
        (hfree a i)
    · intro i j k hji hki hjk
      rw [hD w i j, hD w i k]
      exact ties_of_Distinct6 hd6 i j k hji hki hjk
    · intro i j hij hne
      rw [hD w i j, hD w 0 1]
      exact WP_T8.longest_of_sorted4 hs i j hij hne
  unfold groupFC
  rw [Set.indicator_of_mem hG]
  simp only [hmat]
  rw [hC, chi4C_eq_groupTermC]

/-! ### The change of variables -/

theorem lintegral_groupPhiC (κ c : ℝ) :
    ∫⁻ v, groupPhiC κ c v = ENNReal.ofReal (Real.pi / 2) *
      ∫⁻ p in shapeD4, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 5) * groupPhiC0 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] := by
  unfold groupPhiC
  have hm : Measurable (sorted4.indicator fun v => groupPhiC0 κ c (vert4 v)) :=
    ((measurable_groupPhiC0 κ c).comp measurable_cons_origin).indicator measurableSet_sorted4
  rw [lintegral_const_mul _ hm, lintegral_indicator measurableSet_sorted4]
  exact lintegral_sorted4_shape (groupPhiC0 κ c) (measurable_groupPhiC0 κ c)
    fun θ y => groupPhiC0_rot κ c θ y

/-- `W_C` is at most the integral of `φ`; the indicator of `Distinct6` drops out on a null set of
shapes. -/
theorem ofReal_WC_def_le {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) :
    ENNReal.ofReal (WC_def κ c) ≤ ∫⁻ v, groupPhiC κ c v := by
  rw [lintegral_groupPhiC]
  unfold WC_def
  rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ Real.pi / 2 by positivity)]
  gcongr
  have hf0 : ∀ p : Pt × Pt, ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r ^ 5 *
      chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := fun p r hr =>
    mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr) 5) (chi4C_nonneg κ c _))
      (Real.exp_pos _).le
  have hG0 : ∀ p : Pt × Pt, 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ 5 *
      chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := fun p =>
    setIntegral_nonneg measurableSet_Ioi (hf0 p)
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_WC_shape hκ hc)
    (Eventually.of_forall hG0)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_shapeD4,
    ae_restrict_of_ae ae_distinct6_shape] with p hp hd
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_WC_size hκ hc hp)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => hf0 p r hr)]
  refine le_of_eq (setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_)
  have hr0 : 0 < r := hr
  unfold groupPhiC0
  rw [Set.indicator_of_mem (show ![(0, 0), (r, 0), r • p.1, r • p.2] ∈
    {y : Fin 4 → Pt | Distinct6 y} from (distinct6_config4 hr0 p).mpr hd)]
  simp only [U4_config4 hr0]
  rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le 5), mul_assoc]

/-- **Lemma 5.13 and (5.8)**: `W_C` bounds the group terms of the claims per point. -/
theorem le_liminf_groupSumC_proved {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) :
    ENNReal.ofReal (WC_def κ c) ≤
      liminf (fun n => perPoint n fun x => groupSumC κ c (Dn x)) atTop := by
  refine (ofReal_WC_def_le hκ hc).trans ?_
  refine (le_liminf_tuples 3 (groupFC κ c) (groupFC_perm κ c) (groupFC_trans κ c)
    (measurable_groupFC κ c) (groupPhiC κ c) groupPhiC_le_liminf).trans ?_
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  unfold perPoint
  gcongr with x
  exact sum_groupFC_le κ c n x

end GroupCS4

end

end TSPConstantL2
