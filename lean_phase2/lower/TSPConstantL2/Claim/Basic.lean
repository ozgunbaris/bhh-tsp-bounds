/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Claim.Rank
import TSPConstantL2.Limit.Sample

/-!
# The claim term at finite `n`: a functional of ordered quadruples (Lemma 5.8, label C4)

The reduction of the claim sum to three marked points besides the point `u`, in the form of the
phase-1 degree term (`TSPConstant.WP_T7`, `Terms/Degree/Basic.lean`):

* `ClaimE d t`: the event `DegE` of the quadruple `t = (u, a, b, c)` (the three nearest points
  of `u` are `a, b, c`, with `c` the farthest) and the condition `QNT` (no ties at the points of
  the quadruple);
* `claimF`: half the claim `C(u)` on `ClaimE`; `sum_claimF_le`: at most two quadruples with first
  entry `u` satisfy `DegE`, so the sum over the quadruples is at most `claimSum`;
* `claimF_perm`, `claimF_trans`, `measurable_claimF`: the hypotheses of `le_liminf_tuples`;
* the layer cake in the level `s` (`C/2 = (1/4) ∫₀^∞ 1{s ≤ 2C} ds`), the conditional
  probabilities `claimP` at the marked points, their lower limit `claimLam` and the function
  `claimPhi` of `le_liminf_tuples` (`claimPhi_le_liminf`, Fatou's lemma in the level).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace ClaimS4

variable {n : ℕ}

/-- The condition of the claim functional at the quadruple `t`. -/
def ClaimE (d : Fin n → Fin n → ℝ) (t : Tuple 3 n) : Prop := WP_T7.DegE d t ∧ QNT d t

/-- The samples on which the quadruple `t` satisfies `ClaimE`. -/
def claimSet (n : ℕ) (t : Tuple 3 n) : Set (Fin n → Tor) := {x | ClaimE (Dn x) t}

/-- The claim of `t 0` in the sample. -/
def claimAt (κ c : ℝ) {n : ℕ} (x : Fin n → Tor) (u : Fin n) : ℝ :=
  (sampleNear (Dn x)).claimTerm (wPair κ c (Dn x)) u

/-- The functional of ordered quadruples for the claim term: half the claim of `t 0` on
`ClaimE`. -/
def claimF (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 3 n) : ℝ≥0∞ :=
  (claimSet n t).indicator (fun x => ENNReal.ofReal (claimAt κ c x (t 0) / 2)) x

theorem claimAt_nonneg (κ c : ℝ) (x : Fin n → Tor) (u : Fin n) : 0 ≤ claimAt κ c x u :=
  NearData.claimTerm_nonneg (excess_nonneg _ _) u

/-- **The sum over ordered quadruples is at most the claim sum**: for each point `u` at most two
quadruples `(u, a, b, c)` satisfy `DegE`, and then `u ∈ V_X`. -/
theorem sum_claimF_le (κ c : ℝ) (x : Fin n → Tor) :
    ∑ t : Tuple 3 n, claimF κ c n x t ≤ ENNReal.ofReal (claimSum κ c (Dn x)) := by
  classical
  set d := Dn x with hd
  set N := sampleNear d with hN
  set w := wPair κ c d with hw
  have key : ∀ u : Fin n, ∑ t ∈ Finset.univ.filter (fun t : Tuple 3 n => t 0 = u),
      claimF κ c n x t ≤ if u ∈ N.nearFull then ENNReal.ofReal (N.claimTerm w u) else 0 := by
    intro u
    set A := Finset.univ.filter (fun t : Tuple 3 n => t 0 = u ∧ ClaimE d t) with hA
    have hA' : ∑ t ∈ A, ENNReal.ofReal (N.claimTerm w u / 2) =
        ∑ t ∈ Finset.univ.filter (fun t : Tuple 3 n => t 0 = u),
          if ClaimE d t then ENNReal.ofReal (N.claimTerm w u / 2) else 0 := by
      rw [hA, ← Finset.filter_filter]
      exact Finset.sum_filter _ _
    have hsum : ∑ t ∈ Finset.univ.filter (fun t : Tuple 3 n => t 0 = u), claimF κ c n x t =
        ∑ t ∈ A, ENNReal.ofReal (N.claimTerm w u / 2) := by
      rw [hA']
      refine Finset.sum_congr rfl fun t ht => ?_
      have htu : t 0 = u := (Finset.mem_filter.mp ht).2
      unfold claimF
      by_cases h : ClaimE d t
      · rw [indicator_of_mem (show x ∈ claimSet n t from h), if_pos h, claimAt, htu]
      · rw [indicator_of_notMem (show x ∉ claimSet n t from h), if_neg h]
    rw [hsum]
    rcases A.eq_empty_or_nonempty with hA0 | ⟨t0, ht0⟩
    · rw [hA0, Finset.sum_empty]
      exact bot_le
    obtain ⟨ht0u, ht0E⟩ := (Finset.mem_filter.mp ht0).2
    have hnf : u ∈ N.nearFull := by
      rw [NearData.mem_nearFull, ← ht0u]
      change (nearest d 3 (t0 0)).card = 3
      rw [WP_T7.nearest_eq_of_degE ht0E.1, Finset.card_erase_of_mem
        (Finset.mem_map_of_mem t0 (Finset.mem_univ 0)), Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    rw [if_pos hnf]
    have hcard : A.card ≤ 2 := by
      set S := Finset.univ.filter (fun p => p ≠ u ∧ d u p < d u (t0 3)) with hS
      have hSsub : S ⊆ {t0 1, t0 2} := by
        intro p hp
        obtain ⟨hpu, hpl⟩ := (Finset.mem_filter.mp hp).2
        by_cases hm : p ∈ Finset.univ.map t0
        · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hm
          fin_cases a
          · exact absurd ht0u hpu
          · simp
          · simp
          · exact absurd hpl (lt_irrefl _)
        · have := ht0E.1.2.2 p hm
          rw [ht0u] at this
          linarith
      refine (Finset.card_le_card_of_injOn (fun t => t 1) (fun t ht => ?_) ?_).trans
        ((Finset.card_le_card hSsub).trans Finset.card_le_two)
      · obtain ⟨htu, htE⟩ := (Finset.mem_filter.mp ht).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← htu]; exact t.injective.ne (by decide)
        · have e := WP_T7.third_eq_of_degE htE.1
          have e0 := WP_T7.third_eq_of_degE ht0E.1
          rw [htu] at e
          rw [ht0u] at e0
          have := htE.1.1
          rw [htu] at this
          linarith
      · intro t ht t' ht' h
        obtain ⟨htu, htE⟩ := (Finset.mem_filter.mp ht).2
        obtain ⟨htu', htE'⟩ := (Finset.mem_filter.mp ht').2
        exact WP_T7.degE_inj htE.1 htE'.1 (htu.trans htu'.symm) h
    calc ∑ t ∈ A, ENNReal.ofReal (N.claimTerm w u / 2)
        = A.card * ENNReal.ofReal (N.claimTerm w u / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ENNReal.ofReal (N.claimTerm w u / 2) := by
          gcongr
          exact_mod_cast hcard
      _ = ENNReal.ofReal (N.claimTerm w u) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  rw [← Finset.sum_fiberwise Finset.univ (fun t : Tuple 3 n => t 0)]
  calc ∑ u, ∑ t ∈ Finset.univ.filter (fun t : Tuple 3 n => t 0 = u), claimF κ c n x t
      ≤ ∑ u, if u ∈ N.nearFull then ENNReal.ofReal (N.claimTerm w u) else 0 :=
        Finset.sum_le_sum fun u _ => key u
    _ = ∑ u ∈ N.nearFull, ENNReal.ofReal (N.claimTerm w u) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ENNReal.ofReal (claimSum κ c (Dn x)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun u _ =>
          NearData.claimTerm_nonneg (N := N) (w := w) (fun a b => excess_nonneg _ _ a b) u]
        rfl

theorem measurableSet_claimSet (n : ℕ) (t : Tuple 3 n) : MeasurableSet (claimSet n t) := by
  have hne : ∀ p q r s : Fin n, MeasurableSet {x : Fin n → Tor | Dn x p q ≠ Dn x r s} :=
    fun p q r s => (measurableSet_eq_fun (measurable_Dn_apply p q) (measurable_Dn_apply r s)).compl
  have hq : MeasurableSet {x : Fin n → Tor | QNT (Dn x) t} := by
    unfold QNT NoTieAt
    refine measurableSet_setOfPred.2 (Measurable.forall fun i => Measurable.forall fun j =>
      Measurable.imp measurable_const <| Measurable.forall fun r =>
        Measurable.imp measurable_const <| Measurable.imp measurable_const ?_)
    exact measurableSet_setOfPred.1 (hne _ _ _ _)
  exact (WP_T7.measurableSet_degSet n t).inter hq

theorem measurable_claimAt (κ c : ℝ) (u : Fin n) :
    Measurable fun x : Fin n → Tor => claimAt κ c x u :=
  (measurable_claimTerm κ c u).comp measurable_Dn

/-- `hmeas` of `le_liminf_tuples`. -/
theorem measurable_claimF (κ c : ℝ) (n : ℕ) (t : Tuple 3 n) :
    Measurable fun x => claimF κ c n x t :=
  ((measurable_claimAt κ c (t 0)).div_const 2).ennreal_ofReal.indicator
    (measurableSet_claimSet n t)

/-- `hperm` of `le_liminf_tuples`: relabelling the points moves the quadruple. -/
theorem claimF_perm (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n))
    (t : Tuple 3 n) : claimF κ c n (x ∘ σ) t = claimF κ c n x (t.trans σ.toEmbedding) := by
  have hmem : x ∘ σ ∈ claimSet n t ↔ x ∈ claimSet n (t.trans σ.toEmbedding) := by
    change ClaimE (fun a b => Dn x (σ a) (σ b)) t ↔ ClaimE (Dn x) (t.trans σ.toEmbedding)
    exact and_congr (degE_comp_perm' σ t) (QNT_comp_perm σ t)
  unfold claimF
  by_cases h : x ∘ σ ∈ claimSet n t
  · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h)]
    have h' : ClaimE (fun a b => Dn x (σ a) (σ b)) t := h
    have e := claimTerm_comp_perm κ c σ h'.1 h'.2
    unfold claimAt
    rw [Dn_comp_perm, e]
    rfl
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hmem.mpr h')]

/-- `htrans` of `le_liminf_tuples`: a common translation changes nothing. -/
theorem claimF_trans (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (a : Tor) (t : Tuple 3 n) :
    claimF κ c n (fun i => x i + a) t = claimF κ c n x t := by
  unfold claimF claimAt
  have hmem : (fun i => x i + a) ∈ claimSet n t ↔ x ∈ claimSet n t := by
    simp only [claimSet, mem_ofPred_eq, Dn_add_const]
  by_cases h : x ∈ claimSet n t
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h, Dn_add_const]
  · rw [indicator_of_notMem (fun h' => h (hmem.mp h')), indicator_of_notMem h]

/-! ### The level variable (layer cake) and the conditional probabilities -/

/-- The joint event of a sample and a level `s`: `ClaimE` and `s ≤ 2 C(t 0)`. -/
def claimEv (κ c : ℝ) (n : ℕ) (t : Tuple 3 n) : Set ((Fin n → Tor) × ℝ) :=
  {p | p.1 ∈ claimSet n t ∧ p.2 ≤ 2 * claimAt κ c p.1 (t 0)}

theorem measurableSet_claimEv (κ c : ℝ) (n : ℕ) (t : Tuple 3 n) :
    MeasurableSet (claimEv κ c n t) := by
  rw [show claimEv κ c n t = Prod.fst ⁻¹' claimSet n t ∩
    {p : (Fin n → Tor) × ℝ | p.2 ≤ 2 * claimAt κ c p.1 (t 0)} from rfl]
  exact (measurable_fst (measurableSet_claimSet n t)).inter
    (measurableSet_le measurable_snd (((measurable_claimAt κ c (t 0)).comp
      measurable_fst).const_mul _))

/-- **Layer cake in the level**: `C/2 = (1/4) ∫₀^∞ 1{s ≤ 2C} ds`. -/
theorem claimF_eq_lintegral (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 3 n) :
    claimF κ c n x t = ∫⁻ s in Ioi (0 : ℝ),
      (claimEv κ c n t).indicator (fun _ => ENNReal.ofReal (1 / 4)) (x, s) := by
  unfold claimF
  by_cases h : x ∈ claimSet n t
  · rw [indicator_of_mem h]
    have hfun : (fun s : ℝ => (claimEv κ c n t).indicator
        (fun _ => ENNReal.ofReal (1 / 4)) (x, s)) =
        (Iic (2 * claimAt κ c x (t 0))).indicator (fun _ => ENNReal.ofReal (1 / 4)) := by
      funext s
      simp only [indicator, claimEv, mem_ofPred_eq, h, true_and, mem_Iic]
    rw [hfun, lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ioi, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · rw [indicator_of_notMem h]
    symm
    refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun s => ?_)
    · exact (measurable_const.indicator (measurableSet_claimEv κ c n t)).comp
        (measurable_const.prodMk measurable_id)
    · exact indicator_of_notMem (fun (h' : (x, s) ∈ claimEv κ c n t) => h h'.1) _

/-- The conditional probability at the marked points `v` (with the origin) that the standard
quadruple of a sample of `3 + m + 1` points satisfies `ClaimE` and `s ≤ 2 C(o)`. -/
def claimP (κ c : ℝ) (m : ℕ) (v : Fin 3 → Pt) (s : ℝ) : ℝ≥0∞ :=
  torPi m {z | (marked (3 + m + 1) v z, s) ∈ claimEv κ c (3 + m + 1) (stdTuple 3 m)}

theorem measurable_claimP (κ c : ℝ) (m : ℕ) :
    Measurable fun p : (Fin 3 → Pt) × ℝ => claimP κ c m p.1 p.2 := by
  have hm : Measurable fun q : ((Fin 3 → Pt) × ℝ) × (Fin m → Tor) =>
      (marked (3 + m + 1) q.1.1 q.2, q.1.2) :=
    ((WP_P3.measurable_marked (3 + m + 1)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  exact measurable_measure_prodMk_left (hm (measurableSet_claimEv κ c _ _))

theorem measurable_claimP_level (κ c : ℝ) (m : ℕ) (v : Fin 3 → Pt) :
    Measurable fun s => claimP κ c m v s := by
  have hm : Measurable fun q : ℝ × (Fin m → Tor) => (marked (3 + m + 1) v q.2, q.1) :=
    ((WP_P3.measurable_marked (3 + m + 1)).comp
      ((measurable_const (a := v)).prodMk measurable_snd)).prodMk measurable_fst
  exact measurable_measure_prodMk_left (hm (measurableSet_claimEv κ c _ _))

/-- The conditional expectation of `claimF` at the marked points. -/
theorem condInt_claimF_eq (κ c : ℝ) (m : ℕ) (v : Fin 3 → Pt) :
    ∫⁻ z, claimF κ c (3 + m + 1) (marked (3 + m + 1) v z) (stdTuple 3 m) ∂torPi m =
      ENNReal.ofReal (1 / 4) * ∫⁻ s in Ioi (0 : ℝ), claimP κ c m v s := by
  have hmeas : Measurable fun q : (Fin m → Tor) × ℝ =>
      (claimEv κ c (3 + m + 1) (stdTuple 3 m)).indicator
        (fun _ => ENNReal.ofReal (1 / 4)) (marked (3 + m + 1) v q.1, q.2) :=
    (measurable_const.indicator (measurableSet_claimEv κ c _ _)).comp
      (((WP_T7.measurable_marked_left m v).comp measurable_fst).prodMk measurable_snd)
  simp_rw [claimF_eq_lintegral]
  rw [lintegral_lintegral_swap hmeas.aemeasurable, ← lintegral_const_mul _
    (measurable_claimP_level κ c m v)]
  refine lintegral_congr fun s => ?_
  have hs : MeasurableSet {z : Fin m → Tor |
      (marked (3 + m + 1) v z, s) ∈ claimEv κ c (3 + m + 1) (stdTuple 3 m)} :=
    ((WP_T7.measurable_marked_left m v).prodMk measurable_const) (measurableSet_claimEv κ c _ _)
  unfold claimP
  rw [← lintegral_indicator_const hs]
  rfl

/-- The lower limit of the conditional probabilities: the function `Φ` of
`le_lintegral_farLast3_level`. -/
def claimLam (κ c : ℝ) (v : Fin 3 → Pt) (s : ℝ) : ℝ≥0∞ :=
  liminf (fun m => claimP κ c m v s) atTop

theorem measurable_claimLam (κ c : ℝ) : Measurable (Function.uncurry (claimLam κ c)) :=
  Measurable.liminf fun m => measurable_claimP κ c m

/-- The function `φ` of `le_liminf_tuples` for the claim term. -/
def claimPhi (κ c : ℝ) (v : Fin 3 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 4) * ∫⁻ s in Ioi (0 : ℝ), claimLam κ c v s

/-- `hφ` of `le_liminf_tuples` for `φ = claimPhi` (Fatou's lemma in the level). -/
theorem claimPhi_le_liminf (κ c : ℝ) (v : Fin 3 → Pt) :
    claimPhi κ c v ≤ liminf (fun m : ℕ =>
      ∫⁻ z, claimF κ c (3 + m + 1) (marked (3 + m + 1) v z) (stdTuple 3 m) ∂torPi m) atTop := by
  simp_rw [condInt_claimF_eq]
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  unfold claimPhi claimLam
  gcongr
  exact lintegral_liminf_le fun m => measurable_claimP_level κ c m v

end ClaimS4

end

end TSPConstantL2
