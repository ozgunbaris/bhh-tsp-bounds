/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.SampleExt
import TSPConstant.Prob.Marked

/-!
# The degree terms at finite `n`: a functional of ordered quadruples

Helper module of `Terms/Degree` (package WP-T7), for the reduction (8.18) of the proof of
Proposition 8.30 (`prop:Mformula`) to three marked points besides the point `u`
(`arch_probability.md` Section 5.8, `paper_prob.md` Section 2.8):

* `DegE d t`: the event `E(a, b, c)` of the ordered quadruple `t = (u, a, b, c)`: `a` and `b` are
  strictly nearer to `u` than `c`, and every other point is strictly farther than `c`; then the
  three nearest points of `u` are `a, b, c` (`nearest_eq_of_strict`);
* `degV w t`: the degree term (Definition 8.25) computed from the six pairs of the quadruple;
  on `DegE` it is at most the degree term of `u` (`degV_le_degTerm`);
* `degF`: half of `degV` on the event; `sum_degF_le`: at most two quadruples with first entry `u`
  satisfy the event, so the sum over the quadruples is at most `degSum`;
* `degF_perm`, `degF_trans`, `measurable_degF`: the hypotheses of `le_liminf_tuples` with `k = 3`;
* the layer cake in the level `s` (`E[M] = (1/2) ∫ P(2M ≥ s) ds`, proof of Proposition 8.30) and
  the conditional probabilities `degP` at the marked points, with their lower limit `degLam` and
  the function `degPhi` of `le_liminf_tuples` (`degPhi_le_liminf`, Fatou's lemma in the level).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T7

variable {n : ℕ}

/-! ### The event `E(a, b, c)` and the degree term of a quadruple -/

/-- The event `E(a, b, c)` of the proof of Proposition 8.30 for `t = (u, a, b, c)`. -/
def DegE (d : Fin n → Fin n → ℝ) (t : Tuple 3 n) : Prop :=
  d (t 0) (t 1) < d (t 0) (t 3) ∧ d (t 0) (t 2) < d (t 0) (t 3) ∧
    ∀ q, q ∉ Finset.univ.map t → d (t 0) (t 3) < d (t 0) q

/-- `w(u, t i) - w(t i, t j)` for the quadruple `t` with `u = t 0`. -/
def pairDiff (w : Fin n → Fin n → ℝ) (t : Tuple 3 n) (i j : Fin 4) : ℝ :=
  w (t 0) (t i) - w (t i) (t j)

/-- The smallest of the six differences of Definition 8.25 for the points `t 1, t 2, t 3`. -/
def minSix (w : Fin n → Fin n → ℝ) (t : Tuple 3 n) : ℝ :=
  min (min (min (pairDiff w t 1 2) (pairDiff w t 1 3))
    (min (pairDiff w t 2 1) (pairDiff w t 2 3))) (min (pairDiff w t 3 1) (pairDiff w t 3 2))

/-- The degree term (Definition 8.25) of `t 0` computed with the points `t 1, t 2, t 3`. -/
def degV (w : Fin n → Fin n → ℝ) (t : Tuple 3 n) : ℝ := (1 / 2) * max (minSix w t) 0

theorem minSix_le (w : Fin n → Fin n → ℝ) (t : Tuple 3 n) {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) : minSix w t ≤ pairDiff w t a b := by
  unfold minSix
  fin_cases a <;> fin_cases b <;> simp_all

theorem le_minSix (w : Fin n → Fin n → ℝ) (t : Tuple 3 n) {s : ℝ}
    (h : ∀ i j : Fin 3, i ≠ j → s ≤ pairDiff w t i.succ j.succ) : s ≤ minSix w t :=
  le_min (le_min (le_min (h 0 1 (by decide)) (h 0 2 (by decide)))
    (le_min (h 1 0 (by decide)) (h 1 2 (by decide))))
    (le_min (h 2 0 (by decide)) (h 2 1 (by decide)))

/-- The level bound of Lemma 8.27(b) at the quadruple: `s ≤ 2 degV` when `s` is at most each of
the six differences. -/
theorem le_two_mul_degV (w : Fin n → Fin n → ℝ) (t : Tuple 3 n) {s : ℝ}
    (h : ∀ i j : Fin 3, i ≠ j → s ≤ pairDiff w t i.succ j.succ) : s ≤ 2 * degV w t := by
  have := le_minSix w t h
  unfold degV
  have := le_max_left (minSix w t) 0
  linarith

theorem degV_nonneg (w : Fin n → Fin n → ℝ) (t : Tuple 3 n) : 0 ≤ degV w t := by
  unfold degV
  have := le_max_right (minSix w t) 0
  linarith

/-- On `DegE` the three nearest points of `t 0` are `t 1, t 2, t 3`. -/
theorem nearest_eq_of_degE {d : Fin n → Fin n → ℝ} {t : Tuple 3 n} (ht : DegE d t) :
    nearest d 3 (t 0) = (Finset.univ.map t).erase (t 0) := by
  classical
  obtain ⟨h1, h2, h3⟩ := ht
  refine nearest_eq_of_strict (Finset.notMem_erase _ _) ?_ ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_map_of_mem t (Finset.mem_univ 0)), Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
  · intro p hp q hq hqx
    obtain ⟨hp0, hpm⟩ := Finset.mem_erase.mp hp
    have hqm : q ∉ Finset.univ.map t := fun h => hq (Finset.mem_erase.mpr ⟨hqx, h⟩)
    have hlt := h3 q hqm
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hpm
    fin_cases a
    · exact absurd rfl hp0
    · exact h1.trans hlt
    · exact h2.trans hlt
    · exact hlt

/-- On `DegE` the third smallest distance at `t 0` is the distance to `t 3`. -/
theorem third_eq_of_degE {d : Fin n → Fin n → ℝ} {t : Tuple 3 n} (ht : DegE d t) :
    third d (t 0) = d (t 0) (t 3) := by
  have hnear := nearest_eq_of_degE ht
  have h3 : t 3 ∈ nearest d 3 (t 0) := by
    rw [hnear]
    exact Finset.mem_erase.mpr ⟨t.injective.ne (by decide),
      Finset.mem_map_of_mem t (Finset.mem_univ 3)⟩
  refine le_antisymm ?_ (le_kth h3)
  rw [← kth_three]
  refine kth_le_of_forall ⟨_, h3⟩ fun p hp => ?_
  rw [hnear] at hp
  obtain ⟨hp0, hpm⟩ := Finset.mem_erase.mp hp
  obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hpm
  obtain ⟨h1, h2, -⟩ := ht
  fin_cases a
  · exact absurd rfl hp0
  · exact h1.le
  · exact h2.le
  · exact le_rfl

/-- On `DegE` the degree term of the quadruple is at most the degree term of `t 0`. -/
theorem degV_le_degTerm {d : Fin n → Fin n → ℝ} {t : Tuple 3 n} (ht : DegE d t)
    (w : Fin n → Fin n → ℝ) : degV w t ≤ (sampleNear d).degTerm w (t 0) := by
  classical
  have hn3 : (sampleNear d).n3 (t 0) = (Finset.univ.map t).erase (t 0) := nearest_eq_of_degE ht
  have hmem : ∀ a : Fin 4, a ≠ 0 → t a ∈ (Finset.univ.map t).erase (t 0) := fun a ha =>
    Finset.mem_erase.mpr ⟨t.injective.ne ha, Finset.mem_map_of_mem t (Finset.mem_univ a)⟩
  have hne : ((sampleNear d).n3 (t 0)).offDiag.Nonempty := by
    refine ⟨(t 1, t 2), Finset.mem_offDiag.mpr ⟨?_, ?_, t.injective.ne (by decide)⟩⟩
    · rw [hn3]; exact hmem 1 (by decide)
    · rw [hn3]; exact hmem 2 (by decide)
  have hmin : minSix w t ≤ minOn ((sampleNear d).n3 (t 0)).offDiag
      (fun p => w (t 0) p.1 - w p.1 p.2) := by
    unfold minOn
    simp only [hne, ↓reduceDIte]
    refine (Finset.le_inf'_iff hne _).mpr fun p hp => ?_
    obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hp
    rw [hn3] at hp1 hp2
    obtain ⟨hp1', hp1m⟩ := Finset.mem_erase.mp hp1
    obtain ⟨hp2', hp2m⟩ := Finset.mem_erase.mp hp2
    obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hp1m
    obtain ⟨b, -, hb⟩ := Finset.mem_map.mp hp2m
    have ha0 : a ≠ 0 := by rintro rfl; exact hp1' ha.symm
    have hb0 : b ≠ 0 := by rintro rfl; exact hp2' hb.symm
    have hab : a ≠ b := by rintro rfl; exact hp12 (ha.symm.trans hb)
    have := minSix_le w t ha0 hb0 hab
    unfold pairDiff at this
    rw [ha, hb] at this
    exact this
  unfold degV NearData.degTerm
  have := max_le_max_right 0 hmin
  linarith

/-- Two quadruples on `DegE` with the same first two entries are equal. -/
theorem degE_inj {d : Fin n → Fin n → ℝ} {t t' : Tuple 3 n} (ht : DegE d t) (ht' : DegE d t')
    (h0 : t 0 = t' 0) (h1 : t 1 = t' 1) : t = t' := by
  classical
  have e3 := third_eq_of_degE ht
  have e3' := third_eq_of_degE ht'
  rw [← h0] at e3'
  obtain ⟨a1, a2, a3⟩ := ht
  obtain ⟨b1, b2, b3⟩ := ht'
  rw [← h0] at b1 b2 b3
  have hq3 : t' 3 = t 3 := by
    by_cases hm : t' 3 ∈ Finset.univ.map t
    · obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hm
      fin_cases a
      · exact absurd (h0.symm.trans ha) (t'.injective.ne (by decide))
      · exact absurd (h1.symm.trans ha) (t'.injective.ne (by decide))
      · have : d (t 0) (t 2) = d (t 0) (t 3) := by
          rw [show t 2 = t' 3 from ha]; linarith
        linarith
      · exact ha.symm
    · have := a3 _ hm
      linarith
  have hq2 : t' 2 = t 2 := by
    by_cases hm : t' 2 ∈ Finset.univ.map t
    · obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hm
      fin_cases a
      · exact absurd (h0.symm.trans ha) (t'.injective.ne (by decide))
      · exact absurd (h1.symm.trans ha) (t'.injective.ne (by decide))
      · exact ha.symm
      · exact absurd (hq3.trans ha) (t'.injective.ne (by decide))
    · have := a3 _ hm
      rw [hq3] at b2
      linarith
  ext i
  fin_cases i
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · exact congrArg Fin.val hq2.symm
  · exact congrArg Fin.val hq3.symm

/-! ### The functional of ordered quadruples -/

/-- The samples on which the quadruple `t` satisfies `E(a, b, c)`. -/
def degSet (n : ℕ) (t : Tuple 3 n) : Set (Fin n → Tor) := {x | DegE (Dn x) t}

/-- The functional of ordered quadruples for the degree term: half the degree term of `t 0` on the
event `E(t 1, t 2, t 3)` (the factor `1/2` of (8.18)). -/
def degF (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 3 n) : ℝ≥0∞ :=
  (degSet n t).indicator (fun x => ENNReal.ofReal (degV (wPair κ c (Dn x)) t / 2)) x

/-- **The sum over ordered quadruples is at most the sum of the degree terms**: for each point
`u` at most two quadruples `(u, a, b, c)` satisfy `E(a, b, c)`, and then `u ∈ V_X`. -/
theorem sum_degF_le (κ c : ℝ) (x : Fin n → Tor) :
    ∑ t : Tuple 3 n, degF κ c n x t ≤ ENNReal.ofReal (degSum κ c (Dn x)) := by
  classical
  set d := Dn x with hd
  set N := sampleNear d with hN
  set w := wPair κ c d with hw
  have key : ∀ u : Fin n, ∑ t ∈ Finset.univ.filter (fun t : Tuple 3 n => t 0 = u),
      degF κ c n x t ≤ if u ∈ N.nearFull then ENNReal.ofReal (N.degTerm w u) else 0 := by
    intro u
    set A := Finset.univ.filter (fun t : Tuple 3 n => t 0 = u ∧ DegE d t) with hA
    have hA' : ∑ t ∈ A, ENNReal.ofReal (degV w t / 2) =
        ∑ t ∈ Finset.univ.filter (fun t : Tuple 3 n => t 0 = u),
          if DegE d t then ENNReal.ofReal (degV w t / 2) else 0 := by
      rw [hA, ← Finset.filter_filter]
      exact Finset.sum_filter _ _
    have hsum : ∑ t ∈ Finset.univ.filter (fun t : Tuple 3 n => t 0 = u), degF κ c n x t =
        ∑ t ∈ A, ENNReal.ofReal (degV w t / 2) := by
      rw [hA']
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold degF
      by_cases h : DegE d t
      · rw [indicator_of_mem (show x ∈ degSet n t from h),
          ite_eq_left_iff.mpr fun h' => absurd h h']
      · rw [indicator_of_notMem (show x ∉ degSet n t from h),
          ite_eq_right_iff.mpr fun h' => absurd h' h]
    rw [hsum]
    rcases A.eq_empty_or_nonempty with hA0 | ⟨t0, ht0⟩
    · rw [hA0, Finset.sum_empty]
      exact bot_le
    obtain ⟨ht0u, ht0E⟩ := (Finset.mem_filter.mp ht0).2
    have hnf : u ∈ N.nearFull := by
      rw [NearData.mem_nearFull, ← ht0u]
      change (nearest d 3 (t0 0)).card = 3
      rw [nearest_eq_of_degE ht0E, Finset.card_erase_of_mem
        (Finset.mem_map_of_mem t0 (Finset.mem_univ 0)), Finset.card_map, Finset.card_univ,
        Fintype.card_fin]
    rw [ite_eq_left_iff.mpr fun h' => absurd hnf h']
    have hle : ∀ t ∈ A, ENNReal.ofReal (degV w t / 2) ≤ ENNReal.ofReal (N.degTerm w u / 2) := by
      intro t ht
      obtain ⟨htu, htE⟩ := (Finset.mem_filter.mp ht).2
      refine ENNReal.ofReal_le_ofReal ?_
      have := degV_le_degTerm htE w
      rw [htu] at this
      linarith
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
        · have := ht0E.2.2 p hm
          rw [ht0u] at this
          linarith
      refine (Finset.card_le_card_of_injOn (fun t => t 1) (fun t ht => ?_) ?_).trans
        ((Finset.card_le_card hSsub).trans Finset.card_le_two)
      · obtain ⟨htu, htE⟩ := (Finset.mem_filter.mp ht).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← htu]; exact t.injective.ne (by decide)
        · have e := third_eq_of_degE htE
          have e0 := third_eq_of_degE ht0E
          rw [htu] at e
          rw [ht0u] at e0
          have := htE.1
          rw [htu] at this
          linarith
      · intro t ht t' ht' h
        obtain ⟨htu, htE⟩ := (Finset.mem_filter.mp ht).2
        obtain ⟨htu', htE'⟩ := (Finset.mem_filter.mp ht').2
        exact degE_inj htE htE' (htu.trans htu'.symm) h
    calc ∑ t ∈ A, ENNReal.ofReal (degV w t / 2)
        ≤ ∑ _t ∈ A, ENNReal.ofReal (N.degTerm w u / 2) := Finset.sum_le_sum hle
      _ = A.card * ENNReal.ofReal (N.degTerm w u / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ENNReal.ofReal (N.degTerm w u / 2) := by
        gcongr
        exact_mod_cast hcard
      _ = ENNReal.ofReal (N.degTerm w u) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  rw [← Finset.sum_fiberwise Finset.univ (fun t : Tuple 3 n => t 0)]
  calc ∑ u, ∑ t ∈ Finset.univ.filter (fun t : Tuple 3 n => t 0 = u), degF κ c n x t
      ≤ ∑ u, if u ∈ N.nearFull then ENNReal.ofReal (N.degTerm w u) else 0 :=
        Finset.sum_le_sum fun u _ => key u
    _ = ∑ u ∈ N.nearFull, ENNReal.ofReal (N.degTerm w u) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ENNReal.ofReal (degSum κ c (Dn x)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun u _ => NearData.degTerm_nonneg w u]
        rfl

theorem measurableSet_degSet (n : ℕ) (t : Tuple 3 n) : MeasurableSet (degSet n t) := by
  classical
  have hq : MeasurableSet {x : Fin n → Tor | ∀ q, q ∉ Finset.univ.map t →
      Dn x (t 0) (t 3) < Dn x (t 0) q} := by
    rw [show {x : Fin n → Tor | ∀ q, q ∉ Finset.univ.map t → Dn x (t 0) (t 3) < Dn x (t 0) q} =
      ⋂ q, {x | q ∉ Finset.univ.map t → Dn x (t 0) (t 3) < Dn x (t 0) q} by ext; simp]
    refine MeasurableSet.iInter fun q => ?_
    by_cases hm : q ∈ Finset.univ.map t
    · simp [hm]
    · simp only [hm, not_false_eq_true, forall_const]
      exact measurableSet_lt (measurable_Dn_apply _ _) (measurable_Dn_apply _ _)
  rw [show degSet n t = {x | Dn x (t 0) (t 1) < Dn x (t 0) (t 3)} ∩
    ({x | Dn x (t 0) (t 2) < Dn x (t 0) (t 3)} ∩ {x : Fin n → Tor | ∀ q, q ∉ Finset.univ.map t →
      Dn x (t 0) (t 3) < Dn x (t 0) q}) from rfl]
  exact (measurableSet_lt (measurable_Dn_apply _ _) (measurable_Dn_apply _ _)).inter
    ((measurableSet_lt (measurable_Dn_apply _ _) (measurable_Dn_apply _ _)).inter hq)

theorem measurable_degV (κ c : ℝ) (n : ℕ) (t : Tuple 3 n) :
    Measurable fun x : Fin n → Tor => degV (wPair κ c (Dn x)) t := by
  have hp : ∀ i j : Fin 4, Measurable fun x : Fin n → Tor => pairDiff (wPair κ c (Dn x)) t i j :=
    fun i j => (measurable_wPair_Dn κ c _ _).sub (measurable_wPair_Dn κ c _ _)
  unfold degV minSix
  exact ((((hp 1 2).min (hp 1 3)).min ((hp 2 1).min (hp 2 3))).min
    ((hp 3 1).min (hp 3 2))).max measurable_const |>.const_mul _

/-- `hmeas` of `le_liminf_tuples`. -/
theorem measurable_degF (κ c : ℝ) (n : ℕ) (t : Tuple 3 n) :
    Measurable fun x => degF κ c n x t :=
  ((measurable_degV κ c n t).div_const 2).ennreal_ofReal.indicator (measurableSet_degSet n t)

theorem degE_comp_perm (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple 3 n) :
    DegE (Dn (x ∘ σ)) t ↔ DegE (Dn x) (t.trans σ.toEmbedding) := by
  unfold DegE
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h q hq => ?_, fun h q hq => ?_⟩)
  · have hq' : σ.symm q ∉ Finset.univ.map t := by
      intro hm
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hm
      exact hq (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, by
        change σ (t a) = q
        rw [ha, Equiv.apply_symm_apply]⟩)
    have := h _ hq'
    simpa [Dn_comp_perm] using this
  · have hq' : σ q ∉ Finset.univ.map (t.trans σ.toEmbedding) := by
      intro hm
      obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hm
      exact hq (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, σ.injective ha⟩)
    exact h _ hq'

/-- `hperm` of `le_liminf_tuples`: relabelling the points moves the quadruple. -/
theorem degF_perm (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n))
    (t : Tuple 3 n) : degF κ c n (x ∘ σ) t = degF κ c n x (t.trans σ.toEmbedding) := by
  have hV : degV (wPair κ c (Dn (x ∘ σ))) t = degV (wPair κ c (Dn x)) (t.trans σ.toEmbedding) := by
    simp only [degV, minSix, pairDiff, wPair_Dn_comp_perm]
    rfl
  have hmem : x ∘ σ ∈ degSet n t ↔ x ∈ degSet n (t.trans σ.toEmbedding) :=
    degE_comp_perm x σ t
  unfold degF
  by_cases h : x ∘ σ ∈ degSet n t
  · rw [indicator_of_mem h, indicator_of_mem (hmem.mp h), hV]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hmem.mpr h')]

/-- `htrans` of `le_liminf_tuples`: a common translation changes nothing. -/
theorem degF_trans (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (a : Tor) (t : Tuple 3 n) :
    degF κ c n (fun i => x i + a) t = degF κ c n x t := by
  unfold degF
  have hmem : (fun i => x i + a) ∈ degSet n t ↔ x ∈ degSet n t := by
    simp only [degSet, mem_ofPred_eq, Dn_add_const]
  by_cases h : x ∈ degSet n t
  · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h, Dn_add_const]
  · rw [indicator_of_notMem (fun h' => h (hmem.mp h')), indicator_of_notMem h]

/-! ### The level variable (layer cake) and the conditional probabilities -/

/-- The joint event of a sample and a level `s`: `E(t 1, t 2, t 3)` and `s ≤ 2 M(t 0)`. -/
def degEv (κ c : ℝ) (n : ℕ) (t : Tuple 3 n) : Set ((Fin n → Tor) × ℝ) :=
  {p | p.1 ∈ degSet n t ∧ p.2 ≤ 2 * degV (wPair κ c (Dn p.1)) t}

theorem measurableSet_degEv (κ c : ℝ) (n : ℕ) (t : Tuple 3 n) :
    MeasurableSet (degEv κ c n t) := by
  rw [show degEv κ c n t = Prod.fst ⁻¹' degSet n t ∩
    {p : (Fin n → Tor) × ℝ | p.2 ≤ 2 * degV (wPair κ c (Dn p.1)) t} from rfl]
  exact (measurable_fst (measurableSet_degSet n t)).inter
    (measurableSet_le measurable_snd (((measurable_degV κ c n t).comp measurable_fst).const_mul _))

/-- **Layer cake in the level** (proof of Proposition 8.30): `M/2 = (1/4) ∫₀^∞ 1{s ≤ 2M} ds`. -/
theorem degF_eq_lintegral (κ c : ℝ) (n : ℕ) (x : Fin n → Tor) (t : Tuple 3 n) :
    degF κ c n x t = ∫⁻ s in Ioi (0 : ℝ),
      (degEv κ c n t).indicator (fun _ => ENNReal.ofReal (1 / 4)) (x, s) := by
  unfold degF
  by_cases h : x ∈ degSet n t
  · rw [indicator_of_mem h]
    have hfun : (fun s : ℝ => (degEv κ c n t).indicator
        (fun _ => ENNReal.ofReal (1 / 4)) (x, s)) =
        (Iic (2 * degV (wPair κ c (Dn x)) t)).indicator (fun _ => ENNReal.ofReal (1 / 4)) := by
      funext s
      simp only [indicator, degEv, mem_ofPred_eq, h, true_and, mem_Iic]
    rw [hfun, lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
      Iic_inter_Ioi, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  · rw [indicator_of_notMem h]
    symm
    refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun s => ?_)
    · exact (measurable_const.indicator (measurableSet_degEv κ c n t)).comp
        (measurable_const.prodMk measurable_id)
    · exact indicator_of_notMem (fun (h' : (x, s) ∈ degEv κ c n t) => h h'.1) _

/-- The conditional probability at the marked points `v` (with the origin) that the standard
quadruple of a sample of `3 + m + 1` points satisfies `E` and `s ≤ 2 M(o)`. -/
def degP (κ c : ℝ) (m : ℕ) (v : Fin 3 → Pt) (s : ℝ) : ℝ≥0∞ :=
  torPi m {z | (marked (3 + m + 1) v z, s) ∈ degEv κ c (3 + m + 1) (stdTuple 3 m)}

theorem measurable_degP (κ c : ℝ) (m : ℕ) :
    Measurable fun p : (Fin 3 → Pt) × ℝ => degP κ c m p.1 p.2 := by
  have hm : Measurable fun q : ((Fin 3 → Pt) × ℝ) × (Fin m → Tor) =>
      (marked (3 + m + 1) q.1.1 q.2, q.1.2) :=
    ((WP_P3.measurable_marked (3 + m + 1)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  exact measurable_measure_prodMk_left (hm (measurableSet_degEv κ c _ _))

theorem measurable_degP_level (κ c : ℝ) (m : ℕ) (v : Fin 3 → Pt) :
    Measurable fun s => degP κ c m v s := by
  have hm : Measurable fun q : ℝ × (Fin m → Tor) => (marked (3 + m + 1) v q.2, q.1) :=
    ((WP_P3.measurable_marked (3 + m + 1)).comp
      ((measurable_const (a := v)).prodMk measurable_snd)).prodMk measurable_fst
  exact measurable_measure_prodMk_left (hm (measurableSet_degEv κ c _ _))

theorem measurable_marked_left (m : ℕ) (v : Fin 3 → Pt) :
    Measurable fun z : Fin m → Tor => marked (3 + m + 1) v z :=
  (WP_P3.measurable_marked (3 + m + 1)).comp (measurable_const.prodMk measurable_id)

/-- The conditional expectation of `degF` at the marked points. -/
theorem condInt_degF_eq (κ c : ℝ) (m : ℕ) (v : Fin 3 → Pt) :
    ∫⁻ z, degF κ c (3 + m + 1) (marked (3 + m + 1) v z) (stdTuple 3 m) ∂torPi m =
      ENNReal.ofReal (1 / 4) * ∫⁻ s in Ioi (0 : ℝ), degP κ c m v s := by
  have hmeas : Measurable fun q : (Fin m → Tor) × ℝ =>
      (degEv κ c (3 + m + 1) (stdTuple 3 m)).indicator
        (fun _ => ENNReal.ofReal (1 / 4)) (marked (3 + m + 1) v q.1, q.2) :=
    (measurable_const.indicator (measurableSet_degEv κ c _ _)).comp
      (((measurable_marked_left m v).comp measurable_fst).prodMk measurable_snd)
  simp_rw [degF_eq_lintegral]
  rw [lintegral_lintegral_swap hmeas.aemeasurable, ← lintegral_const_mul _
    (measurable_degP_level κ c m v)]
  refine lintegral_congr fun s => ?_
  have hs : MeasurableSet {z : Fin m → Tor |
      (marked (3 + m + 1) v z, s) ∈ degEv κ c (3 + m + 1) (stdTuple 3 m)} :=
    ((measurable_marked_left m v).prodMk measurable_const) (measurableSet_degEv κ c _ _)
  unfold degP
  rw [← lintegral_indicator_const hs]
  rfl

/-- The lower limit of the conditional probabilities: the function `Φ` of
`le_lintegral_farLast3_level`. -/
def degLam (κ c : ℝ) (v : Fin 3 → Pt) (s : ℝ) : ℝ≥0∞ :=
  liminf (fun m => degP κ c m v s) atTop

theorem measurable_degLam (κ c : ℝ) : Measurable (Function.uncurry (degLam κ c)) :=
  Measurable.liminf fun m => measurable_degP κ c m

/-- The function `φ` of `le_liminf_tuples` for the degree term. -/
def degPhi (κ c : ℝ) (v : Fin 3 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 4) * ∫⁻ s in Ioi (0 : ℝ), degLam κ c v s

/-- `hφ` of `le_liminf_tuples` for `φ = degPhi` (Fatou's lemma in the level). -/
theorem degPhi_le_liminf (κ c : ℝ) (v : Fin 3 → Pt) :
    degPhi κ c v ≤ liminf (fun m : ℕ =>
      ∫⁻ z, degF κ c (3 + m + 1) (marked (3 + m + 1) v z) (stdTuple 3 m) ∂torPi m) atTop := by
  simp_rw [condInt_degF_eq]
  rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  unfold degPhi degLam
  gcongr
  exact lintegral_liminf_le fun m => measurable_degP_level κ c m v

end WP_T7

end

end TSPConstant
