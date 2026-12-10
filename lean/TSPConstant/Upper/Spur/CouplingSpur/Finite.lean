/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.CouplingSpur.Walk

/-!
# The coupling with spurs for fixed parameters (Section 9.8, Theorem 9.11)

Owned by WP-U6d (item 5 of WP-U6a's remaining work; `lean_work/wp/WP-U6s.md`, Section 5,
items 1 to 3 and 6). For `M ≥ 2` strips of height `h` (window `T = M h`), the Poisson mixture
of mean `T²` of the expected tour lengths equals the mean over `M` independent infinite strips of
the shortest tour through their arrivals (WP-U6a's `tsum_poissonProb_lintegral_eq`). The tour is
at most the closed walk with doubled edges of `tourLength_le_walk`: the interior strips use the
paths with spurs of Proposition 9.16 (`StripSpurBound.path`), the two boundary strips the paths
through their arrivals in order.

* `stripCost`, `back`, `costBound`: the cost of a strip in strip units, the distance from the
  right end of the window to the first of the last `w` arrivals, and a measurable bound of the
  cost in `ℝ≥0∞`.
* `tourLength_le_cost`: the pointwise bound of the tour (Section 5, items 2 and 3).
* `finite_bound`: the bound of `P(Poisson(T²) ∈ [n, R]) E L_n` by the expected costs, given a
  bound `Sb` of the expected cost of an interior strip with spurs (Step 6) and a bound `Dbd` of the
  expected distance `back` (Step 5).

All declarations are in the namespace `TSPConstant.WP_U6d`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6d

noncomputable section

open BHHBounds (Pt euclidDist)
open BHHBounds.Upper (poissonProb poissonProb_nonneg)
open WP_U6a (iStrip iPoint iWinEvent iMulti)
open WP_U6s (StripSample StripGood Tri TriGood nbrPt triStrip StripSpurBound)

/-! ## Helpers -/

theorem measurable_comp_nArr {α : Type*} [MeasurableSpace α] (T : ℝ) {f : α → StripSample}
    (hf : Measurable f) {F : ℕ → α → ℝ≥0∞} (hF : ∀ k, Measurable (F k)) :
    Measurable fun x => F (nArr T (f x)) x := by
  have h : Measurable fun q : α × ℕ => F q.2 q.1 :=
    measurable_from_prod_countable_left fun k => hF k
  exact h.comp (measurable_id.prodMk ((measurable_nArr T).comp hf))

theorem ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

theorem ofReal_div_eq {x T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal (x / T) = ENNReal.ofReal (1 / T) * ENNReal.ofReal x := by
  rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]

theorem list_sum_map_div (l : List ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (l.map fun u => f u / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, add_div]

/-- Almost every sample of `M` strips has good strips, each in the window event of its own number
of arrivals. -/
theorem ae_multi_good (G : StripGrid) (M : ℕ) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂(iMulti G M), ∀ s, StripGood G (ω s) ∧ ω s ∈ iWinEvent T (nArr T (ω s)) := by
  refine ae_all_iff.mpr fun s => ?_
  have hev := measurePreserving_eval (fun _ : Fin M => iStrip G) s
  filter_upwards [hev.quasiMeasurePreserving.ae (WP_U6s.ae_stripGood G),
    hev.quasiMeasurePreserving.ae (ae_mem_win G hT)] with ω h1 h2
  exact ⟨h1, h2⟩

/-! ## The cost of a strip -/

/-- The distance from the right end `T` of the window to the first of the last `w` arrivals (to
the vertex `0` if there are fewer). -/
def back (T : ℝ) (w : ℕ) (p : StripSample) : ℝ := T - (iPoint p (nArr T p + 1 - w)).1

theorem measurable_back (T : ℝ) (w : ℕ) :
    Measurable fun p : StripSample => ENNReal.ofReal (back T w p) :=
  measurable_comp_nArr T measurable_id
    (F := fun k p => ENNReal.ofReal (T - (iPoint p (k + 1 - w)).1))
    fun _ => ENNReal.measurable_ofReal.comp
      (measurable_const.sub (WP_U6a.continuous_iPoint _).fst.measurable)

theorem nbhd_fst {M : ℕ} (s : Fin M) (ω : Fin M → StripSample) : (nbhd s ω).1 = ω s := rfl

/-- The cost of the steps of the rule with spurs up to the arrivals of the middle strip in the
window `(0, T]` (Step 6 of the proof of Proposition 9.16). -/
def sumLen (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) (T : ℝ) (ω : Tri) : ℝ :=
  ∑ n ∈ range (nArr T ω.1 + 1 - Q.w), B.len ω n

/-- The cost of strip `s` of `M` strips in strip units: for an interior strip the cost of the
rule with spurs up to its arrivals plus the completion bound of `StripSpurBound.path`, for the
two boundary strips the bound `T + N h` of the path through the arrivals in order. -/
def stripCost (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) (M : ℕ) (s : Fin M)
    (ω : Fin M → StripSample) : ℝ :=
  if 1 ≤ s.val ∧ s.val + 1 < M then
    sumLen Q B (M * Q.G.h) (nbhd s ω) + ((Q.w : ℝ) - 1) * (back (M * Q.G.h) Q.w (ω s) + Q.G.h)
  else M * Q.G.h + nArr (M * Q.G.h) (ω s) * Q.G.h

/-- A measurable bound of `stripCost / (M h)` in `ℝ≥0∞`. -/
def costBound (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) (M : ℕ) (s : Fin M)
    (ω : Fin M → StripSample) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (M * Q.G.h)) *
    if 1 ≤ s.val ∧ s.val + 1 < M then
      ENNReal.ofReal (sumLen Q B (M * Q.G.h) (nbhd s ω)) +
        ENNReal.ofReal ((Q.w : ℝ) - 1) * ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s)) +
        ENNReal.ofReal (((Q.w : ℝ) - 1) * Q.G.h)
    else ENNReal.ofReal (M * Q.G.h) +
      ENNReal.ofReal (nArr (M * Q.G.h) (ω s) : ℝ) * ENNReal.ofReal Q.G.h

theorem measurable_sumLen (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) (T : ℝ) :
    Measurable fun ω : Tri => ENNReal.ofReal (sumLen Q B T ω) :=
  measurable_comp_nArr T measurable_fst
    (F := fun k ω => ENNReal.ofReal (∑ n ∈ range (k + 1 - Q.w), B.len ω n))
    fun _ => ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun n _ => B.measurable_len n)

theorem measurable_costBound (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) (M : ℕ)
    (s : Fin M) : Measurable (costBound Q B M s) := by
  have hS : Measurable fun ω : Fin M → StripSample =>
      ENNReal.ofReal (sumLen Q B (M * Q.G.h) (nbhd s ω)) :=
    (measurable_sumLen Q B (M * Q.G.h)).comp (measurable_nbhd s)
  have hb : Measurable fun ω : Fin M → StripSample =>
      ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s)) :=
    (measurable_back _ _).comp (measurable_pi_apply s)
  have hN : Measurable fun ω : Fin M → StripSample =>
      ENNReal.ofReal (nArr (M * Q.G.h) (ω s) : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal (k : ℝ))).comp
      ((measurable_nArr _).comp (measurable_pi_apply s))
  unfold costBound
  refine Measurable.const_mul ?_ _
  refine Measurable.ite (MeasurableSet.const _) ?_ ?_
  · exact (hS.add (hb.const_mul _)).add measurable_const
  · exact measurable_const.add (hN.mul measurable_const)

theorem ofReal_cost_le (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) {M : ℕ} (hM : 0 < M)
    (s : Fin M) (ω : Fin M → StripSample) :
    ENNReal.ofReal (stripCost Q B M s ω / (M * Q.G.h)) ≤ costBound Q B M s ω := by
  have hT : (0 : ℝ) < M * Q.G.h := mul_pos (by exact_mod_cast hM) Q.G.h_pos
  have hw1 : (0 : ℝ) ≤ (Q.w : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Q.w := by exact_mod_cast Q.w_pos
    linarith
  rw [ofReal_div_eq hT]
  unfold costBound
  refine mul_le_mul_right ?_ _
  unfold stripCost
  split_ifs
  · rw [mul_add, ← add_assoc, ← ENNReal.ofReal_mul hw1]
    exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
  · rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_add_le

/-! ## The closed walk through the strips -/

/-- **Pointwise bound of the tour** (`WP-U6s.md`, Section 5, items 2 and 3): for good samples of
`M` strips, each in the window event of its number of arrivals, the shortest tour through the
arrivals is at most the sum of the strip costs divided by `T = M h`, three times the distances
`back` divided by `T`, and `4`. -/
theorem tourLength_le_cost (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) {M : ℕ}
    (hM : 0 < M) (ω : Fin M → StripSample) (hgood : ∀ s, StripGood Q.G (ω s))
    (hwin : ∀ s, ω s ∈ iWinEvent (M * Q.G.h) (nArr (M * Q.G.h) (ω s)))
    {r : ℕ} (e : (Σ s : Fin M, Fin (nArr (M * Q.G.h) (ω s))) ≃ Fin r) :
    BHHBounds.tourLength (WP_U6a.iMultiPts Q.G M (fun s => nArr (M * Q.G.h) (ω s)) e ω) ≤
      ∑ s, stripCost Q B M s ω / (M * Q.G.h) +
        3 * ∑ s, back (M * Q.G.h) Q.w (ω s) / (M * Q.G.h) + 4 := by
  have hw := Q.w_pos
  have hh := Q.G.h_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hT : (0 : ℝ) < M * Q.G.h := mul_pos hMr hh
  have hg : ∀ s l, 0 ≤ (ω s).1 l := fun s l => ((hgood s).1 l).le
  have hXT : ∀ s j, j ≤ nArr (M * Q.G.h) (ω s) → (iPoint (ω s) j).1 ≤ M * Q.G.h :=
    fun s j hj => iPoint_fst_le_of_win (hwin s) hj
  have hdata : ∀ s : Fin M, ∃ (P Sp : List ℕ) (tg : ℕ → Pt),
      (P ++ Sp).Perm (List.range (nArr (M * Q.G.h) (ω s) + 1)) ∧ ∃ hne : P ≠ [],
      P.head hne = 0 ∧ nArr (M * Q.G.h) (ω s) + 1 - Q.w ≤ P.getLast hne ∧
      (∀ u ∈ Sp, ∃ s' j, j ≤ nArr (M * Q.G.h) (ω s') ∧ tg u = uPt Q.G M s' (ω s') j) ∧
      (∀ u ∈ Sp, (uPt Q.G M s (ω s) u).1 < (tg u).1) ∧
      BHHBounds.Upper.listPathLen (P.map (iPoint (ω s))) / (M * Q.G.h) +
        2 * (Sp.map fun u => euclidDist (uPt Q.G M s (ω s) u) (tg u)).sum ≤
        stripCost Q B M s ω / (M * Q.G.h) := by
    intro s
    by_cases hs : 1 ≤ s.val ∧ s.val + 1 < M
    · -- an interior strip: Proposition 9.16 with spurs
      have hTri : TriGood Q.G (nbhd s ω) := ⟨hgood _, hgood _, hgood _⟩
      obtain ⟨P, Sp, tgt, hne, hperm, hhead, hlast, htgt, hlen⟩ :=
        B.path (nbhd s ω) hTri (nArr (M * Q.G.h) (ω s))
      have hlen' : BHHBounds.Upper.listPathLen (P.map (iPoint (ω s))) +
          2 * (Sp.map fun u => euclidDist (iPoint (ω s) u)
            (nbrPt Q.G (nbhd s ω) (tgt u).1 (tgt u).2)).sum ≤
          ∑ n ∈ range (nArr (M * Q.G.h) (ω s) + 1 - Q.w), B.len (nbhd s ω) n +
            ((Q.w : ℝ) - 1) * ((iPoint (ω s) (nArr (M * Q.G.h) (ω s))).1 -
              (iPoint (ω s) (nArr (M * Q.G.h) (ω s) + 1 - Q.w)).1 + Q.G.h) := hlen
      refine ⟨P, Sp, fun u => aff Q.G M s (nbrPt Q.G (nbhd s ω) (tgt u).1 (tgt u).2), hperm,
        hne, hhead, hlast, ?_, ?_, ?_⟩
      · intro u hu
        have hle : (nbrPt Q.G (nbhd s ω) (tgt u).1 (tgt u).2).1 ≤ M * Q.G.h :=
          (htgt u hu).2.trans (hXT s _ le_rfl)
        change ∃ s' j, j ≤ nArr (M * Q.G.h) (ω s') ∧
          aff Q.G M s (nbrPt Q.G (nbhd s ω) (tgt u).1 (tgt u).2) = uPt Q.G M s' (ω s') j
        cases hb : (tgt u).1
        · rw [hb] at hle
          refine ⟨⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩, (tgt u).2, ?_,
            aff_nbrPt_down Q.G s _ (by change s.val - 1 + 1 = s.val; omega) (nbhd s ω) _⟩
          by_contra hj
          have hlt := lt_iPoint_fst_of_win (hwin ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _)
            s.isLt⟩) (hg _) (not_le.mp hj)
          exact absurd hle (not_le.mpr hlt)
        · rw [hb] at hle
          refine ⟨⟨min (s.val + 1) (M - 1), by have := s.isLt; omega⟩, (tgt u).2, ?_,
            aff_nbrPt_up Q.G s _ (by change min (s.val + 1) (M - 1) = s.val + 1; omega)
              (nbhd s ω) _⟩
          by_contra hj
          have hlt := lt_iPoint_fst_of_win (hwin ⟨min (s.val + 1) (M - 1),
            by have := s.isLt; omega⟩) (hg _) (not_le.mp hj)
          exact absurd hle (not_le.mpr hlt)
      · intro u hu
        exact div_lt_div_of_pos_right (htgt u hu).1 hT
      · have hmap : (Sp.map fun u => euclidDist (uPt Q.G M s (ω s) u)
            (aff Q.G M s (nbrPt Q.G (nbhd s ω) (tgt u).1 (tgt u).2))) =
            Sp.map fun u => euclidDist (iPoint (ω s) u)
              (nbrPt Q.G (nbhd s ω) (tgt u).1 (tgt u).2) / (M * Q.G.h) :=
          List.map_congr_left fun u _ => euclidDist_aff Q.G hM s _ _
        rw [hmap, list_sum_map_div]
        have hcost : stripCost Q B M s ω =
            ∑ n ∈ range (nArr (M * Q.G.h) (ω s) + 1 - Q.w), B.len (nbhd s ω) n +
              ((Q.w : ℝ) - 1) * (back (M * Q.G.h) Q.w (ω s) + Q.G.h) := by
          rw [stripCost, ite_eq_left_of_eq_true _ _ (eq_true hs), sumLen, nbhd_fst]
        rw [hcost]
        have hw1 : (0 : ℝ) ≤ (Q.w : ℝ) - 1 := by
          have : (1 : ℝ) ≤ Q.w := by exact_mod_cast hw
          linarith
        have hstep : (iPoint (ω s) (nArr (M * Q.G.h) (ω s))).1 -
            (iPoint (ω s) (nArr (M * Q.G.h) (ω s) + 1 - Q.w)).1 + Q.G.h ≤
            back (M * Q.G.h) Q.w (ω s) + Q.G.h := by
          unfold back
          linarith [hXT s (nArr (M * Q.G.h) (ω s)) le_rfl]
        have h2 := mul_le_mul_of_nonneg_left hstep hw1
        have h3 := div_le_div_of_nonneg_right (hlen'.trans (add_le_add le_rfl h2)) hT.le
        calc BHHBounds.Upper.listPathLen (P.map (iPoint (ω s))) / (M * Q.G.h) +
              2 * ((Sp.map fun u => euclidDist (iPoint (ω s) u)
                (nbrPt Q.G (nbhd s ω) (tgt u).1 (tgt u).2)).sum / (M * Q.G.h))
            = (BHHBounds.Upper.listPathLen (P.map (iPoint (ω s))) +
              2 * (Sp.map fun u => euclidDist (iPoint (ω s) u)
                (nbrPt Q.G (nbhd s ω) (tgt u).1 (tgt u).2)).sum) / (M * Q.G.h) := by ring
          _ ≤ _ := h3
    · -- a boundary strip: the arrivals in their order
      refine ⟨List.range (nArr (M * Q.G.h) (ω s) + 1), [], fun _ => (0, 0), by simp,
        by simp, by simp, ?_, by simp, by simp, ?_⟩
      · rw [List.getLast_range]
        omega
      · have hcost : stripCost Q B M s ω = M * Q.G.h + nArr (M * Q.G.h) (ω s) * Q.G.h := by
          rw [stripCost, ite_eq_right_of_eq_false _ _ (eq_false hs)]
        rw [hcost, List.map_nil, List.sum_nil, mul_zero, add_zero]
        exact div_le_div_of_nonneg_right ((listPathLen_range_le Q.G (hgood s) _).trans
          (by linarith [hXT s (nArr (M * Q.G.h) (ω s)) le_rfl])) hT.le
  choose P Sp tg hperm hne hhead hlast htg htgx hc using hdata
  exact tourLength_le_walk Q.G hM hw ω hgood (fun s => nArr (M * Q.G.h) (ω s)) hwin P Sp tg
    hperm hne hhead hlast htg htgx (fun s => stripCost Q B M s ω / (M * Q.G.h)) hc e

/-! ## Expected costs -/

/-- The expected cost bound of strip `s`: `(Sb + (w - 1)(Dbd + h)) / T` for an interior strip and
`(T + h · h T) / T` for a boundary strip. -/
theorem lintegral_costBound_le (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) {M : ℕ}
    (hM : 0 < M) (s : Fin M) {Sb Dbd : ℝ} (hSb : 0 ≤ Sb) (hDbd : 0 ≤ Dbd)
    (hS : ∫⁻ ω, ENNReal.ofReal (sumLen Q B (M * Q.G.h) ω) ∂(triStrip Q.G) ≤ ENNReal.ofReal Sb)
    (hD : ∫⁻ p, ENNReal.ofReal (back (M * Q.G.h) Q.w p) ∂(iStrip Q.G) ≤ ENNReal.ofReal Dbd) :
    ∫⁻ ω, costBound Q B M s ω ∂(iMulti Q.G M) ≤
      if 1 ≤ s.val ∧ s.val + 1 < M then
        ENNReal.ofReal ((Sb + ((Q.w : ℝ) - 1) * (Dbd + Q.G.h)) / (M * Q.G.h))
      else ENNReal.ofReal ((M * Q.G.h + Q.G.h * (Q.G.h * (M * Q.G.h))) / (M * Q.G.h)) := by
  have hh := Q.G.h_pos
  have hT : (0 : ℝ) < M * Q.G.h := mul_pos (by exact_mod_cast hM) hh
  have hw1 : (0 : ℝ) ≤ (Q.w : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Q.w := by exact_mod_cast Q.w_pos
    linarith
  have hT1 : (0 : ℝ) ≤ 1 / (M * Q.G.h) := by positivity
  have hev := measurePreserving_eval (fun _ : Fin M => iStrip Q.G) s
  have hb : Measurable fun ω : Fin M → StripSample =>
      ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s)) :=
    (measurable_back _ _).comp (measurable_pi_apply s)
  have hbint : ∫⁻ ω, ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s)) ∂(iMulti Q.G M) ≤
      ENNReal.ofReal Dbd :=
    (le_of_eq (hev.lintegral_comp (measurable_back _ _))).trans hD
  unfold costBound
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  split_ifs with hs
  · have hS' : Measurable fun ω : Fin M → StripSample =>
        ENNReal.ofReal (sumLen Q B (M * Q.G.h) (nbhd s ω)) :=
      (measurable_sumLen Q B (M * Q.G.h)).comp (measurable_nbhd s)
    have hSint : ∫⁻ ω, ENNReal.ofReal (sumLen Q B (M * Q.G.h) (nbhd s ω)) ∂(iMulti Q.G M) ≤
        ENNReal.ofReal Sb :=
      (le_of_eq ((measurePreserving_nbhd Q.G s hs.1 hs.2).lintegral_comp
        (measurable_sumLen Q B (M * Q.G.h)))).trans hS
    rw [lintegral_add_right _ measurable_const, lintegral_add_left hS',
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
    calc ENNReal.ofReal (1 / (M * Q.G.h)) *
          (∫⁻ ω, ENNReal.ofReal (sumLen Q B (M * Q.G.h) (nbhd s ω)) ∂(iMulti Q.G M) +
            ENNReal.ofReal ((Q.w : ℝ) - 1) *
            ∫⁻ ω, ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s)) ∂(iMulti Q.G M) +
            ENNReal.ofReal (((Q.w : ℝ) - 1) * Q.G.h))
        ≤ ENNReal.ofReal (1 / (M * Q.G.h)) * (ENNReal.ofReal Sb +
            ENNReal.ofReal ((Q.w : ℝ) - 1) * ENNReal.ofReal Dbd +
            ENNReal.ofReal (((Q.w : ℝ) - 1) * Q.G.h)) := by
          gcongr
      _ = ENNReal.ofReal ((Sb + ((Q.w : ℝ) - 1) * (Dbd + Q.G.h)) / (M * Q.G.h)) := by
          rw [← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_add hSb (mul_nonneg hw1 hDbd),
            ← ENNReal.ofReal_add (add_nonneg hSb (mul_nonneg hw1 hDbd)) (mul_nonneg hw1 hh.le),
            ← ENNReal.ofReal_mul hT1]
          congr 1
          ring
  · have hN : Measurable fun ω : Fin M → StripSample =>
        ENNReal.ofReal (nArr (M * Q.G.h) (ω s) : ℝ) :=
      (measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal (k : ℝ))).comp
        ((measurable_nArr _).comp (measurable_pi_apply s))
    have hNint : ∫⁻ ω, ENNReal.ofReal (nArr (M * Q.G.h) (ω s) : ℝ) ∂(iMulti Q.G M) =
        ENNReal.ofReal (Q.G.h * (M * Q.G.h)) :=
      (hev.lintegral_comp (f := fun p => ENNReal.ofReal (nArr (M * Q.G.h) p : ℝ))
        ((measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal (k : ℝ))).comp
          (measurable_nArr _))).trans (lintegral_nArr_cast Q.G hT)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_mul_const _ hN, hNint, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hT.le (by positivity), ← ENNReal.ofReal_mul hT1]
    refine le_of_eq ?_
    congr 1
    ring

/-! ## The finite bound -/

/-- **The coupling with spurs for fixed `(n, M, R)`** (Section 9.8, `WP-U6s.md` Section 5,
items 1 to 3 and 6): with `T = M h`, the probability that a Poisson number of mean `T²` lies in
`[n, R]` times `E L_n` is at most `M` interior strip costs `(Sb + (w - 1)(Dbd + h)) / T`, two
boundary strip costs `(T + h · h T) / T`, three times `M` deviations `Dbd / T` of the right ends,
and `4`, where `Sb` bounds the expected cost of a strip with spurs up to its arrivals (Step 6 of
Proposition 9.16) and `Dbd` the expected distance `back` (Step 5). -/
theorem finite_bound (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) {M : ℕ} (hM : 2 ≤ M)
    {Sb Dbd : ℝ} (hSb : 0 ≤ Sb) (hDbd : 0 ≤ Dbd)
    (hS : ∫⁻ ω, ENNReal.ofReal (sumLen Q B (M * Q.G.h) ω) ∂(triStrip Q.G) ≤ ENNReal.ofReal Sb)
    (hD : ∫⁻ p, ENNReal.ofReal (back (M * Q.G.h) Q.w p) ∂(iStrip Q.G) ≤ ENNReal.ofReal Dbd)
    (n R : ℕ) :
    (∑ r ∈ Finset.Icc n R, poissonProb ((M : ℝ) * ((M : ℝ) * Q.G.h ^ 2)) r) *
        BHHBounds.expectedTourLength n ≤
      M * ((Sb + ((Q.w : ℝ) - 1) * (Dbd + Q.G.h)) / (M * Q.G.h)) +
        2 * ((M * Q.G.h + Q.G.h * (Q.G.h * (M * Q.G.h))) / (M * Q.G.h)) +
        3 * (M * (Dbd / (M * Q.G.h))) + 4 := by
  classical
  have hM0 : 0 < M := by omega
  have hh := Q.G.h_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hT : (0 : ℝ) < M * Q.G.h := mul_pos hMr hh
  have hw1 : (0 : ℝ) ≤ (Q.w : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Q.w := by exact_mod_cast Q.w_pos
    linarith
  have hlam : 0 ≤ (M : ℝ) * ((M : ℝ) * Q.G.h ^ 2) := by positivity
  -- the coupling of the strips with a Poisson number of uniform points
  let e : ∀ k : Fin M → ℕ, (Σ s : Fin M, Fin (k s)) ≃ Fin (∑ s, k s) := fun k =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp)
  have hΦ : ∀ k, ∀ ω ∈ WP_U6a.iMultiEvent Q.G M k,
      ENNReal.ofReal (BHHBounds.tourLength (WP_U6a.iMultiPts Q.G M
        (fun s => nArr (M * Q.G.h) (ω s)) (e _) ω)) =
      ENNReal.ofReal (BHHBounds.tourLength (WP_U6a.iMultiPts Q.G M k (e k) ω)) := by
    intro k ω hω
    have hk : (fun s => nArr (M * Q.G.h) (ω s)) = k := funext fun s => nArr_eq (by
      rw [← WP_U6a.iArrEvent_eq_iWinEvent]
      exact hω s (Set.mem_univ s))
    rw [hk]
  have hcoup := WP_U6a.tsum_poissonProb_lintegral_eq Q.G hM0
    (fun r (x : Fin r → Pt) => ENNReal.ofReal (BHHBounds.tourLength x))
    (fun r => ENNReal.measurable_ofReal.comp (BHHBounds.continuous_tourLength r).measurable)
    (fun r σ x => congrArg ENNReal.ofReal (BHHBounds.Upper.tourLength_perm x σ)) e
    (fun ω => ENNReal.ofReal (BHHBounds.tourLength (WP_U6a.iMultiPts Q.G M
      (fun s => nArr (M * Q.G.h) (ω s)) (e _) ω))) hΦ
  -- Step 1: the left side in `ℝ≥0∞`
  have h1 : ENNReal.ofReal ((∑ r ∈ Finset.Icc n R,
        poissonProb ((M : ℝ) * ((M : ℝ) * Q.G.h ^ 2)) r) * BHHBounds.expectedTourLength n) ≤
      ∑' r, ENNReal.ofReal (poissonProb ((M : ℝ) * ((M : ℝ) * Q.G.h ^ 2)) r) *
        ∫⁻ x, ENNReal.ofReal (BHHBounds.tourLength x) ∂(BHHBounds.unitSquarePi r) := by
    have hmono_sum : (∑ r ∈ Finset.Icc n R,
          poissonProb ((M : ℝ) * ((M : ℝ) * Q.G.h ^ 2)) r) * BHHBounds.expectedTourLength n ≤
        ∑ r ∈ Finset.Icc n R, poissonProb ((M : ℝ) * ((M : ℝ) * Q.G.h ^ 2)) r *
          BHHBounds.expectedTourLength r := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r hr =>
        mul_le_mul_of_nonneg_left (BHHBounds.Upper.expectedTourLength_mono
          (Finset.mem_Icc.mp hr).1) (poissonProb_nonneg hlam r)
    refine (ENNReal.ofReal_le_ofReal hmono_sum).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun r => poissonProb ((M : ℝ) * ((M : ℝ) *
      Q.G.h ^ 2)) r * BHHBounds.expectedTourLength r) (fun r _ => mul_nonneg
        (poissonProb_nonneg hlam r) (integral_nonneg fun x => BHHBounds.tourLength_nonneg x))]
    refine le_trans (Finset.sum_le_sum fun r _ => le_of_eq ?_) (sum_le_tsum _)
    rw [ENNReal.ofReal_mul (poissonProb_nonneg hlam r)]
    dsimp only [BHHBounds.expectedTourLength]
    rw [ofReal_integral_eq_lintegral_ofReal (BHHBounds.Upper.tourLength_integrable r)
      (ae_of_all _ fun x => BHHBounds.tourLength_nonneg x)]
  -- Step 2: the closed walk, almost surely
  have h2 : ∫⁻ ω, ENNReal.ofReal (BHHBounds.tourLength (WP_U6a.iMultiPts Q.G M
        (fun s => nArr (M * Q.G.h) (ω s)) (e _) ω)) ∂(iMulti Q.G M) ≤
      ∫⁻ ω, (∑ s, costBound Q B M s ω + 3 * ∑ s,
        ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s) / (M * Q.G.h)) + 4) ∂(iMulti Q.G M) := by
    refine lintegral_mono_ae ((ae_multi_good Q.G M hT).mono fun ω hω => ?_)
    have ht := tourLength_le_cost Q B hM0 ω (fun s => (hω s).1) (fun s => (hω s).2) (e _)
    refine (ENNReal.ofReal_le_ofReal ht).trans ?_
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ (le_of_eq (ENNReal.ofReal_ofNat 4)))
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · exact (ofReal_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ofReal_cost_le Q B hM0 s ω)
    · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (ofReal_sum_le _ _) _
  -- Step 3: the expected bound
  have hdev : ∀ s : Fin M, ∫⁻ ω, ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s) / (M * Q.G.h))
      ∂(iMulti Q.G M) ≤ ENNReal.ofReal (Dbd / (M * Q.G.h)) := by
    intro s
    have hev := measurePreserving_eval (fun _ : Fin M => iStrip Q.G) s
    calc ∫⁻ ω, ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s) / (M * Q.G.h)) ∂(iMulti Q.G M)
        = ∫⁻ ω, ENNReal.ofReal (1 / (M * Q.G.h)) *
            ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s)) ∂(iMulti Q.G M) :=
          lintegral_congr fun ω => ofReal_div_eq hT
      _ = ENNReal.ofReal (1 / (M * Q.G.h)) *
            ∫⁻ ω, ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s)) ∂(iMulti Q.G M) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (1 / (M * Q.G.h)) * ENNReal.ofReal Dbd :=
          mul_le_mul_right ((le_of_eq (hev.lintegral_comp (measurable_back _ _))).trans hD) _
      _ = ENNReal.ofReal (Dbd / (M * Q.G.h)) := (ofReal_div_eq hT).symm
  have hmeas_dev : ∀ s : Fin M, Measurable fun ω : Fin M → StripSample =>
      ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s) / (M * Q.G.h)) := fun s => by
    have hfun : (fun ω : Fin M → StripSample =>
        ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s) / (M * Q.G.h))) = fun ω =>
        ENNReal.ofReal (1 / (M * Q.G.h)) * ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s)) :=
      funext fun ω => ofReal_div_eq hT
    rw [hfun]
    exact ((measurable_back _ _).comp (measurable_pi_apply s)).const_mul _
  have h3 : ∫⁻ ω, (∑ s, costBound Q B M s ω + 3 * ∑ s,
        ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s) / (M * Q.G.h)) + 4) ∂(iMulti Q.G M) ≤
      M * ENNReal.ofReal ((Sb + ((Q.w : ℝ) - 1) * (Dbd + Q.G.h)) / (M * Q.G.h)) +
        2 * ENNReal.ofReal ((M * Q.G.h + Q.G.h * (Q.G.h * (M * Q.G.h))) / (M * Q.G.h)) +
        3 * (M * ENNReal.ofReal (Dbd / (M * Q.G.h))) + 4 := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_add_left (Finset.measurable_sum _ fun s _ => measurable_costBound Q B M s),
      lintegral_const_mul' _ _ (by norm_num),
      lintegral_finsetSum _ fun s _ => measurable_costBound Q B M s,
      lintegral_finsetSum _ fun s _ => hmeas_dev s]
    refine add_le_add (add_le_add ?_ (mul_le_mul_right ?_ _)) le_rfl
    · -- the strips: `M` interior bounds and two boundary bounds
      have hcard : (Finset.univ.filter fun s : Fin M => ¬(1 ≤ s.val ∧ s.val + 1 < M)).card ≤
          2 := by
        have hsub : (Finset.univ.filter fun s : Fin M => ¬(1 ≤ s.val ∧ s.val + 1 < M)) ⊆
            {⟨0, hM0⟩, ⟨M - 1, by omega⟩} := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      calc ∑ s, ∫⁻ ω, costBound Q B M s ω ∂(iMulti Q.G M)
          ≤ ∑ s : Fin M, (ENNReal.ofReal ((Sb + ((Q.w : ℝ) - 1) * (Dbd + Q.G.h)) /
              (M * Q.G.h)) + if 1 ≤ s.val ∧ s.val + 1 < M then 0 else
              ENNReal.ofReal ((M * Q.G.h + Q.G.h * (Q.G.h * (M * Q.G.h))) / (M * Q.G.h))) := by
            refine Finset.sum_le_sum fun s _ => ?_
            refine (lintegral_costBound_le Q B hM0 s hSb hDbd hS hD).trans ?_
            split_ifs
            · rw [add_zero]
            · exact le_add_self
        _ = M * ENNReal.ofReal ((Sb + ((Q.w : ℝ) - 1) * (Dbd + Q.G.h)) / (M * Q.G.h)) +
            (Finset.univ.filter fun s : Fin M => ¬(1 ≤ s.val ∧ s.val + 1 < M)).card *
              ENNReal.ofReal ((M * Q.G.h + Q.G.h * (Q.G.h * (M * Q.G.h))) / (M * Q.G.h)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
              nsmul_eq_mul]
        _ ≤ _ := by
            gcongr
            exact_mod_cast hcard
    · calc ∑ s : Fin M, ∫⁻ ω, ENNReal.ofReal (back (M * Q.G.h) Q.w (ω s) / (M * Q.G.h))
            ∂(iMulti Q.G M)
          ≤ ∑ _s : Fin M, ENNReal.ofReal (Dbd / (M * Q.G.h)) :=
            Finset.sum_le_sum fun s _ => hdev s
        _ = M * ENNReal.ofReal (Dbd / (M * Q.G.h)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Step 4: back to real numbers
  have hA : 0 ≤ (Sb + ((Q.w : ℝ) - 1) * (Dbd + Q.G.h)) / (M * Q.G.h) := by positivity
  have hB : 0 ≤ (M * Q.G.h + Q.G.h * (Q.G.h * (M * Q.G.h))) / (M * Q.G.h) := by positivity
  have hC : 0 ≤ Dbd / (M * Q.G.h) := by positivity
  have hfold : M * ENNReal.ofReal ((Sb + ((Q.w : ℝ) - 1) * (Dbd + Q.G.h)) / (M * Q.G.h)) +
        2 * ENNReal.ofReal ((M * Q.G.h + Q.G.h * (Q.G.h * (M * Q.G.h))) / (M * Q.G.h)) +
        3 * (M * ENNReal.ofReal (Dbd / (M * Q.G.h))) + 4 =
      ENNReal.ofReal (M * ((Sb + ((Q.w : ℝ) - 1) * (Dbd + Q.G.h)) / (M * Q.G.h)) +
        2 * ((M * Q.G.h + Q.G.h * (Q.G.h * (M * Q.G.h))) / (M * Q.G.h)) +
        3 * (M * (Dbd / (M * Q.G.h))) + 4) := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have htot := h1.trans (le_of_eq hcoup) |>.trans h2 |>.trans h3
  rw [hfold] at htot
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htot

end

end TSPConstant.WP_U6d
