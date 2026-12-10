/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.GapDeg.Marked
import TSPConstant.Limit.Gap
import TSPConstant.Geom.Lens.Area

/-!
# The gap term: Lemma 8.23 at finite n with its Poisson limit

Helper module of `Prob/Poisson/GapDeg` (package WP-P5c). For the cells of the gap term
(`GapCell`, paper:2038-2052) it proves the laws that WP-T6 (Proposition 8.24, `prop:gapcells`, and
(8.15)) needs, in the indexing of the marked-point tools of `Prob/Marked` (`m` free points, a
sample of `k + m + 1` points):

* Lemma 8.23 (`lem:Gform`) on the product Poisson law: the seven plane atoms `WP_P5c.guAtom` (the
  rings `B(o, R_i) \ B(o, R_{i-1})` inside and outside `B(u, τ)`, and `B(u, τ) \ B(o, R₃)`) have
  the means of the frozen `Gu` (`WP_P5c.area_guAtom`), and the Poisson sum over the event of `Gu`
  is `Gu` (`sum_guEvent_eq_Gu`); the same for `G0` with the three rings (`sum_g0Event_eq_G0`).
* The finite-n laws with their limits: `tendsto_torPi_Gu` (`P(d₁(o) > r₁, d₂(o) > r₂,
  d₃(o) > r₃, d₃(u) > τ) → Gu r τ |u|` with one marked point `u`) and `tendsto_torPi_G0` (no
  marked point), with the count forms `tendsto_torPi_Gu_count`, `tendsto_torPi_G0_count`.
* The corner sum (8.12): `toReal_cell_eq`, `toReal_cell_and_eq` at finite n, and the limits
  `tendsto_torPi_cell_G0` (`P_m(C) → cornerSum C G0`) and `tendsto_torPi_cell_Gu`
  (`P_m(C, d₃(u) > τ) → cornerSum C (Gu · τ |u|)`); `G0_nonneg`, `Gu_nonneg`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open ProbabilityTheory
open BHHBounds (Pt euclidDist euclidNorm)

namespace WP_P5c

/-! ### Plane facts -/

/-- Disks are bounded. -/
theorem isBounded_cdisk (p : Pt) (r : ℝ) : Bornology.IsBounded (cdisk p r) := by
  refine (Metric.isBounded_closedBall (x := p) (r := |r|)).subset fun q hq => ?_
  have hq' : euclidDist q p ≤ r := hq
  rw [Metric.mem_closedBall, Prod.dist_eq]
  have e1 := (WP_P1.abs_fst_sub_le_euclidDist q p).trans hq'
  have e2 := (WP_P1.abs_snd_sub_le_euclidDist q p).trans hq'
  refine max_le ?_ ?_
  · rw [Real.dist_eq]
    exact e1.trans (le_abs_self r)
  · rw [Real.dist_eq]
    exact e2.trans (le_abs_self r)

/-- Disks grow with the radius. -/
theorem cdisk_mono (p : Pt) {r r' : ℝ} (h : r ≤ r') : cdisk p r ⊆ cdisk p r' :=
  fun _ hq => le_trans hq h

/-- `area (A \ B) + area (A ∩ B) = area A` for measurable `B` and `A` of finite area. -/
theorem area_sdiff_add_inter {A B : Set Pt} (hB : MeasurableSet B) (hA : volume A ≠ ∞) :
    area (A \ B) + area (A ∩ B) = area A := by
  have h := measure_sdiff_add_inter (μ := volume) A hB
  have h1 : volume (A \ B) ≠ ∞ := ne_top_of_le_ne_top hA (measure_mono sdiff_subset)
  have h2 : volume (A ∩ B) ≠ ∞ := ne_top_of_le_ne_top hA (measure_mono inter_subset_left)
  unfold area
  rw [← ENNReal.toReal_add h1 h2, h]

/-- `area (A \ B) = area A - area B` for measurable `B ⊆ A` of finite area. -/
theorem area_sdiff_of_subset {A B : Set Pt} (h : B ⊆ A) (hB : MeasurableSet B)
    (hA : volume A ≠ ∞) : area (A \ B) = area A - area B := by
  have := area_sdiff_add_inter hB hA
  rw [inter_eq_right.mpr h] at this
  linarith

/-- The lens area at a marked point: `|B(o, s) ∩ B(u, t)| = Λ(s, t, |u|)`. -/
theorem area_cdisk_origin_inter (u : Pt) (s t : ℝ) :
    area (cdisk (0, 0) s ∩ cdisk u t) = lens s t (euclidNorm u) := by
  rw [area_cdisk_inter, BHHBounds.euclidDist_symm, euclidDist_origin]

/-! ### The seven atoms of Lemma 8.23 -/

/-- The rings `B(o, R₀)`, `B(o, R₁) \ B(o, R₀)`, `B(o, R₂) \ B(o, R₁)` around the origin. -/
def ring3 (R : Fin 3 → ℝ) : Fin 3 → Set Pt :=
  ![cdisk (0, 0) (R 0), cdisk (0, 0) (R 1) \ cdisk (0, 0) (R 0),
    cdisk (0, 0) (R 2) \ cdisk (0, 0) (R 1)]

/-- The seven atoms of Lemma 8.23 (paper:2058-2059): the three rings inside `B(u, τ)`, the part
of `B(u, τ)` outside `B(o, R₂)`, and the three rings outside `B(u, τ)`. -/
def guAtom (R : Fin 3 → ℝ) (u : Pt) (τ : ℝ) : Fin 4 ⊕ Fin 3 → Set Pt :=
  Sum.elim (Fin.snoc (α := fun _ => Set Pt) (fun i => ring3 R i ∩ cdisk u τ)
      (cdisk u τ \ cdisk (0, 0) (R 2)))
    fun i => ring3 R i \ cdisk u τ

/-- The means of the seven counts: `Λ₁, Λ₂, Λ₃, Λ₄` and `Δ₁, Δ₂, Δ₃` of Lemma 8.23, written as in
the frozen `Gu` (with the radii `R`). -/
def guMean (R : Fin 3 → ℝ) (τ ρ : ℝ) : Fin 4 ⊕ Fin 3 → ℝ :=
  let Rp : Fin 3 → ℝ := ![0, R 0, R 1]
  let Lam : Fin 3 → ℝ := fun i => lens (R i) τ ρ - lens (Rp i) τ ρ
  let Del : Fin 3 → ℝ := fun i => Real.pi * (R i ^ 2 - Rp i ^ 2) - Lam i
  Sum.elim (Fin.snoc (α := fun _ => ℝ) Lam (Real.pi * τ ^ 2 - lens (R 2) τ ρ)) Del

/-- The count vectors of the event of `Gu` (paper:2063-2064): the counts of `B(o, R_i)` together
with the marked point when `ρ ≤ R_i` are at most `i`, and the count of `B(u, τ)` together with the
origin when `ρ ≤ τ` is at most `2`. -/
def guEvent (R : Fin 3 → ℝ) (τ ρ : ℝ) : Set (Fin 4 ⊕ Fin 3 → ℕ) :=
  {c | (∀ i : Fin 3, (∑ j ∈ Finset.univ.filter (· ≤ i), (c (Sum.inl j.castSucc) + c (Sum.inr j))) +
      (if ρ ≤ R i then 1 else 0) ≤ (i : ℕ)) ∧
    (∑ j, c (Sum.inl j)) + (if ρ ≤ τ then 1 else 0) ≤ 2}

/-- The counts of the event of `Gu` are at most `2`. -/
theorem lt_three_of_mem_guEvent {R : Fin 3 → ℝ} {τ ρ : ℝ} {c : Fin 4 ⊕ Fin 3 → ℕ}
    (hc : c ∈ guEvent R τ ρ) (I : Fin 4 ⊕ Fin 3) : c I < 3 := by
  obtain ⟨h1, h2⟩ := hc
  rcases I with j | j
  · have := Finset.single_le_sum (f := fun j => c (Sum.inl j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  · have h := h1 2
    have hj : j ∈ Finset.univ.filter (· ≤ (2 : Fin 3)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Fin.le_last j
    have := Finset.single_le_sum
      (f := fun j => c (Sum.inl j.castSucc) + c (Sum.inr j)) (fun _ _ => Nat.zero_le _) hj
    have h2' : ((2 : Fin 3) : ℕ) = 2 := rfl
    rw [h2'] at h
    omega

end WP_P5c

open Classical in
/-- **Lemma 8.23 on the product Poisson law** (`lem:Gform`, paper:2055-2073): the finite Poisson
sum over the count vectors of the event of `Gu`, with the seven means `Λ_i`, `Δ_i`, `Λ₄`, is the
frozen `Gu r τ ρ`. -/
theorem sum_guEvent_eq_Gu (r : Fin 3 → ℝ) (τ ρ : ℝ) :
    (∑ c : Fin 4 ⊕ Fin 3 → Fin 3,
      if (fun I => (c I : ℕ)) ∈ WP_P5c.guEvent (runMax r) τ ρ then
        ∏ I, pw (WP_P5c.guMean (runMax r) τ ρ I) (c I) else 0) = Gu r τ ρ := by
  classical
  simp only [Gu]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun c => ?_
  by_cases hc : (fun I => (c I : ℕ)) ∈ WP_P5c.guEvent (runMax r) τ ρ
  swap
  · rw [ite_eq_right hc, ite_eq_right, mul_zero]
    exact hc
  rw [ite_eq_left hc, ite_eq_left]
  swap
  · exact hc
  simp only [Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd]
  rw [Fintype.prod_sum_type, prod_pw, prod_pw]
  have hsum : (∑ a : Fin 4, WP_P5c.guMean (runMax r) τ ρ (Sum.inl a)) +
      ∑ b : Fin 3, WP_P5c.guMean (runMax r) τ ρ (Sum.inr b) =
      Real.pi * runMax r 2 ^ 2 + (Real.pi * τ ^ 2 - lens (runMax r 2) τ ρ) := by
    rw [Fin.sum_univ_castSucc]
    simp only [WP_P5c.guMean, Sum.elim_inl, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h0 : lens 0 τ ρ = 0 := lens_of_nonpos_left le_rfl τ ρ
    rw [h0]
    ring
  have hexp : Real.exp (-∑ a : Fin 4, WP_P5c.guMean (runMax r) τ ρ (Sum.inl a)) *
      Real.exp (-∑ b : Fin 3, WP_P5c.guMean (runMax r) τ ρ (Sum.inr b)) =
      Real.exp (-(Real.pi * runMax r 2 ^ 2 + (Real.pi * τ ^ 2 - lens (runMax r 2) τ ρ))) := by
    rw [← Real.exp_add, ← hsum]
    congr 1
    ring
  have hprod4 : ∏ a : Fin 4, WP_P5c.guMean (runMax r) τ ρ (Sum.inl a) ^ (c (Sum.inl a) : ℕ) /
      ((c (Sum.inl a) : ℕ).factorial : ℝ) =
      (∏ x : Fin 3, (lens (runMax r x) τ ρ - lens (![0, runMax r 0, runMax r 1] x) τ ρ) ^
          (c (Sum.inl x.castSucc) : ℕ) / ((c (Sum.inl x.castSucc) : ℕ).factorial : ℝ)) *
        ((Real.pi * τ ^ 2 - lens (runMax r 2) τ ρ) ^ (c (Sum.inl 3) : ℕ) /
          ((c (Sum.inl 3) : ℕ).factorial : ℝ)) := by
    rw [Fin.prod_univ_castSucc]
    simp only [WP_P5c.guMean, Sum.elim_inl, Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  have hprod3 : ∏ b : Fin 3, WP_P5c.guMean (runMax r) τ ρ (Sum.inr b) ^ (c (Sum.inr b) : ℕ) /
      ((c (Sum.inr b) : ℕ).factorial : ℝ) =
      ∏ x : Fin 3, (Real.pi * (runMax r x ^ 2 - ![0, runMax r 0, runMax r 1] x ^ 2) -
          (lens (runMax r x) τ ρ - lens (![0, runMax r 0, runMax r 1] x) τ ρ)) ^
          (c (Sum.inr x) : ℕ) / ((c (Sum.inr x) : ℕ).factorial : ℝ) := by
    simp only [WP_P5c.guMean, Sum.elim_inr]
  rw [hprod4, hprod3, ← hexp]
  ring

namespace WP_P5c

/-- The areas of the rings. -/
theorem area_ring3 {R : Fin 3 → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h12 : R 1 ≤ R 2)
    (i : Fin 3) : area (ring3 R i) = Real.pi * (R i ^ 2 - (![0, R 0, R 1] : Fin 3 → ℝ) i ^ 2) := by
  have hm := WP_N3a.measurableSet_cdisk ((0 : ℝ), (0 : ℝ))
  have hfin := WP_N3a.volume_cdisk_ne_top ((0 : ℝ), (0 : ℝ))
  fin_cases i
  · change area (cdisk (0, 0) (R 0)) = Real.pi * (R 0 ^ 2 - 0 ^ 2)
    rw [WP_N3a.area_cdisk_eq _ h0]
    ring
  · change area (cdisk (0, 0) (R 1) \ cdisk (0, 0) (R 0)) = Real.pi * (R 1 ^ 2 - R 0 ^ 2)
    rw [area_sdiff_of_subset (cdisk_mono _ h01) (hm _) (hfin _),
      WP_N3a.area_cdisk_eq _ (h0.trans h01), WP_N3a.area_cdisk_eq _ h0]
    ring
  · change area (cdisk (0, 0) (R 2) \ cdisk (0, 0) (R 1)) = Real.pi * (R 2 ^ 2 - R 1 ^ 2)
    rw [area_sdiff_of_subset (cdisk_mono _ h12) (hm _) (hfin _),
      WP_N3a.area_cdisk_eq _ ((h0.trans h01).trans h12), WP_N3a.area_cdisk_eq _ (h0.trans h01)]
    ring

/-- The areas of the rings inside `B(u, τ)`: the differences of lens areas. -/
theorem area_ring3_inter {R : Fin 3 → ℝ} (h01 : R 0 ≤ R 1) (h12 : R 1 ≤ R 2) (u : Pt) (τ : ℝ)
    (i : Fin 3) : area (ring3 R i ∩ cdisk u τ) =
      lens (R i) τ (euclidNorm u) - lens ((![0, R 0, R 1] : Fin 3 → ℝ) i) τ (euclidNorm u) := by
  have hm := WP_N3a.measurableSet_cdisk ((0 : ℝ), (0 : ℝ))
  have hT := WP_N3a.measurableSet_cdisk u τ
  have hfin := WP_N3a.volume_cdisk_ne_top ((0 : ℝ), (0 : ℝ))
  have key : ∀ {s s' : ℝ}, s ≤ s' →
      area ((cdisk (0, 0) s' \ cdisk (0, 0) s) ∩ cdisk u τ) =
        lens s' τ (euclidNorm u) - lens s τ (euclidNorm u) := by
    intro s s' hss
    have e : (cdisk (0, 0) s' \ cdisk (0, 0) s) ∩ cdisk u τ =
        (cdisk (0, 0) s' ∩ cdisk u τ) \ (cdisk (0, 0) s ∩ cdisk u τ) := by
      ext q
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    rw [e, area_sdiff_of_subset (inter_subset_inter_left _ (cdisk_mono _ hss)) ((hm _).inter hT)
      (ne_top_of_le_ne_top (hfin s') (measure_mono inter_subset_left)),
      area_cdisk_origin_inter, area_cdisk_origin_inter]
  fin_cases i
  · change area (cdisk (0, 0) (R 0) ∩ cdisk u τ) =
      lens (R 0) τ (euclidNorm u) - lens 0 τ (euclidNorm u)
    rw [area_cdisk_origin_inter, lens_of_nonpos_left le_rfl, sub_zero]
  · exact key h01
  · exact key h12

/-- The rings have finite area. -/
theorem volume_ring3_ne_top (R : Fin 3 → ℝ) (i : Fin 3) : volume (ring3 R i) ≠ ∞ := by
  have hfin := WP_N3a.volume_cdisk_ne_top ((0 : ℝ), (0 : ℝ))
  fin_cases i
  · exact hfin _
  · exact ne_top_of_le_ne_top (hfin _) (measure_mono sdiff_subset)
  · exact ne_top_of_le_ne_top (hfin _) (measure_mono sdiff_subset)

/-- The rings are measurable. -/
theorem measurableSet_ring3 (R : Fin 3 → ℝ) (i : Fin 3) : MeasurableSet (ring3 R i) := by
  have hm := WP_N3a.measurableSet_cdisk ((0 : ℝ), (0 : ℝ))
  fin_cases i
  · exact hm _
  · exact (hm _).diff (hm _)
  · exact (hm _).diff (hm _)

/-- The rings are bounded. -/
theorem isBounded_ring3 (R : Fin 3 → ℝ) (i : Fin 3) : Bornology.IsBounded (ring3 R i) := by
  fin_cases i
  · exact isBounded_cdisk _ _
  · exact (isBounded_cdisk _ _).subset sdiff_subset
  · exact (isBounded_cdisk _ _).subset sdiff_subset

/-- **The areas of the seven atoms** are the means of `Gu` (paper:2058-2059, :2072-2073). -/
theorem area_guAtom {R : Fin 3 → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1) (h12 : R 1 ≤ R 2)
    (u : Pt) {τ : ℝ} (hτ : 0 ≤ τ) (I : Fin 4 ⊕ Fin 3) :
    area (guAtom R u τ I) = guMean R τ (euclidNorm u) I := by
  have hm := WP_N3a.measurableSet_cdisk ((0 : ℝ), (0 : ℝ))
  have hT := WP_N3a.measurableSet_cdisk u τ
  rcases I with j | i
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [guAtom, guMean, Sum.elim_inl, Fin.snoc_last]
      have h := area_sdiff_add_inter (hm (R 2)) (WP_N3a.volume_cdisk_ne_top u τ)
      rw [inter_comm, area_cdisk_origin_inter, WP_N3a.area_cdisk_eq u hτ] at h
      linarith
    · simp only [guAtom, guMean, Sum.elim_inl, Fin.snoc_castSucc]
      exact area_ring3_inter h01 h12 u τ i
  · simp only [guAtom, guMean, Sum.elim_inr]
    have h := area_sdiff_add_inter hT (volume_ring3_ne_top R i)
    rw [area_ring3_inter h01 h12 u τ i, area_ring3 h0 h01 h12 i] at h
    linarith

/-- The atoms are measurable. -/
theorem measurableSet_guAtom (R : Fin 3 → ℝ) (u : Pt) (τ : ℝ) (I : Fin 4 ⊕ Fin 3) :
    MeasurableSet (guAtom R u τ I) := by
  have hm := WP_N3a.measurableSet_cdisk ((0 : ℝ), (0 : ℝ))
  have hT := WP_N3a.measurableSet_cdisk u τ
  rcases I with j | i
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [guAtom, Sum.elim_inl, Fin.snoc_last]
      exact hT.diff (hm _)
    · simp only [guAtom, Sum.elim_inl, Fin.snoc_castSucc]
      exact (measurableSet_ring3 R i).inter hT
  · simp only [guAtom, Sum.elim_inr]
    exact (measurableSet_ring3 R i).diff hT

/-- The atoms are bounded. -/
theorem isBounded_guAtom (R : Fin 3 → ℝ) (u : Pt) (τ : ℝ) (I : Fin 4 ⊕ Fin 3) :
    Bornology.IsBounded (guAtom R u τ I) := by
  rcases I with j | i
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [guAtom, Sum.elim_inl, Fin.snoc_last]
      exact (isBounded_cdisk _ _).subset sdiff_subset
    · simp only [guAtom, Sum.elim_inl, Fin.snoc_castSucc]
      exact (isBounded_ring3 R i).subset inter_subset_left
  · simp only [guAtom, Sum.elim_inr]
    exact (isBounded_ring3 R i).subset sdiff_subset

open Classical in
/-- The atom of a point of the plane (meaningful for the points of the atoms). -/
def guLabel (R : Fin 3 → ℝ) (u : Pt) (τ : ℝ) (q : Pt) : Fin 4 ⊕ Fin 3 :=
  if q ∈ cdisk u τ then
    (if q ∈ cdisk (0, 0) (R 0) then Sum.inl 0 else if q ∈ cdisk (0, 0) (R 1) then Sum.inl 1
      else if q ∈ cdisk (0, 0) (R 2) then Sum.inl 2 else Sum.inl 3)
  else
    (if q ∈ cdisk (0, 0) (R 0) then Sum.inr 0 else if q ∈ cdisk (0, 0) (R 1) then Sum.inr 1
      else Sum.inr 2)

/-- A point of an atom has that atom as its label. -/
theorem guLabel_eq {R : Fin 3 → ℝ} (h01 : R 0 ≤ R 1) (h12 : R 1 ≤ R 2) (u : Pt) (τ : ℝ)
    {I : Fin 4 ⊕ Fin 3} {q : Pt} (hq : q ∈ guAtom R u τ I) : guLabel R u τ q = I := by
  have n01 := cdisk_mono ((0 : ℝ), (0 : ℝ)) h01 (a := q)
  have n12 := cdisk_mono ((0 : ℝ), (0 : ℝ)) h12 (a := q)
  rcases I with j | i
  · induction j using Fin.lastCases with
    | last =>
      have hq' : q ∈ cdisk u τ \ cdisk (0, 0) (R 2) := hq
      have h1 : q ∉ cdisk (0, 0) (R 1) := fun h => hq'.2 (n12 h)
      have h0 : q ∉ cdisk (0, 0) (R 0) := fun h => h1 (n01 h)
      simp only [guLabel, hq'.1, hq'.2, h0, h1, ite_true, ite_false]
      rfl
    | cast i =>
      fin_cases i
      · have hq' : q ∈ cdisk (0, 0) (R 0) ∩ cdisk u τ := hq
        simp only [guLabel, hq'.1, hq'.2, ite_true]
        rfl
      · have hq' : q ∈ (cdisk (0, 0) (R 1) \ cdisk (0, 0) (R 0)) ∩ cdisk u τ := hq
        simp only [guLabel, hq'.1.1, hq'.1.2, hq'.2, ite_true, ite_false]
        rfl
      · have hq' : q ∈ (cdisk (0, 0) (R 2) \ cdisk (0, 0) (R 1)) ∩ cdisk u τ := hq
        have h0 : q ∉ cdisk (0, 0) (R 0) := fun h => hq'.1.2 (n01 h)
        simp only [guLabel, hq'.1.1, hq'.1.2, hq'.2, h0, ite_true, ite_false]
        rfl
  · fin_cases i
    · have hq' : q ∈ cdisk (0, 0) (R 0) \ cdisk u τ := hq
      simp only [guLabel, hq'.1, hq'.2, ite_true, ite_false]
      rfl
    · have hq' : q ∈ (cdisk (0, 0) (R 1) \ cdisk (0, 0) (R 0)) \ cdisk u τ := hq
      simp only [guLabel, hq'.1.1, hq'.1.2, hq'.2, ite_true, ite_false]
      rfl
    · have hq' : q ∈ (cdisk (0, 0) (R 2) \ cdisk (0, 0) (R 1)) \ cdisk u τ := hq
      have h0 : q ∉ cdisk (0, 0) (R 0) := fun h => hq'.1.2 (n01 h)
      simp only [guLabel, hq'.1.2, hq'.2, h0, ite_false]
      rfl

/-- The seven atoms are pairwise disjoint. -/
theorem pairwise_disjoint_guAtom {R : Fin 3 → ℝ} (h01 : R 0 ≤ R 1) (h12 : R 1 ≤ R 2) (u : Pt)
    (τ : ℝ) : Pairwise (Function.onFun Disjoint (guAtom R u τ)) := by
  intro I J hIJ
  rw [Function.onFun, Set.disjoint_left]
  intro q hI hJ
  exact hIJ ((guLabel_eq h01 h12 u τ hI).symm.trans (guLabel_eq h01 h12 u τ hJ))

end WP_P5c

namespace WP_P5c

/-- The atoms inside `B(u, τ)` that lie in the rings. -/
theorem guAtom_inl_castSucc (R : Fin 3 → ℝ) (u : Pt) (τ : ℝ) (i : Fin 3) :
    guAtom R u τ (Sum.inl i.castSucc) = ring3 R i ∩ cdisk u τ := by
  simp only [guAtom, Sum.elim_inl, Fin.snoc_castSucc]

/-- The ring counts split by `B(u, τ)`. -/
theorem countIn_ring3 {m N : ℕ} (z : Fin m → Tor) (R : Fin 3 → ℝ) (u : Pt) (τ : ℝ) (i : Fin 3) :
    countIn z (torLift N ⁻¹' ring3 R i) =
      countIn z (torLift N ⁻¹' guAtom R u τ (Sum.inl i.castSucc)) +
        countIn z (torLift N ⁻¹' guAtom R u τ (Sum.inr i)) := by
  rw [guAtom_inl_castSucc]
  exact (countIn_inter_add_sdiff z (torLift N ⁻¹' ring3 R i) (torLift N ⁻¹' cdisk u τ)).symm

/-- The count of a disk around the origin is the sum of the counts of the rings inside it. -/
theorem countIn_disk_eq_rings {m N : ℕ} (z : Fin m → Tor) {R : Fin 3 → ℝ} (h01 : R 0 ≤ R 1)
    (h12 : R 1 ≤ R 2) :
    countIn z (torLift N ⁻¹' cdisk (0, 0) (R 0)) = countIn z (torLift N ⁻¹' ring3 R 0) ∧
      countIn z (torLift N ⁻¹' cdisk (0, 0) (R 1)) =
        countIn z (torLift N ⁻¹' ring3 R 0) + countIn z (torLift N ⁻¹' ring3 R 1) ∧
      countIn z (torLift N ⁻¹' cdisk (0, 0) (R 2)) =
        countIn z (torLift N ⁻¹' ring3 R 0) + countIn z (torLift N ⁻¹' ring3 R 1) +
          countIn z (torLift N ⁻¹' ring3 R 2) := by
  have e1 := countIn_add_sdiff_of_subset z
    (preimage_mono (f := torLift N) (cdisk_mono ((0 : ℝ), (0 : ℝ)) h01))
  have e2 := countIn_add_sdiff_of_subset z
    (preimage_mono (f := torLift N) (cdisk_mono ((0 : ℝ), (0 : ℝ)) h12))
  refine ⟨rfl, ?_, ?_⟩
  · exact e1.symm
  · rw [← e2, ← e1]
    rfl

/-- The sums over `j ≤ i` in `Fin 3`. -/
theorem sum_filter_le_fin_three (f : Fin 3 → ℕ) :
    (∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), f j) = f 0 ∧
      (∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 3)), f j) = f 0 + f 1 ∧
      (∑ j ∈ Finset.univ.filter (· ≤ (2 : Fin 3)), f j) = f 0 + f 1 + f 2 := by
  have h0 : Finset.univ.filter (· ≤ (0 : Fin 3)) = {0} := by decide
  have h1 : Finset.univ.filter (· ≤ (1 : Fin 3)) = {0, 1} := by decide
  have h2 : Finset.univ.filter (· ≤ (2 : Fin 3)) = Finset.univ := by decide
  refine ⟨by rw [h0, Finset.sum_singleton], by rw [h1, Finset.sum_pair (by decide)], ?_⟩
  rw [h2, Fin.sum_univ_three]

/-- **The event of `Gu` as an event of the seven atom counts**: the conditions on the counts in
the disks `B(o, R_i)` and in `B(u, τ)` are the conditions of `guEvent` on the atom counts. -/
theorem guEvent_iff {m N : ℕ} (z : Fin m → Tor) {R : Fin 3 → ℝ} (h01 : R 0 ≤ R 1)
    (h12 : R 1 ≤ R 2) (u : Pt) (τ ρ : ℝ) :
    ((∀ i : Fin 3, countIn z (torLift N ⁻¹' cdisk (0, 0) (R i)) +
        (if ρ ≤ R i then 1 else 0) ≤ (i : ℕ)) ∧
      countIn z (torLift N ⁻¹' cdisk u τ) + (if ρ ≤ τ then 1 else 0) ≤ 2) ↔
      (fun I => countIn z (torLift N ⁻¹' guAtom R u τ I)) ∈ guEvent R τ ρ := by
  obtain ⟨d0, d1, d2⟩ := countIn_disk_eq_rings z (N := N) h01 h12
  obtain ⟨s0, s1, s2⟩ := sum_filter_le_fin_three
    (fun j => countIn z (torLift N ⁻¹' guAtom R u τ (Sum.inl j.castSucc)) +
      countIn z (torLift N ⁻¹' guAtom R u τ (Sum.inr j)))
  have r0 := countIn_ring3 z (N := N) R u τ 0
  have r1 := countIn_ring3 z (N := N) R u τ 1
  have r2 := countIn_ring3 z (N := N) R u τ 2
  -- the ball around `u`
  have hT : countIn z (torLift N ⁻¹' cdisk u τ) =
      ∑ j : Fin 4, countIn z (torLift N ⁻¹' guAtom R u τ (Sum.inl j)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_three]
    simp only [guAtom_inl_castSucc]
    have hlast : guAtom R u τ (Sum.inl (Fin.last 3)) = cdisk u τ \ cdisk (0, 0) (R 2) := by
      simp only [guAtom, Sum.elim_inl, Fin.snoc_last]
    rw [hlast]
    have a := countIn_inter_add_sdiff z (torLift N ⁻¹' cdisk u τ) (torLift N ⁻¹' cdisk (0, 0) (R 2))
    have b1 := countIn_add_sdiff_of_subset z
      (inter_subset_inter_left (torLift N ⁻¹' cdisk u τ)
        (preimage_mono (f := torLift N) (cdisk_mono ((0 : ℝ), (0 : ℝ)) h01)))
    have b2 := countIn_add_sdiff_of_subset z
      (inter_subset_inter_left (torLift N ⁻¹' cdisk u τ)
        (preimage_mono (f := torLift N) (cdisk_mono ((0 : ℝ), (0 : ℝ)) h12)))
    have e1 : ((torLift N ⁻¹' cdisk (0, 0) (R 1)) ∩ (torLift N ⁻¹' cdisk u τ)) \
        ((torLift N ⁻¹' cdisk (0, 0) (R 0)) ∩ (torLift N ⁻¹' cdisk u τ)) =
        torLift N ⁻¹' (ring3 R 1 ∩ cdisk u τ) := by
      change _ = torLift N ⁻¹' ((cdisk (0, 0) (R 1) \ cdisk (0, 0) (R 0)) ∩ cdisk u τ)
      ext w
      simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage]
      tauto
    have e2 : ((torLift N ⁻¹' cdisk (0, 0) (R 2)) ∩ (torLift N ⁻¹' cdisk u τ)) \
        ((torLift N ⁻¹' cdisk (0, 0) (R 1)) ∩ (torLift N ⁻¹' cdisk u τ)) =
        torLift N ⁻¹' (ring3 R 2 ∩ cdisk u τ) := by
      change _ = torLift N ⁻¹' ((cdisk (0, 0) (R 2) \ cdisk (0, 0) (R 1)) ∩ cdisk u τ)
      ext w
      simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage]
      tauto
    rw [inter_comm (torLift N ⁻¹' cdisk u τ)] at a
    rw [e1] at b1
    rw [e2] at b2
    rw [← a, ← b2, ← b1]
    rfl
  constructor
  · rintro ⟨h, hu⟩
    refine ⟨fun i => ?_, by rw [← hT]; exact hu⟩
    have hi := h i
    fin_cases i
    · change (∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), _) + _ ≤ 0
      rw [s0, ← r0, ← d0]
      exact hi
    · change (∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 3)), _) + _ ≤ 1
      rw [s1, ← r0, ← r1, ← d1]
      exact hi
    · change (∑ j ∈ Finset.univ.filter (· ≤ (2 : Fin 3)), _) + _ ≤ 2
      rw [s2, ← r0, ← r1, ← r2, ← d2]
      exact hi
  · rintro ⟨h, hu⟩
    refine ⟨fun i => ?_, by rw [hT]; exact hu⟩
    have hi := h i
    fin_cases i
    · change (∑ j ∈ Finset.univ.filter (· ≤ (0 : Fin 3)), _) + _ ≤ 0 at hi
      rw [s0, ← r0, ← d0] at hi
      exact hi
    · change (∑ j ∈ Finset.univ.filter (· ≤ (1 : Fin 3)), _) + _ ≤ 1 at hi
      rw [s1, ← r0, ← r1, ← d1] at hi
      exact hi
    · change (∑ j ∈ Finset.univ.filter (· ≤ (2 : Fin 3)), _) + _ ≤ 2 at hi
      rw [s2, ← r0, ← r1, ← r2, ← d2] at hi
      exact hi

/-- The running maxima are nondecreasing and nonnegative when `r 0 ≥ 0`. -/
theorem runMax_mono (r : Fin 3 → ℝ) :
    runMax r 0 ≤ runMax r 1 ∧ runMax r 1 ≤ runMax r 2 := by
  simp only [runMax, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨le_max_left _ _, le_max_left _ _⟩

end WP_P5c

open Classical in
/-- **Lemma 8.23 at finite n with its Poisson limit, as counts** (`lem:Gform`, paper:2055-2073):
for fixed radii `r` with `r 0 ≥ 0`, a fixed point `u` and `τ ≥ 0`, the probability that, for
`i = 0, 1, 2`, at most `i` of the free points together with `u` (when `|u| ≤ R_i`) have their
representatives in the disk `B(o, R_i)`, `R = runMax r`, and at most `2` free points together with
the origin (when `|u| ≤ τ`) in `B(u, τ)`, tends to `G(r₁, r₂, r₃, τ; |u|)`. -/
theorem tendsto_torPi_Gu_count (k : ℕ) (r : Fin 3 → ℝ) (hr : 0 ≤ r 0) (u : Pt) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    Tendsto (fun m : ℕ => torPi m {z |
      (∀ i : Fin 3, countIn z (torLift (k + m + 1) ⁻¹' cdisk (0, 0) (runMax r i)) +
          (if euclidNorm u ≤ runMax r i then 1 else 0) ≤ (i : ℕ)) ∧
        countIn z (torLift (k + m + 1) ⁻¹' cdisk u τ) +
          (if euclidNorm u ≤ τ then 1 else 0) ≤ 2}) atTop
      (𝓝 (ENNReal.ofReal (Gu r τ (euclidNorm u)))) := by
  obtain ⟨h01, h12⟩ := WP_P5c.runMax_mono r
  have h0 : 0 ≤ runMax r 0 := hr
  have h := tendsto_torPi_torLift_free k 3 (WP_P5c.guAtom (runMax r) u τ)
    (WP_P5c.measurableSet_guAtom _ u τ) (WP_P5c.isBounded_guAtom _ u τ)
    (WP_P5c.pairwise_disjoint_guAtom h01 h12 u τ) (WP_P5c.guEvent (runMax r) τ (euclidNorm u))
    (fun c hc I => WP_P5c.lt_three_of_mem_guEvent hc I)
  simp only [WP_P5c.area_guAtom h0 h01 h12 u hτ] at h
  rw [sum_guEvent_eq_Gu] at h
  refine h.congr fun m => ?_
  congr 1
  ext z
  exact (WP_P5c.guEvent_iff z h01 h12 u τ (euclidNorm u)).symm

namespace WP_P5c

/-- Conditions on a monotone count at the running maxima: `f(r₀) < 1`, `f(r₁) < 2`, `f(r₂) < 3`
hold exactly when `f(R_i) ≤ i` for the running maxima `R = runMax r`. -/
theorem runMax_count_iff {f : ℝ → ℕ} (hf : Monotone f) (r : Fin 3 → ℝ) :
    (f (r 0) < 1 ∧ f (r 1) < 2 ∧ f (r 2) < 3) ↔ ∀ i : Fin 3, f (runMax r i) ≤ (i : ℕ) := by
  have e0 : f (runMax r 0) = f (r 0) := rfl
  have e1 : f (runMax r 1) = max (f (r 0)) (f (r 1)) := hf.map_max
  have e2 : f (runMax r 2) = max (max (f (r 0)) (f (r 1))) (f (r 2)) := by
    change f (max (max (r 0) (r 1)) (r 2)) = _
    rw [hf.map_max, hf.map_max]
  constructor
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i
    · change f (runMax r 0) ≤ 0
      omega
    · change f (runMax r 1) ≤ 1
      rw [e1]
      omega
    · change f (runMax r 2) ≤ 2
      rw [e2]
      omega
  · intro h
    have h0 : f (runMax r 0) ≤ 0 := h 0
    have h1 : f (runMax r 1) ≤ 1 := h 1
    have h2 : f (runMax r 2) ≤ 2 := h 2
    rw [e1] at h1
    rw [e2] at h2
    omega

/-- The count of a disk around the origin together with an indicator is monotone in the radius. -/
theorem monotone_countIn_disk_add {m N : ℕ} (z : Fin m → Tor) (ρ : ℝ) :
    Monotone fun s : ℝ => countIn z (torLift N ⁻¹' cdisk (0, 0) s) +
      (if ρ ≤ s then 1 else 0) := by
  intro s s' hss
  have h1 := countIn_le_of_subset z (preimage_mono (f := torLift N)
    (cdisk_mono ((0 : ℝ), (0 : ℝ)) hss))
  have h2 : (if ρ ≤ s then 1 else 0) ≤ (if ρ ≤ s' then 1 else 0) := by
    split_ifs with ha hb
    · exact le_rfl
    · exact absurd (ha.trans hss) hb
    · exact Nat.zero_le _
    · exact le_rfl
  exact Nat.add_le_add h1 h2

/-- The count of a disk around the origin is monotone in the radius. -/
theorem monotone_countIn_disk {m N : ℕ} (z : Fin m → Tor) :
    Monotone fun s : ℝ => countIn z (torLift N ⁻¹' cdisk (0, 0) s) :=
  fun _ _ hss => countIn_le_of_subset z (preimage_mono (f := torLift N)
    (cdisk_mono ((0 : ℝ), (0 : ℝ)) hss))

end WP_P5c

/-- **Lemma 8.23 at finite n with its Poisson limit** (`lem:Gform`, paper:2055-2073): in a sample of
`1 + m + 1` points with the origin, one marked plane point `v 0` and `m` free points, the
probability of `d₁(o) > r₁`, `d₂(o) > r₂`, `d₃(o) > r₃` and `d₃(u) > τ` at the marked point `u`
tends to `G(r₁, r₂, r₃, τ; |v 0|)` (`Gu`), for `r 0 ≥ 0` and `τ ≥ 0`. -/
theorem tendsto_torPi_Gu (r : Fin 3 → ℝ) (hr : 0 ≤ r 0) {τ : ℝ} (hτ : 0 ≤ τ) (v : Fin 1 → Pt) :
    Tendsto (fun m : ℕ => torPi m {z |
      r 0 < kth (Dn (marked (1 + m + 1) v z)) 1 (stdTuple 1 m 0) ∧
        r 1 < kth (Dn (marked (1 + m + 1) v z)) 2 (stdTuple 1 m 0) ∧
        r 2 < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∧
        τ < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)}) atTop
      (𝓝 (ENNReal.ofReal (Gu r τ (euclidNorm (v 0))))) := by
  refine (tendsto_torPi_Gu_count 1 r hr (v 0) hτ).congr' ?_
  filter_upwards [WP_P5c.eventually_mem_cubeQ_size 1 (v 0), WP_P5c.eventually_torBall_eq 1 (v 0) τ,
    eventually_ge_atTop 2] with m hv hball hm
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  rw [← kth_three, ← kth_three, lt_kth_marked_one_origin_iff (le_refl 1) (by omega) v hv z,
    lt_kth_marked_one_origin_iff (by norm_num) (by omega) v hv z,
    lt_kth_marked_one_origin_iff (by norm_num) (by omega) v hv z,
    lt_kth_marked_one_point_iff (by norm_num) (by omega) v hv z, hball]
  have h := WP_P5c.runMax_count_iff (WP_P5c.monotone_countIn_disk_add z (N := 1 + m + 1)
    (euclidNorm (v 0))) r
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h.mpr h1 |>.1, (h.mpr h1).2.1, (h.mpr h1).2.2, by omega⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨h.mp ⟨h0, h1, h2⟩, by omega⟩

/-! ### The law without marked points -/

namespace WP_P5c

/-- The count vectors of the event of `G0` on the three rings. -/
def g0Event : Set (Fin 3 → ℕ) := {c | c 0 ≤ 0 ∧ c 0 + c 1 ≤ 1 ∧ c 0 + c 1 + c 2 ≤ 2}

/-- The means of the three ring counts. -/
def g0Mean (R : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  Real.pi * (R i ^ 2 - (![0, R 0, R 1] : Fin 3 → ℝ) i ^ 2)

/-- The ring counts of the event of `G0` are at most `2`. -/
theorem lt_three_of_mem_g0Event {c : Fin 3 → ℕ} (hc : c ∈ g0Event) (i : Fin 3) : c i < 3 := by
  obtain ⟨h0, h1, h2⟩ := hc
  fin_cases i
  · change c 0 < 3
    omega
  · change c 1 < 3
    omega
  · change c 2 < 3
    omega

/-- The event of `G0` as an event of the ring counts. -/
theorem g0Event_iff {m N : ℕ} (z : Fin m → Tor) {R : Fin 3 → ℝ} (h01 : R 0 ≤ R 1)
    (h12 : R 1 ≤ R 2) :
    (∀ i : Fin 3, countIn z (torLift N ⁻¹' cdisk (0, 0) (R i)) ≤ (i : ℕ)) ↔
      (fun i => countIn z (torLift N ⁻¹' ring3 R i)) ∈ g0Event := by
  obtain ⟨d0, d1, d2⟩ := countIn_disk_eq_rings z (N := N) h01 h12
  constructor
  · intro h
    have h0 : countIn z (torLift N ⁻¹' cdisk (0, 0) (R 0)) ≤ 0 := h 0
    have h1 : countIn z (torLift N ⁻¹' cdisk (0, 0) (R 1)) ≤ 1 := h 1
    have h2 : countIn z (torLift N ⁻¹' cdisk (0, 0) (R 2)) ≤ 2 := h 2
    refine ⟨?_, ?_, ?_⟩
    · change countIn z (torLift N ⁻¹' ring3 R 0) ≤ 0
      omega
    · change countIn z (torLift N ⁻¹' ring3 R 0) + countIn z (torLift N ⁻¹' ring3 R 1) ≤ 1
      omega
    · change countIn z (torLift N ⁻¹' ring3 R 0) + countIn z (torLift N ⁻¹' ring3 R 1) +
        countIn z (torLift N ⁻¹' ring3 R 2) ≤ 2
      omega
  · rintro ⟨h0, h1, h2⟩ i
    change countIn z (torLift N ⁻¹' ring3 R 0) ≤ 0 at h0
    change countIn z (torLift N ⁻¹' ring3 R 0) + countIn z (torLift N ⁻¹' ring3 R 1) ≤ 1 at h1
    change countIn z (torLift N ⁻¹' ring3 R 0) + countIn z (torLift N ⁻¹' ring3 R 1) +
      countIn z (torLift N ⁻¹' ring3 R 2) ≤ 2 at h2
    fin_cases i
    · change countIn z (torLift N ⁻¹' cdisk (0, 0) (R 0)) ≤ 0
      omega
    · change countIn z (torLift N ⁻¹' cdisk (0, 0) (R 1)) ≤ 1
      omega
    · change countIn z (torLift N ⁻¹' cdisk (0, 0) (R 2)) ≤ 2
      omega

/-- The rings are pairwise disjoint. -/
theorem pairwise_disjoint_ring3 {R : Fin 3 → ℝ} (h01 : R 0 ≤ R 1) :
    Pairwise (Function.onFun Disjoint (ring3 R)) := by
  have n01 := cdisk_mono ((0 : ℝ), (0 : ℝ)) h01
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro q hi hj
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hij rfl
    | (change q ∈ cdisk (0, 0) (R 0) at hi
       first
       | (change q ∈ cdisk (0, 0) (R 1) \ cdisk (0, 0) (R 0) at hj; exact hj.2 hi)
       | (change q ∈ cdisk (0, 0) (R 2) \ cdisk (0, 0) (R 1) at hj; exact hj.2 (n01 hi)))
    | (change q ∈ cdisk (0, 0) (R 1) \ cdisk (0, 0) (R 0) at hi
       first
       | (change q ∈ cdisk (0, 0) (R 0) at hj; exact hi.2 hj)
       | (change q ∈ cdisk (0, 0) (R 2) \ cdisk (0, 0) (R 1) at hj; exact hj.2 hi.1))
    | (change q ∈ cdisk (0, 0) (R 2) \ cdisk (0, 0) (R 1) at hi
       first
       | (change q ∈ cdisk (0, 0) (R 0) at hj; exact hi.2 (n01 hj))
       | (change q ∈ cdisk (0, 0) (R 1) \ cdisk (0, 0) (R 0) at hj; exact hi.2 hj.1))

end WP_P5c

open Classical in
/-- **`G0` on the product Poisson law** (Lemma 8.23 with `τ = 0`, paper:2070-2071): the finite
Poisson sum over the ring counts of `g0Event` with the ring areas as means is `G0 r`. -/
theorem sum_g0Event_eq_G0 (r : Fin 3 → ℝ) :
    (∑ c : Fin 3 → Fin 3, if (fun i => (c i : ℕ)) ∈ WP_P5c.g0Event then
      ∏ i, pw (WP_P5c.g0Mean (runMax r) i) (c i) else 0) = G0 r := by
  simp only [sum_pi_fin_succ, Fin.sum_univ_three, Fintype.sum_unique]
  simp only [WP_P5c.g0Event, mem_ofPred_eq, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num
  simp only [pw_zero, pw_one, pw_two]
  have hexp : Real.exp (-(Real.pi * runMax r 2 ^ 2)) = Real.exp (-WP_P5c.g0Mean (runMax r) 0) *
      Real.exp (-WP_P5c.g0Mean (runMax r) 1) * Real.exp (-WP_P5c.g0Mean (runMax r) 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [WP_P5c.g0Mean, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  simp only [G0]
  rw [hexp]
  simp only [WP_P5c.g0Mean, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

open Classical in
/-- **`G0` at finite n with its Poisson limit, as counts** (Lemma 8.23 with `τ = 0`): for
`r 0 ≥ 0`, the probability that at most `i` of the free points have their representatives in
`B(o, R_i)`, `R = runMax r`, tends to `G0 r`. -/
theorem tendsto_torPi_G0_count (k : ℕ) (r : Fin 3 → ℝ) (hr : 0 ≤ r 0) :
    Tendsto (fun m : ℕ => torPi m {z | ∀ i : Fin 3,
      countIn z (torLift (k + m + 1) ⁻¹' cdisk (0, 0) (runMax r i)) ≤ (i : ℕ)}) atTop
      (𝓝 (ENNReal.ofReal (G0 r))) := by
  obtain ⟨h01, h12⟩ := WP_P5c.runMax_mono r
  have h0 : 0 ≤ runMax r 0 := hr
  have h := tendsto_torPi_torLift_free k 3 (WP_P5c.ring3 (runMax r))
    (WP_P5c.measurableSet_ring3 _) (WP_P5c.isBounded_ring3 _)
    (WP_P5c.pairwise_disjoint_ring3 h01) WP_P5c.g0Event
    (fun c hc i => WP_P5c.lt_three_of_mem_g0Event hc i)
  have harea : ∀ i, area (WP_P5c.ring3 (runMax r) i) = WP_P5c.g0Mean (runMax r) i :=
    fun i => WP_P5c.area_ring3 h0 h01 h12 i
  simp only [harea] at h
  rw [sum_g0Event_eq_G0] at h
  refine h.congr fun m => ?_
  congr 1
  ext z
  exact (WP_P5c.g0Event_iff z h01 h12).symm

/-- **`G0` at finite n with its Poisson limit** (Lemma 8.23 with `τ = 0`, the law
`P^o(d₁(o) > r₁, d₂(o) > r₂, d₃(o) > r₃)` of paper:2070-2071): in a sample of `0 + m + 1` points
with the origin and `m` free points, the probability tends to `G0 r` for `r 0 ≥ 0`. -/
theorem tendsto_torPi_G0 (r : Fin 3 → ℝ) (hr : 0 ≤ r 0) (v : Fin 0 → Pt) :
    Tendsto (fun m : ℕ => torPi m {z |
      r 0 < kth (Dn (marked (0 + m + 1) v z)) 1 (stdTuple 0 m 0) ∧
        r 1 < kth (Dn (marked (0 + m + 1) v z)) 2 (stdTuple 0 m 0) ∧
        r 2 < third (Dn (marked (0 + m + 1) v z)) (stdTuple 0 m 0)}) atTop
      (𝓝 (ENNReal.ofReal (G0 r))) := by
  refine (tendsto_torPi_G0_count 0 r hr).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  rw [← kth_three, lt_kth_marked_zero_iff (le_refl 1) (by omega) v z,
    lt_kth_marked_zero_iff (by norm_num) (by omega) v z,
    lt_kth_marked_zero_iff (by norm_num) (by omega) v z]
  exact (WP_P5c.runMax_count_iff (WP_P5c.monotone_countIn_disk z) r).symm

open Classical in
/-- `G0 r ≥ 0` for `r 0 ≥ 0`. -/
theorem G0_nonneg {r : Fin 3 → ℝ} (hr : 0 ≤ r 0) : 0 ≤ G0 r := by
  obtain ⟨h01, h12⟩ := WP_P5c.runMax_mono r
  rw [← sum_g0Event_eq_G0]
  refine Finset.sum_nonneg fun c _ => ?_
  split_ifs
  · refine Finset.prod_nonneg fun i _ => pw_nonneg ?_ _
    unfold WP_P5c.g0Mean
    rw [← WP_P5c.area_ring3 (R := runMax r) hr h01 h12 i]
    exact ENNReal.toReal_nonneg
  · exact le_rfl

open Classical in
/-- `G(r, τ; ρ) ≥ 0` for `r 0 ≥ 0`, `τ ≥ 0` and `ρ ≥ 0`. -/
theorem Gu_nonneg {r : Fin 3 → ℝ} (hr : 0 ≤ r 0) {τ ρ : ℝ} (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) :
    0 ≤ Gu r τ ρ := by
  obtain ⟨h01, h12⟩ := WP_P5c.runMax_mono r
  have hn : euclidNorm (ρ, 0) = ρ := by
    unfold euclidNorm
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq hρ
  rw [← sum_guEvent_eq_Gu]
  refine Finset.sum_nonneg fun c _ => ?_
  split_ifs
  · refine Finset.prod_nonneg fun I _ => pw_nonneg ?_ _
    rw [← hn, ← WP_P5c.area_guAtom (R := runMax r) hr h01 h12 (ρ, 0) hτ I]
    exact ENNReal.toReal_nonneg
  · exact le_rfl

/-! ### Cells and corner sums (8.12) -/

/-- **The corner sum (8.12) at finite n** (paper:2045-2052): for a cell with `a ≤ a'`, `b ≤ b'`,
`s ≤ s'` and measurable `d₁`, `d₂`, `d₃`, the probability of `S` and the cell is the alternating
sum over the eight corners of the probabilities of `S` and `d₁ > ·`, `d₂ > ·`, `d₃ > ·`. -/
theorem toReal_cell_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (C : GapCell) (hC : C.a ≤ C.a' ∧ C.b ≤ C.b' ∧ C.s ≤ C.s') (S : Set Ω) {d₁ d₂ d₃ : Ω → ℝ}
    (h₁ : Measurable d₁) (h₂ : Measurable d₂) (h₃ : Measurable d₃) :
    (μ (S ∩ {ω | (d₁ ω, d₂ ω, d₃ ω) ∈ C.box})).toReal =
      ∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
        (μ (S ∩ {ω | C.corner e 0 < d₁ ω ∧ C.corner e 1 < d₂ ω ∧ C.corner e 2 < d₃ ω})).toReal := by
  set d : Fin 3 → Ω → ℝ := ![d₁, d₂, d₃] with hd
  set lo : Fin 3 → ℝ := ![C.a, C.b, C.s] with hlo
  set hi : Fin 3 → ℝ := ![C.a', C.b', C.s'] with hhi
  have hmeas : ∀ j, Measurable (d j) := by
    intro j
    fin_cases j
    · exact h₁
    · exact h₂
    · exact h₃
  have hY : ∀ j, MeasurableSet {ω | hi j < d j ω} := fun j =>
    measurableSet_lt measurable_const (hmeas j)
  have hYX : ∀ j, {ω | hi j < d j ω} ⊆ {ω | lo j < d j ω} := by
    intro j ω hω
    have hlh : lo j ≤ hi j := by
      fin_cases j
      · exact hC.1
      · exact hC.2.1
      · exact hC.2.2
    exact lt_of_le_of_lt hlh hω
  have h := toReal_inter_iInter_sdiff μ S (fun j => {ω | lo j < d j ω})
    (fun j => {ω | hi j < d j ω}) hY hYX
  have hL : S ∩ {ω | (d₁ ω, d₂ ω, d₃ ω) ∈ C.box} =
      S ∩ ⋂ j, ({ω | lo j < d j ω} \ {ω | hi j < d j ω}) := by
    rw [WP_P5c.inter_iInter_fin_three]
    ext ω
    simp only [GapCell.box, mem_inter_iff, mem_ofPred_eq, Set.mem_prod, mem_Ioc, Set.mem_sdiff,
      not_lt, hd, hlo, hhi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    tauto
  rw [hL, h]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 3
  rw [WP_P5c.inter_iInter_fin_three]
  ext ω
  simp only [GapCell.corner, mem_inter_iff, hd, hlo, hhi, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mem_ofPred_eq]
  cases e 0 <;> cases e 1 <;> cases e 2 <;> simp only [ite_true, ite_false, mem_ofPred_eq,
    Bool.false_eq_true] <;> tauto

/-- The corner sum (8.12) at finite n for an event `(d₁, d₂, d₃) ∈ C ∧ P`. -/
theorem toReal_cell_and_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (C : GapCell) (hC : C.a ≤ C.a' ∧ C.b ≤ C.b' ∧ C.s ≤ C.s') (P : Ω → Prop)
    {d₁ d₂ d₃ : Ω → ℝ} (h₁ : Measurable d₁) (h₂ : Measurable d₂) (h₃ : Measurable d₃) :
    (μ {ω | (d₁ ω, d₂ ω, d₃ ω) ∈ C.box ∧ P ω}).toReal =
      ∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
        (μ {ω | C.corner e 0 < d₁ ω ∧ C.corner e 1 < d₂ ω ∧ C.corner e 2 < d₃ ω ∧ P ω}).toReal := by
  have h := toReal_cell_eq μ C hC {ω | P ω} h₁ h₂ h₃
  have e1 : {ω | P ω} ∩ {ω | (d₁ ω, d₂ ω, d₃ ω) ∈ C.box} =
      {ω | (d₁ ω, d₂ ω, d₃ ω) ∈ C.box ∧ P ω} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto
  have e2 : ∀ e : Fin 3 → Bool,
      {ω | P ω} ∩ {ω | C.corner e 0 < d₁ ω ∧ C.corner e 1 < d₂ ω ∧ C.corner e 2 < d₃ ω} =
        {ω | C.corner e 0 < d₁ ω ∧ C.corner e 1 < d₂ ω ∧ C.corner e 2 < d₃ ω ∧ P ω} := by
    intro e
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto
  simp only [e1, e2] at h
  exact h

/-- **The probability of a cell tends to the corner sum of `G0`** (paper:2052, Lemma 8.23 with
`τ = 0`): for a cell with `0 ≤ a ≤ a'`, `0 ≤ b ≤ b'`, `0 ≤ s ≤ s'`, `P_m(C) → ∑_e (-1)^{|e|}
G0(corner e)`. -/
theorem tendsto_torPi_cell_G0 (C : GapCell)
    (hC : 0 ≤ C.a ∧ C.a ≤ C.a' ∧ 0 ≤ C.b ∧ C.b ≤ C.b' ∧ 0 ≤ C.s ∧ C.s ≤ C.s') (v : Fin 0 → Pt) :
    Tendsto (fun m : ℕ => (torPi m {z | (kth (Dn (marked (0 + m + 1) v z)) 1 (stdTuple 0 m 0),
        kth (Dn (marked (0 + m + 1) v z)) 2 (stdTuple 0 m 0),
        third (Dn (marked (0 + m + 1) v z)) (stdTuple 0 m 0)) ∈ C.box}).toReal) atTop
      (𝓝 (cornerSum C G0)) := by
  have hC' : C.a ≤ C.a' ∧ C.b ≤ C.b' ∧ C.s ≤ C.s' := ⟨hC.2.1, hC.2.2.2.1, hC.2.2.2.2.2⟩
  have heq : ∀ m : ℕ, (torPi m {z | (kth (Dn (marked (0 + m + 1) v z)) 1 (stdTuple 0 m 0),
      kth (Dn (marked (0 + m + 1) v z)) 2 (stdTuple 0 m 0),
      third (Dn (marked (0 + m + 1) v z)) (stdTuple 0 m 0)) ∈ C.box}).toReal =
      ∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
        (torPi m {z | C.corner e 0 < kth (Dn (marked (0 + m + 1) v z)) 1 (stdTuple 0 m 0) ∧
          C.corner e 1 < kth (Dn (marked (0 + m + 1) v z)) 2 (stdTuple 0 m 0) ∧
          C.corner e 2 < third (Dn (marked (0 + m + 1) v z)) (stdTuple 0 m 0)}).toReal := by
    intro m
    have h := toReal_cell_eq (torPi m) C hC' univ
      ((measurable_kth_Dn 1 (stdTuple 0 m 0)).comp (WP_P6.measurable_marked (0 + m + 1) v))
      ((measurable_kth_Dn 2 (stdTuple 0 m 0)).comp (WP_P6.measurable_marked (0 + m + 1) v))
      ((measurable_third_Dn (stdTuple 0 m 0)).comp (WP_P6.measurable_marked (0 + m + 1) v))
    simp only [univ_inter, Function.comp_apply] at h
    exact h
  simp only [heq]
  refine tendsto_finsetSum _ fun e _ => (Tendsto.const_mul _ ?_)
  have hc0 : 0 ≤ C.corner e 0 := by
    simp only [GapCell.corner, Matrix.cons_val_zero]
    split_ifs
    · exact hC.1.trans hC.2.1
    · exact hC.1
  have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (tendsto_torPi_G0 (C.corner e) hc0 v)
  rw [ENNReal.toReal_ofReal (G0_nonneg hc0)] at h
  exact h

/-- **The probability of a cell with `d₃(u) > τ` tends to the corner sum of `Gu`** ((8.12) with
Lemma 8.23, the terms of (8.14)): with one marked point `v 0`, `τ ≥ 0` and a cell with
`0 ≤ a ≤ a'`, `0 ≤ b ≤ b'`, `0 ≤ s ≤ s'`, `P_m(C, d₃(u) > τ) → ∑_e (-1)^{|e|}
G(corner e, τ; |v 0|)`. -/
theorem tendsto_torPi_cell_Gu (C : GapCell)
    (hC : 0 ≤ C.a ∧ C.a ≤ C.a' ∧ 0 ≤ C.b ∧ C.b ≤ C.b' ∧ 0 ≤ C.s ∧ C.s ≤ C.s') {τ : ℝ}
    (hτ : 0 ≤ τ) (v : Fin 1 → Pt) :
    Tendsto (fun m : ℕ => (torPi m {z | (kth (Dn (marked (1 + m + 1) v z)) 1 (stdTuple 1 m 0),
        kth (Dn (marked (1 + m + 1) v z)) 2 (stdTuple 1 m 0),
        third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0)) ∈ C.box ∧
        τ < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)}).toReal) atTop
      (𝓝 (cornerSum C fun r => Gu r τ (euclidNorm (v 0)))) := by
  have hC' : C.a ≤ C.a' ∧ C.b ≤ C.b' ∧ C.s ≤ C.s' := ⟨hC.2.1, hC.2.2.2.1, hC.2.2.2.2.2⟩
  have heq : ∀ m : ℕ, (torPi m {z | (kth (Dn (marked (1 + m + 1) v z)) 1 (stdTuple 1 m 0),
      kth (Dn (marked (1 + m + 1) v z)) 2 (stdTuple 1 m 0),
      third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0)) ∈ C.box ∧
      τ < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)}).toReal =
      ∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
        (torPi m {z | C.corner e 0 < kth (Dn (marked (1 + m + 1) v z)) 1 (stdTuple 1 m 0) ∧
          C.corner e 1 < kth (Dn (marked (1 + m + 1) v z)) 2 (stdTuple 1 m 0) ∧
          C.corner e 2 < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 0) ∧
          τ < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1)}).toReal := fun m =>
    toReal_cell_and_eq (torPi m) C hC'
      (fun z => τ < third (Dn (marked (1 + m + 1) v z)) (stdTuple 1 m 1))
      ((measurable_kth_Dn 1 (stdTuple 1 m 0)).comp (WP_P6.measurable_marked (1 + m + 1) v))
      ((measurable_kth_Dn 2 (stdTuple 1 m 0)).comp (WP_P6.measurable_marked (1 + m + 1) v))
      ((measurable_third_Dn (stdTuple 1 m 0)).comp (WP_P6.measurable_marked (1 + m + 1) v))
  simp only [heq]
  refine tendsto_finsetSum _ fun e _ => (Tendsto.const_mul _ ?_)
  have hc0 : 0 ≤ C.corner e 0 := by
    simp only [GapCell.corner, Matrix.cons_val_zero]
    split_ifs
    · exact hC.1.trans hC.2.1
    · exact hC.1
  have h := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
    (tendsto_torPi_Gu (C.corner e) hc0 hτ v)
  rw [ENNReal.toReal_ofReal (Gu_nonneg hc0 hτ (show 0 ≤ euclidNorm (v 0) from Real.sqrt_nonneg _))]
    at h
  exact h

end

end TSPConstant
