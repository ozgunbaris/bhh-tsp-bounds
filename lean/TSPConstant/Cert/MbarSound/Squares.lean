/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.MbarSound.Pair


/-!
# The squares of the check of `M̄` and their weights

Helper module of WP-N8 (written by WP-N8b) for `TSPConstant.MCells_of_ranges`: grid squares with
different indices are disjoint (`sqr_disj`), and the weight `μ_Z` of `Mbar.subCount` is at most
`|Z ∩ B(o, 1)|` (`mu_le`, paper:2310), because a sub-square whose farthest corner lies in the
closed unit disk lies in the disk.
-/

open MeasureTheory Set
open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

open TSPCheck TSPCheck.Mbar

noncomputable section

/-! ## Grid squares -/

theorem int_eq_of_Ico {r : ℝ} (hr : 0 < r) {m m' : ℤ} {x : ℝ} (h : x ∈ Ico (m * r) (m * r + r))
    (h' : x ∈ Ico (m' * r) (m' * r + r)) : m = m' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have a1 : (m : ℝ) < m' + 1 := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have a2 : (m' : ℝ) < m + 1 := by
    by_contra hc
    nlinarith [not_lt.1 hc]
  have b1 : m < m' + 1 := by exact_mod_cast a1
  have b2 : m' < m + 1 := by exact_mod_cast a2
  omega

/-- Grid squares with different indices are disjoint. -/
theorem sqr_disj {r : ℝ} (hr : 0 < r) {m n m' n' : ℤ} (hne : (m, n) ≠ (m', n')) :
    Disjoint (sqr (m * r) (n * r) r) (sqr (m' * r) (n' * r) r) := by
  rw [Set.disjoint_left]
  rintro p ⟨h1, h2⟩ ⟨h1', h2'⟩
  exact hne (Prod.ext (int_eq_of_Ico hr h1 h1') (int_eq_of_Ico hr h2 h2'))

theorem volume_sqr (x y r : ℝ) :
    volume (sqr x y r) = ENNReal.ofReal r * ENNReal.ofReal r := by
  rw [sqr, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

/-! ## The count of a square -/

theorem foldl_ite_count {β : Type} (P : β → Prop) [DecidablePred P] :
    ∀ (l : List β) (acc : ℕ),
      l.foldl (fun acc b => if P b then acc + 1 else acc) acc =
        acc + (l.map fun b => if P b then 1 else 0).sum := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    split_ifs <;> ring

theorem foldl_add_sum {β : Type} (f : β → ℕ) :
    ∀ (l : List β) (acc : ℕ), l.foldl (fun acc b => acc + f b) acc = acc + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    ring

theorem list_range_sum (f : ℕ → ℕ) (s : ℕ) :
    ((List.range s).map f).sum = ∑ i ∈ Finset.range s, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The test of `Mbar.subCount` on the sub-square `(a, b)`. -/
def goodSub (hExp subExp : ℕ) (ix : ℤ) (iy : ℕ) (a b : ℕ) : Prop :=
  let s := 2 ^ subExp
  let N : ℤ := 2 ^ (hExp + subExp)
  let u0 : ℤ := ix * s + a
  let fx : ℤ := max u0.natAbs (u0 + 1).natAbs
  let ty : ℤ := iy * s + b + 1
  fx * fx + ty * ty ≤ N * N

instance (hExp subExp : ℕ) (ix : ℤ) (iy : ℕ) (a b : ℕ) :
    Decidable (goodSub hExp subExp ix iy a b) := by
  unfold goodSub
  infer_instance

theorem subCount_eq (hExp subExp : ℕ) (ix : ℤ) (iy : ℕ) :
    subCount hExp subExp ix iy = ((Finset.range (2 ^ subExp) ×ˢ Finset.range (2 ^ subExp)).filter
      fun p => goodSub hExp subExp ix iy p.1 p.2).card := by
  have e : subCount hExp subExp ix iy = (List.range (2 ^ subExp)).foldl (fun acc a =>
      (List.range (2 ^ subExp)).foldl (fun acc b =>
        if goodSub hExp subExp ix iy a b then acc + 1 else acc) acc) 0 := rfl
  have e2 : (fun acc a => (List.range (2 ^ subExp)).foldl (fun acc b =>
        if goodSub hExp subExp ix iy a b then acc + 1 else acc) acc) =
      fun acc a => acc + ∑ b ∈ Finset.range (2 ^ subExp),
        if goodSub hExp subExp ix iy a b then 1 else 0 := by
    funext acc a
    rw [foldl_ite_count, list_range_sum]
  rw [e, e2, foldl_add_sum, list_range_sum, Finset.card_filter, Finset.sum_product, zero_add]

/-- The sub-square `(a, b)` of the square `(ix, iy)`. -/
def subSq (hExp subExp : ℕ) (ix : ℤ) (iy : ℕ) (a b : ℕ) : Set Pt :=
  sqr (((ix * 2 ^ subExp + a : ℤ) : ℝ) * ((2 : ℝ) ^ (hExp + subExp))⁻¹)
    (((iy * 2 ^ subExp + b : ℤ) : ℝ) * ((2 : ℝ) ^ (hExp + subExp))⁻¹)
    ((2 : ℝ) ^ (hExp + subExp))⁻¹

theorem subSq_sub (hExp subExp : ℕ) (ix : ℤ) (iy : ℕ) {a b : ℕ} (ha : a < 2 ^ subExp)
    (hb : b < 2 ^ subExp) :
    subSq hExp subExp ix iy a b ⊆ sqr (ix * ((2 : ℝ) ^ hExp)⁻¹) (iy * ((2 : ℝ) ^ hExp)⁻¹)
      ((2 : ℝ) ^ hExp)⁻¹ := by
  have hr : ((2 : ℝ) ^ hExp)⁻¹ = (2 : ℝ) ^ subExp * ((2 : ℝ) ^ (hExp + subExp))⁻¹ := by
    rw [pow_add]
    field_simp
  set r := ((2 : ℝ) ^ (hExp + subExp))⁻¹ with hrdef
  have hr0 : 0 < r := by positivity
  have ha' : (a : ℝ) + 1 ≤ (2 : ℝ) ^ subExp := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ (2 : ℝ) ^ subExp := by exact_mod_cast hb
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  rw [hr]
  push_cast at h1 h2 h3 h4
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]

theorem subSq_disk (hExp subExp : ℕ) (ix : ℤ) (iy : ℕ) {a b : ℕ}
    (hg : goodSub hExp subExp ix iy a b) : subSq hExp subExp ix iy a b ⊆ cdisk (0, 0) 1 := by
  unfold goodSub at hg
  simp only at hg
  have hgR := (Int.cast_le (R := ℝ)).2 hg
  push_cast at hgR
  set r := ((2 : ℝ) ^ (hExp + subExp))⁻¹ with hrdef
  have hr0 : 0 < r := by positivity
  have hNr : (2 : ℝ) ^ (hExp + subExp) * r = 1 := by
    rw [hrdef]
    field_simp
  set u : ℝ := (ix : ℝ) * 2 ^ subExp + a with hu
  set M : ℝ := max |u| |u + 1| with hM
  set T : ℝ := (iy : ℝ) * 2 ^ subExp + b + 1 with hT
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  push_cast at h1 h2 h3 h4
  have hx1 : -(M * r) ≤ q.1 := by
    have : -|u| ≤ u := neg_abs_le u
    have : |u| ≤ M := le_max_left _ _
    nlinarith
  have hx2 : q.1 ≤ M * r := by
    have : u + 1 ≤ |u + 1| := le_abs_self _
    have : |u + 1| ≤ M := le_max_right _ _
    nlinarith
  have hx : q.1 ^ 2 ≤ (M * r) ^ 2 := sq_le_sq' hx1 hx2
  have hy0 : 0 ≤ q.2 := by
    have : (0 : ℝ) ≤ (iy : ℝ) * 2 ^ subExp + b := by positivity
    nlinarith
  have hy : q.2 ≤ T * r := by
    rw [hT]
    nlinarith
  have hy2 : q.2 ^ 2 ≤ (T * r) ^ 2 := pow_le_pow_left₀ hy0 hy 2
  simp only [cdisk, mem_ofPred_eq, euclidDist_zero_right, nrm]
  rw [Real.sqrt_le_one]
  have : (M * r) ^ 2 + (T * r) ^ 2 ≤ 1 := by
    have e : (M * r) ^ 2 + (T * r) ^ 2 = (M * M + T * T) * r ^ 2 := by ring
    have e1 : (1 : ℝ) = ((2 : ℝ) ^ (hExp + subExp) * (2 : ℝ) ^ (hExp + subExp)) * r ^ 2 := by
      have : ((2 : ℝ) ^ (hExp + subExp) * (2 : ℝ) ^ (hExp + subExp)) * r ^ 2 =
          ((2 : ℝ) ^ (hExp + subExp) * r) * ((2 : ℝ) ^ (hExp + subExp) * r) := by ring
      rw [this, hNr, one_mul]
    rw [e, e1]
    exact mul_le_mul_of_nonneg_right hgR (by positivity)
  linarith

theorem measurableSet_sqr (x y r : ℝ) : MeasurableSet (sqr x y r) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- **`μ_Z ≤ |Z ∩ B(o, 1)|`** for the count of `Mbar.subCount` (paper:2310): the sub-squares
whose farthest corner lies in the closed unit disk lie in `Z ∩ B(o, 1)`. -/
theorem mu_le (hExp subExp : ℕ) (ix : ℤ) (iy : ℕ) :
    (subCount hExp subExp ix iy : ℝ) / 2 ^ (2 * (hExp + subExp)) ≤
      area (sqr (ix * ((2 : ℝ) ^ hExp)⁻¹) (iy * ((2 : ℝ) ^ hExp)⁻¹) ((2 : ℝ) ^ hExp)⁻¹ ∩
        cdisk (0, 0) 1) := by
  rw [subCount_eq]
  set G := (Finset.range (2 ^ subExp) ×ˢ Finset.range (2 ^ subExp)).filter
    fun p => goodSub hExp subExp ix iy p.1 p.2 with hGdef
  set r := ((2 : ℝ) ^ (hExp + subExp))⁻¹ with hrdef
  have hr0 : 0 < r := by positivity
  have hsub : (⋃ p ∈ G, subSq hExp subExp ix iy p.1 p.2) ⊆
      sqr (ix * ((2 : ℝ) ^ hExp)⁻¹) (iy * ((2 : ℝ) ^ hExp)⁻¹) ((2 : ℝ) ^ hExp)⁻¹ ∩
        cdisk (0, 0) 1 := by
    intro q hq
    simp only [mem_iUnion] at hq
    obtain ⟨p, hp, hq⟩ := hq
    rw [hGdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact ⟨subSq_sub hExp subExp ix iy hp.1.1 hp.1.2 hq, subSq_disk hExp subExp ix iy hp.2 hq⟩
  have hdisj : (G : Set (ℕ × ℕ)).PairwiseDisjoint fun p => subSq hExp subExp ix iy p.1 p.2 := by
    intro p _ p' _ hne
    refine sqr_disj hr0 ?_
    intro h
    simp only [Prod.mk.injEq] at h
    exact hne (Prod.ext (by omega) (by omega))
  have hvol : volume (⋃ p ∈ G, subSq hExp subExp ix iy p.1 p.2) =
      G.card * (ENNReal.ofReal r * ENNReal.ofReal r) := by
    rw [measure_biUnion_finset hdisj (fun p _ => measurableSet_sqr _ _ _)]
    simp only [subSq, volume_sqr, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hfin : volume (sqr (ix * ((2 : ℝ) ^ hExp)⁻¹) (iy * ((2 : ℝ) ^ hExp)⁻¹)
      ((2 : ℝ) ^ hExp)⁻¹ ∩ cdisk (0, 0) 1) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_right (WP_N3a.volume_cdisk_ne_top _ _)
  have hle := ENNReal.toReal_mono hfin (measure_mono hsub)
  rw [hvol] at hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hr0.le] at hle
  refine le_trans (le_of_eq ?_) hle
  rw [hrdef]
  field_simp
  ring

end

end WP_N8b

end TSPConstant
