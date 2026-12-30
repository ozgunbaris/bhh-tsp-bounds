/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Gap.Combine
import TSPConstant.Prob.SampleExt
import TSPConstant.Prob.Marked

/-!
# G1 and G2: the levels and the linear form with selection, pathwise for `n` points

Lemma 3.1 and Lemma 3.2 of the proof note (DESIGN Lemmas 1 and 2) for a finite sample, in the form
that the limit tools of `Prob/Marked.lean` need: sums over ordered tuples `τ = (v, p₁, p₂, p₃)` of
different points (`Tuple 3 n`).

* `sTrip d τ`: `p₁, p₂, p₃` are the three nearest points of `v`, at strictly increasing distances,
  and every other point is strictly farther than `p₃` (the value-based form, so that the
  functionals are equivariant under relabelling; ties have probability `0`).
* `sCoord d τ = (r₃, s, φ)`: `r₃ = d(v, p₃)`, `s = r₃ - d(v, p₂)`, and the angle `φ ∈ [0, π]` at
  `v` of the triangle `(v, p₂, p₃)` by the law of cosines, so the coordinates are functions of the
  distance matrix.
* `Pval κ c t C d τ = 1{τ selected} (1 + 1{E₁}) / 2` and `Qval κ c t C d τ = 1{τ selected} N_far`,
  where "selected" means `sTrip`, coordinates in `C`, and `E₂ E₃` (`p₂`, `p₃` good at level `t`).
* **G2** `fiber_le`: for pairwise disjoint cells and weights in `[0, Δ]`, the tuples starting at `v`
  give `∑_e w_e ∑_τ (Pval - Qval / 2) ≤ Δ (1 - N_t(v)/2)₊`. On `E₂ E₃`,
  `N_t = 1{p₁ bad} + N_far` (`card_bad_eq`), so `1 - N_t/2 = (1 + 1{E₁})/2 - N_far/2`.
* **G1 + G2** `pathwise`: with the levels identity of phase 1 (`levels_le_half_sampleA`),
  `∑_j ∑_e w_je ∑_τ Pval ≤ (1/2) gapSum + ∑_j ∑_e (w_je/2) ∑_τ Qval` for weights in
  `[0, t_j - t_{j-1}]` and pairwise disjoint cells at each level.
* `measurable_Pval`, `measurable_Qval`: both are measurable functions of the distance matrix.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

variable {n : ℕ}

/-! ## The sample form of the coordinates and events -/

/-- The cell coordinates `(r₃, s, φ)` of the tuple `τ = (v, p₁, p₂, p₃)`. -/
def sCoord (d : Fin n → Fin n → ℝ) (τ : Tuple 3 n) : ℝ × ℝ × ℝ :=
  (d (τ 0) (τ 3), d (τ 0) (τ 3) - d (τ 0) (τ 2),
    Real.arccos ((d (τ 0) (τ 2) ^ 2 + d (τ 0) (τ 3) ^ 2 - d (τ 2) (τ 3) ^ 2) /
      (2 * d (τ 0) (τ 2) * d (τ 0) (τ 3))))

/-- `τ 1, τ 2, τ 3` are the three nearest points of `τ 0` at strictly increasing distances, and
every other point is strictly farther than `τ 3`. -/
def sTrip (d : Fin n → Fin n → ℝ) (τ : Tuple 3 n) : Prop :=
  d (τ 0) (τ 1) < d (τ 0) (τ 2) ∧ d (τ 0) (τ 2) < d (τ 0) (τ 3) ∧
    ∀ p, (∀ i, τ i ≠ p) → d (τ 0) (τ 3) < d (τ 0) p

/-- `p` is good at level `t` as seen from `v`: its gap is at least `t`. -/
def sGood (κ c t : ℝ) (d : Fin n → Fin n → ℝ) (v p : Fin n) : Prop :=
  t ≤ gap d (pot κ c d) v p

/-- `N_far`: the number of points outside the tuple whose gap to `τ 0` is below `t`. -/
def sNfar (κ c t : ℝ) (d : Fin n → Fin n → ℝ) (τ : Tuple 3 n) : ℕ :=
  (Finset.univ.filter fun p => (∀ i, τ i ≠ p) ∧ gap d (pot κ c d) (τ 0) p < t).card

/-- The selection event of the cell `C`: the tuple is the nearest triple, its coordinates lie in
`C`, and `p₂`, `p₃` are good. -/
def sSel (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ) (τ : Tuple 3 n) : Prop :=
  sTrip d τ ∧ sCoord d τ ∈ C ∧ sGood κ c t d (τ 0) (τ 2) ∧ sGood κ c t d (τ 0) (τ 3)

open Classical in
/-- The main and bonus part of a tuple: `1{selected} (1 + 1{E₁}) / 2`. -/
def Pval (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ) (τ : Tuple 3 n) : ℝ :=
  if sSel κ c t C d τ then (1 + if sGood κ c t d (τ 0) (τ 1) then 1 else 0) / 2 else 0

open Classical in
/-- The far part of a tuple: `1{selected} N_far`. -/
def Qval (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ) (τ : Tuple 3 n) : ℝ :=
  if sSel κ c t C d τ then (sNfar κ c t d τ : ℝ) else 0

theorem Pval_nonneg (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ)
    (τ : Tuple 3 n) : 0 ≤ Pval κ c t C d τ := by
  unfold Pval
  split_ifs <;> norm_num

theorem Qval_nonneg (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (d : Fin n → Fin n → ℝ)
    (τ : Tuple 3 n) : 0 ≤ Qval κ c t C d τ := by
  unfold Qval
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-! ## The nearest triple is unique -/

theorem Tuple.ne {k : ℕ} (τ : Tuple k n) {i j : Fin (k + 1)} (h : i ≠ j) : τ i ≠ τ j :=
  τ.injective.ne h

theorem sTrip_min1 {d : Fin n → Fin n → ℝ} {τ : Tuple 3 n} (h : sTrip d τ) (p : Fin n)
    (h0 : p ≠ τ 0) (h1 : p ≠ τ 1) : d (τ 0) (τ 1) < d (τ 0) p := by
  obtain ⟨h12, h23, hfar⟩ := h
  by_cases hp : ∃ i, τ i = p
  · obtain ⟨i, rfl⟩ := hp
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact h12
    · exact h12.trans h23
  · push Not at hp
    exact h12.trans (h23.trans (hfar p hp))

theorem sTrip_min2 {d : Fin n → Fin n → ℝ} {τ : Tuple 3 n} (h : sTrip d τ) (p : Fin n)
    (h0 : p ≠ τ 0) (h1 : p ≠ τ 1) (h2 : p ≠ τ 2) : d (τ 0) (τ 2) < d (τ 0) p := by
  obtain ⟨h12, h23, hfar⟩ := h
  by_cases hp : ∃ i, τ i = p
  · obtain ⟨i, rfl⟩ := hp
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h23
  · push Not at hp
    exact h23.trans (hfar p hp)

theorem sTrip_min3 {d : Fin n → Fin n → ℝ} {τ : Tuple 3 n} (h : sTrip d τ) (p : Fin n)
    (h0 : p ≠ τ 0) (h1 : p ≠ τ 1) (h2 : p ≠ τ 2) (h3 : p ≠ τ 3) : d (τ 0) (τ 3) < d (τ 0) p := by
  refine h.2.2 p fun i => ?_
  fin_cases i
  · exact fun e => h0 e.symm
  · exact fun e => h1 e.symm
  · exact fun e => h2 e.symm
  · exact fun e => h3 e.symm

/-- **At most one nearest triple per point.** -/
theorem sTrip_unique {d : Fin n → Fin n → ℝ} {τ τ' : Tuple 3 n} (h : sTrip d τ)
    (h' : sTrip d τ') (h0 : τ' 0 = τ 0) : τ' = τ := by
  have n10 : τ 1 ≠ τ 0 := Tuple.ne τ (by decide)
  have n20 : τ 2 ≠ τ 0 := Tuple.ne τ (by decide)
  have n21 : τ 2 ≠ τ 1 := Tuple.ne τ (by decide)
  have n30 : τ 3 ≠ τ 0 := Tuple.ne τ (by decide)
  have n31 : τ 3 ≠ τ 1 := Tuple.ne τ (by decide)
  have n32 : τ 3 ≠ τ 2 := Tuple.ne τ (by decide)
  have m10 : τ' 1 ≠ τ' 0 := Tuple.ne τ' (by decide)
  have m20 : τ' 2 ≠ τ' 0 := Tuple.ne τ' (by decide)
  have m21 : τ' 2 ≠ τ' 1 := Tuple.ne τ' (by decide)
  have m30 : τ' 3 ≠ τ' 0 := Tuple.ne τ' (by decide)
  have m31 : τ' 3 ≠ τ' 1 := Tuple.ne τ' (by decide)
  have m32 : τ' 3 ≠ τ' 2 := Tuple.ne τ' (by decide)
  rw [h0] at m10 m20 m30
  have e1 : τ' 1 = τ 1 := by
    by_contra hne
    have a := sTrip_min1 h (τ' 1) m10 hne
    have b := sTrip_min1 h' (τ 1) (h0 ▸ n10) (Ne.symm hne)
    rw [h0] at b
    exact lt_asymm a b
  have e2 : τ' 2 = τ 2 := by
    by_contra hne
    have a := sTrip_min2 h (τ' 2) m20 (e1 ▸ m21) hne
    have b := sTrip_min2 h' (τ 2) (h0 ▸ n20) (e1 ▸ n21) (Ne.symm hne)
    rw [h0] at b
    exact lt_asymm a b
  have e3 : τ' 3 = τ 3 := by
    by_contra hne
    have a := sTrip_min3 h (τ' 3) m30 (e1 ▸ m31) (e2 ▸ m32) hne
    have b := sTrip_min3 h' (τ 3) (h0 ▸ n30) (e1 ▸ n31) (e2 ▸ n32) (Ne.symm hne)
    rw [h0] at b
    exact lt_asymm a b
  refine Function.Embedding.ext fun i => ?_
  fin_cases i
  exacts [h0, e1, e2, e3]

/-! ## Counting the bad points -/

open Classical in
/-- `N_t(τ 0) = 1{p₁ bad} + 1{p₂ bad} + 1{p₃ bad} + N_far` for every tuple. -/
theorem card_bad_eq (κ c t : ℝ) (d : Fin n → Fin n → ℝ) (τ : Tuple 3 n) :
    ((Finset.univ.filter fun p => p ≠ τ 0 ∧ gap d (pot κ c d) (τ 0) p < t).card : ℝ) =
      (if gap d (pot κ c d) (τ 0) (τ 1) < t then 1 else 0) +
        (if gap d (pot κ c d) (τ 0) (τ 2) < t then 1 else 0) +
          (if gap d (pot κ c d) (τ 0) (τ 3) < t then 1 else 0) + (sNfar κ c t d τ : ℝ) := by
  set B : Fin n → Prop := fun p => gap d (pot κ c d) (τ 0) p < t with hB
  set S := Finset.univ.filter fun p => p ≠ τ 0 ∧ B p with hS
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun p => ∃ i, τ i = p)
  have hfar : S.filter (fun p => ¬ ∃ i, τ i = p) =
      Finset.univ.filter fun p => (∀ i, τ i ≠ p) ∧ B p := by
    ext p
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    constructor
    · rintro ⟨⟨-, hb⟩, hp⟩
      exact ⟨hp, hb⟩
    · rintro ⟨hp, hb⟩
      exact ⟨⟨fun e => hp 0 e.symm, hb⟩, hp⟩
  have hnear : S.filter (fun p => ∃ i, τ i = p) =
      (Finset.univ.filter fun i : Fin 4 => i ≠ 0 ∧ B (τ i)).map τ := by
    ext p
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨⟨hp0, hb⟩, i, rfl⟩
      exact ⟨i, ⟨fun e => hp0 (e ▸ rfl), hb⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
      exact ⟨⟨τ.injective.ne hi, hb⟩, i, rfl⟩
  have hcard4 : ((Finset.univ.filter fun i : Fin 4 => i ≠ 0 ∧ B (τ i)).card : ℝ) =
      (if B (τ 1) then 1 else 0) + (if B (τ 2) then 1 else 0) + (if B (τ 3) then 1 else 0) := by
    rw [Finset.card_filter, Nat.cast_sum, Fin.sum_univ_four]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Nat.cast_zero, zero_add]
    have h1 : (1 : Fin 4) ≠ 0 := by decide
    have h2 : (2 : Fin 4) ≠ 0 := by decide
    have h3 : (3 : Fin 4) ≠ 0 := by decide
    simp only [h1, h2, h3, not_false_eq_true, true_and]
    split_ifs <;> norm_num
  rw [← hsplit, Nat.cast_add, hnear, Finset.card_map, hcard4, hfar]
  rfl

/-! ## G2 for the tuples of one point -/

open Classical in
/-- At most one of pairwise disjoint sets contains `q` (the general form of `WP_T6.sum_box_le`). -/
theorem sum_box_le' {E : Type*} [Fintype E] (box : E → Set (ℝ × ℝ × ℝ))
    (hdisj : Pairwise (Function.onFun Disjoint box)) (q : ℝ × ℝ × ℝ) (w : E → ℝ) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hw0 : ∀ e, 0 ≤ w e) (hwΔ : ∀ e, w e ≤ Δ) (x : ℝ) :
    ∑ e, w e * ((if q ∈ box e then 1 else 0) * x) ≤ Δ * max x 0 := by
  by_cases h : ∃ e0, q ∈ box e0
  · obtain ⟨e0, he0⟩ := h
    rw [Finset.sum_eq_single e0 (fun e _ he => by
      have : q ∉ box e := fun hq => Set.disjoint_left.mp (hdisj he) hq he0
      simp [this]) (fun h => absurd (Finset.mem_univ e0) h)]
    simp only [he0, ↓reduceIte, one_mul]
    rcases le_or_gt 0 x with hx | hx
    · rw [max_eq_left hx]
      exact mul_le_mul_of_nonneg_right (hwΔ e0) hx
    · rw [max_eq_right hx.le, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hw0 e0) hx.le
  · push Not at h
    simp only [h, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg hΔ (le_max_right _ _)

open Classical in
/-- **G2 for one point.** For pairwise disjoint cells and weights in `[0, Δ]`, the tuples that
start at `v` satisfy `∑_e w_e ∑_τ (Pval - Qval/2) ≤ Δ (1 - N_t(v)/2)₊`. -/
theorem fiber_le (κ c t : ℝ) (d : Fin n → Fin n → ℝ) (v : Fin n) {E : Type*} [Fintype E]
    (box : E → Set (ℝ × ℝ × ℝ)) (hdisj : Pairwise (Function.onFun Disjoint box)) (w : E → ℝ)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hw0 : ∀ e, 0 ≤ w e) (hwΔ : ∀ e, w e ≤ Δ) :
    ∑ e, w e * ∑ τ ∈ Finset.univ.filter (fun τ : Tuple 3 n => τ 0 = v),
        (Pval κ c t (box e) d τ - Qval κ c t (box e) d τ / 2) ≤
      Δ * max (1 - ((Finset.univ.filter fun p => p ≠ v ∧ gap d (pot κ c d) v p < t).card : ℝ) / 2)
        0 := by
  by_cases h : ∃ τ : Tuple 3 n, τ 0 = v ∧ sTrip d τ
  · obtain ⟨τ, hτv, hτ⟩ := h
    set X : ℝ := if sGood κ c t d (τ 0) (τ 2) ∧ sGood κ c t d (τ 0) (τ 3) then
      (1 + if sGood κ c t d (τ 0) (τ 1) then 1 else 0) / 2 - (sNfar κ c t d τ : ℝ) / 2 else 0
      with hX
    have hone : ∀ e, ∑ τ' ∈ Finset.univ.filter (fun τ' : Tuple 3 n => τ' 0 = v),
        (Pval κ c t (box e) d τ' - Qval κ c t (box e) d τ' / 2) =
          (if sCoord d τ ∈ box e then 1 else 0) * X := by
      intro e
      rw [Finset.sum_eq_single_of_mem τ (by simp [hτv])]
      · have hsel : sSel κ c t (box e) d τ ↔ sCoord d τ ∈ box e ∧
            (sGood κ c t d (τ 0) (τ 2) ∧ sGood κ c t d (τ 0) (τ 3)) :=
          ⟨fun hs => ⟨hs.2.1, hs.2.2⟩, fun hs => ⟨hτ, hs.1, hs.2⟩⟩
        unfold Pval Qval
        by_cases hc : sCoord d τ ∈ box e
        · by_cases hg : sGood κ c t d (τ 0) (τ 2) ∧ sGood κ c t d (τ 0) (τ 3)
          · rw [if_pos (hsel.mpr ⟨hc, hg⟩), if_pos (hsel.mpr ⟨hc, hg⟩), if_pos hc, hX, if_pos hg,
              one_mul]
          · have hns : ¬ sSel κ c t (box e) d τ := fun hs => hg (hsel.mp hs).2
            rw [if_neg hns, if_neg hns, if_pos hc, hX, if_neg hg]
            ring
        · have hns : ¬ sSel κ c t (box e) d τ := fun hs => hc (hsel.mp hs).1
          rw [if_neg hns, if_neg hns, if_neg hc]
          ring
      · intro τ' hτ' hne
        have hv' : τ' 0 = v := (Finset.mem_filter.mp hτ').2
        have hns : ¬ sSel κ c t (box e) d τ' := fun hs =>
          hne (sTrip_unique hτ hs.1 (hv'.trans hτv.symm))
        unfold Pval Qval
        rw [if_neg hns, if_neg hns]
        ring
    simp only [hone]
    refine (sum_box_le' box hdisj (sCoord d τ) w hΔ hw0 hwΔ X).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hΔ
    rw [hX]
    by_cases hg : sGood κ c t d (τ 0) (τ 2) ∧ sGood κ c t d (τ 0) (τ 3)
    · rw [if_pos hg]
      refine max_le_max (le_of_eq ?_) le_rfl
      have hcard := card_bad_eq κ c t d τ
      rw [hτv] at hcard
      rw [hcard]
      have g2 := hg.1
      have g3 := hg.2
      unfold sGood at g2 g3
      rw [hτv] at g2 g3
      rw [if_neg (not_lt.mpr g2), if_neg (not_lt.mpr g3)]
      by_cases h1 : sGood κ c t d (τ 0) (τ 1)
      · have g1 := h1
        unfold sGood at g1
        rw [hτv] at g1
        rw [if_pos h1, if_neg (not_lt.mpr g1)]
        ring
      · have g1 := h1
        unfold sGood at g1
        rw [hτv] at g1
        rw [if_neg h1, if_pos (not_le.mp g1)]
        ring
    · rw [if_neg hg, max_self]
      exact le_max_right _ _
  · push Not at h
    have hzero : ∀ e, ∑ τ' ∈ Finset.univ.filter (fun τ' : Tuple 3 n => τ' 0 = v),
        (Pval κ c t (box e) d τ' - Qval κ c t (box e) d τ' / 2) = 0 := by
      intro e
      refine Finset.sum_eq_zero fun τ' hτ' => ?_
      have hns : ¬ sSel κ c t (box e) d τ' := fun hs => h τ' (Finset.mem_filter.mp hτ').2 hs.1
      unfold Pval Qval
      rw [if_neg hns, if_neg hns]
      ring
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg hΔ (le_max_right _ _)

/-! ## G1 and G2 for the whole sample and several levels -/

/-- The sum over the tuples, grouped by their first point. -/
theorem sum_tuple_fiber (f : Tuple 3 n → ℝ) :
    ∑ τ, f τ = ∑ v, ∑ τ ∈ Finset.univ.filter (fun τ : Tuple 3 n => τ 0 = v), f τ :=
  (Finset.sum_fiberwise Finset.univ (fun τ : Tuple 3 n => τ 0) f).symm

/-- **G1 and G2 for a finite sample.** For levels `0 < ξ 0 < ξ 1 < …`, pairwise disjoint cells at
each level and weights in `[0, ξ_j - ξ_{j-1}]`:
`∑_j ∑_e w_je ∑_τ Pval ≤ (1/2) gapSum + ∑_j ∑_e (w_je / 2) ∑_τ Qval`. -/
theorem pathwise (κ c : ℝ) (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) {nlev : ℕ} (ξ : Fin nlev → ℝ)
    (hξ0 : ∀ j, 0 < ξ j) (hξ : StrictMono ξ) {E : Fin nlev → Type*} [∀ j, Fintype (E j)]
    (box : ∀ j, E j → Set (ℝ × ℝ × ℝ)) (hdisj : ∀ j, Pairwise (Function.onFun Disjoint (box j)))
    (w : ∀ j, E j → ℝ) (hw0 : ∀ j e, 0 ≤ w j e) (hwΔ : ∀ j e, w j e ≤ WP_T6.dξ ξ j) :
    ∑ j, ∑ e, w j e * ∑ τ : Tuple 3 n, Pval κ c (ξ j) (box j e) d τ ≤
      (1 / 2) * gapSum κ c d +
        ∑ j, ∑ e, w j e / 2 * ∑ τ : Tuple 3 n, Qval κ c (ξ j) (box j e) d τ := by
  classical
  set N : Fin nlev → Fin n → ℝ := fun j v =>
    ((Finset.univ.filter fun p => p ≠ v ∧ gap d (pot κ c d) v p < ξ j).card : ℝ) with hN
  have hterm : ∀ j e, w j e * ∑ τ : Tuple 3 n, Pval κ c (ξ j) (box j e) d τ -
      w j e / 2 * ∑ τ : Tuple 3 n, Qval κ c (ξ j) (box j e) d τ =
      ∑ v, w j e * ∑ τ ∈ Finset.univ.filter (fun τ : Tuple 3 n => τ 0 = v),
        (Pval κ c (ξ j) (box j e) d τ - Qval κ c (ξ j) (box j e) d τ / 2) := by
    intro j e
    rw [← Finset.mul_sum, ← sum_tuple_fiber, Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  have hdiff : ∑ j, ∑ e, w j e * ∑ τ : Tuple 3 n, Pval κ c (ξ j) (box j e) d τ -
      ∑ j, ∑ e, w j e / 2 * ∑ τ : Tuple 3 n, Qval κ c (ξ j) (box j e) d τ =
      ∑ v, ∑ j, ∑ e, w j e * ∑ τ ∈ Finset.univ.filter (fun τ : Tuple 3 n => τ 0 = v),
        (Pval κ c (ξ j) (box j e) d τ - Qval κ c (ξ j) (box j e) d τ / 2) := by
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, hterm]
    exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
  have hv : ∀ v, ∑ j, ∑ e, w j e * ∑ τ ∈ Finset.univ.filter (fun τ : Tuple 3 n => τ 0 = v),
      (Pval κ c (ξ j) (box j e) d τ - Qval κ c (ξ j) (box j e) d τ / 2) ≤
      (1 / 2) * sampleA d (pot κ c d) v := by
    intro v
    refine (Finset.sum_le_sum fun j _ => fiber_le κ c (ξ j) d v (box j) (hdisj j) (w j)
      (WP_T6.dξ_pos hξ0 hξ j).le (hw0 j) (hwΔ j)).trans ?_
    have hlev := levels_le_half_sampleA hn d (pot κ c d) v ξ hξ0 hξ
    simpa only [WP_T6.dξ] using hlev
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv v
  rw [← hdiff, ← Finset.mul_sum] at hsum
  have hg : gapSum κ c d = ∑ v, sampleA d (pot κ c d) v := rfl
  rw [hg]
  linarith

/-! ## Measurability in the distance matrix -/

theorem measurable_lt_entries {a b a' b' : Fin n} :
    Measurable fun d : Fin n → Fin n → ℝ => d a b < d a' b' :=
  measurableSet_setOfPred.1 (measurableSet_lt (WP_P2a.measurable_entry a b)
    (WP_P2a.measurable_entry a' b'))

theorem measurable_sTrip (τ : Tuple 3 n) : Measurable fun d : Fin n → Fin n → ℝ => sTrip d τ :=
  measurable_lt_entries.and (measurable_lt_entries.and
    (Measurable.forall fun _ => measurable_const.imp measurable_lt_entries))

theorem measurable_sCoord (τ : Tuple 3 n) :
    Measurable fun d : Fin n → Fin n → ℝ => sCoord d τ := by
  have e : ∀ a b : Fin n, Measurable fun d : Fin n → Fin n → ℝ => d a b :=
    fun a b => WP_P2a.measurable_entry a b
  refine (e _ _).prodMk (((e _ _).sub (e _ _)).prodMk ?_)
  refine Real.continuous_arccos.measurable.comp ?_
  exact ((((e _ _).pow_const 2).add ((e _ _).pow_const 2)).sub ((e _ _).pow_const 2)).div
    (((e _ _).const_mul 2).mul (e _ _))

theorem measurable_sGood (κ c t : ℝ) (v p : Fin n) :
    Measurable fun d : Fin n → Fin n → ℝ => sGood κ c t d v p :=
  measurableSet_setOfPred.1 (measurableSet_le measurable_const (measurable_gap_pot κ c v p))

theorem measurable_sSel (κ c t : ℝ) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C)
    (τ : Tuple 3 n) : Measurable fun d : Fin n → Fin n → ℝ => sSel κ c t C d τ :=
  (measurable_sTrip τ).and ((measurable_mem.2 hC |>.comp (measurable_sCoord τ)).and
    ((measurable_sGood κ c t _ _).and (measurable_sGood κ c t _ _)))

theorem measurable_sNfar (κ c t : ℝ) (τ : Tuple 3 n) :
    Measurable fun d : Fin n → Fin n → ℝ => (sNfar κ c t d τ : ℝ) := by
  classical
  have h : (fun d : Fin n → Fin n → ℝ => (sNfar κ c t d τ : ℝ)) = fun d =>
      ∑ p, if (∀ i, τ i ≠ p) ∧ gap d (pot κ c d) (τ 0) p < t then (1 : ℝ) else 0 := by
    funext d
    rw [sNfar, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [h]
  refine Finset.measurable_sum _ fun p _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_setOfPred.2 (measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_lt (measurable_gap_pot κ c _ p) measurable_const)))

theorem measurable_Pval (κ c t : ℝ) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C)
    (τ : Tuple 3 n) : Measurable fun d : Fin n → Fin n → ℝ => Pval κ c t C d τ := by
  unfold Pval
  refine Measurable.ite (measurableSet_setOfPred.2 (measurable_sSel κ c t hC τ)) ?_
    measurable_const
  refine (measurable_const.add (Measurable.ite
    (measurableSet_setOfPred.2 (measurable_sGood κ c t _ _)) measurable_const
    measurable_const)).div_const _

theorem measurable_Qval (κ c t : ℝ) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C)
    (τ : Tuple 3 n) : Measurable fun d : Fin n → Fin n → ℝ => Qval κ c t C d τ := by
  unfold Qval
  exact Measurable.ite (measurableSet_setOfPred.2 (measurable_sSel κ c t hC τ))
    (measurable_sNfar κ c t τ) measurable_const

end Gap2

end

end TSPConstantL2
