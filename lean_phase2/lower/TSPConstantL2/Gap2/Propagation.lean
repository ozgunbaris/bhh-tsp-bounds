/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Basic
import TSPConstant.Prob.SampleExt.Kth

/-!
# G6: propagation (Lemma 3.4 of the proof note, DESIGN Lemma 4)

* Matrix form, for the sample: for a distance matrix with the triangle inequality,
  `d_k(u) ≤ d(u, q) + d_k(q)` for `u ≠ q` (`kth_le_dist_add_kth`, phase-1 `kth`), and on `E_p`
  every `x ∈ R_p` is good: `d₃(x) ≤ (|x| - c - t)/κ - r₃` (`kth_le_wR_of_mem_R`).
* Count form, for the limit object `pBad23` of `Limit/Gap2.lean`: if `x ∈ R₂` (or `R₃`) then
  `B₂ ⊆ X` (`B₃ ⊆ X`), `p₂ ∈ X` when `B₂` is not empty, and the event `{x bad} ∩ E₂ ∩ E₃` of the
  atom counts has probability `0` (`pBad23_eq_zero_of_mem_regR2`, `…_regR3`). The empty Venn atoms
  (points of `B₂ \ X` outside `O`) have Poisson mean `0`, so their counts vanish almost surely
  (`ae_setCount_le`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Matrix form -/

/-- **G6, first part.** For a nonnegative distance matrix with the triangle inequality and
`1 ≤ k < n`: `d_k(u) ≤ d(u, q) + d_k(q)` for `u ≠ q` (the `k` nearest points of `q` and `q` itself
are `k + 1` points within `d(u, q) + d_k(q)` of `u`, at least `k` of them other than `u`). -/
theorem kth_le_dist_add_kth {n : ℕ} {d : Fin n → Fin n → ℝ} (hd0 : ∀ i j, 0 ≤ d i j)
    (htri : ∀ i j l, d i l ≤ d i j + d j l) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {u q : Fin n}
    (huq : u ≠ q) : kth d k u ≤ d u q + kth d k q := by
  rw [kth_le_iff hk1 hkn]
  have hqT : q ∉ nearest d k q := notMem_nearest_self d k q
  have hcardT : (insert q (nearest d k q)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hqT, card_nearest d (by omega) q]
  have hsub : (insert q (nearest d k q)).erase u ⊆
      (Finset.univ.erase u).filter fun p => d u p ≤ d u q + kth d k q := by
    intro p hp
    rw [Finset.mem_erase] at hp
    rw [Finset.mem_filter, Finset.mem_erase]
    refine ⟨⟨hp.1, Finset.mem_univ p⟩, ?_⟩
    rcases Finset.mem_insert.mp hp.2 with h | hp'
    · rw [h]; linarith [kth_nonneg hd0 k q]
    · linarith [htri u q p, le_kth hp']
  have h1 := Finset.pred_card_le_card_erase (s := insert q (nearest d k q)) (a := u)
  have h2 := Finset.card_le_card hsub
  omega

/-- **G6, second part (sample form).** If `p` is good (`d₃(p) ≤ (ρ_p - c - t)/κ - r₃`) and
`x ≠ p` lies in the propagation region of `p` (`d(x, p) ≤ (ρ_x - ρ_p)/κ`), then `x` is good. -/
theorem kth_le_wR_of_mem_R {n : ℕ} {d : Fin n → Fin n → ℝ} (hd0 : ∀ i j, 0 ≤ d i j)
    (htri : ∀ i j l, d i l ≤ d i j + d j l) (hn : 3 < n) {x p : Fin n} (hxp : x ≠ p)
    {κ c t r3 ρx ρp : ℝ} (hR : d x p ≤ (ρx - ρp) / κ) (hgood : kth d 3 p ≤ wR κ c t ρp r3) :
    kth d 3 x ≤ wR κ c t ρx r3 := by
  have h := kth_le_dist_add_kth hd0 htri (by norm_num) hn hxp
  have he : wR κ c t ρx r3 = (ρx - ρp) / κ + wR κ c t ρp r3 := by unfold wR; ring
  linarith

/-! ## Discs and propagation regions -/

theorem mem_cdisk_iff {q p : Pt} {r : ℝ} : q ∈ cdisk p r ↔ euclidDist q p ≤ r := Iff.rfl

theorem wR_eq_add (κ c t r3 : ℝ) (x p : Pt) :
    wR κ c t (nrm x) r3 = wR κ c t (nrm p) r3 + (nrm x - nrm p) / κ := by
  unfold wR; ring

/-- `x ∈ R_p` gives `B_p ⊆ X`: `|q - x| ≤ |q - p| + |p - x| ≤ w_p + (|x| - |p|)/κ = g`. -/
theorem gdisk_subset_of_mem_regR {κ c t r3 : ℝ} {p x : Pt} (hx : x ∈ regR κ p) :
    gdisk κ c t r3 p ⊆ gdisk κ c t r3 x := by
  intro q hq
  have h1 := BHHBounds.euclidDist_triangle q p x
  have h2 := BHHBounds.euclidDist_symm p x
  have he := wR_eq_add κ c t r3 x p
  have hq' : euclidDist q p ≤ wR κ c t (nrm p) r3 := hq
  have hx' : euclidDist x p ≤ (nrm x - nrm p) / κ := hx
  show euclidDist q x ≤ wR κ c t (nrm x) r3
  linarith

/-- `x ∈ R_p` and `w_p ≥ 0` give `p ∈ X`. -/
theorem mem_gdisk_of_mem_regR {κ c t r3 : ℝ} {p x : Pt} (hx : x ∈ regR κ p)
    (hw : 0 ≤ wR κ c t (nrm p) r3) : p ∈ gdisk κ c t r3 x := by
  have h2 := BHHBounds.euclidDist_symm p x
  have he := wR_eq_add κ c t r3 x p
  have hx' : euclidDist x p ≤ (nrm x - nrm p) / κ := hx
  show euclidDist p x ≤ wR κ c t (nrm x) r3
  linarith

theorem gdisk_eq_empty {κ c t r3 : ℝ} {p : Pt} (hw : wR κ c t (nrm p) r3 < 0) :
    gdisk κ c t r3 p = ∅ := by
  ext q
  simp only [mem_empty_iff_false, iff_false]
  intro hq
  have hq' : euclidDist q p ≤ wR κ c t (nrm p) r3 := hq
  linarith [BHHBounds.euclidDist_nonneg q p]

theorem known_four (a b c d : Pt) (A : Set Pt) :
    known [a, b, c, d] A = bit A a + bit A b + bit A c + bit A d := by
  rw [known_cons a, known_cons b, known_cons c]; simp only [bit]; omega

theorem known_three (a b c : Pt) (A : Set Pt) :
    known [a, b, c] A = bit A a + bit A b + bit A c := by
  rw [known_cons a, known_cons b]; simp only [bit]; omega

theorem known_two (a b : Pt) (A : Set Pt) : known [a, b] A = bit A a + bit A b := by
  rw [known_cons a]; simp only [bit]

/-! ## Atom counts of empty atoms vanish -/

theorem poissonMeasure_zero_ne : ProbabilityTheory.poissonMeasure 0 {n | n ≠ 0} = 0 := by
  have h : {n : ℕ | n ≠ 0} = {0}ᶜ := by ext n; simp
  rw [h, prob_compl_eq_one_sub (measurableSet_singleton 0),
    ProbabilityTheory.poissonMeasure_singleton]
  simp

/-- The count of an empty Venn atom is `0` almost surely. -/
theorem ae_atom_eq_zero {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (I : AtomIdx m)
    (hI : vennAtom S O I.1 = ∅) : ∀ᵐ k ∂(atomLaw S O), k I = 0 := by
  rw [ae_iff]
  have he : {k : AtomIdx m → ℕ | ¬ k I = 0} = Function.eval I ⁻¹' {n | n ≠ 0} := rfl
  rw [he]
  unfold atomLaw
  apply Measure.pi_eval_preimage_null
  rw [hI]
  simp only [area, measure_empty, ENNReal.toReal_zero, Real.toNNReal_zero]
  exact poissonMeasure_zero_ne

/-- If `S j ⊆ S j'` outside `O`, the count of `S j \ O` is at most that of `S j' \ O`
almost surely. -/
theorem ae_setCount_le {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) {j j' : Fin m}
    (h : ∀ q, q ∉ O → q ∈ S j → q ∈ S j') :
    ∀ᵐ k ∂(atomLaw S O), setCount k j ≤ setCount k j' := by
  have hbad : ∀ I : AtomIdx m, j ∈ I.1 → j' ∉ I.1 → vennAtom S O I.1 = ∅ := by
    intro I hj hj'
    ext q
    simp only [vennAtom, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hqO hmem
    exact hj' ((hmem j').1 (h q hqO ((hmem j).2 hj)))
  have hae : ∀ᵐ k ∂(atomLaw S O), ∀ I : AtomIdx m, j ∈ I.1 → j' ∉ I.1 → k I = 0 := by
    rw [ae_all_iff]
    intro I
    by_cases hc : j ∈ I.1 ∧ j' ∉ I.1
    · filter_upwards [ae_atom_eq_zero S O I (hbad I hc.1 hc.2)] with k hk _ _ using hk
    · exact Filter.Eventually.of_forall fun k h1 h2 => absurd ⟨h1, h2⟩ hc
  filter_upwards [hae] with k hk
  unfold setCount
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun I _ => ?_
  by_cases h1 : j ∈ I.1
  · by_cases h2 : j' ∈ I.1
    · simp [h1, h2]
    · simp [h1, h2, hk I h1 h2]
  · simp [h1]

/-- An event of the set counts that fails almost surely has probability `0`. -/
theorem atomProb_eq_zero_of_ae {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt)
    (E : (Fin m → ℕ) → Prop) {P : (AtomIdx m → ℕ) → Prop} (hP : ∀ᵐ k ∂(atomLaw S O), P k)
    (h : ∀ k, P k → ¬ E (setCount k)) : atomProb S O E = 0 := by
  have hz : atomLaw S O {k | E (setCount k)} = 0 := by
    have h' : ∀ᵐ k ∂(atomLaw S O), ¬ E (setCount k) := by
      filter_upwards [hP] with k hk using h k hk
    rw [ae_iff] at h'
    simpa only [not_not] using h'
  simp [atomProb, hz]

/-! ## The far integrand vanishes on `R₂ ∪ R₃` -/

/-- `pBad23` with the discs written as `gdisk`. -/
theorem pBad23_eq (κ c t : ℝ) (p1 p2 p3 x : Pt) :
    pBad23 κ c t p1 p2 p3 x =
      atomProb ![gdisk κ c t (nrm p3) x, gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3)
        fun N => N 0 + known [(0, 0), p1, p2, p3] (gdisk κ c t (nrm p3) x) ≤ 2 ∧
          3 ≤ N 1 + known [(0, 0), p1, p3, x] (gdisk κ c t (nrm p3) p2) ∧
            3 ≤ N 2 + known [(0, 0), p1, p2, x] (gdisk κ c t (nrm p3) p3) := rfl

/-- **G6, count form for `R₂`.** On `R₂` the far integrand `P(x bad, E₂, E₃ | F, x)` is `0`. -/
theorem pBad23_eq_zero_of_mem_regR2 (κ c t : ℝ) (p1 p2 p3 x : Pt) (hx : x ∈ regR κ p2) :
    pBad23 κ c t p1 p2 p3 x = 0 := by
  rw [pBad23_eq]
  have hsub : gdisk κ c t (nrm p3) p2 ⊆ gdisk κ c t (nrm p3) x := gdisk_subset_of_mem_regR hx
  have hk : known [(0, 0), p1, p3, x] (gdisk κ c t (nrm p3) p2) ≤
      known [(0, 0), p1, p2, p3] (gdisk κ c t (nrm p3) x) := by
    by_cases hw : 0 ≤ wR κ c t (nrm p2) (nrm p3)
    · have hp2 := bit_of_mem (mem_gdisk_of_mem_regR hx hw)
      rw [known_four, known_four]
      have := bit_mono hsub (0, 0); have := bit_mono hsub p1; have := bit_mono hsub p3
      have := bit_le_one (gdisk κ c t (nrm p3) p2) x
      omega
    · rw [gdisk_eq_empty (not_le.mp hw), known_eq_zero_of_empty]; exact Nat.zero_le _
  refine atomProb_eq_zero_of_ae _ _ _ (ae_setCount_le (j := 1) (j' := 0) _ _ ?_) ?_
  · intro q _ hq
    exact hsub hq
  · intro k hk' hE
    obtain ⟨h0, h1, -⟩ := hE
    omega

/-- **G6, count form for `R₃`.** On `R₃` the far integrand `P(x bad, E₂, E₃ | F, x)` is `0`. -/
theorem pBad23_eq_zero_of_mem_regR3 (κ c t : ℝ) (p1 p2 p3 x : Pt) (hx : x ∈ regR κ p3) :
    pBad23 κ c t p1 p2 p3 x = 0 := by
  rw [pBad23_eq]
  have hsub : gdisk κ c t (nrm p3) p3 ⊆ gdisk κ c t (nrm p3) x := gdisk_subset_of_mem_regR hx
  have hk : known [(0, 0), p1, p2, x] (gdisk κ c t (nrm p3) p3) ≤
      known [(0, 0), p1, p2, p3] (gdisk κ c t (nrm p3) x) := by
    by_cases hw : 0 ≤ wR κ c t (nrm p3) (nrm p3)
    · have hp3 := bit_of_mem (mem_gdisk_of_mem_regR hx hw)
      rw [known_four, known_four]
      have := bit_mono hsub (0, 0); have := bit_mono hsub p1; have := bit_mono hsub p2
      have := bit_le_one (gdisk κ c t (nrm p3) p3) x
      omega
    · rw [gdisk_eq_empty (not_le.mp hw), known_eq_zero_of_empty]; exact Nat.zero_le _
  refine atomProb_eq_zero_of_ae _ _ _ (ae_setCount_le (j := 2) (j' := 0) _ _ ?_) ?_
  · intro q _ hq
    exact hsub hq
  · intro k hk' hE
    obtain ⟨h0, -, h2⟩ := hE
    omega

/-- **G6, count form.** `P(x bad, E₂, E₃ | F, x) = 0` for `x ∈ R₂ ∪ R₃`. -/
theorem pBad23_eq_zero_of_mem_regR (κ c t : ℝ) (p1 p2 p3 x : Pt)
    (hx : x ∈ regR κ p2 ∪ regR κ p3) : pBad23 κ c t p1 p2 p3 x = 0 :=
  hx.elim (pBad23_eq_zero_of_mem_regR2 κ c t p1 p2 p3 x)
    (pBad23_eq_zero_of_mem_regR3 κ c t p1 p2 p3 x)

end Gap2

end

end TSPConstantL2
