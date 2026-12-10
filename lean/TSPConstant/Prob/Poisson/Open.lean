/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.Open.Regions
import TSPConstant.Prob.Poisson.Open.Laws
import TSPConstant.Prob.Poisson.Open.Scale
import TSPConstant.Prob.Poisson.Open.Path

/-!
# Poisson laws of the open triples

Owned by WP-P5b (BLUEPRINT.md Section 4.1, row `Prob/Poisson/Open`; no frozen declaration). The
laws of Lemma 8.7 (`lem:law`), Lemma 8.8 (`lem:strip`), Lemma 8.13(e),(f) (`lem:law3`) and
Lemma 8.14 (`lem:pieces3`) of Sections 8.3 and 8.4 of the paper, in the finite-n form with a
Poisson limit of `arch_probability.md` Sections 3 and 4: the `m` free points of a sample of
`k + m + 1` points (`marked (k + m + 1) v w` of `Prob/Marked`, `w ∼ torPi m`) fall into the torus
images `torImage (k + m + 1) X` of plane sets `X`, and the probability of a condition on their
numbers tends, as `m → ∞`, to the value of the lemma, computed with the areas of the plane sets.
The term packages WP-T4 (`T₂`, Proposition 8.9 `prop:scale2`) and WP-T5 (`T₃`, Proposition 8.15
`prop:scale3`) use these limits for the pieces of the lower limit that `le_liminf_tuples` leaves
(with `k = 2`).

* General plane sets: `tendsto_torPi_law` (Lemma 8.7), `tendsto_torPi_strip` (Lemma 8.8),
  `tendsto_torPi_law3_high`, `tendsto_torPi_law3_low` (Lemma 8.13(e),(f)),
  `tendsto_torPi_pieces3` (the event `F₀` of the proof of Lemma 8.14, with the inclusion
  `WP_P5b.pieces3_subset`) and `le_liminf_torPi_pieces3` (Lemma 8.14).
* Disk forms, whose limits carry the areas in the form of `U2`, `Lam2`, `U3`, `Lam3` and of the
  ring areas of `T2Data.Admissible` and `T3Data.Admissible` (`Limit/Triangle`) at general points
  `p_e`, `p_f`, `p_k`: `tendsto_torPi_law_disk`, `tendsto_torPi_strip_disk`,
  `tendsto_torPi_law3_high_disk`, `tendsto_torPi_law3_low_disk`, `tendsto_torPi_pieces3_disk`,
  `eventually_pieces3_disk_subset`, `le_liminf_torPi_pieces3_disk`.
* Measurability of the disk events for large `m`: `eventually_measurableSet_law_disk` and the
  analogous statements.

Each proof writes the event, for large `m` (when the sets lie in `cubeQ (k + m + 1)`, where the
torus images of disjoint plane sets are disjoint), as a count event on the disjoint regions of the
paper's proof (`WP_P5b.countIn_torImage_split`), takes the Poisson limit of `Prob/Counts`
(`WP_P5b.tendsto_torPi_regions`) and evaluates it on the product Poisson law (`poiVec_law`,
`poiVec_strip`, `poiVec_law3_high`, `poiVec_law3_low`, `poiVec_pieces3` of
`Prob/Poisson/Open/Laws`). The monotonicity of the values in the areas, which the propositions
use to insert the bounds of the cell data, is in `Prob/Poisson/Open/Laws` (`law_value_le` and the
analogous statements), and the scaling of the areas from the triangle of size `r` to `triV z` is
in `Prob/Poisson/Open/Scale` (`WP_P5b.area_free_rotScale` and the analogous statements). The
pathwise parts of Lemma 8.13(e),(f) (on the bins, `n_k ≤ t_k ≤ ρ'`, `t_k > ρ`, `N_k(m_k) ≥ 2`)
are in the torus-free `Prob/Poisson/Open/Path` (`WP_P5b.third_le_iff_outside` and its
consequences).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

/-! ### General plane sets -/

/-- **Lemma 8.7** (`lem:law`, paper:1352-1364) at finite `n`: the probability that no free point
lies in the torus image of `V` and exactly one in that of `C` tends to `|C \ V| e^{-|V ∪ C|}`. In
the paper `V = B(v_e, x_e) ∪ B(v_f, x_f)` and `C = B(v_k, m_k)`. -/
theorem tendsto_torPi_law (k : ℕ) {V C : Set Pt} (hV : MeasurableSet V) (hC : MeasurableSet C)
    (hVb : Bornology.IsBounded V) (hCb : Bornology.IsBounded C) :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) V) = 0 ∧
        countIn w (torImage (k + m + 1) C) = 1}) atTop
      (𝓝 (ENNReal.ofReal (area (C \ V) * Real.exp (-area (V ∪ C))))) := by
  have hd : Pairwise (Function.onFun Disjoint ![V, C \ V]) := by
    intro I J hIJ
    fin_cases I <;> fin_cases J <;> simp_all [Function.onFun, Set.disjoint_left]
  have h := WP_P5b.tendsto_torPi_regions k ![V, C \ V]
    (Fin.forall_fin_two.mpr ⟨hV, hC.diff hV⟩)
    (Fin.forall_fin_two.mpr ⟨hVb, hCb.subset sdiff_subset⟩) hd {c | c 0 = 0 ∧ c 1 = 1}
  rw [poiVec_law] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WP_P5b.coe_toNNReal_volume] at h
  have hU : area V + area (C \ V) = area (V ∪ C) := by
    rw [← WP_P5b.area_union_eq (hC.diff hV) disjoint_sdiff_right hVb (hCb.subset sdiff_subset),
      union_sdiff_self]
  rw [hU] at h
  refine h.congr' ?_
  filter_upwards [WP_P5b.eventually_subset_cubeQ_size k hCb] with m hm
  congr 1
  ext w
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0, (WP_P5b.countIn_torImage_sdiff_of_zero (by omega) w hm h0).trans h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨h0, (WP_P5b.countIn_torImage_sdiff_of_zero (by omega) w hm h0).symm.trans h1⟩

/-- **Lemma 8.8** (`lem:strip`, paper:1366-1384) at finite `n`: the probability that no free point
lies in the image of `V`, at least one in that of `W` and exactly one in that of `C` tends to
`e^{-|V ∪ C|}[|C \ (V ∪ W)|(1 - e^{-|W \ (V ∪ C)|}) + |(W ∩ C) \ V|]`. In the paper
`V = B(v_e, s) ∪ B(v_f, b)`, `W = B(v_e, s')` and `C = B(v_k, m_k)`, so that the four regions of
the proof are `V`, `(W ∩ C) \ V`, `W \ (V ∪ C)` and `C \ (V ∪ W)`. -/
theorem tendsto_torPi_strip (k : ℕ) {V W C : Set Pt} (hV : MeasurableSet V)
    (hW : MeasurableSet W) (hC : MeasurableSet C) (hVb : Bornology.IsBounded V)
    (hWb : Bornology.IsBounded W) (hCb : Bornology.IsBounded C) :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) V) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) W) ∧ countIn w (torImage (k + m + 1) C) = 1}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (V ∪ C)) *
        (area (C \ (V ∪ W)) * (1 - Real.exp (-area (W \ (V ∪ C)))) + area ((W ∩ C) \ V))))) := by
  set R : Fin 4 → Set Pt := ![V, (W ∩ C) \ V, W \ (V ∪ C), C \ (V ∪ W)] with hR
  have hd : Pairwise (Function.onFun Disjoint R) := by
    intro I J hIJ
    fin_cases I <;> fin_cases J <;> simp_all [R, Function.onFun, Set.disjoint_left]
  have hRm : ∀ I, MeasurableSet (R I) := by
    intro I
    fin_cases I
    · exact hV
    · exact (hW.inter hC).diff hV
    · exact hW.diff (hV.union hC)
    · exact hC.diff (hV.union hW)
  have hRb : ∀ I, Bornology.IsBounded (R I) := by
    intro I
    fin_cases I
    · exact hVb
    · exact (hWb.subset inter_subset_left).subset sdiff_subset
    · exact hWb.subset sdiff_subset
    · exact hCb.subset sdiff_subset
  have h := WP_P5b.tendsto_torPi_regions k R hRm hRb hd
    {c | c 0 = 0 ∧ 1 ≤ c 1 + c 2 ∧ c 1 + c 3 = 1}
  rw [poiVec_strip] at h
  simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, WP_P5b.coe_toNNReal_volume] at h
  have hU : area V + area ((W ∩ C) \ V) + area (C \ (V ∪ W)) = area (V ∪ C) := by
    have e : V ∪ C = (V ∪ (W ∩ C) \ V) ∪ C \ (V ∪ W) := by
      ext p
      simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
      tauto
    rw [WP_P5b.area_eq_add e (hC.diff (hV.union hW)) ?_ (hVb.union
        ((hWb.subset inter_subset_left).subset sdiff_subset)) (hCb.subset sdiff_subset),
      WP_P5b.area_union_eq ((hW.inter hC).diff hV) disjoint_sdiff_right hVb
        ((hWb.subset inter_subset_left).subset sdiff_subset)]
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff] at hp hq
    tauto
  rw [hU] at h
  refine h.congr' ?_
  filter_upwards [WP_P5b.eventually_subset_cubeQ_size k hWb,
    WP_P5b.eventually_subset_cubeQ_size k hCb] with m hmW hmC
  have hn : k + m + 1 ≠ 0 := by omega
  congr 1
  ext w
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  have hcount : countIn w (torImage (k + m + 1) V) = 0 →
      countIn w (torImage (k + m + 1) W) = countIn w (torImage (k + m + 1) ((W ∩ C) \ V)) +
        countIn w (torImage (k + m + 1) (W \ (V ∪ C))) ∧
      countIn w (torImage (k + m + 1) C) = countIn w (torImage (k + m + 1) ((W ∩ C) \ V)) +
        countIn w (torImage (k + m + 1) (C \ (V ∪ W))) := by
    intro h0
    have e1 : (W \ V) ∩ C = (W ∩ C) \ V := by
      ext p
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    have e2 : (W \ V) \ C = W \ (V ∪ C) := by
      ext p
      simp only [mem_union, Set.mem_sdiff]
      tauto
    have e3 : (C \ V) ∩ W = (W ∩ C) \ V := by
      ext p
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    have e4 : (C \ V) \ W = C \ (V ∪ W) := by
      ext p
      simp only [mem_union, Set.mem_sdiff]
      tauto
    refine ⟨?_, ?_⟩
    · rw [WP_P5b.countIn_torImage_sdiff_of_zero hn w hmW h0,
        WP_P5b.countIn_torImage_split hn w (sdiff_subset.trans hmW) C, e1, e2]
    · rw [WP_P5b.countIn_torImage_sdiff_of_zero hn w hmC h0,
        WP_P5b.countIn_torImage_split hn w (sdiff_subset.trans hmC) W, e3, e4]
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨e1, e2⟩ := hcount h0
    exact ⟨h0, e1 ▸ h1, e2 ▸ h2⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨e1, e2⟩ := hcount h0
    exact ⟨h0, e1.symm ▸ h1, e2.symm ▸ h2⟩

/-- The Poisson limit for the three regions `V`, `B \ V`, `B' \ (V ∪ B)` of Lemma 8.13. -/
theorem WP_P5b.law3_regions (k : ℕ) {V B B' : Set Pt} (hBB' : B ⊆ B') (hV : MeasurableSet V)
    (hB : MeasurableSet B) (hB' : MeasurableSet B') (hVb : Bornology.IsBounded V)
    (hB'b : Bornology.IsBounded B') (E : Set (Fin 3 → ℕ)) :
    Tendsto (fun m : ℕ => torPi m {w | (fun I => countIn w (torImage (k + m + 1)
        (![V, B \ V, B' \ (V ∪ B)] I))) ∈ E}) atTop
      (𝓝 (poiVec (fun I => (volume (![V, B \ V, B' \ (V ∪ B)] I)).toNNReal) E)) := by
  have hd : Pairwise (Function.onFun Disjoint ![V, B \ V, B' \ (V ∪ B)]) := by
    intro I J hIJ
    fin_cases I <;> fin_cases J <;> simp_all [Function.onFun, Set.disjoint_left]
  refine WP_P5b.tendsto_torPi_regions k _ ?_ ?_ hd E
  · intro I
    fin_cases I
    · exact hV
    · exact hB.diff hV
    · exact hB'.diff (hV.union hB)
  · intro I
    fin_cases I
    · exact hVb
    · exact (hB'b.subset hBB').subset sdiff_subset
    · exact hB'b.subset sdiff_subset

/-- The areas of the three regions of Lemma 8.13. -/
theorem WP_P5b.law3_areas {V B B' : Set Pt} (hBB' : B ⊆ B') (hV : MeasurableSet V)
    (hB : MeasurableSet B) (hB' : MeasurableSet B') (hVb : Bornology.IsBounded V)
    (hB'b : Bornology.IsBounded B') :
    area V + area (B \ V) + area (B' \ (V ∪ B)) = area (V ∪ B') ∧
      area (B' \ (V ∪ B)) = area (B' \ V) - area (B \ V) := by
  have hBb := hB'b.subset hBB'
  have e1 : V ∪ B' = (V ∪ B \ V) ∪ B' \ (V ∪ B) := by
    ext p
    have := @hBB' p
    simp only [mem_union, Set.mem_sdiff]
    tauto
  have e2 : B' \ V = B \ V ∪ B' \ (V ∪ B) := by
    ext p
    have := @hBB' p
    simp only [mem_union, Set.mem_sdiff]
    tauto
  have d1 : Disjoint (V ∪ B \ V) (B' \ (V ∪ B)) := by
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [mem_union, Set.mem_sdiff] at hp hq
    tauto
  have d2 : Disjoint (B \ V) (B' \ (V ∪ B)) := by
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [mem_union, Set.mem_sdiff] at hp hq
    tauto
  have a1 := WP_P5b.area_eq_add e1 (hB'.diff (hV.union hB)) d1 (hVb.union (hBb.subset sdiff_subset))
    (hB'b.subset sdiff_subset)
  have a2 := WP_P5b.area_union_eq (hB.diff hV) disjoint_sdiff_right hVb (hBb.subset sdiff_subset)
  have a3 := WP_P5b.area_eq_add e2 (hB'.diff (hV.union hB)) d2 (hBb.subset sdiff_subset)
    (hB'b.subset sdiff_subset)
  constructor <;> linarith

/-- The counts of Lemma 8.13 in the planar regime, with no free point in the image of `V`. -/
theorem WP_P5b.law3_counts {m n : ℕ} (hn : n ≠ 0) (w : Fin m → Tor) {V B B' : Set Pt}
    (hBB' : B ⊆ B') (hB'Q : B' ⊆ cubeQ n) (h0 : countIn w (torImage n V) = 0) :
    countIn w (torImage n B) = countIn w (torImage n (B \ V)) ∧
      countIn w (torImage n B') =
        countIn w (torImage n (B \ V)) + countIn w (torImage n (B' \ (V ∪ B))) := by
  have e1 : (B' \ V) ∩ B = B \ V := by
    ext p
    have := @hBB' p
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  have e2 : (B' \ V) \ B = B' \ (V ∪ B) := by
    ext p
    simp only [mem_union, Set.mem_sdiff]
    tauto
  refine ⟨WP_P5b.countIn_torImage_sdiff_of_zero hn w (hBB'.trans hB'Q) h0, ?_⟩
  rw [WP_P5b.countIn_torImage_sdiff_of_zero hn w hB'Q h0,
    WP_P5b.countIn_torImage_split hn w (sdiff_subset.trans hB'Q) B, e1, e2]

/-- **Lemma 8.13(e)** (`lem:law3`, paper:1561-1614) at finite `n`: the probability that no free
point lies in the image of `V`, two in that of `B'` and at most one in that of `B` (`B ⊆ B'`)
tends to `e^{-|V ∪ B'|} Υ(|B \ V|, |B' \ V| - |B \ V|)`. In the paper
`V = B(v_e, x_e) ∪ B(v_f, x_f)`, `B = B(v_k, ρ)`, `B' = B(v_k, ρ')`, and the event is `E₀ ∩ F`
(the condition at `ρ` is kept for `ρ = 0` too, where `|B \ V| = 0` and the value is the same). -/
theorem tendsto_torPi_law3_high (k : ℕ) {V B B' : Set Pt} (hBB' : B ⊆ B')
    (hV : MeasurableSet V) (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (hVb : Bornology.IsBounded V) (hB'b : Bornology.IsBounded B') :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) V) = 0 ∧
        countIn w (torImage (k + m + 1) B') = 2 ∧ countIn w (torImage (k + m + 1) B) ≤ 1}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (V ∪ B')) *
        ups (area (B \ V)) (area (B' \ V) - area (B \ V))))) := by
  have h := WP_P5b.law3_regions k hBB' hV hB hB' hVb hB'b {c | c 0 = 0 ∧ c 1 + c 2 = 2 ∧ c 1 ≤ 1}
  rw [poiVec_law3_high] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, WP_P5b.coe_toNNReal_volume] at h
  obtain ⟨hU, hR⟩ := WP_P5b.law3_areas hBB' hV hB hB' hVb hB'b
  rw [hU, hR] at h
  refine h.congr' ?_
  filter_upwards [WP_P5b.eventually_subset_cubeQ_size k hB'b] with m hm
  congr 1
  ext w
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨e1, e2⟩ := WP_P5b.law3_counts (by omega) w hBB' hm h0
    exact ⟨h0, e2 ▸ h1, e1 ▸ h2⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨e1, e2⟩ := WP_P5b.law3_counts (by omega) w hBB' hm h0
    exact ⟨h0, e2.symm ▸ h1, e1.symm ▸ h2⟩

/-- **Lemma 8.13(f)** (`lem:law3`, paper:1561-1614) at finite `n`: the probability that no free
point lies in the image of `V`, at most two in that of `B` and three in that of `B'` (`B ⊆ B'`)
tends to `e^{-|V ∪ B'|} Υ'(|B \ V|, |B' \ V| - |B \ V|)` (the event `E₀ ∩ F'`). -/
theorem tendsto_torPi_law3_low (k : ℕ) {V B B' : Set Pt} (hBB' : B ⊆ B')
    (hV : MeasurableSet V) (hB : MeasurableSet B) (hB' : MeasurableSet B')
    (hVb : Bornology.IsBounded V) (hB'b : Bornology.IsBounded B') :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) V) = 0 ∧
        countIn w (torImage (k + m + 1) B) ≤ 2 ∧ countIn w (torImage (k + m + 1) B') = 3}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (V ∪ B')) *
        ups3 (area (B \ V)) (area (B' \ V) - area (B \ V))))) := by
  have h := WP_P5b.law3_regions k hBB' hV hB hB' hVb hB'b {c | c 0 = 0 ∧ c 1 ≤ 2 ∧ c 1 + c 2 = 3}
  rw [poiVec_law3_low] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, WP_P5b.coe_toNNReal_volume] at h
  obtain ⟨hU, hR⟩ := WP_P5b.law3_areas hBB' hV hB hB' hVb hB'b
  rw [hU, hR] at h
  refine h.congr' ?_
  filter_upwards [WP_P5b.eventually_subset_cubeQ_size k hB'b] with m hm
  congr 1
  ext w
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨e1, e2⟩ := WP_P5b.law3_counts (by omega) w hBB' hm h0
    exact ⟨h0, e1 ▸ h1, e2 ▸ h2⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨e1, e2⟩ := WP_P5b.law3_counts (by omega) w hBB' hm h0
    exact ⟨h0, e1.symm ▸ h1, e2.symm ▸ h2⟩

/-- **Lemma 8.14** (`lem:pieces3`, paper:1619-1649) at finite `n`, the event `F₀` of the proof:
the probability that no free point lies in the images of `V` and `(W ∩ B') \ V`, at least one in
that of `W \ (V ∪ B')`, two in that of `B' \ (V ∪ W)` and at most one in that of `B \ (V ∪ W)`
(`B ⊆ B'`) tends to `e^{-|V ∪ B'|}(1 - e^{-|W \ (V ∪ B')|}) Υ(|W_ρ|, |W_ρ'| - |W_ρ|)` with
`W_ρ = B \ (V ∪ W)`, `W_ρ' = B' \ (V ∪ W)`. In the paper `V = B(v_e, s) ∪ B(v_f, b)`,
`W = B(v_e, s')`, `B = B(v_k, ρ)`, `B' = B(v_k, ρ')`. -/
theorem tendsto_torPi_pieces3 (k : ℕ) {V W B B' : Set Pt} (hBB' : B ⊆ B')
    (hV : MeasurableSet V) (hW : MeasurableSet W) (hB : MeasurableSet B)
    (hB' : MeasurableSet B') (hVb : Bornology.IsBounded V) (hWb : Bornology.IsBounded W)
    (hB'b : Bornology.IsBounded B') :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) V) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) (W \ (V ∪ B'))) ∧
        countIn w (torImage (k + m + 1) ((W ∩ B') \ V)) = 0 ∧
        countIn w (torImage (k + m + 1) (B' \ (V ∪ W))) = 2 ∧
        countIn w (torImage (k + m + 1) (B \ (V ∪ W))) ≤ 1}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (V ∪ B')) * (1 - Real.exp (-area (W \ (V ∪ B')))) *
        ups (area (B \ (V ∪ W))) (area (B' \ (V ∪ W)) - area (B \ (V ∪ W)))))) := by
  have hBb := hB'b.subset hBB'
  set R : Fin 5 → Set Pt :=
    ![V, W \ (V ∪ B'), (W ∩ B') \ V, B \ (V ∪ W), B' \ (V ∪ W ∪ B)] with hRdef
  have hd : Pairwise (Function.onFun Disjoint R) := by
    intro I J hIJ
    fin_cases I <;> fin_cases J <;> simp_all [R, Function.onFun, Set.disjoint_left]
  have hRm : ∀ I, MeasurableSet (R I) := by
    intro I
    fin_cases I
    · exact hV
    · exact hW.diff (hV.union hB')
    · exact (hW.inter hB').diff hV
    · exact hB.diff (hV.union hW)
    · exact hB'.diff ((hV.union hW).union hB)
  have hRb : ∀ I, Bornology.IsBounded (R I) := by
    intro I
    fin_cases I
    · exact hVb
    · exact hWb.subset sdiff_subset
    · exact (hWb.subset inter_subset_left).subset sdiff_subset
    · exact hBb.subset sdiff_subset
    · exact hB'b.subset sdiff_subset
  have h := WP_P5b.tendsto_torPi_regions k R hRm hRb hd
    {c | c 0 = 0 ∧ 1 ≤ c 1 ∧ c 2 = 0 ∧ c 3 + c 4 = 2 ∧ c 3 ≤ 1}
  rw [poiVec_pieces3] at h
  simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    WP_P5b.coe_toNNReal_volume] at h
  -- the areas
  have e1 : V ∪ B' = ((V ∪ (W ∩ B') \ V) ∪ B \ (V ∪ W)) ∪ B' \ (V ∪ W ∪ B) := by
    ext p
    have := @hBB' p
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
    tauto
  have e2 : B' \ (V ∪ W) = B \ (V ∪ W) ∪ B' \ (V ∪ W ∪ B) := by
    ext p
    have := @hBB' p
    simp only [mem_union, Set.mem_sdiff]
    tauto
  have d1 : Disjoint V ((W ∩ B') \ V) := disjoint_sdiff_right
  have d2 : Disjoint (V ∪ (W ∩ B') \ V) (B \ (V ∪ W)) := by
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff] at hp hq
    tauto
  have d3 : Disjoint ((V ∪ (W ∩ B') \ V) ∪ B \ (V ∪ W)) (B' \ (V ∪ W ∪ B)) := by
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [mem_union, Set.mem_sdiff, mem_inter_iff] at hp hq
    tauto
  have d4 : Disjoint (B \ (V ∪ W)) (B' \ (V ∪ W ∪ B)) := by
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [mem_union, Set.mem_sdiff] at hp hq
    tauto
  have b2 : Bornology.IsBounded ((W ∩ B') \ V) := (hWb.subset inter_subset_left).subset sdiff_subset
  have b3 : Bornology.IsBounded (B \ (V ∪ W)) := hBb.subset sdiff_subset
  have b4 : Bornology.IsBounded (B' \ (V ∪ W ∪ B)) := hB'b.subset sdiff_subset
  have a1 := WP_P5b.area_eq_add e1 (hB'.diff ((hV.union hW).union hB)) d3
    ((hVb.union b2).union b3) b4
  have a2 := WP_P5b.area_union_eq (hB.diff (hV.union hW)) d2 (hVb.union b2) b3
  have a3 := WP_P5b.area_union_eq ((hW.inter hB').diff hV) d1 hVb b2
  have a4 := WP_P5b.area_eq_add e2 (hB'.diff ((hV.union hW).union hB)) d4 b3 b4
  have hU : area V + area ((W ∩ B') \ V) + area (B \ (V ∪ W)) + area (B' \ (V ∪ W ∪ B)) =
      area (V ∪ B') := by linarith
  have hR : area (B' \ (V ∪ W ∪ B)) = area (B' \ (V ∪ W)) - area (B \ (V ∪ W)) := by linarith
  rw [hU, hR] at h
  refine h.congr' ?_
  filter_upwards [WP_P5b.eventually_subset_cubeQ_size k hB'b] with m hm
  have hn : k + m + 1 ≠ 0 := by omega
  congr 1
  ext w
  simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  have f1 : (B' \ (V ∪ W)) ∩ B = B \ (V ∪ W) := by
    ext p
    have := @hBB' p
    simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    tauto
  have f2 : (B' \ (V ∪ W)) \ B = B' \ (V ∪ W ∪ B) := by
    ext p
    simp only [mem_union, Set.mem_sdiff]
    tauto
  have hsplit := WP_P5b.countIn_torImage_split hn w (sdiff_subset.trans hm : B' \ (V ∪ W) ⊆ _) B
  rw [f1, f2] at hsplit
  rw [hsplit]

/-- The event `F₀` of Lemma 8.14 lies in the event of the lemma (no free point in `V`, at least one
in `W`, two in `B'`, at most one in `B`), in the planar regime (proof of Lemma 8.14). -/
theorem WP_P5b.pieces3_subset {m n : ℕ} (hn : n ≠ 0) {V W B B' : Set Pt} (hBB' : B ⊆ B')
    (hB'Q : B' ⊆ cubeQ n) :
    {w : Fin m → Tor | countIn w (torImage n V) = 0 ∧
        1 ≤ countIn w (torImage n (W \ (V ∪ B'))) ∧
        countIn w (torImage n ((W ∩ B') \ V)) = 0 ∧
        countIn w (torImage n (B' \ (V ∪ W))) = 2 ∧
        countIn w (torImage n (B \ (V ∪ W))) ≤ 1} ⊆
      {w | countIn w (torImage n V) = 0 ∧ 1 ≤ countIn w (torImage n W) ∧
        countIn w (torImage n B') = 2 ∧ countIn w (torImage n B) ≤ 1} := by
  rintro w ⟨h0, h1, h2, h3, h4⟩
  have g1 : (B' \ V) ∩ W = (W ∩ B') \ V := by
    ext p
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  have g2 : (B' \ V) \ W = B' \ (V ∪ W) := by
    ext p
    simp only [mem_union, Set.mem_sdiff]
    tauto
  have g3 : (B \ V) ∩ W ⊆ (W ∩ B') \ V := by
    intro p hp
    simp only [mem_inter_iff, Set.mem_sdiff] at hp ⊢
    exact ⟨⟨hp.2, hBB' hp.1.1⟩, hp.1.2⟩
  have g4 : (B \ V) \ W = B \ (V ∪ W) := by
    ext p
    simp only [mem_union, Set.mem_sdiff]
    tauto
  refine ⟨h0, h1.trans (WP_P5b.countIn_torImage_mono n w sdiff_subset), ?_, ?_⟩
  · rw [WP_P5b.countIn_torImage_sdiff_of_zero hn w hB'Q h0,
      WP_P5b.countIn_torImage_split hn w (sdiff_subset.trans hB'Q) W, g1, g2, h2, h3]
  · rw [WP_P5b.countIn_torImage_sdiff_of_zero hn w (hBB'.trans hB'Q) h0,
      WP_P5b.countIn_torImage_split hn w (sdiff_subset.trans (hBB'.trans hB'Q)) W, g4]
    have := WP_P5b.countIn_torImage_mono n w g3
    omega

/-- **Lemma 8.14** (`lem:pieces3`) at finite `n`: the lower limit of the probability that no
free point lies in `V`, at least one in `W`, two in `B'` and at most one in `B` (`B ⊆ B'`) is at
least `e^{-U}(1 - e^{-Δ}) Υ(|W_ρ|, |W_ρ'| - |W_ρ|)`. -/
theorem le_liminf_torPi_pieces3 (k : ℕ) {V W B B' : Set Pt} (hBB' : B ⊆ B')
    (hV : MeasurableSet V) (hW : MeasurableSet W) (hB : MeasurableSet B)
    (hB' : MeasurableSet B') (hVb : Bornology.IsBounded V) (hWb : Bornology.IsBounded W)
    (hB'b : Bornology.IsBounded B') :
    ENNReal.ofReal (Real.exp (-area (V ∪ B')) * (1 - Real.exp (-area (W \ (V ∪ B')))) *
        ups (area (B \ (V ∪ W))) (area (B' \ (V ∪ W)) - area (B \ (V ∪ W)))) ≤
      liminf (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) V) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) W) ∧ countIn w (torImage (k + m + 1) B') = 2 ∧
        countIn w (torImage (k + m + 1) B) ≤ 1}) atTop := by
  rw [← (tendsto_torPi_pieces3 k hBB' hV hW hB hB' hVb hWb hB'b).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [WP_P5b.eventually_subset_cubeQ_size k hB'b] with m hm
  exact measure_mono (WP_P5b.pieces3_subset (by omega) hBB' hm)

/-! ### Disk forms -/

/-- The plane sets of the strips: with `s ≤ s'`, the free area outside `B(p_e, s') ∪ B(p_f, b)`
is the free area outside the void set and the larger disk. -/
theorem WP_P5b.sdiff_strip {pe pf : Pt} {s s' : ℝ} (hss' : s ≤ s') (b : ℝ) (X : Set Pt) :
    X \ (cdisk pe s ∪ cdisk pf b ∪ cdisk pe s') = X \ (cdisk pe s' ∪ cdisk pf b) := by
  ext p
  have := @WP_P5b.cdisk_mono pe s s' hss' p
  simp only [mem_union, Set.mem_sdiff]
  tauto

theorem WP_P5b.ring_sdiff (pe pf : Pt) (s s' b : ℝ) (X : Set Pt) :
    cdisk pe s' \ (cdisk pe s ∪ cdisk pf b ∪ X) = annulus pe s s' \ (cdisk pf b ∪ X) := by
  rw [WP_P5b.annulus_eq_sdiff]
  ext p
  simp only [mem_union, Set.mem_sdiff]
  tauto

theorem WP_P5b.ring_inter_sdiff (pe pf : Pt) (s s' b : ℝ) (X : Set Pt) :
    (cdisk pe s' ∩ X) \ (cdisk pe s ∪ cdisk pf b) = (annulus pe s s' ∩ X) \ cdisk pf b := by
  rw [WP_P5b.annulus_eq_sdiff]
  ext p
  simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
  tauto

/-- **Lemma 8.7** (`lem:law`) at finite `n` for the quadrant of Proposition 8.9: no free point
within `x_e` of `p_e` and within `x_f` of `p_f`, exactly one within `μ` of `p_k`. The limit is
`Λ(x_e, x_f) e^{-U(x_e, x_f)}` with the areas of `Lam2` and `U2`. -/
theorem tendsto_torPi_law_disk (k : ℕ) (pe pf pk : Pt) (xe xf μ : ℝ) :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) (cdisk pe xe)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pf xf)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk μ)) = 1}) atTop
      (𝓝 (ENNReal.ofReal (area (cdisk pk μ \ (cdisk pe xe ∪ cdisk pf xf)) *
        Real.exp (-area (cdisk pe xe ∪ cdisk pf xf ∪ cdisk pk μ))))) := by
  have h := tendsto_torPi_law k ((WP_P5b.measurableSet_cdisk pe xe).union
    (WP_P5b.measurableSet_cdisk pf xf)) (WP_P5b.measurableSet_cdisk pk μ)
    ((WP_P5b.isBounded_cdisk pe xe).union (WP_P5b.isBounded_cdisk pf xf))
    (WP_P5b.isBounded_cdisk pk μ)
  simp only [WP_P5b.countIn_torImage_union_eq_zero_iff, and_assoc] at h
  exact h

/-- **Lemma 8.8** (`lem:strip`) at finite `n` for a strip of Proposition 8.9: `s < t_e ≤ s'`,
`t_f > b` and exactly one free point within `μ` of `p_k`. The limit is
`e^{-U(s, b)}[Λ(s', b)(1 - e^{-Δ}) + Λ^ring]` with the areas of `U2`, `Lam2` and the ring areas of
`T2Data.Admissible`. -/
theorem tendsto_torPi_strip_disk (k : ℕ) (pe pf pk : Pt) {s s' : ℝ} (hss' : s ≤ s')
    (b μ : ℝ) :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) (cdisk pe s)) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) (cdisk pe s')) ∧
        countIn w (torImage (k + m + 1) (cdisk pf b)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk μ)) = 1}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (cdisk pe s ∪ cdisk pf b ∪ cdisk pk μ)) *
        (area (cdisk pk μ \ (cdisk pe s' ∪ cdisk pf b)) *
            (1 - Real.exp (-area (annulus pe s s' \ (cdisk pf b ∪ cdisk pk μ)))) +
          area ((annulus pe s s' ∩ cdisk pk μ) \ cdisk pf b))))) := by
  have h := tendsto_torPi_strip k ((WP_P5b.measurableSet_cdisk pe s).union
    (WP_P5b.measurableSet_cdisk pf b)) (WP_P5b.measurableSet_cdisk pe s')
    (WP_P5b.measurableSet_cdisk pk μ)
    ((WP_P5b.isBounded_cdisk pe s).union (WP_P5b.isBounded_cdisk pf b))
    (WP_P5b.isBounded_cdisk pe s') (WP_P5b.isBounded_cdisk pk μ)
  rw [WP_P5b.sdiff_strip hss', WP_P5b.ring_sdiff, WP_P5b.ring_inter_sdiff] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  simp only
  congr 1
  ext w
  simp only [mem_ofPred_eq, WP_P5b.countIn_torImage_union_eq_zero_iff]
  tauto

/-- **Lemma 8.13(e)** (`lem:law3`) at finite `n` for the quadrant of a high bin of Proposition
8.15: no free point within `x_e` of `p_e` and within `x_f` of `p_f`, two within `hi` of `p_k`, at
most one within `lo` (`lo ≤ hi`). The limit is `e^{-U(hi)} Υ(Λ(lo), Λ(hi) - Λ(lo))` with the
areas of `U3` and `Lam3`. -/
theorem tendsto_torPi_law3_high_disk (k : ℕ) (pe pf pk : Pt) (xe xf : ℝ) {lo hi : ℝ}
    (hlh : lo ≤ hi) :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) (cdisk pe xe)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pf xf)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi)) = 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo)) ≤ 1}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (cdisk pe xe ∪ cdisk pf xf ∪ cdisk pk hi)) *
        ups (area (cdisk pk lo \ (cdisk pe xe ∪ cdisk pf xf)))
          (area (cdisk pk hi \ (cdisk pe xe ∪ cdisk pf xf)) -
            area (cdisk pk lo \ (cdisk pe xe ∪ cdisk pf xf)))))) := by
  have h := tendsto_torPi_law3_high k (WP_P5b.cdisk_mono pk hlh)
    ((WP_P5b.measurableSet_cdisk pe xe).union (WP_P5b.measurableSet_cdisk pf xf))
    (WP_P5b.measurableSet_cdisk pk lo) (WP_P5b.measurableSet_cdisk pk hi)
    ((WP_P5b.isBounded_cdisk pe xe).union (WP_P5b.isBounded_cdisk pf xf))
    (WP_P5b.isBounded_cdisk pk hi)
  simp only [WP_P5b.countIn_torImage_union_eq_zero_iff, and_assoc] at h
  exact h

/-- **Lemma 8.13(f)** (`lem:law3`) at finite `n` for a low bin of Proposition 8.15: no free point
within `x_e` of `p_e` and within `x_f` of `p_f`, at most two within `lo` of `p_k`, three within
`hi` (`lo ≤ hi`). The limit is `e^{-U(hi)} Υ'(Λ(lo), Λ(hi) - Λ(lo))`. -/
theorem tendsto_torPi_law3_low_disk (k : ℕ) (pe pf pk : Pt) (xe xf : ℝ) {lo hi : ℝ}
    (hlh : lo ≤ hi) :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) (cdisk pe xe)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pf xf)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo)) ≤ 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi)) = 3}) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (cdisk pe xe ∪ cdisk pf xf ∪ cdisk pk hi)) *
        ups3 (area (cdisk pk lo \ (cdisk pe xe ∪ cdisk pf xf)))
          (area (cdisk pk hi \ (cdisk pe xe ∪ cdisk pf xf)) -
            area (cdisk pk lo \ (cdisk pe xe ∪ cdisk pf xf)))))) := by
  have h := tendsto_torPi_law3_low k (WP_P5b.cdisk_mono pk hlh)
    ((WP_P5b.measurableSet_cdisk pe xe).union (WP_P5b.measurableSet_cdisk pf xf))
    (WP_P5b.measurableSet_cdisk pk lo) (WP_P5b.measurableSet_cdisk pk hi)
    ((WP_P5b.isBounded_cdisk pe xe).union (WP_P5b.isBounded_cdisk pf xf))
    (WP_P5b.isBounded_cdisk pk hi)
  simp only [WP_P5b.countIn_torImage_union_eq_zero_iff, and_assoc] at h
  exact h

/-- **Lemma 8.14** (`lem:pieces3`) at finite `n` for a strip of a high bin of Proposition 8.15,
the event `F₀` of the proof with the disks: no free point within `s` of `p_e`, within `b` of
`p_f` and in the ring inside `B(p_k, hi)`, at least one in the ring
`s < |q - p_e| ≤ s'` outside `B(p_f, b) ∪ B(p_k, hi)`, two in `W_hi` and at most one in `W_lo`,
where `W_ρ = B(p_k, ρ) \ (B(p_e, s') ∪ B(p_f, b))` (`s ≤ s'`, `lo ≤ hi`). The limit is
`e^{-U}(1 - e^{-Δ}) Υ(|W_lo|, |W_hi| - |W_lo|)` with the areas of `U3`, `Lam3` and the ring area
of `T3Data.Admissible`. -/
theorem tendsto_torPi_pieces3_disk (k : ℕ) (pe pf pk : Pt) {s s' : ℝ} (hss' : s ≤ s') (b : ℝ)
    {lo hi : ℝ} (hlh : lo ≤ hi) :
    Tendsto (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) (cdisk pe s)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pf b)) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) (annulus pe s s' \ (cdisk pf b ∪ cdisk pk hi))) ∧
        countIn w (torImage (k + m + 1) ((annulus pe s s' ∩ cdisk pk hi) \ cdisk pf b)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi \ (cdisk pe s' ∪ cdisk pf b))) = 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo \ (cdisk pe s' ∪ cdisk pf b))) ≤ 1})
      atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (cdisk pe s ∪ cdisk pf b ∪ cdisk pk hi)) *
        (1 - Real.exp (-area (annulus pe s s' \ (cdisk pf b ∪ cdisk pk hi)))) *
        ups (area (cdisk pk lo \ (cdisk pe s' ∪ cdisk pf b)))
          (area (cdisk pk hi \ (cdisk pe s' ∪ cdisk pf b)) -
            area (cdisk pk lo \ (cdisk pe s' ∪ cdisk pf b)))))) := by
  have h := tendsto_torPi_pieces3 k (WP_P5b.cdisk_mono pk hlh)
    ((WP_P5b.measurableSet_cdisk pe s).union (WP_P5b.measurableSet_cdisk pf b))
    (WP_P5b.measurableSet_cdisk pe s') (WP_P5b.measurableSet_cdisk pk lo)
    (WP_P5b.measurableSet_cdisk pk hi)
    ((WP_P5b.isBounded_cdisk pe s).union (WP_P5b.isBounded_cdisk pf b))
    (WP_P5b.isBounded_cdisk pe s') (WP_P5b.isBounded_cdisk pk hi)
  rw [WP_P5b.ring_sdiff, WP_P5b.ring_inter_sdiff, WP_P5b.sdiff_strip hss',
    WP_P5b.sdiff_strip hss'] at h
  simp only [WP_P5b.countIn_torImage_union_eq_zero_iff, and_assoc] at h
  exact h

/-- The event `F₀` of `tendsto_torPi_pieces3_disk` lies in the event of Lemma 8.14 with the
disks, for large `m`. -/
theorem eventually_pieces3_disk_subset (k : ℕ) (pe pf pk : Pt) {s s' : ℝ} (hss' : s ≤ s')
    (b : ℝ) {lo hi : ℝ} (hlh : lo ≤ hi) :
    ∀ᶠ m : ℕ in atTop,
      {w : Fin m → Tor | countIn w (torImage (k + m + 1) (cdisk pe s)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pf b)) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) (annulus pe s s' \ (cdisk pf b ∪ cdisk pk hi))) ∧
        countIn w (torImage (k + m + 1) ((annulus pe s s' ∩ cdisk pk hi) \ cdisk pf b)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi \ (cdisk pe s' ∪ cdisk pf b))) = 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo \ (cdisk pe s' ∪ cdisk pf b))) ≤ 1} ⊆
      {w | countIn w (torImage (k + m + 1) (cdisk pe s)) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) (cdisk pe s')) ∧
        countIn w (torImage (k + m + 1) (cdisk pf b)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi)) = 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo)) ≤ 1} := by
  filter_upwards [WP_P5b.eventually_subset_cubeQ_size k (WP_P5b.isBounded_cdisk pk hi)]
    with m hm
  have h := WP_P5b.pieces3_subset (m := m) (by omega) (V := cdisk pe s ∪ cdisk pf b)
    (W := cdisk pe s') (WP_P5b.cdisk_mono pk hlh) hm
  rw [WP_P5b.ring_sdiff, WP_P5b.ring_inter_sdiff, WP_P5b.sdiff_strip hss',
    WP_P5b.sdiff_strip hss'] at h
  intro w hw
  have hw' := h (by
    simp only [mem_ofPred_eq, WP_P5b.countIn_torImage_union_eq_zero_iff] at hw ⊢
    tauto)
  simp only [mem_ofPred_eq, WP_P5b.countIn_torImage_union_eq_zero_iff] at hw' ⊢
  tauto

/-- **Lemma 8.14** (`lem:pieces3`) at finite `n` for a strip of a high bin of Proposition 8.15:
the lower limit of the probability of `s < t_e ≤ s'`, `t_f > b`, two free points within `hi` of
`p_k` and at most one within `lo` (`s ≤ s'`, `lo ≤ hi`). -/
theorem le_liminf_torPi_pieces3_disk (k : ℕ) (pe pf pk : Pt) {s s' : ℝ} (hss' : s ≤ s')
    (b : ℝ) {lo hi : ℝ} (hlh : lo ≤ hi) :
    ENNReal.ofReal (Real.exp (-area (cdisk pe s ∪ cdisk pf b ∪ cdisk pk hi)) *
        (1 - Real.exp (-area (annulus pe s s' \ (cdisk pf b ∪ cdisk pk hi)))) *
        ups (area (cdisk pk lo \ (cdisk pe s' ∪ cdisk pf b)))
          (area (cdisk pk hi \ (cdisk pe s' ∪ cdisk pf b)) -
            area (cdisk pk lo \ (cdisk pe s' ∪ cdisk pf b)))) ≤
      liminf (fun m : ℕ => torPi m {w | countIn w (torImage (k + m + 1) (cdisk pe s)) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) (cdisk pe s')) ∧
        countIn w (torImage (k + m + 1) (cdisk pf b)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi)) = 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo)) ≤ 1}) atTop := by
  rw [← (tendsto_torPi_pieces3_disk k pe pf pk hss' b hlh).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_pieces3_disk_subset k pe pf pk hss' b hlh] with m hm
  exact measure_mono hm

/-! ### Measurability of the events -/

/-- The event of `tendsto_torPi_law_disk` is measurable for large `m`. -/
theorem eventually_measurableSet_law_disk (k : ℕ) (pe pf pk : Pt) (xe xf μ : ℝ) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet {w : Fin m → Tor |
      countIn w (torImage (k + m + 1) (cdisk pe xe)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pf xf)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk μ)) = 1} := by
  filter_upwards [WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pe xe)
      (WP_P5b.isBounded_cdisk pe xe) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pf xf)
      (WP_P5b.isBounded_cdisk pf xf) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pk μ)
      (WP_P5b.isBounded_cdisk pk μ) {1}] with m h1 h2 h3
  exact h1.inter (h2.inter h3)

/-- The event of `tendsto_torPi_strip_disk` is measurable for large `m`. -/
theorem eventually_measurableSet_strip_disk (k : ℕ) (pe pf pk : Pt) (s s' b μ : ℝ) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet {w : Fin m → Tor |
      countIn w (torImage (k + m + 1) (cdisk pe s)) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) (cdisk pe s')) ∧
        countIn w (torImage (k + m + 1) (cdisk pf b)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk μ)) = 1} := by
  filter_upwards [WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pe s)
      (WP_P5b.isBounded_cdisk pe s) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pe s')
      (WP_P5b.isBounded_cdisk pe s') (Ici 1),
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pf b)
      (WP_P5b.isBounded_cdisk pf b) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pk μ)
      (WP_P5b.isBounded_cdisk pk μ) {1}] with m h1 h2 h3 h4
  exact h1.inter (h2.inter (h3.inter h4))

/-- The event of `tendsto_torPi_law3_high_disk` is measurable for large `m`. -/
theorem eventually_measurableSet_law3_high_disk (k : ℕ) (pe pf pk : Pt) (xe xf lo hi : ℝ) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet {w : Fin m → Tor |
      countIn w (torImage (k + m + 1) (cdisk pe xe)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pf xf)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi)) = 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo)) ≤ 1} := by
  filter_upwards [WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pe xe)
      (WP_P5b.isBounded_cdisk pe xe) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pf xf)
      (WP_P5b.isBounded_cdisk pf xf) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pk hi)
      (WP_P5b.isBounded_cdisk pk hi) {2},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pk lo)
      (WP_P5b.isBounded_cdisk pk lo) (Iic 1)] with m h1 h2 h3 h4
  exact h1.inter (h2.inter (h3.inter h4))

/-- The event of `tendsto_torPi_law3_low_disk` is measurable for large `m`. -/
theorem eventually_measurableSet_law3_low_disk (k : ℕ) (pe pf pk : Pt) (xe xf lo hi : ℝ) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet {w : Fin m → Tor |
      countIn w (torImage (k + m + 1) (cdisk pe xe)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pf xf)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo)) ≤ 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi)) = 3} := by
  filter_upwards [WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pe xe)
      (WP_P5b.isBounded_cdisk pe xe) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pf xf)
      (WP_P5b.isBounded_cdisk pf xf) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pk lo)
      (WP_P5b.isBounded_cdisk pk lo) (Iic 2),
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pk hi)
      (WP_P5b.isBounded_cdisk pk hi) {3}] with m h1 h2 h3 h4
  exact h1.inter (h2.inter (h3.inter h4))

/-- The event `F₀` of `tendsto_torPi_pieces3_disk` is measurable for large `m`. -/
theorem eventually_measurableSet_pieces3_disk (k : ℕ) (pe pf pk : Pt) (s s' b lo hi : ℝ) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet {w : Fin m → Tor |
      countIn w (torImage (k + m + 1) (cdisk pe s)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pf b)) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) (annulus pe s s' \ (cdisk pf b ∪ cdisk pk hi))) ∧
        countIn w (torImage (k + m + 1) ((annulus pe s s' ∩ cdisk pk hi) \ cdisk pf b)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi \ (cdisk pe s' ∪ cdisk pf b))) = 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo \ (cdisk pe s' ∪ cdisk pf b))) ≤ 1} := by
  have mA := WP_P5b.measurableSet_annulus pe s s'
  have bA := WP_P5b.isBounded_annulus pe s s'
  have m1 := WP_P5b.measurableSet_cdisk pe s'
  have m2 := WP_P5b.measurableSet_cdisk pf b
  have m3 := WP_P5b.measurableSet_cdisk pk hi
  have m4 := WP_P5b.measurableSet_cdisk pk lo
  filter_upwards [WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pe s)
      (WP_P5b.isBounded_cdisk pe s) {0},
    WP_P5b.eventually_measurableSet_count k m2 (WP_P5b.isBounded_cdisk pf b) {0},
    WP_P5b.eventually_measurableSet_count k (mA.diff (m2.union m3)) (bA.subset sdiff_subset)
      (Ici 1),
    WP_P5b.eventually_measurableSet_count k ((mA.inter m3).diff m2)
      ((bA.subset inter_subset_left).subset sdiff_subset) {0},
    WP_P5b.eventually_measurableSet_count k (m3.diff (m1.union m2))
      ((WP_P5b.isBounded_cdisk pk hi).subset sdiff_subset) {2},
    WP_P5b.eventually_measurableSet_count k (m4.diff (m1.union m2))
      ((WP_P5b.isBounded_cdisk pk lo).subset sdiff_subset) (Iic 1)] with m h1 h2 h3 h4 h5 h6
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- The event of `le_liminf_torPi_pieces3_disk` is measurable for large `m`. -/
theorem eventually_measurableSet_pieces3_event_disk (k : ℕ) (pe pf pk : Pt) (s s' b lo hi : ℝ) :
    ∀ᶠ m : ℕ in atTop, MeasurableSet {w : Fin m → Tor |
      countIn w (torImage (k + m + 1) (cdisk pe s)) = 0 ∧
        1 ≤ countIn w (torImage (k + m + 1) (cdisk pe s')) ∧
        countIn w (torImage (k + m + 1) (cdisk pf b)) = 0 ∧
        countIn w (torImage (k + m + 1) (cdisk pk hi)) = 2 ∧
        countIn w (torImage (k + m + 1) (cdisk pk lo)) ≤ 1} := by
  filter_upwards [WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pe s)
      (WP_P5b.isBounded_cdisk pe s) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pe s')
      (WP_P5b.isBounded_cdisk pe s') (Ici 1),
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pf b)
      (WP_P5b.isBounded_cdisk pf b) {0},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pk hi)
      (WP_P5b.isBounded_cdisk pk hi) {2},
    WP_P5b.eventually_measurableSet_count k (WP_P5b.measurableSet_cdisk pk lo)
      (WP_P5b.isBounded_cdisk pk lo) (Iic 1)] with m h1 h2 h3 h4 h5
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

end

end TSPConstant
