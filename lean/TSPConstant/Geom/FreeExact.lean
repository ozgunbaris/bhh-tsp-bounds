/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.T3Sound.Bins
import TSPConstant.Geom.Union4.Sector

/-!
# Free areas from exact union areas (Lemma 8.17)

Owned by WP-N12b: Lemma 8.17 (`lem:freeexact`, paper:1830-1862) with the part of Lemma 8.16(a)
(`lem:ringshift`, paper:1787-1800) that it uses, for the free areas `Λ = Lam3` of Lemma 8.13 and
Proposition 8.15 (`TSPConstant.Lam3`, `TSPConstant.U3` of `TSPConstant/Limit/Triangle.lean`).

Let `Z` be a cell with the centre `ẑ` and every point within `δ` of `ẑ`, `k` an open vertex with
near vertex `v_e` and far vertex `v_f`, and `x_e⁺ ≥ x_e + δ`, `x_f⁺ ≥ x_f` (`k = 0, 1`) or
`x_f⁺ ≥ x_f + δ` (`k = 2`); the paper takes equality, rounded upward in the program (paper:1977).

* `area_annulus_sdiff_shift` (Lemma 8.16(a), the monotonicity in `σ`): for a set `W` that contains
  with every point the segment from `v` to it along its ray, the area of the ring
  `ρ + σ < |q - v| ≤ ρ' + σ` outside `W` does not decrease in `σ ≥ 0` (polar coordinates; the
  integrand `r 1[v + r u ∉ W]` does not decrease when `r` is shifted outward).
* `star_cdisk_union`: two closed disks that contain `v` form such a set (convexity).
* `area_ring_le_of_near`: the ring around `v̂_k` outside the enlarged disks of the triangle with
  the vertex `ẑ` has at most the area of the ring around `v_k` outside the disks of the triangle
  with the vertex `z` (inclusion for `k = 0, 1`, translation by `ẑ - z` for `k = 2`).
* `freeexact_a`: Lemma 8.17(a), `Λ̂(ρ) = Lam3 ẑ k ρ x_e⁺ x_f⁺ ≤ Lam3 z k ρ x_e x_f`.
* `freeexact_b`: Lemma 8.17(b), `Λ̂(ρ') - Λ̂(ρ) ≤ Λ_z(ρ' + σ) - Λ_z(ρ + σ)` when the enlarged
  radii are at least the distances from `v̂_k` in the triangle with the vertex `ẑ`.
* `U3_eq_add_Lam3`: `U(ρ; x_e, x_f) = |B(v_e, x_e) ∪ B(v_f, x_f)| + Λ(ρ; x_e, x_f)`, so that
  `Λ̂(ρ) = Û₃(ρ) - Û₂` and the two parts read as in the paper (`freeexact_a_union`,
  `freeexact_b_union`).

All declarations are in the namespace `TSPConstant.WP_N12b`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace TSPConstant

namespace WP_N12b

open BHHBounds (Pt euclidDist sqDist euclidNorm)

/-! ## Lemma 8.16(a): the free area of a ring grows when the ring moves outward -/

theorem euclidDist_eq_norm (q v : Pt) : euclidDist q v = euclidNorm (q - v) := by
  simp [euclidDist, euclidNorm, sqDist]

/-- **Lemma 8.16(a) for exact areas**: if `W` contains with every point `v + t u` (`t ≥ 0`) the
points `v + s u`, `0 ≤ s ≤ t`, then the area of the ring `ρ + σ < |q - v| ≤ ρ' + σ` outside `W`
does not decrease in `σ ≥ 0`. -/
theorem area_annulus_sdiff_shift (v : Pt) {W : Set Pt} (hW : MeasurableSet W)
    (hstar : ∀ (u : Pt) (s t : ℝ), 0 ≤ s → s ≤ t → v + t • u ∈ W → v + s • u ∈ W)
    {ρ ρ' σ : ℝ} (hσ : 0 ≤ σ) :
    area (annulus v ρ ρ' \ W) ≤ area (annulus v (ρ + σ) (ρ' + σ) \ W) := by
  set S : ℝ → ℝ → Set Pt := fun a b => {y | a < euclidNorm y ∧ euclidNorm y ≤ b ∧ v + y ∉ W}
  have hc : Continuous euclidNorm := by unfold euclidNorm; fun_prop
  have hS : ∀ a b, MeasurableSet (S a b) := fun a b =>
    (measurableSet_lt measurable_const hc.measurable).inter
      ((measurableSet_le hc.measurable measurable_const).inter
        (hW.compl.preimage (measurable_const.add measurable_id)))
  have hpre : ∀ a b, annulus v a b \ W = (fun q => q - v) ⁻¹' S a b := by
    intro a b
    ext q
    simp only [annulus, S, mem_sdiff, mem_preimage, mem_ofPred_eq, euclidDist_eq_norm,
      add_sub_cancel]
    tauto
  have hmp : MeasurePreserving (fun q : Pt => q - v) volume volume :=
    measurePreserving_sub_right volume v
  have hvol : ∀ a b, volume (annulus v a b \ W) = volume (S a b) := fun a b => by
    rw [hpre, hmp.measure_preimage (hS a b).nullMeasurableSet]
  have hpol : ∀ a b, volume (S a b) = ∫⁻ p, polarCoord.target.indicator
      (fun p => ENNReal.ofReal p.1 • (S a b).indicator 1 (polarCoord.symm p)) p := fun a b => by
    rw [lintegral_indicator polarCoord.open_target.measurableSet,
      lintegral_comp_polarCoord_symm, lintegral_indicator_one (hS a b)]
  have key : volume (S ρ ρ') ≤ volume (S (ρ + σ) (ρ' + σ)) := by
    rw [hpol, hpol]
    refine le_of_le_of_eq ?_ (lintegral_add_right_eq_self (fun p => polarCoord.target.indicator
      (fun p => ENNReal.ofReal p.1 • (S (ρ + σ) (ρ' + σ)).indicator 1 (polarCoord.symm p)) p)
      ((σ, 0) : ℝ × ℝ))
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ polarCoord.target
    · rw [indicator_of_mem hp]
      by_cases hs : polarCoord.symm p ∈ S ρ ρ'
      · obtain ⟨hp1, hp2⟩ := hp
        have hp1' : 0 < p.1 := hp1
        have hq : p + ((σ, 0) : ℝ × ℝ) ∈ polarCoord.target := by
          refine ⟨?_, ?_⟩
          · change 0 < p.1 + σ
            linarith
          · simpa using hp2
        rw [indicator_of_mem hq, indicator_of_mem hs]
        have hs2 : polarCoord.symm (p + ((σ, 0) : ℝ × ℝ)) ∈ S (ρ + σ) (ρ' + σ) := by
          simp only [S, polarCoord_symm_apply, mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
            add_zero] at hs ⊢
          rw [WP_N3b.euclidNorm_polar hp1'.le] at hs
          rw [WP_N3b.euclidNorm_polar (by linarith)]
          refine ⟨by linarith [hs.1], by linarith [hs.2.1], fun hW' => hs.2.2 ?_⟩
          have := hstar (Real.cos p.2, Real.sin p.2) p.1 (p.1 + σ) hp1'.le (by linarith)
          simp only [Prod.smul_mk, smul_eq_mul] at this
          exact this hW'
        rw [indicator_of_mem hs2]
        simp only [Pi.one_apply, smul_eq_mul, mul_one, Prod.fst_add]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [indicator_of_notMem hs]
        simp
    · rw [indicator_of_notMem hp]
      exact bot_le
  have hfin : volume (S (ρ + σ) (ρ' + σ)) ≠ ⊤ := by
    rw [← hvol]
    exact ne_top_of_le_ne_top (WP_N3b.volume_annulus_ne_top v _ _) (measure_mono sdiff_subset)
  unfold area
  rw [hvol, hvol]
  exact ENNReal.toReal_mono hfin key

/-- **Two disks that contain `v` contain the segments from `v`** to their points. -/
theorem star_cdisk_union {v a b : Pt} {ra rb : ℝ} (ha : euclidDist v a ≤ ra)
    (hb : euclidDist v b ≤ rb) (u : Pt) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (h : v + t • u ∈ cdisk a ra ∪ cdisk b rb) : v + s • u ∈ cdisk a ra ∪ cdisk b rb := by
  have seg : ∀ {c : Pt} {r : ℝ}, euclidDist v c ≤ r → v + t • u ∈ cdisk c r →
      v + s • u ∈ cdisk c r := by
    intro c r hc ht
    have hv : v ∈ cdisk c r := hc
    rcases eq_or_lt_of_le (hs.trans hst) with h0 | hpos
    · have : s = 0 := le_antisymm (h0 ▸ hst) hs
      simpa [this] using hv
    · have hconv := WP_N8b.convex_cdisk c r hv ht
        (show (0 : ℝ) ≤ 1 - s / t by rw [sub_nonneg, div_le_one hpos]; exact hst)
        (div_nonneg hs hpos.le) (by ring)
      have e : (1 - s / t) • v + (s / t) • (v + t • u) = v + s • u := by
        rw [smul_add, smul_smul, div_mul_cancel₀ s hpos.ne', ← add_assoc, ← add_smul]
        simp
      rwa [e] at hconv
  rcases h with h | h
  · exact Or.inl (seg ha h)
  · exact Or.inr (seg hb h)

/-! ## The translation argument of Lemma 8.17 -/

/-- The finiteness of the free part of a ring. -/
theorem volume_ring_sdiff_ne_top (v : Pt) (a b : ℝ) (W : Set Pt) :
    volume (annulus v a b \ W) ≠ ⊤ :=
  ne_top_of_le_ne_top (WP_N3b.volume_annulus_ne_top v a b) (measure_mono sdiff_subset)

/-- **The comparison of Lemma 8.17**: the ring `a < |q - v̂_k| ≤ b` outside the disks with the
radii `x_e⁺`, `x_f⁺` of the triangle with the vertex `ẑ` has at most the area of the ring around
`v_k` outside the disks with the radii `x_e`, `x_f` of the triangle with the vertex `z`. -/
theorem area_ring_le_of_near {z zh : Pt} {δ : ℝ} (hz : euclidDist z zh ≤ δ) (k : Fin 3)
    {a b xe xf xeP xfP : ℝ} (he : xe + δ ≤ xeP) (hf : xf + (if k = 2 then δ else 0) ≤ xfP) :
    area (annulus (triV zh k) a b \
        (cdisk (triV zh (nearV k)) xeP ∪ cdisk (triV zh (farV k)) xfP)) ≤
      area (annulus (triV z k) a b \
        (cdisk (triV z (nearV k)) xe ∪ cdisk (triV z (farV k)) xf)) := by
  have near : ∀ q : Pt, euclidDist q z ≤ xe → euclidDist q zh ≤ xeP := fun q hq => by
    have := BHHBounds.euclidDist_triangle q z zh
    linarith
  fin_cases k
  · -- `k = 0`: `v_e = z`, `v_f = (1, 0)`
    have hf' : xf ≤ xfP := by simpa using hf
    refine ENNReal.toReal_mono (volume_ring_sdiff_ne_top _ _ _ _) (measure_mono ?_)
    rintro q ⟨hq1, hq2⟩
    refine ⟨by simpa [triV] using hq1, fun hq => hq2 ?_⟩
    simp only [nearV, farV, triV, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, cdisk, mem_union, mem_ofPred_eq] at hq ⊢
    rcases hq with hq | hq
    · exact Or.inl (near q hq)
    · exact Or.inr (by linarith)
  · -- `k = 1`: `v_e = z`, `v_f = (0, 0)`
    have hf' : xf ≤ xfP := by simpa using hf
    refine ENNReal.toReal_mono (volume_ring_sdiff_ne_top _ _ _ _) (measure_mono ?_)
    rintro q ⟨hq1, hq2⟩
    refine ⟨by simpa [triV] using hq1, fun hq => hq2 ?_⟩
    simp only [nearV, farV, triV, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, cdisk, mem_union, mem_ofPred_eq] at hq ⊢
    rcases hq with hq | hq
    · exact Or.inl (near q hq)
    · exact Or.inr (by linarith)
  · -- `k = 2`: `v_k = z` moves; translate by `ẑ - z`
    have hf' : xf + δ ≤ xfP := by simpa using hf
    set c : Pt := zh - z
    have hdc : ∀ q p : Pt, euclidDist (q + c) p ≤ euclidDist q p + δ := fun q p => by
      have h1 := BHHBounds.euclidDist_triangle (q + c) q p
      have h2 : euclidDist (q + c) q = euclidDist zh z := by
        simp only [euclidDist, sqDist, c, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub]
        ring_nf
      rw [BHHBounds.euclidDist_symm zh z] at h2
      linarith
    have hsub : (fun q => q + c) ⁻¹' (annulus (triV zh 2) a b \
        (cdisk (triV zh (nearV 2)) xeP ∪ cdisk (triV zh (farV 2)) xfP)) ⊆
        annulus (triV z 2) a b \ (cdisk (triV z (nearV 2)) xe ∪ cdisk (triV z (farV 2)) xf) := by
      rintro q ⟨hq1, hq2⟩
      have hd : euclidDist (q + c) zh = euclidDist q z := by
        simp only [euclidDist, sqDist, c, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
          Prod.snd_sub]
        ring_nf
      simp only [nearV, farV, triV, Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, annulus, cdisk, mem_union, mem_ofPred_eq, mem_sdiff, hd,
        not_or] at hq1 hq2 ⊢
      refine ⟨hq1, fun h => hq2.1 ?_, fun h => hq2.2 ?_⟩
      · linarith [hdc q ((0 : ℝ), (0 : ℝ))]
      · linarith [hdc q ((1 : ℝ), (0 : ℝ))]
    unfold area
    rw [← measure_preimage_add_right volume c]
    exact ENNReal.toReal_mono (volume_ring_sdiff_ne_top _ _ _ _) (measure_mono hsub)

/-- A closed disk is the ring with the inner radius `-1`. -/
theorem cdisk_eq_annulus (v : Pt) (ρ : ℝ) : cdisk v ρ = annulus v (-1) ρ := by
  ext q
  simp only [cdisk, annulus, mem_ofPred_eq, iff_and_self]
  intro _
  linarith [BHHBounds.euclidDist_nonneg q v]

/-- **Lemma 8.17(a)**: for every `z` within `δ` of `ẑ` and every `ρ`, the free area of the
triangle with the vertex `ẑ` and the enlarged radii is at most the free area for `z`:
`Λ̂(ρ) = Lam3 ẑ k ρ x_e⁺ x_f⁺ ≤ Λ_z(ρ) = Lam3 z k ρ x_e x_f`. -/
theorem freeexact_a {z zh : Pt} {δ : ℝ} (hz : euclidDist z zh ≤ δ) (k : Fin 3)
    {xe xf xeP xfP : ℝ} (he : xe + δ ≤ xeP) (hf : xf + (if k = 2 then δ else 0) ≤ xfP)
    (ρ : ℝ) : Lam3 zh k ρ xeP xfP ≤ Lam3 z k ρ xe xf := by
  unfold Lam3
  rw [show cdisk (triV zh k) ρ = annulus (triV zh k) (-1) ρ from cdisk_eq_annulus _ _,
    show cdisk (triV z k) ρ = annulus (triV z k) (-1) ρ from cdisk_eq_annulus _ _]
  exact area_ring_le_of_near hz k he hf

/-- **Lemma 8.17(b)**: if moreover the enlarged radii are at least the distances from `v̂_k` in
the triangle with the vertex `ẑ`, then for `ρ ≤ ρ'` and `σ ≥ 0`,
`Λ̂(ρ') - Λ̂(ρ) ≤ Λ_z(ρ' + σ) - Λ_z(ρ + σ)`. -/
theorem freeexact_b {z zh : Pt} {δ : ℝ} (hz : euclidDist z zh ≤ δ) (k : Fin 3)
    {xe xf xeP xfP : ℝ} (he : xe + δ ≤ xeP) (hf : xf + (if k = 2 then δ else 0) ≤ xfP)
    (hke : side zh (nearV k) k ≤ xeP) (hkf : side zh (farV k) k ≤ xfP)
    {ρ ρ' σ : ℝ} (hρρ : ρ ≤ ρ') (hσ : 0 ≤ σ) :
    Lam3 zh k ρ' xeP xfP - Lam3 zh k ρ xeP xfP ≤
      Lam3 z k (ρ' + σ) xe xf - Lam3 z k (ρ + σ) xe xf := by
  rw [WP_N6.Lam3_sub_eq zh k hρρ, WP_N6.Lam3_sub_eq z k (by linarith)]
  have ha : euclidDist (triV zh k) (triV zh (nearV k)) ≤ xeP := by
    rw [BHHBounds.euclidDist_symm]
    exact hke
  have hb : euclidDist (triV zh k) (triV zh (farV k)) ≤ xfP := by
    rw [BHHBounds.euclidDist_symm]
    exact hkf
  calc _ ≤ area (annulus (triV zh k) (ρ + σ) (ρ' + σ) \
        (cdisk (triV zh (nearV k)) xeP ∪ cdisk (triV zh (farV k)) xfP)) :=
        area_annulus_sdiff_shift (triV zh k) (WP_N6.measurableSet_disks _ _ _ _)
          (star_cdisk_union ha hb) hσ
    _ ≤ _ := area_ring_le_of_near hz k he hf

/-- `U(ρ; x_e, x_f) = |B(v_e, x_e) ∪ B(v_f, x_f)| + Λ(ρ; x_e, x_f)` (Lemma 8.13). -/
theorem U3_eq_add_Lam3 (z : Pt) (k : Fin 3) (ρ xe xf : ℝ) :
    U3 z k ρ xe xf = area (cdisk (triV z (nearV k)) xe ∪ cdisk (triV z (farV k)) xf) +
      Lam3 z k ρ xe xf := by
  set W := cdisk (triV z (nearV k)) xe ∪ cdisk (triV z (farV k)) xf
  have hset : W ∪ cdisk (triV z k) ρ = W ∪ (cdisk (triV z k) ρ \ W) := by
    rw [union_sdiff_self]
  have hdisj : Disjoint W (cdisk (triV z k) ρ \ W) := disjoint_sdiff_right
  have hm : MeasurableSet (cdisk (triV z k) ρ \ W) :=
    (WP_N3a.measurableSet_cdisk _ _).diff (WP_N6.measurableSet_disks _ _ _ _)
  have hW : volume W ≠ ⊤ :=
    measure_union_ne_top (WP_N3a.volume_cdisk_ne_top _ _) (WP_N3a.volume_cdisk_ne_top _ _)
  have hL : volume (cdisk (triV z k) ρ \ W) ≠ ⊤ :=
    ne_top_of_le_ne_top (WP_N3a.volume_cdisk_ne_top _ _) (measure_mono sdiff_subset)
  unfold U3 Lam3 area
  rw [hset, measure_union hdisj hm, ENNReal.toReal_add hW hL]

/-- **Lemma 8.17(a) in the paper's form**: `Λ_z(ρ) ≥ Û₃(ρ) - Û₂`. -/
theorem freeexact_a_union {z zh : Pt} {δ : ℝ} (hz : euclidDist z zh ≤ δ) (k : Fin 3)
    {xe xf xeP xfP : ℝ} (he : xe + δ ≤ xeP) (hf : xf + (if k = 2 then δ else 0) ≤ xfP)
    (ρ : ℝ) :
    U3 zh k ρ xeP xfP - area (cdisk (triV zh (nearV k)) xeP ∪ cdisk (triV zh (farV k)) xfP) ≤
      Lam3 z k ρ xe xf := by
  rw [U3_eq_add_Lam3, add_sub_cancel_left]
  exact freeexact_a hz k he hf ρ

/-- **Lemma 8.17(b) in the paper's form**: `Λ_z(ρ' + σ) - Λ_z(ρ + σ) ≥ Û₃(ρ') - Û₃(ρ)`. -/
theorem freeexact_b_union {z zh : Pt} {δ : ℝ} (hz : euclidDist z zh ≤ δ) (k : Fin 3)
    {xe xf xeP xfP : ℝ} (he : xe + δ ≤ xeP) (hf : xf + (if k = 2 then δ else 0) ≤ xfP)
    (hke : side zh (nearV k) k ≤ xeP) (hkf : side zh (farV k) k ≤ xfP)
    {ρ ρ' σ : ℝ} (hρρ : ρ ≤ ρ') (hσ : 0 ≤ σ) :
    U3 zh k ρ' xeP xfP - U3 zh k ρ xeP xfP ≤
      Lam3 z k (ρ' + σ) xe xf - Lam3 z k (ρ + σ) xe xf := by
  rw [U3_eq_add_Lam3, U3_eq_add_Lam3, add_sub_add_left_eq_sub]
  exact freeexact_b hz k he hf hke hkf hρρ hσ

end WP_N12b

end TSPConstant
