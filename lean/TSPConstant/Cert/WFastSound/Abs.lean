/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Geom.Group4

/-!
# Lower bounds of the cell integrals with abstract values (WP-N9b)

`gR_lower_abs`, `fine_lower_abs` and `cell_lower_abs` are the steps `gR_lower`, `fine_lower` and
`cell_lower` of WP-N9 (Lemma 8.45 and Proposition 8.47 for one coarse cell) with the value of the
reduced term on each fine record and size interval, and the value of the size integral on each
interval, given as functions. `bin_levels`: the levels `sm ≤ -c/r ≤ sp` of a size interval.
-/

/-! ## The cell chain with abstract fine and bin values (as `gR_lower`, `fine_lower`, `cell_lower`
of WP-N9) -/

namespace TSPConstant.WP_N9b

open TSPCheck TSPCheck.Group4 TSPConstant.WP_N9 TSPConstant.Elem
open BHHBounds (Pt euclidDist)
open MeasureTheory Set

noncomputable section

local notation "vl" => TSPConstant.DirArithModel.val

section Abs

variable {α : Type} [DirArith α] [DirArithModel α]

/-- **The size integral at one shape** with abstract values `φ b` of the reduced term and `ψ b`
of the size integral on the interval `b`. -/
theorem gR_lower_abs {cα : α} {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {g : WGrid}
    (he0 : 0 < vl (Ival.ofRat g.r0 : Ival α).lo) (hbok : W.binsOk (W.bins cα g) = true)
    {p : Pt × Pt} (hp : p ∈ shapeD4) (φ ψ : W.Bin α → ℝ) (hφ0 : ∀ b, 0 ≤ φ b)
    (hφ : ∀ b ∈ W.bins cα g, ∀ r ∈ Ioc (vl b.lo) (vl b.hi), r * φ b ≤ chi4 κ c (spts r p))
    (hψ : ∀ b ∈ W.bins cα g, ψ b ≤ IpBin 7 (U4 (shp p)) (vl b.lo) (some (vl b.hi))) :
    ((W.bins cα g).map fun b => φ b * ψ b).sum / 2 ≤ gR κ c p := by
  set f := fun r : ℝ => r ^ 5 * chi4 κ c (spts r p) * Real.exp (-(r ^ 2 * U4 (shp p)))
  have hint : IntegrableOn f (Ioi 0) := integrableOn_W_size hκ hκ1 hc hp
  have h0 : ∀ r, 0 < r → 0 ≤ f r := fun r hr =>
    mul_nonneg (mul_nonneg (by positivity) (chi4_nonneg hκ hκ1 hc _)) (Real.exp_pos _).le
  have hUp := U4_shp_pos p
  have hmem := mkBins_mem (c := cα) (ratio := (Ival.ofRat g.ratio : Ival α).lo)
    (rEnd := (Ival.ofRat g.rEnd : Ival α).hi) 100000 _ he0 hbok
  have hbin : ∀ b ∈ W.bins cα g, φ b * ψ b / 2 ≤ ∫ r in Ioc (vl b.lo) (vl b.hi), f r := by
    intro b hb
    obtain ⟨hlo, hle, -, -⟩ := hmem b hb
    have hb2 := bin_lower hUp hlo hle (hφ0 b) (hφ b hb)
      (hint.mono_set fun r hr => hlo.trans hr.1)
    have : φ b * ψ b / 2 ≤ φ b * (IpBin 7 (U4 (shp p)) (vl b.lo) (some (vl b.hi)) / 2) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [hψ b hb]) (hφ0 b)
    exact this.trans hb2
  have hsum := bins_integral (c := cα) (ratio := (Ival.ofRat g.ratio : Ival α).lo)
    (rEnd := (Ival.ofRat g.rEnd : Ival α).hi) hint h0 100000 _ he0 hbok
  have hmono : ∫ r in Ioi (vl (Ival.ofRat g.r0 : Ival α).lo), f r ≤ ∫ r in Ioi (0 : ℝ), f r :=
    setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun r hr => h0 r hr))
      (LE.le.eventuallySubset (Ioi_subset_Ioi he0.le))
  calc ((W.bins cα g).map fun b => φ b * ψ b).sum / 2
      = ((W.bins cα g).map fun b => φ b * ψ b / 2).sum := by
        simp only [div_eq_mul_inv]
        rw [List.sum_map_mul_right]
    _ ≤ ((W.bins cα g).map fun b => ∫ r in Ioc (vl b.lo) (vl b.hi), f r).sum :=
        List.sum_le_sum hbin
    _ ≤ _ := hsum
    _ ≤ _ := hmono

/-- **Lemma 8.45 and the bound of a fine cell** with abstract values. -/
theorem fine_lower_abs {κα cα : α} {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0) {g : WGrid}
    (hn : 0 < g.n) (hq : 0 < g.q) (hs : 0 < g.s) (he0 : 0 < vl (Ival.ofRat g.r0 : Ival α).lo)
    (hbok : W.binsOk (W.bins cα g) = true) {X Y X' Y' : ℤ} {R : W.FineRec α}
    (hR : W.fineRec κα (g.n * g.q) g.s X Y X' Y' = some R) (φ ψ : W.Bin α → ℝ)
    (hφ0 : ∀ b, 0 ≤ φ b)
    (hφ : ∀ p ∈ shapeD4, Distinct6 (shp p) → p.1 ∈ sqN (g.n * g.q) X Y →
      p.2 ∈ sqN (g.n * g.q) X' Y' →
        ∀ b ∈ W.bins cα g, ∀ r ∈ Ioc (vl b.lo) (vl b.hi), r * φ b ≤ chi4 κ c (spts r p))
    (hψ : ∀ p ∈ ccell (g.n * g.q) X Y X' Y' ∩ shapeD4,
      ∀ b ∈ W.bins cα g, ψ b ≤ IpBin 7 (U4 (shp p)) (vl b.lo) (some (vl b.hi))) :
    (R.nu : ℝ) * (((W.bins cα g).map fun b => φ b * ψ b).sum / 2 *
      (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4) ≤
      ∫ p in hcell (g.n * g.q) X Y X' Y' ∩ shapeD4, gR κ c p := by
  set N := g.n * g.q with hNdef
  set s := g.s
  have hN : 0 < N := Nat.mul_pos hn hq
  have hM : 0 < N * s := Nat.mul_pos hN hs
  set K := ((W.bins cα g).map fun b => φ b * ψ b).sum / 2 * (1 / ((N * s : ℕ) : ℝ)) ^ 4
    with hKdef
  have hint := gR_integrable hκ hκ1 hc
  have hnn : ∀ A : Set (Pt × Pt), ∀ᵐ x ∂(volume.restrict A), 0 ≤ gR κ c x := fun A =>
    Filter.Eventually.of_forall fun x => gR_nonneg hκ hκ1 hc x
  have hsubD : ∀ A : Set (Pt × Pt), IntegrableOn (gR κ c) (A ∩ shapeD4) :=
    fun A => hint.mono_set inter_subset_right
  have hmD : ∀ A : Set (Pt × Pt), MeasurableSet A → MeasurableSet (A ∩ shapeD4) :=
    fun A hA => hA.inter measurableSet_shapeD4
  rw [fineRec_nu hR]
  simp only [nu, natSum_eq]
  push_cast
  simp only [Finset.sum_mul, ite_mul, zero_mul, one_mul]
  refine le_trans (Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' =>
    (?_ : _ ≤ ∫ p in (hsq (N * s) (X * s + a') (Y * s + b') ×ˢ hsq N X' Y') ∩ shapeD4,
      gR κ c p)) ?_
  · have ha := Finset.mem_range.mp ha'
    have hb := Finset.mem_range.mp hb'
    split_ifs with c1
    · refine le_trans (Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun b2 hb2 =>
        (?_ : _ ≤ ∫ p in hcell (N * s) (X * s + a') (Y * s + b') (X' * s + a2) (Y' * s + b2) ∩
          shapeD4, gR κ c p)) ?_
      · have ha2' := Finset.mem_range.mp ha2
        have hb2' := Finset.mem_range.mp hb2
        split_ifs with c2
        · simp only [Bool.and_eq_true] at c2
          have hD : hcell (N * s) (X * s + a') (Y * s + b') (X' * s + a2) (Y' * s + b2) ⊆
              shapeD4 :=
            (hcell_subset_ccell _ _ _ _ _).trans (ccell_subset_D4 hM c1 c2.1 c2.2)
          refine subcell_lower hκ hκ1 hc hM hD fun p hp hd => ?_
          have hpc := hcell_subset_ccell _ _ _ _ _ hp
          have hv : p.1 ∈ sqN N X Y := sq_sub hN hs ha hb hpc.1
          have hz : p.2 ∈ sqN N X' Y' := sq_sub hN hs ha2' hb2' hpc.2
          exact gR_lower_abs hκ hκ1 hc he0 hbok (hD hp) φ ψ hφ0 (hφ p (hD hp) hd hv hz)
            (hψ p ⟨⟨hv, hz⟩, hD hp⟩)
        · exact setIntegral_nonneg (hmD _ (measurableSet_hcell _ _ _ _ _)) fun p _ =>
            gR_nonneg hκ hκ1 hc p
      · refine sum2_setIntegral_le s _ (fun a2 _ b2 _ => hmD _ (measurableSet_hcell _ _ _ _ _))
          (fun a2 _ b2 _ a3 _ b3 _ hne => ?_) (fun a2 ha2 b2 hb2 => ?_) (hsubD _) (hnn _)
        · refine Disjoint.mono inter_subset_left inter_subset_left
            (disjoint_prod.mpr (Or.inr (hsq_disjoint hM ?_)))
          intro h
          apply hne
          simp only [Prod.mk.injEq] at h ⊢
          omega
        · exact inter_subset_inter_left _ (prod_mono le_rfl (hsq_sub hN hs ha2 hb2))
    · exact setIntegral_nonneg ((measurableSet_Ico.prod measurableSet_Ico).prod
        (measurableSet_Ico.prod measurableSet_Ico) |>.inter measurableSet_shapeD4) fun p _ =>
          gR_nonneg hκ hκ1 hc p
  · refine sum2_setIntegral_le s _ (fun a _ b _ => hmD _ ((measurableSet_Ico.prod
      measurableSet_Ico).prod (measurableSet_Ico.prod measurableSet_Ico)))
      (fun a _ b _ a3 _ b3 _ hne => ?_) (fun a ha b hb => ?_) (hsubD _) (hnn _)
    · refine Disjoint.mono inter_subset_left inter_subset_left
        (disjoint_prod.mpr (Or.inl (hsq_disjoint hM ?_)))
      intro h
      apply hne
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · exact inter_subset_inter_left _ (prod_mono (hsq_sub hN hs ha hb) le_rfl)

/-- The abstract cell value: `∑_b (∑_R ν_R φ_R b) ψ b` over the fine records of `C`. -/
def cellTargetAbs (κα : α) (g : WGrid) (bs : List (W.Bin α)) (C : Idx)
    (φ : W.FineRec α → W.Bin α → ℝ) (ψ : W.Bin α → ℝ) : ℝ :=
  (bs.map fun b => ((W.fineRecs κα g C).map fun R => (R.nu : ℝ) * φ R b).sum * ψ b).sum

/-- **Proposition 8.47 for one coarse cell** with abstract values. -/
theorem cell_lower_abs {κα cα : α} {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c < 0)
    {g : WGrid} (hn : 0 < g.n) (hq : 0 < g.q) (hs : 0 < g.s)
    (he0 : 0 < vl (Ival.ofRat g.r0 : Ival α).lo) (hbok : W.binsOk (W.bins cα g) = true) (C : Idx)
    (φ : W.FineRec α → W.Bin α → ℝ) (ψ : W.Bin α → ℝ) (hφ0 : ∀ R b, 0 ≤ φ R b)
    (hφ : ∀ X Y X' Y' R, W.fineRec κα (g.n * g.q) g.s X Y X' Y' = some R →
      ∀ p ∈ shapeD4, Distinct6 (shp p) → p.1 ∈ sqN (g.n * g.q) X Y →
        p.2 ∈ sqN (g.n * g.q) X' Y' →
          ∀ b ∈ W.bins cα g, ∀ r ∈ Ioc (vl b.lo) (vl b.hi), r * φ R b ≤ chi4 κ c (spts r p))
    (hψ : ∀ p ∈ ccell g.n C.1 C.2.1 C.2.2.1 C.2.2.2 ∩ shapeD4,
      ∀ b ∈ W.bins cα g, ψ b ≤ IpBin 7 (U4 (shp p)) (vl b.lo) (some (vl b.hi))) :
    cellTargetAbs κα g (W.bins cα g) C φ ψ * (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4) ≤
      ∫ p in ccell g.n C.1 C.2.1 C.2.2.1 C.2.2.2 ∩ shapeD4, gR κ c p := by
  obtain ⟨i, j, k, l⟩ := C
  set q := g.q
  set N := g.n * q with hNdef
  have hN : 0 < N := Nat.mul_pos hn hq
  have hint := gR_integrable hκ hκ1 hc
  have hnn : ∀ A : Set (Pt × Pt), ∀ᵐ x ∂(volume.restrict A), 0 ≤ gR κ c x := fun A =>
    Filter.Eventually.of_forall fun x => gR_nonneg hκ hκ1 hc x
  have hsubD : ∀ A : Set (Pt × Pt), IntegrableOn (gR κ c) (A ∩ shapeD4) :=
    fun A => hint.mono_set inter_subset_right
  set bS := fun R : W.FineRec α => ((W.bins cα g).map fun b => φ R b * ψ b).sum
  have hT : cellTargetAbs κα g (W.bins cα g) (i, j, k, l) φ ψ =
      ((W.fineRecs κα g (i, j, k, l)).map fun R => (R.nu : ℝ) * bS R).sum := by
    unfold cellTargetAbs
    simp only [bS, ← List.sum_map_mul_right]
    rw [list_sum_comm]
    congr 1
    apply List.map_congr_left
    intro R _
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro b _
    ring
  rw [hT]
  unfold W.fineRecs
  simp only [list_flatMap_sum, list_filterMap_sum, list_range_sum, Finset.sum_mul]
  have hfine : ∀ a < q, ∀ b < q, ∀ a2 < q, ∀ b2 < q,
      (W.fineRec κα N g.s (q * i + a) (q * j + b) (q * k + a2) (q * l + b2)).elim 0
        (fun R => (R.nu : ℝ) * bS R) *
          (1 / 2 * (1 / ((g.n * q * g.s : ℕ) : ℝ)) ^ 4) ≤
        ∫ p in hcell N (q * i + a) (q * j + b) (q * k + a2) (q * l + b2) ∩ shapeD4, gR κ c p := by
    intro a ha b hb a2 ha2 b2 hb2
    rcases hR : W.fineRec κα N g.s (q * i + a) (q * j + b) (q * k + a2) (q * l + b2) with _ | R
    · simp only [Option.elim_none, zero_mul]
      exact setIntegral_nonneg ((measurableSet_hcell _ _ _ _ _).inter measurableSet_shapeD4)
        fun p _ => gR_nonneg hκ hκ1 hc p
    · simp only [Option.elim_some]
      have := fine_lower_abs hκ hκ1 hc hn hq hs he0 hbok hR (φ R) ψ (hφ0 R)
        (fun p hp hd hv hz => hφ _ _ _ _ R hR p hp hd hv hz) fun p hp => by
          refine hψ p ⟨⟨?_, ?_⟩, hp.2⟩
          · have := hp.1.1
            rw [show (q : ℤ) * i + a = i * q + a by ring,
              show (q : ℤ) * j + b = j * q + b by ring] at this
            exact sq_sub hn hq ha hb this
          · have := hp.1.2
            rw [show (q : ℤ) * k + a2 = k * q + a2 by ring,
              show (q : ℤ) * l + b2 = l * q + b2 by ring] at this
            exact sq_sub hn hq ha2 hb2 this
      calc (R.nu : ℝ) * bS R * (1 / 2 * (1 / ((g.n * q * g.s : ℕ) : ℝ)) ^ 4)
          = (R.nu : ℝ) * (bS R / 2 * (1 / ((g.n * q * g.s : ℕ) : ℝ)) ^ 4) := by
            ring
        _ ≤ _ := this
  refine le_trans (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    (?_ : _ ≤ ∫ p in (hsq N (q * i + a) (q * j + b) ×ˢ sqN g.n k l) ∩ shapeD4, gR κ c p)) ?_
  · have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    refine le_trans (Finset.sum_le_sum fun a2 ha2 => Finset.sum_le_sum fun b2 hb2 =>
      hfine a ha' b hb' a2 (Finset.mem_range.mp ha2) b2 (Finset.mem_range.mp hb2)) ?_
    refine sum2_setIntegral_le q _ (fun a2 _ b2 _ => (measurableSet_hcell _ _ _ _ _).inter
      measurableSet_shapeD4) (fun a2 _ b2 _ a3 _ b3 _ hne => ?_) (fun a2 ha2 b2 hb2 => ?_)
      (hsubD _) (hnn _)
    · refine Disjoint.mono inter_subset_left inter_subset_left
        (disjoint_prod.mpr (Or.inr (hsq_disjoint hN ?_)))
      intro h
      apply hne
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine inter_subset_inter_left _ (prod_mono le_rfl ?_)
      intro z hz
      have := hsq_subset_sq _ _ _ hz
      rw [show (q : ℤ) * k + a2 = k * q + a2 by ring,
        show (q : ℤ) * l + b2 = l * q + b2 by ring] at this
      exact sq_sub hn hq ha2 hb2 this
  · refine sum2_setIntegral_le q _ (fun a _ b _ => ((measurableSet_Ico.prod
      measurableSet_Ico).prod (measurableSet_Icc.prod measurableSet_Icc)).inter
      measurableSet_shapeD4) (fun a _ b _ a3 _ b3 _ hne => ?_) (fun a ha b hb => ?_)
      (hsubD _) (hnn _)
    · refine Disjoint.mono inter_subset_left inter_subset_left
        (disjoint_prod.mpr (Or.inl (hsq_disjoint hN ?_)))
      intro h
      apply hne
      simp only [Prod.mk.injEq] at h ⊢
      omega
    · refine inter_subset_inter_left _ (prod_mono ?_ le_rfl)
      intro v hv
      have := hsq_subset_sq _ _ _ hv
      rw [show (q : ℤ) * i + a = i * q + a by ring, show (q : ℤ) * j + b = j * q + b by ring]
        at this
      exact sq_sub hn hq ha hb this

/-- The levels of a size interval of `W.bins`: `sp ≥ -c/r ≥ sm` on `(lo, hi]`. -/
theorem bin_levels {cα : α} {c : ℝ} (hcv : vl cα = c) (hcf : DirArith.isFin cα = true)
    (hc : c < 0) {g : WGrid} (he0 : 0 < vl (Ival.ofRat g.r0 : Ival α).lo)
    (hbok : W.binsOk (W.bins cα g) = true) {b : W.Bin α} (hb : b ∈ W.bins cα g) :
    0 < vl b.lo ∧ vl b.lo ≤ vl b.hi ∧
      ∀ r ∈ Ioc (vl b.lo) (vl b.hi), Hi b.sp (-c / r) ∧ Lo b.sm (-c / r) := by
  have hneg : Hi (TSPCheck.Elem.chk (DirArith.neg cα)) (-c) := by
    have := hi_chk (DirArith.neg cα)
    rwa [(DirArithModel.val_neg cα hcf).2, hcv] at this
  have hneg' : Lo (TSPCheck.Elem.chk (DirArith.neg cα)) (-c) := by
    have := lo_chk (DirArith.neg cα)
    rwa [(DirArithModel.val_neg cα hcf).2, hcv] at this
  obtain ⟨hlo, hle, hsp, hsm⟩ := mkBins_mem (c := cα) (ratio := (Ival.ofRat g.ratio : Ival α).lo)
    (rEnd := (Ival.ofRat g.rEnd : Ival α).hi) 100000 _ he0 hbok b hb
  refine ⟨hlo, hle, fun r hr => ⟨?_, ?_⟩⟩
  · rw [hsp]
    exact (hi_div hneg (lo_chk b.lo) (by linarith)).mono
      (div_le_div_of_nonneg_left (by linarith) hlo hr.1.le)
  · have hr0 : 0 < r := hlo.trans hr.1
    rw [hsm]
    exact (lo_div hneg' (hi_chk b.hi) (by linarith) (hlo.trans_le hle)).mono
      (div_le_div_of_nonneg_left (by linarith) hr0 hr.2)

end Abs

end

end TSPConstant.WP_N9b
