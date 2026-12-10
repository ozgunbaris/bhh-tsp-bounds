/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.WFastSound.Cell
import TSPConstant.Cert.WFastSound.Abs
import TSPConstant.Cert.WSound
import TSPConstant.Num.FloatModel.Lower

/-!
# Proposition 8.47 for the fast kernel (WP-N9b)

`TSPConstant.W_def_ge_of_rangesFast`: if `TSPCheck.WFast.rangeFloat g (cut k) (cut (k + 1)) (b k)`
holds for every `k < K` and `cut` is monotone, then `∑_{k < K} b k ≤ W_def kappa0 c0`
(Proposition 8.47, with the checks of `TSPCheck.WFast` in place of `TSPCheck.W.range`).

Steps: `fineRecF_sound` (Lemma 8.43 on a fine cell), `cellF_lf` and `cellTF_le` (one coarse cell),
`vsquareF_lf` (one first square), `shardsF_le` (the shards together, through `orbit_sum_le`).
-/

/-! ## The fast cell sums and the shards (Proposition 8.47 for `TSPCheck.WFast`) -/

namespace TSPConstant.WP_N9b

open TSPCheck TSPCheck.Group4 TSPCheck.FloatDir TSPCheck.WFast TSPConstant.WP_N9
open TSPConstant.WP_N11
open BHHBounds (Pt euclidDist)
open MeasureTheory Set

noncomputable section

/-- **Lemma 8.43 on a fine cell for the fast kernel** (as `fineRec_sound`). -/
theorem fineRecF_sound {κα : Float} {κ c r : ℝ} (hκv : fval κα = κ) (hκ : 0 < κ) (hκ1 : κ < 1)
    (hc : c < 0) (hr : 0 < r) {N s : ℕ} (hN : 0 < N) {X Y X' Y' : ℤ} {R : W.FineRec Float}
    (hR : W.fineRec κα N s X Y X' Y' = some R) {p : Pt × Pt} (hp : p ∈ shapeD4)
    (hd : Distinct6 (shp p)) (hv : p.1 ∈ sqN N X Y) (hz : p.2 ∈ sqN N X' Y') {sp sm : Float}
    (hsp : HF sp (-c / r)) (hsm : LF sm (-c / r)) :
    LF (fineLF (ofRec R) sp sm) (chi4 κ c (spts r p) / r) := by
  unfold W.fineRec at hR
  dsimp only at hR
  split_ifs at hR with h1 h2
  obtain rfl := (Option.some.inj hR).symm
  have hD := dists_ok hN hp hv hz
  have hab := aBounds_sound (α := Float) hκv hκ hκ1 hN hp hD hd
  refine fineLF_sound hκ hκ1 hc hr (distinct6_spts hr hd) (spts_max hr hp)
    (fun e _ => W6_spts κ c hr p e) _ (fun e he => (hab e he).1) (fun e he => (hab e he).2)
    hsp hsm ?_
  intro f2 f3 hf2 hf3 h2 h3
  have h2' : ∀ q, q ≠ 2 → dm (shp p) 2 q ≤ dm (shp p) 2 f2 := fun q hq => by
    have := h2 q hq
    rw [dm_spts hr.le] at this
    exact le_of_mul_le_mul_left this hr
  have h3' : ∀ q, q ≠ 3 → dm (shp p) 3 q ≤ dm (shp p) 3 f3 := fun q hq => by
    have := h3 q hq
    rw [dm_spts hr.le] at this
    exact le_of_mul_le_mul_left this hr
  exact ⟨far_v hN hD hd hf2 h2', far_z hN hD hd hf3 h3'⟩

/-- The real number of the reduced term of the record `R` on the size interval `b`. -/
def phiF (R : W.FineRec Float) (b : W.Bin Float) : ℝ :=
  vF (fineLF (ofRec R) (ent b.sp) (ent b.sm))

/-- The real number of the size integral of the cell `C` on the interval `b`, from the table
row that `cellF` uses (`0` when there is none). -/
def psiF (g : WGrid) (rows : Array (Float × List BinRow)) (C : Idx) (b : W.Bin Float) : ℝ :=
  if (W.areaHi g.n C : Float × Bool).2 then
    (findRow rows (W.areaHi g.n C : Float × Bool).1).elim 0 fun r =>
      vF (addDn (mkRow r.1 b).t7
        (mulDn (posLo (subDn r.1 (W.areaHi g.n C : Float × Bool).1)) (mkRow r.1 b).t9))
  else 0

/-- The real number of `cellF`. -/
def cellTF (g : WGrid) (rows : Array (Float × List BinRow)) (C : Idx) : ℝ :=
  cellTargetAbs kappa0Float g (W.bins c0Float g) C phiF (psiF g rows C)

theorem psiF_nonneg (g : WGrid) (rows : Array (Float × List BinRow)) (C : Idx)
    (b : W.Bin Float) : 0 ≤ psiF g rows C b := by
  unfold psiF
  split_ifs
  · rcases findRow rows (W.areaHi g.n C : Float × Bool).1 with _ | r
    · exact le_rfl
    · exact vF_nonneg _
  · exact le_rfl

theorem cellTF_nonneg (g : WGrid) (rows : Array (Float × List BinRow)) (C : Idx) :
    0 ≤ cellTF g rows C :=
  sum_nonneg' fun _ _ => mul_nonneg (sum_nonneg' fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (vF_nonneg _)) (psiF_nonneg _ _ _ _)

/-- `cellF` bounds `cellTF` from below. -/
theorem cellF_lf {g : WGrid} {rows : Array (Float × List BinRow)}
    (hrows : rows = mkRows (W.bins c0Float g)) (C : Idx) :
    LF (cellF g rows C) (cellTF g rows C) := by
  have h0 := cellTF_nonneg g rows C
  unfold cellF
  dsimp only
  split_ifs with hE hU
  · exact lf_zero h0
  · rcases hr : findRow rows (W.areaHi g.n C : Float × Bool).1 with _ | r
    · exact lf_zero h0
    · have hmem := mem_mkRows (hrows ▸ (findRow_spec hr).1)
      dsimp only
      rw [hmem]
      refine (cellBins_lf (W.fineRecs kappa0Float g C) r.1 _ (W.bins c0Float g)).mono
        (le_of_eq ?_)
      unfold cellTF cellTargetAbs psiF phiF
      simp only [hU, hr, ↓reduceIte, Option.elim]
  · exact lf_zero h0

/-- **Proposition 8.47 for one coarse cell of the fast kernel.** -/
theorem cellTF_le {g : WGrid} (hn : 0 < g.n) (hq : 0 < g.q) (hs : 0 < g.s)
    (hcf : isFin c0Float = true) (he0 : 0 < fval (Ival.ofRat g.r0 : Ival Float).lo)
    (hbok : W.binsOk (W.bins c0Float g) = true) (rows : Array (Float × List BinRow)) (C : Idx) :
    cellTF g rows C * (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4) ≤
      ∫ p in ccell g.n C.1 C.2.1 C.2.2.1 C.2.2.2 ∩ shapeD4, gR kappa0 c0 p := by
  refine cell_lower_abs (κα := kappa0Float) kappa0_pos kappa0_lt_one c0_neg hn hq hs he0 hbok C
    phiF (psiF g rows C) (fun _ _ => vF_nonneg _) ?_ ?_
  · intro X Y X' Y' R hR p hp hd hv hz b hb r hr
    obtain ⟨hlo, -, hlev⟩ := bin_levels (cα := c0Float) val_c0Float hcf c0_neg he0 hbok hb
    obtain ⟨hsp, hsm⟩ := hlev r hr
    have hr0 : 0 < r := hlo.trans hr.1
    have h := fineRecF_sound val_kappa0Float kappa0_pos kappa0_lt_one c0_neg hr0
      (Nat.mul_pos hn hq) hR hp hd hv hz (hf_ent hsp) (lf_ent hsm)
    have h2 := vF_le h (div_nonneg (chi4_nonneg kappa0_pos kappa0_lt_one c0_neg _) hr0.le)
    unfold phiF
    calc r * vF (fineLF (ofRec R) (ent b.sp) (ent b.sm))
        ≤ r * (chi4 kappa0 c0 (spts r p) / r) := mul_le_mul_of_nonneg_left h2 hr0.le
      _ = chi4 kappa0 c0 (spts r p) := mul_div_cancel₀ _ hr0.ne'
  · intro p hp b hb
    obtain ⟨hlo, hle, -⟩ := bin_levels (cα := c0Float) val_c0Float hcf c0_neg he0 hbok hb
    have hUp := U4_shp_pos p
    have hI : 0 ≤ IpBin 7 (U4 (shp p)) (fval b.lo) (some (fval b.hi)) :=
      Gamma.IpBin_nonneg 7 hUp hlo.le (fun d hd => by cases hd; exact hle)
    unfold psiF
    split_ifs with hU
    · rcases hr : findRow rows (W.areaHi g.n C : Float × Bool).1 with _ | r
      · exact hI
      · simp only [Option.elim]
        have hrow := rowOk_spec (findRow_spec hr).2
        have hA := areaHi_sound (α := Float) hn C p hp hU
        exact vF_le (ipv_lf hrow.2.1 hrow.1 hrow.2.2 hA.2 hUp b rfl rfl hlo hle) hI
    · exact hI

/-- The real number of `vsquareF`. -/
def vsTF (g : WGrid) (rows : Array (Float × List BinRow)) (t : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (2 * g.n * g.n),
    if condTU g.n t u then (mult g.n (cellTU g.n t u) : ℝ) * cellTF g rows (cellTU g.n t u)
    else 0

theorem vsTF_nonneg (g : WGrid) (rows : Array (Float × List BinRow)) (t : ℕ) :
    0 ≤ vsTF g rows t :=
  Finset.sum_nonneg fun u _ => by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (cellTF_nonneg _ _ _)
    · exact le_rfl

/-- The rounded-down sum `sumNA` bounds the real sum from below. -/
theorem sumNA_lf (f : ℕ → Float) (G : ℕ → ℝ) :
    ∀ (k t : ℕ) (acc : Float) (A : ℝ), LF acc A → (∀ i < k, LF (f (t + i)) (G (t + i))) →
      LF (sumNA f t acc k) (A + ∑ i ∈ Finset.range k, G (t + i))
  | 0, t, acc, A, ha, _ => by simpa [sumNA] using ha
  | k + 1, t, acc, A, ha, hf => by
    simp only [sumNA]
    have h0 := hf 0 (Nat.succ_pos k)
    rw [Nat.add_zero] at h0
    refine (sumNA_lf f G k (t + 1) _ _ (lf_addDn ha h0) fun i hi => ?_).mono (le_of_eq ?_)
    · have := hf (i + 1) (by omega)
      rwa [show t + (i + 1) = t + 1 + i by omega] at this
    · rw [Finset.sum_range_succ',
        Finset.sum_congr rfl fun i _ => congrArg G (show t + (i + 1) = t + 1 + i by omega)]
      simp only [add_zero]
      ring

/-- `vsquareF` bounds `vsTF` from below. -/
theorem vsquareF_lf {g : WGrid} {rows : Array (Float × List BinRow)}
    (hrows : rows = mkRows (W.bins c0Float g)) (t : ℕ) :
    LF (vsquareF g rows t) (vsTF g rows t) := by
  unfold vsquareF vsTF
  dsimp only
  split_ifs with h1
  · refine (sumNA_lf _ (fun u => if condTU g.n t u then (mult g.n (cellTU g.n t u) : ℝ) *
      cellTF g rows (cellTU g.n t u) else 0) (2 * g.n * g.n) 0 zero 0 (lf_zero le_rfl)
      fun i _ => ?_).mono (le_of_eq (by simp only [zero_add]))
    simp only [zero_add, condTU, cellTU, h1, Bool.true_and]
    split_ifs
    · have hc := lf_posLo (cellF_lf hrows (((t / (2 * g.n) : ℕ) : ℤ),
        ((t % (2 * g.n) : ℕ) : ℤ) - g.n, ((i / (2 * g.n) : ℕ) : ℤ),
        ((i % (2 * g.n) : ℕ) : ℤ) - g.n))
      rw [max_eq_left (cellTF_nonneg _ _ _)] at hc
      exact lf_mulDn (lf_nat _) hc (fun _ f => Or.inr (posLo_nonneg _ f)) (Nat.cast_nonneg _)
        (cellTF_nonneg _ _ _)
    · exact lf_zero le_rfl
  · refine lf_zero (le_of_eq (Finset.sum_eq_zero fun u _ => ?_).symm)
    rw [show condTU g.n t u = false by
      rw [condTU_eq, Bool.eq_false_iff.mpr h1, Bool.false_and]]
    rfl

/-- **The shards of the fast kernel together** (as `shards_le`). -/
theorem shardsF_le {g : WGrid} (hn : 0 < g.n) (hq : 0 < g.q) (hs : 0 < g.s)
    (hcf : isFin c0Float = true) (he0 : 0 < fval (Ival.ofRat g.r0 : Ival Float).lo)
    (hbok : W.binsOk (W.bins c0Float g) = true) (rows : Array (Float × List BinRow)) (a b : ℕ) :
    Real.pi / 2 * ((∑ t ∈ Finset.Ico a b, vsTF g rows t) *
      (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4)) ≤ W_def kappa0 c0 := by
  rw [W_def_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  set K := 1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4
  set S := (Finset.Ico a b ×ˢ Finset.range (2 * g.n * g.n)).filter fun tu => condTU g.n tu.1 tu.2
  have hstep : (∑ t ∈ Finset.Ico a b, vsTF g rows t) * K ≤
      ∑ tu ∈ S, (mult g.n (cellTU g.n tu.1 tu.2) : ℝ) *
        cellInt kappa0 c0 g.n (cellTU g.n tu.1 tu.2) := by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_le_sum fun t _ => ?_
    unfold vsTF
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ => ?_
    split_ifs with hc'
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (cellTF_le hn hq hs hcf he0 hbok rows _)
        (Nat.cast_nonneg _)
    · simp
  refine hstep.trans ?_
  rw [← Finset.sum_image (f := fun C => (mult g.n C : ℝ) * cellInt kappa0 c0 g.n C)
    (fun x _ y _ hxy => cellTU_inj hn hxy)]
  refine orbit_sum_le kappa0_pos kappa0_lt_one c0_neg hn _ fun C hC => ?_
  obtain ⟨tu, htu, rfl⟩ := Finset.mem_image.mp hC
  have := (Finset.mem_filter.mp htu).2
  simp only [condTU, Bool.and_eq_true] at this
  exact this.2.2

end

end TSPConstant.WP_N9b

namespace TSPConstant

open TSPCheck TSPCheck.FloatDir TSPCheck.WFast TSPConstant.Elem TSPConstant.WP_N9
open TSPConstant.WP_N11 TSPConstant.WP_N9b

/-- **Proposition 8.47 for the fast kernel**: ranges of first squares checked by
`TSPCheck.WFast.rangeFloat` bound `W` from below by the sum of their bounds. -/
theorem W_def_ge_of_rangesFast (g : WGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → Float)
    (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.WFast.rangeFloat g (cut k) (cut (k + 1)) (b k) = true) :
    ∑ k ∈ Finset.range K, fval (b k) ≤ W_def kappa0 c0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using W_def_nonneg kappa0_pos kappa0_lt_one c0_neg
  have h0 := hchk 0 hK
  unfold TSPCheck.WFast.rangeFloat TSPCheck.WFast.rangeVal at h0
  dsimp only at h0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hn⟩, hq⟩, hs⟩, -⟩, hcf⟩, he0⟩, hbok⟩, -⟩ := h0
  have he0' : 0 < fval (Ival.ofRat g.r0 : Ival Float).lo := (Elem.pos_spec he0).2
  set rows := mkRows (W.bins c0Float g) with hrows
  have hk : ∀ k < K, fval (b k) ≤ Real.pi / 2 *
      ((∑ t ∈ Finset.Ico (cut k) (cut (k + 1)), vsTF g rows t) *
        (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4)) := by
    intro k hk
    have h := hchk k hk
    unfold TSPCheck.WFast.rangeFloat TSPCheck.WFast.rangeVal at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hle⟩ := h
    have hS0 : 0 ≤ ∑ i ∈ Finset.range (cut (k + 1) - cut k), vsTF g rows (cut k + i) :=
      Finset.sum_nonneg fun t _ => vsTF_nonneg _ _ _
    have htot := sumNA_lf (vsquareF g rows) (vsTF g rows) (cut (k + 1) - cut k) (cut k) zero 0
      (lf_zero le_rfl) fun i _ => vsquareF_lf hrows (cut k + i)
    rw [zero_add] at htot
    have hpos := lf_posLo htot
    rw [max_eq_left hS0] at hpos
    have hlo := lo_divNat (lo_divNat (lo_mul piHalfLo_sound (lo_chk_iff.mpr hpos)
      Real.pi_div_two_pos.le hS0) (mul_nonneg Real.pi_div_two_pos.le hS0)
      (by norm_num : (0 : ℕ) < 2))
      (div_nonneg (mul_nonneg Real.pi_div_two_pos.le hS0) (by norm_num))
      (pow_pos (Nat.mul_pos (Nat.mul_pos hn hq) hs) 4)
    obtain ⟨-, -, hb⟩ := Elem.leC_spec hle
    refine hb.trans ((hlo hv).2.trans (le_of_eq ?_))
    rw [Finset.sum_Ico_eq_sum_range]
    push_cast
    ring
  have htel : ∀ L ≤ K, ∑ k ∈ Finset.range L,
      ∑ t ∈ Finset.Ico (cut k) (cut (k + 1)), vsTF g rows t =
      ∑ t ∈ Finset.Ico (cut 0) (cut L), vsTF g rows t := by
    intro L _
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ, ih (by omega), Finset.sum_Ico_consecutive _
        (hmono (Nat.zero_le L)) (hmono (Nat.le_succ L))]
  calc ∑ k ∈ Finset.range K, fval (b k)
      ≤ ∑ k ∈ Finset.range K, Real.pi / 2 *
        ((∑ t ∈ Finset.Ico (cut k) (cut (k + 1)), vsTF g rows t) *
          (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4)) :=
        Finset.sum_le_sum fun k hk' => hk k (Finset.mem_range.mp hk')
    _ = Real.pi / 2 * ((∑ t ∈ Finset.Ico (cut 0) (cut K), vsTF g rows t) *
          (1 / 2 * (1 / ((g.n * g.q * g.s : ℕ) : ℝ)) ^ 4)) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, htel K le_rfl]
    _ ≤ W_def kappa0 c0 := shardsF_le hn hq hs hcf he0' hbok rows _ _

end TSPConstant
