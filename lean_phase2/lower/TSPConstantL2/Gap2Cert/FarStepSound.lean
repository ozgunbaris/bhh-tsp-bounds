/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.FarPieceSound
import TSPConstantL2.Gap2Cert.Tables

/-!
# Soundness of the angular sweep, part 3: the integrals of one step and bin

* `dQf_min_le`: `dQ_k(A) = e^{-A} A^j/j!` takes its minimum over `[a, b] ⊂ [0, ∞)` at an end
  (`A ↦ j log A - A` is concave).
* `sweep_le_setIntegral'`: the lower sweep of `Sweep.lean` with only the pieces of positive
  constant inside `[-π, π]`.
* `farSweepL_upper`: `∫_{class ab, ρa < |x| ≤ ρb} Q(k₀, A_x) ≤ ((ρb² - ρa²)/2) u_ab` and `u_ab ≥ 0`;
  `farSweepL_lower`: `((ρb² - ρa²)/2) F l_ab ≤ ∫_{class ab, ρa < |x| ≤ ρb} fc dQ_{k₀}(A_x)` for a lower
  bound `F ≥ 0` of `fc` on the step, where `u_ab`, `l_ab` are the sums of `farSweepL`.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (Hw AI ArcSets PInfo pinfo StepQ Acc8 addU addL pieceStep sweepPieces
  farSweepL acc0 aPiL aPiH angOk sortedChk)
open BHHBounds (Pt euclidDist)
open TSPConstantL2.Overlap (argPt)

/-! ## `dQ_k` over an interval -/

theorem exp_mul_pow_eq {x : ℝ} (hx : 0 < x) (j : ℕ) :
    Real.exp (-x) * x ^ j = Real.exp ((j : ℝ) * Real.log x - x) := by
  have h : x ^ j = Real.exp ((j : ℝ) * Real.log x) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hx j)]
  rw [h, ← Real.exp_add]; ring_nf

theorem exp_mul_pow_min {a A b : ℝ} (ha : 0 < a) (h1 : a ≤ A) (h2 : A ≤ b) (j : ℕ) :
    min (Real.exp (-a) * a ^ j) (Real.exp (-b) * b ^ j) ≤ Real.exp (-A) * A ^ j := by
  have hA : 0 < A := ha.trans_le h1
  have hb : 0 < b := hA.trans_le h2
  rw [exp_mul_pow_eq ha, exp_mul_pow_eq hA, exp_mul_pow_eq hb]
  have hg : ConcaveOn ℝ (Ioi 0) (fun x : ℝ => (j : ℝ) • Real.log x - id x) :=
    (strictConcaveOn_log_Ioi.concaveOn.smul (by positivity)).sub (convexOn_id (convex_Ioi 0))
  have hz : A ∈ segment ℝ a b := by rw [segment_eq_Icc (h1.trans h2)]; exact ⟨h1, h2⟩
  have := hg.ge_on_segment (show a ∈ Ioi (0 : ℝ) from ha) (show b ∈ Ioi (0 : ℝ) from hb) hz
  simp only [smul_eq_mul, id] at this
  rcases min_le_iff.1 this with h | h
  · exact (min_le_left _ _).trans (Real.exp_le_exp.2 h)
  · exact (min_le_right _ _).trans (Real.exp_le_exp.2 h)

/-- **`dQ_k` over an interval**: the minimum is at an end. -/
theorem dQf_min_le (k : ℕ) {a A b : ℝ} (ha : 0 ≤ a) (h1 : a ≤ A) (h2 : A ≤ b) :
    min (dQf k a) (dQf k b) ≤ dQf k A := by
  have hA : 0 ≤ A := ha.trans h1
  have hb : 0 ≤ b := hA.trans h2
  rcases lt_or_ge k 3 with hk | hk
  · rw [dQf_eq ha hk, dQf_eq hA hk, dQf_eq hb hk]
    interval_cases k
    · simp only [↓reduceIte]
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [neg_zero, Real.exp_zero, mul_zero, one_mul]
        exact (min_le_left _ _).trans (by positivity)
      · have := exp_mul_pow_min ha' h1 h2 2
        have e : ∀ x : ℝ, Real.exp (-x) * (1 / 2 * (x * x)) = 1 / 2 * (Real.exp (-x) * x ^ 2) :=
          fun x => by ring
        rw [e, e, e, ← mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left this (by norm_num)
    · simp only [one_ne_zero, ↓reduceIte]
      rcases ha.eq_or_lt with rfl | ha'
      · simp only [neg_zero, Real.exp_zero, mul_zero]
        exact (min_le_left _ _).trans (by positivity)
      · have := exp_mul_pow_min ha' h1 h2 1
        simpa only [pow_one] using this
    · norm_num
      exact Or.inr (by linarith)
  · simp [dQf_three_le hk]

/-! ## The lower sweep with a partial domain -/

theorem sweep_le_setIntegral' {R : Set Pt} (hR : MeasurableSet R) {f : Pt → ℝ}
    (hf : IntegrableOn f R) (hf0 : ∀ x ∈ R, 0 ≤ f x) {ρa ρb : ℝ} (hρa : 0 ≤ ρa) (hρ : ρa ≤ ρb)
    {n : ℕ} (v : ℕ → ℝ) (hv : ∀ i < n, v i ≤ v (i + 1)) (lv : ℕ → ℝ) (hl0 : ∀ i < n, 0 ≤ lv i)
    (hpi : ∀ i < n, 0 < lv i → -Real.pi ≤ v i ∧ v (i + 1) ≤ Real.pi)
    (hl : ∀ i < n, 0 < lv i → ∀ x : Pt, ρa < nrm x → nrm x < ρb → v i < argPt x →
      argPt x < v (i + 1) → x ∈ R ∧ lv i ≤ f x) :
    ((ρb ^ 2 - ρa ^ 2) / 2) * ∑ i ∈ Finset.range n, lv i * (v (i + 1) - v i) ≤
      ∫ x in R, f x := by
  classical
  set s := (Finset.range n).filter fun i => 0 < lv i
  have hP : ∀ i ∈ s, Overlap.openPiece ρa ρb (v i) (v (i + 1)) ⊆ R := by
    intro i hi x hx
    have hi' := Finset.mem_filter.1 hi
    exact (hl i (Finset.mem_range.1 hi'.1) hi'.2 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).1
  have hdisj : (s : Set ℕ).PairwiseDisjoint fun i => Overlap.openPiece ρa ρb (v i) (v (i + 1)) := by
    intro i hi j hj hij
    have hi' := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have hj' := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have hs : ∀ k, Overlap.openPiece ρa ρb (v k) (v (k + 1)) ⊆ angSet v k :=
      fun k x hx => ⟨hx.2.2.1, hx.2.2.2⟩
    exact Disjoint.mono (hs i) (hs j) (angSet_disjoint hv hi' hj' hij)
  have hge := Overlap.integral_ge_pieces s (fun i => Overlap.openPiece ρa ρb (v i) (v (i + 1))) R f
    lv (fun i => (v (i + 1) - v i) * ((ρb ^ 2 - ρa ^ 2) / 2)) hR
    (fun i _ => Overlap.measurableSet_openPiece _ _ _ _) hP hdisj hf0
    (fun i hi x hx => by
      have hi' := Finset.mem_filter.1 hi
      exact (hl i (Finset.mem_range.1 hi'.1) hi'.2 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).2)
    (fun i hi => (Finset.mem_filter.1 hi).2.le)
    (fun i hi => by
      have hi' := Finset.mem_filter.1 hi
      have hn := Finset.mem_range.1 hi'.1
      obtain ⟨h0, h1⟩ := hpi i hn hi'.2
      rw [Overlap.volume_real_openPiece hρa hρ h0 (hv i hn) h1])
    (fun i _ => ne_top_of_le_ne_top (Overlap.volume_polarPiece_ne_top ρa ρb (v i) (v (i + 1)))
      (measure_mono (Overlap.openPiece_subset _ _ _ _))) hf
  calc ((ρb ^ 2 - ρa ^ 2) / 2) * ∑ i ∈ Finset.range n, lv i * (v (i + 1) - v i)
      = ∑ i ∈ s, lv i * ((v (i + 1) - v i) * ((ρb ^ 2 - ρa ^ 2) / 2)) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i hi => ?_
        split_ifs with h
        · ring
        · have : lv i = 0 := le_antisymm (not_lt.1 h) (hl0 i (Finset.mem_range.1 hi))
          rw [this]; ring
    _ ≤ ∫ x in R, f x := hge

/-! ## Flags of the sweep -/

variable {α : Type} [DirArith α] [DirArithModel α]
variable {X : ArcSets α} {S : StepQ α} {κ c t r3 s φ ρa ρb aL : ℝ}

theorem addU_flag {acc d : α} {c : α × Bool} {use : Bool} (h : (addU acc d c use).2 = true)
    (hu : use = true) : c.2 = true := by
  unfold addU at h
  rw [if_pos hu] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1

theorem pieceStep_flagU {A : Acc8 α} {p q : α} (h : (pieceStep S X A p q).ok = true) (a b : Bool)
    (hu : (pinfo X p q).useU a b = true) :
    (S.qAt ((pinfo X p q).klo S.kom a b)).2 = true := by
  simp only [pieceStep, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h00⟩, h10⟩, h01⟩, h11⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  cases a <;> cases b
  · exact addU_flag h00 hu
  · exact addU_flag h01 hu
  · exact addU_flag h10 hu
  · exact addU_flag h11 hu

theorem sweepPieces_pairs : ∀ (rest : List α) (p : α) (A : Acc8 α),
    (sweepPieces S X p rest A).ok = true →
      PairAll (fun p q => ∃ B : Acc8 α, (pieceStep S X B p q).ok = true) (p :: rest)
  | [], _, _, _ => trivial
  | q :: rest, p, A, h => by
    simp only [sweepPieces] at h
    exact ⟨⟨A, sweepPieces_ok rest q _ h⟩, sweepPieces_pairs rest q _ h⟩

theorem cL_dom {a b : Bool} {p q : α} (h : 0 < cL S X a b p q) :
    (pinfo X p q).domL = true := by
  unfold cL at h
  dsimp only at h
  split_ifs at h with hc
  · simp only [Bool.and_eq_true] at hc
    exact (useL_true hc.1.1).1
  · exact absurd h (lt_irrefl 0)

theorem getD_last_eq {p : α} {rest : List α} :
    (p :: rest).getD ((p :: rest).length - 1) p = (p :: rest).getLast?.getD p := by
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

/-! ## The integrals of one step and bin -/

/-- The class points of the step. -/
def clsStep (κ c t r3 s φ : ℝ) (a b : Bool) (ρa ρb : ℝ) : Set Pt :=
  cls κ c t (pt2 r3 s φ) (pt3 r3) a b ∩ {x | ρa < nrm x ∧ nrm x ≤ ρb}

theorem measurableSet_clsStep (a b : Bool) : MeasurableSet (clsStep κ c t r3 s φ a b ρa ρb) :=
  measurableSet_cls κ c t (pt2 r3 s φ) (pt3 r3) a b |>.inter
    ((measurableSet_lt measurable_const continuous_nrm.measurable).inter
      (measurableSet_le continuous_nrm.measurable measurable_const))

theorem pairAll_and {β : Type*} {P Q : β → β → Prop} :
    ∀ {L : List β}, PairAll P L → PairAll Q L → PairAll (fun a b => P a b ∧ Q a b) L
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, h1, h2 => ⟨⟨h1.1, h2.1⟩, pairAll_and h1.2 h2.2⟩

theorem Acc8_with_ok_u (A : Acc8 α) (o : Bool) (a b : Bool) :
    ({ A with ok := o } : Acc8 α).u a b = A.u a b := by cases a <;> cases b <;> rfl

theorem Acc8_with_ok_l (A : Acc8 α) (o : Bool) (a b : Bool) :
    ({ A with ok := o } : Acc8 α).l a b = A.l a b := by cases a <;> cases b <;> rfl

theorem acc0_ok {A : Acc8 α} (h : (acc0 : Acc8 α).ok = true) :
    isFin (ofDyadicUp (α := α) 0 0) = true ∧ isFin (ofDyadicDn (α := α) 0 0) = true := by
  simpa [acc0] using h

theorem acc0_u_nonneg (h : (acc0 : Acc8 α).ok = true) (a b : Bool) :
    0 ≤ val ((acc0 : Acc8 α).u a b) := by
  have h' := (acc0_ok (A := acc0) h).1
  cases a <;> cases b <;> exact zero_le_val_zeroUp h'

theorem acc0_l_nonpos (h : (acc0 : Acc8 α).ok = true) (a b : Bool) :
    val ((acc0 : Acc8 α).l a b) ≤ 0 := by
  have h' := (acc0_ok (A := acc0) h).2
  cases a <;> cases b <;> exact val_zeroDn_le h'

/-- **Upper sums of one step and bin.** -/
theorem farSweepL_upper (hκ : 0 < κ) (hκ1 : κ < 1) (hX : ArcsOK X κ c t r3 s φ ρa ρb)
    (hS : StepOK S κ c t r3 ρa ρb aL) (hr3 : 0 < r3) (hr2 : 0 < r3 - s) (hs : 0 ≤ s)
    (hρa : r3 ≤ ρa) (hρ : ρa ≤ ρb) {E : List α} (hok : (farSweepL S X E).ok = true) (a b : Bool) :
    0 ≤ val ((farSweepL S X E).u a b) ∧
      ∫ x in clsStep κ c t r3 s φ a b ρa ρb,
          Qf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) ≤
        ((ρb ^ 2 - ρa ^ 2) / 2) * val ((farSweepL S X E).u a b) := by
  cases E with
  | nil => simp [farSweepL] at hok
  | cons p rest =>
  simp only [farSweepL, Bool.and_eq_true, Acc8_with_ok_u] at hok ⊢
  obtain ⟨⟨⟨⟨hA, hang⟩, hsort⟩, hhead⟩, hlast⟩ := hok
  obtain ⟨hsorted, -⟩ := sortedChk_sound hsort
  obtain ⟨-, f2, -, -, -, v2, -, -⟩ := angOk_spec hang
  have hpairs := sweepPieces_pairs rest p acc0 hA
  have hsum := sweepPieces_upper (X := X) hS a b rest p acc0 hA hsorted
  have hz := acc0_u_nonneg (α := α) (sweepPieces_ok (S := S) (X := X) rest p _ hA) a b
  have hcU : ∀ p q, (∃ B : Acc8 α, (pieceStep S X B p q).ok = true) → 0 ≤ cU S X a b p q := by
    rintro p q ⟨B, hB⟩
    unfold cU
    split_ifs with hu
    · exact (Qf_nonneg _ aL).trans (hS.q _ (pieceStep_flagU hB a b hu)).2
    · exact le_rfl
  have hg0 : 0 ≤ pairSum (fun p q => cU S X a b p q * (val q - val p)) (p :: rest) :=
    pairSum_nonneg (PairAll_mono (fun p q h => mul_nonneg (hcU p q h.1) (sub_nonneg.2 h.2))
      (pairAll_and hpairs hsorted))
  refine ⟨by linarith, ?_⟩
  have hv : ∀ i < (p :: rest).length - 1,
      val ((p :: rest).getD i p) ≤ val ((p :: rest).getD (i + 1) p) := PairAll_getD p hsorted
  have hpi := PairAll_getD p hpairs
  have h0 : val ((p :: rest).getD 0 p) ≤ -Real.pi := by
    obtain ⟨-, -, v1⟩ := leFin_sound hhead
    rw [(val_neg _ f2).2] at v1
    simp only [List.getD_cons_zero]; linarith
  have hn : Real.pi ≤ val ((p :: rest).getD ((p :: rest).length - 1) p) := by
    obtain ⟨-, -, v1⟩ := leFin_sound hlast
    rw [getD_last_eq]; linarith
  have hR := measurableSet_clsStep (κ := κ) (c := c) (t := t) (r3 := r3) (s := s) (φ := φ)
    (ρa := ρa) (ρb := ρb) a b
  have hint := setIntegral_le_sweep hR
    (integrableOn_Qx_sub hκ hκ1 a b inter_subset_left) (fun x _ => Qf_nonneg _ _)
    (hr3.le.trans hρa) hρ (fun x hx => hx.2) (fun i => val ((p :: rest).getD i p)) hv h0 hn
    (fun i => cU S X a b ((p :: rest).getD i p) ((p :: rest).getD (i + 1) p))
    (fun i hi => hcU _ _ (hpi i hi))
    (fun i hi x hx h1 h2 => piece_upper hκ hX hS hang hr3 hr2 hs hρa a b
      (fun hu => by obtain ⟨B, hB⟩ := hpi i hi; exact pieceStep_flagU hB a b hu) hx.2 h1 h2 hx.1)
  have heq := pairSum_eq_sum (fun p q => cU S X a b p q * (val q - val p)) p (p :: rest)
  have hq : 0 ≤ (ρb ^ 2 - ρa ^ 2) / 2 := by nlinarith [hr3.le.trans hρa]
  refine hint.trans (le_of_eq_of_le (congrArg _ heq.symm) ?_)
  exact mul_le_mul_of_nonneg_left (by linarith) hq

/-- **Lower sums of one step and bin**, for a lower bound `F ≥ 0` of `fc` on the step. -/
theorem farSweepL_lower (hκ : 0 < κ) (hκ1 : κ < 1) (hX : ArcsOK X κ c t r3 s φ ρa ρb)
    (hS : StepOK S κ c t r3 ρa ρb aL) (hr3 : 0 < r3) (hr2 : 0 < r3 - s) (hs : 0 ≤ s)
    (hρa : r3 ≤ ρa) (hρ : ρa ≤ ρb) {E : List α} (hok : (farSweepL S X E).ok = true) (a b : Bool)
    {F : ℝ} (hF0 : 0 ≤ F) (hF : ∀ x, InStep ρa ρb x → F ≤ fcx κ c t (pt2 r3 s φ) (pt3 r3) x) :
    ((ρb ^ 2 - ρa ^ 2) / 2) * (F * val ((farSweepL S X E).l a b)) ≤
      ∫ x in clsStep κ c t r3 s φ a b ρa ρb, fcx κ c t (pt2 r3 s φ) (pt3 r3) x *
          dQf (k0x κ c t (pt2 r3 s φ) (pt3 r3) x) (Ax κ c t (pt3 r3) x) := by
  cases E with
  | nil => simp [farSweepL] at hok
  | cons p rest =>
  simp only [farSweepL, Bool.and_eq_true, Acc8_with_ok_l] at hok ⊢
  obtain ⟨⟨⟨⟨hA, hang⟩, hsort⟩, -⟩, -⟩ := hok
  obtain ⟨hsorted, -⟩ := sortedChk_sound hsort
  obtain ⟨f1, -, -, -, v1, -, -, -⟩ := angOk_spec hang
  have hsum := sweepPieces_lower (S := S) (X := X) a b rest p acc0 hA hsorted
  have hz := acc0_l_nonpos (α := α) (sweepPieces_ok (S := S) (X := X) rest p _ hA) a b
  have hv : ∀ i < (p :: rest).length - 1,
      val ((p :: rest).getD i p) ≤ val ((p :: rest).getD (i + 1) p) := PairAll_getD p hsorted
  have hR := measurableSet_clsStep (κ := κ) (c := c) (t := t) (r3 := r3) (s := s) (φ := φ)
    (ρa := ρa) (ρb := ρb) a b
  have hint := sweep_le_setIntegral' hR
    (integrableOn_fc_dQ_sub hκ hκ1 a b inter_subset_left)
    (fun x _ => mul_nonneg (fcx_nonneg x) (dQf_nonneg _ _))
    (hr3.le.trans hρa) hρ (fun i => val ((p :: rest).getD i p)) hv
    (fun i => F * cL S X a b ((p :: rest).getD i p) ((p :: rest).getD (i + 1) p))
    (fun i _ => mul_nonneg hF0 (cL_nonneg a b _ _))
    (fun i _ hpos => by
      have hc : 0 < cL S X a b ((p :: rest).getD i p) ((p :: rest).getD (i + 1) p) :=
        pos_of_mul_pos_right hpos hF0
      have hd := cL_dom hc
      simp only [pinfo, Bool.and_eq_true] at hd
      obtain ⟨-, -, w1⟩ := leFin_sound hd.1
      obtain ⟨-, -, w2⟩ := leFin_sound hd.2
      rw [(val_neg _ f1).2] at w1
      exact ⟨by linarith, by linarith⟩)
    (fun i _ hpos x h1 h2 h3 h4 => by
      have hc : 0 < cL S X a b ((p :: rest).getD i p) ((p :: rest).getD (i + 1) p) :=
        pos_of_mul_pos_right hpos hF0
      have hx : InStep ρa ρb x := ⟨h1, h2.le⟩
      obtain ⟨hcls, hle⟩ := piece_lower hκ hX hS hr3 hr2 hs hρa a b hc hx h3 h4
      exact ⟨⟨hcls, h1, h2.le⟩, mul_le_mul (hF x hx) hle (cL_nonneg a b _ _) (fcx_nonneg x)⟩)
  have heq := pairSum_eq_sum (fun p q => cL S X a b p q * (val q - val p)) p (p :: rest)
  have hq : 0 ≤ (ρb ^ 2 - ρa ^ 2) / 2 := by nlinarith [hr3.le.trans hρa]
  refine le_trans ?_ hint
  have e2 : ∑ i ∈ Finset.range ((p :: rest).length - 1),
      F * cL S X a b ((p :: rest).getD i p) ((p :: rest).getD (i + 1) p) *
        (val ((p :: rest).getD (i + 1) p) - val ((p :: rest).getD i p)) =
      F * pairSum (fun p q => cL S X a b p q * (val q - val p)) (p :: rest) := by
    rw [heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hF0) hq

end Gap2

end

end TSPConstantL2
