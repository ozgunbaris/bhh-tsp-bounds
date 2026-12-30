/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlSweepSound

/-!
# Soundness of the overlap checker: the discs of a box and the count states

* `boxDiscs_facts`: under `BoxHyp`, the seven discs of `boxDiscs` are inner or outer discs
  (`InnerOK`, `OuterOK`) of `B₂ = B(p₂, W(r₂))`, `B₃ = B(p₃, W(r₃))`, `O = B(o, r₃)` and
  `D_c = B(o, r₂)`, so `sweep_sound` applies to them.
* `mem_statesOf`: if every decided status of `sv` is the true bit, the count state of the true
  bits is among `statesOf sv`.
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl TSPCheckL2.Gap2
open TSPConstantL2.Overlap (ed disc smulPt ePt gR)

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## The discs of a box -/

section Box

variable {L : LevelC α} {κ c t : ℝ} {r3lo r3hi slo shi phlo phhi : α} {r3 s φ : ℝ}

theorem innerDisc_R (cx cy : α) (R : α × Bool) : (innerDisc cx cy R).R = R := rfl

theorem innerOK_inner {cx cy : α} {R : α × Bool} {C : Set (ℝ × ℝ)}
    (hf : R.2 = true → fin R.1 = true)
    (hC : (innerDisc cx cy R).empty = false → dsk (innerDisc cx cy R) ⊆ C) :
    InnerOK (innerDisc cx cy R) C := by
  refine ⟨hf, fun he => ⟨?_, hC he⟩⟩
  obtain ⟨-, hp⟩ := innerDisc_empty he
  exact (pos_spec hp).2.le

/-- **The seven discs of `boxDiscs`** are inner or outer discs of the real sets. -/
theorem boxDiscs_facts (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ) :
    InnerOK (boxDiscs L r3lo r3hi slo shi phlo phhi).b2in
        (disc (smulPt (r3 - s) (ePt φ)) (gR κ c t r3 (r3 - s))) ∧
      OuterOK (boxDiscs L r3lo r3hi slo shi phlo phhi).b2out
        (disc (smulPt (r3 - s) (ePt φ)) (gR κ c t r3 (r3 - s))) ∧
      InnerOK (boxDiscs L r3lo r3hi slo shi phlo phhi).b3in
        (disc (smulPt r3 (ePt 0)) (gR κ c t r3 r3)) ∧
      OuterOK (boxDiscs L r3lo r3hi slo shi phlo phhi).b3out
        (disc (smulPt r3 (ePt 0)) (gR κ c t r3 r3)) ∧
      OuterOK (boxDiscs L r3lo r3hi slo shi phlo phhi).oout (disc (0, 0) r3) ∧
      InnerOK (boxDiscs L r3lo r3hi slo shi phlo phhi).p1in (disc (0, 0) (r3 - s)) ∧
      OuterOK (boxDiscs L r3lo r3hi slo shi phlo phhi).p1out (disc (0, 0) (r3 - s)) := by
  have W := H.whyp
  refine ⟨⟨?_, fun he => ⟨?_, b2in_sub H he⟩⟩, ⟨?_, rfl, fun hR => sub_b2out H hR⟩,
    ⟨?_, fun he => ⟨?_, b3in_sub H he⟩⟩, ⟨?_, rfl, fun hR => sub_b3out H hR⟩,
    ⟨?_, rfl, fun _ => sub_oout H⟩, ⟨?_, fun he => ⟨?_, p1in_sub H he⟩⟩,
    ⟨?_, rfl, fun hR => sub_p1out H hR⟩⟩
  -- `B₂^in`
  · simp only [boxDiscs]
    split_ifs
    · intro h
      simp only [innerDisc, subLo, addLo, negB, Bool.and_eq_true] at h ⊢
      exact h.2
    · intro h
      exact (lo_zLo (α := α) (le_refl (0 : ℝ)) h).1
  · revert he
    simp only [boxDiscs]
    split_ifs
    · intro he
      obtain ⟨-, hp⟩ := innerDisc_empty he
      exact (pos_spec hp).2.le
    · intro he; simp at he
  -- `B₂^out`
  · simp only [boxDiscs, withFlag, addHi, Bool.and_eq_true]
    intro h
    exact h.2.2
  -- `B₃^in`
  · simp only [boxDiscs, innerDisc]
    exact fun h => ((wtentMin_spec W zeroDn) h).1
  · simp only [boxDiscs] at he ⊢
    obtain ⟨-, hp⟩ := innerDisc_empty he
    exact (pos_spec hp).2.le
  -- `B₃^out`
  · simp only [boxDiscs]
    exact fun h => ((wtentMax_spec W zeroDn) h).1
  -- `O^out`
  · simp only [boxDiscs, chk]
    exact id
  -- `P₁^in`
  · simp only [boxDiscs, innerDisc, chk]
    exact id
  · simp only [boxDiscs] at he ⊢
    obtain ⟨-, hp⟩ := innerDisc_empty he
    exact (pos_spec hp).2.le
  -- `P₁^out`
  · simp only [boxDiscs, chk]
    exact id

theorem measurableSet_disc' (p : ℝ × ℝ) (r : ℝ) : MeasurableSet (disc p r) :=
  measurableSet_cdisk' p r

/-- **`sweep_v` for the discs of a box**: the eleven bounds for the true sets
`B₂ = B(p₂, W(r₂))`, `B₃ = B(p₃, W(r₃))`, `O = B(o, r₃)`, `D_c = B(o, r₂)` with
`p₂ = (r₃ - s) e(φ)`, `p₃ = r₃ e(0)`. -/
theorem sweep_box (H : BoxHyp L κ c t r3lo r3hi slo shi phlo phhi r3 s φ) {ang : Array α}
    {CS : Array (Ival α × Ival α)} (hA : sectorOK ang = true) (hT : TableOK ang CS)
    (x0 y0 : α) (gs ge : α × Bool) :
    SweepSpec (sweep x0 y0 gs ge (boxDiscs L r3lo r3hi slo shi phlo phhi) ang CS)
      (disc (vl x0, vl y0) (vl gs.1)) (disc (vl x0, vl y0) (vl ge.1))
      (disc (smulPt (r3 - s) (ePt φ)) (gR κ c t r3 (r3 - s)))
      (disc (smulPt r3 (ePt 0)) (gR κ c t r3 r3)) (disc (0, 0) r3) (disc (0, 0) (r3 - s)) := by
  obtain ⟨i2, o2, i3, o3, oO, iP, oP⟩ := boxDiscs_facts H
  exact sweep_sound H.hC hA hT (measurableSet_disc' _ _) (measurableSet_disc' _ _)
    (measurableSet_disc' _ _) (measurableSet_disc' _ _) i2 o2 i3 o3 oO iP oP

end Box

/-! ## From the sweep to `σ` and the pattern weights -/

section Real

open TSPConstantL2.Overlap (D1 memOf polarSet volume_real_polarSet volume_ne_top_of_ed_le argPt)

/-- **The circle `|q| = r` is a null set**, so `B(o, r)` and the open disc `D₁(r)` have the same
measure on every set. -/
theorem volume_circle (r : ℝ) : volume (disc (0, 0) r \ D1 r) = 0 := by
  have hsub : disc (0, 0) r \ D1 r ⊆ polarSet {r} (-Real.pi) Real.pi ∪ {(0, 0)} := by
    intro q ⟨h1, h2⟩
    have h1' : ed q (0, 0) ≤ r := h1
    have h2' : ¬ ed q (0, 0) < r := h2
    have he : ed q (0, 0) = r := le_antisymm h1' (not_lt.1 h2')
    by_cases h0 : 0 < ed q (0, 0)
    · exact Or.inl ⟨h0, he, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    · right
      have hz : ed q (0, 0) = 0 := le_antisymm (not_lt.1 h0) (Overlap.ed_nonneg _ _)
      have := Overlap.ed_eq_norm q (0, 0)
      rw [hz] at this
      have h' : Overlap.toC q = Overlap.toC (0, 0) := by
        have := this.symm
        rwa [norm_eq_zero, sub_eq_zero] at this
      simp only [Overlap.toC, Complex.mk.injEq] at h'
      exact Prod.ext h'.1 h'.2
  have hfin : volume (polarSet {r} (-Real.pi) Real.pi) ≠ ⊤ :=
    volume_ne_top_of_ed_le (ρ1 := r) fun y hy => le_of_eq hy.2.1
  have hreal := volume_real_polarSet (measurableSet_singleton r) (le_refl (-Real.pi))
    (by linarith [Real.pi_pos]) (le_refl Real.pi)
  have hint : ∫ x in Ioi 0 ∩ {r}, x = 0 := by
    have : volume (Ioi (0 : ℝ) ∩ {r}) = 0 :=
      measure_mono_null inter_subset_right (Real.volume_singleton)
    rw [Measure.restrict_eq_zero.2 this, integral_zero_measure]
  rw [hint, mul_zero] at hreal
  have h0 : volume (polarSet {r} (-Real.pi) Real.pi) = 0 :=
    (measureReal_eq_zero_iff hfin).1 hreal
  have hpt : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, ← Set.singleton_prod_singleton, Measure.prod_prod]
    simp
  exact measure_mono_null hsub (measure_union_null h0 hpt)

theorem lo_pat {v : α × Bool} {Xs W Dc D M : Set (ℝ × ℝ)} (hv : Lo v (volume.real (Xs ∩ W)))
    (hsub : Xs ∩ W ⊆ Dc ∩ M) (hD : D ⊆ Dc) (hnull : volume (Dc \ D) = 0) (hfin : volume Dc ≠ ⊤) :
    Lo v (volume.real (D ∩ M)) := by
  refine hv.mono ((measureReal_mono hsub (ne_top_of_le_ne_top hfin (measure_mono
    inter_subset_left))).trans ?_)
  have h1 : Dc ∩ M ⊆ (D ∩ M) ∪ (Dc \ D) := fun q ⟨h1, h2⟩ => by
    by_cases h : q ∈ D
    · exact Or.inl ⟨h, h2⟩
    · exact Or.inr ⟨h1, h⟩
  have hfin2 : volume (D ∩ M) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono fun q hq => hD hq.1)
  calc volume.real (Dc ∩ M) ≤ volume.real ((D ∩ M) ∪ (Dc \ D)) :=
        measureReal_mono h1 (measure_union_ne_top hfin2 (by rw [hnull]; simp))
    _ ≤ volume.real (D ∩ M) + volume.real (Dc \ D) := measureReal_union_le _ _
    _ = volume.real (D ∩ M) := by
        rw [show volume.real (Dc \ D) = 0 by rw [measureReal_def, hnull, ENNReal.toReal_zero],
          add_zero]

theorem hi_pat {v : α × Bool} {Xe W D M : Set (ℝ × ℝ)} (hv : Hi v (volume.real (Xe ∩ W)))
    (hsub : D ∩ M ⊆ Xe ∩ W) (hfin : volume (Xe ∩ W) ≠ ⊤) : Hi v (volume.real (D ∩ M)) :=
  hv.mono (measureReal_mono hsub hfin)

/-- **The sweep bounds the shared atoms and the pattern areas of `p₁`** for a true region `X`
with `X_s ⊆ X ⊆ X_e`: the atoms `(X \ O) ∩ B₂ ∩ B₃`, `((X \ O) ∩ B₂) \ B₃`,
`((X \ O) \ B₂) ∩ B₃` from below, and `|D₁(r₂) ∩ {p₁ ∈ X, pattern i}|` from both sides. -/
theorem sweep_real {sw : SweepRes α} {Xs Xe X B2 B3 O : Set (ℝ × ℝ)} {r2 : ℝ}
    (hS : SweepSpec sw Xs Xe B2 B3 O (disc (0, 0) r2)) (hXs : Xs ⊆ X) (hXe : X ⊆ Xe)
    (hXfin : volume X ≠ ⊤) :
    Lo sw.s23 (volume.real ((X \ O) ∩ B2 ∩ B3)) ∧
      Lo sw.s2 (volume.real (((X \ O) ∩ B2) \ B3)) ∧
      Lo sw.s3 (volume.real (((X \ O) \ B2) ∩ B3)) ∧
      Lo sw.fl.v00 (volume.real (D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (false, false))})) ∧
      Lo sw.fl.v10 (volume.real (D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (true, false))})) ∧
      Lo sw.fl.v01 (volume.real (D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (false, true))})) ∧
      Lo sw.fl.v11 (volume.real (D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (true, true))})) ∧
      Hi sw.fu.v00 (volume.real (D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (false, false))})) ∧
      Hi sw.fu.v10 (volume.real (D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (true, false))})) ∧
      Hi sw.fu.v01 (volume.real (D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (false, true))})) ∧
      Hi sw.fu.v11 (volume.real (D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (true, true))})) := by
  have fX : ∀ T : Set (ℝ × ℝ), T ⊆ X → volume T ≠ ⊤ := fun T h =>
    ne_top_of_le_ne_top hXfin (measure_mono h)
  have fD : volume (disc ((0 : ℝ), (0 : ℝ)) r2) ≠ ⊤ :=
    volume_ne_top_of_ed_le (ρ1 := r2) fun y hy => hy
  have hD : D1 r2 ⊆ disc (0, 0) r2 := fun q (hq : ed q (0, 0) < r2) => le_of_lt hq
  have hn := volume_circle r2
  have fE : ∀ W : Set (ℝ × ℝ), volume (Xe ∩ (disc (0, 0) r2 ∩ W)) ≠ ⊤ := fun W =>
    ne_top_of_le_ne_top fD (measure_mono fun q hq => hq.2.1)
  have fE' : ∀ W W' : Set (ℝ × ℝ), volume (Xe ∩ ((disc (0, 0) r2 ∩ W) \ W')) ≠ ⊤ := fun W W' =>
    ne_top_of_le_ne_top fD (measure_mono fun q hq => hq.2.1.1)
  have fE'' : ∀ W W' : Set (ℝ × ℝ), volume (Xe ∩ (disc (0, 0) r2 \ W')) ≠ ⊤ := fun W W' =>
    ne_top_of_le_ne_top fD (measure_mono fun q hq => hq.2.1)
  have fE3 : ∀ W W' : Set (ℝ × ℝ), volume (Xe ∩ (disc (0, 0) r2 ∩ W ∩ W')) ≠ ⊤ := fun W W' =>
    ne_top_of_le_ne_top fD (measure_mono fun q hq => hq.2.1.1)
  have mm : ∀ (q : ℝ × ℝ) (i1 i2 : Bool), q ∈ memOf X B2 B3 ⁻¹' {(true, (i1, i2))} ↔
      q ∈ X ∧ (q ∈ B2 ↔ i1 = true) ∧ (q ∈ B3 ↔ i2 = true) := fun q i1 i2 => by
    simp only [mem_preimage, mem_singleton_iff, memOf, Prod.mk.injEq, decide_eq_true_eq]
    cases i1 <;> cases i2 <;> simp
  have l00 : Xs ∩ (disc (0, 0) r2 \ (B2 ∪ B3)) ⊆
      disc (0, 0) r2 ∩ memOf X B2 B3 ⁻¹' {(true, (false, false))} := by
    rintro q ⟨h1, h2, h3⟩
    simp only [mem_union, not_or] at h3
    refine ⟨h2, (mm q _ _).2 ⟨hXs h1, ?_, ?_⟩⟩ <;>
      simp only [Bool.false_eq_true, iff_false, iff_true] <;> tauto
  have l10 : Xs ∩ ((disc (0, 0) r2 ∩ B2) \ B3) ⊆
      disc (0, 0) r2 ∩ memOf X B2 B3 ⁻¹' {(true, (true, false))} := by
    rintro q ⟨h1, ⟨h2, h3⟩, h4⟩
    refine ⟨h2, (mm q _ _).2 ⟨hXs h1, ?_, ?_⟩⟩ <;>
      simp only [Bool.false_eq_true, iff_false, iff_true] <;> tauto
  have l01 : Xs ∩ ((disc (0, 0) r2 ∩ B3) \ B2) ⊆
      disc (0, 0) r2 ∩ memOf X B2 B3 ⁻¹' {(true, (false, true))} := by
    rintro q ⟨h1, ⟨h2, h3⟩, h4⟩
    refine ⟨h2, (mm q _ _).2 ⟨hXs h1, ?_, ?_⟩⟩ <;>
      simp only [Bool.false_eq_true, iff_false, iff_true] <;> tauto
  have l11 : Xs ∩ (disc (0, 0) r2 ∩ B2 ∩ B3) ⊆
      disc (0, 0) r2 ∩ memOf X B2 B3 ⁻¹' {(true, (true, true))} := by
    rintro q ⟨h1, ⟨h2, h3⟩, h4⟩
    refine ⟨h2, (mm q _ _).2 ⟨hXs h1, ?_, ?_⟩⟩ <;>
      simp only [Bool.false_eq_true, iff_false, iff_true] <;> tauto
  have u00 : D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (false, false))} ⊆
      Xe ∩ (disc (0, 0) r2 \ (B2 ∪ B3)) := by
    rintro q ⟨h1, h2⟩
    obtain ⟨hx, h3, h4⟩ := (mm q _ _).1 h2
    simp only [Bool.false_eq_true, iff_false, iff_true] at h3 h4
    exact ⟨hXe hx, hD h1, fun h => h.elim h3 h4⟩
  have u10 : D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (true, false))} ⊆
      Xe ∩ ((disc (0, 0) r2 ∩ B2) \ B3) := by
    rintro q ⟨h1, h2⟩
    obtain ⟨hx, h3, h4⟩ := (mm q _ _).1 h2
    simp only [Bool.false_eq_true, iff_false, iff_true] at h3 h4
    exact ⟨hXe hx, ⟨hD h1, h3⟩, h4⟩
  have u01 : D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (false, true))} ⊆
      Xe ∩ ((disc (0, 0) r2 ∩ B3) \ B2) := by
    rintro q ⟨h1, h2⟩
    obtain ⟨hx, h3, h4⟩ := (mm q _ _).1 h2
    simp only [Bool.false_eq_true, iff_false, iff_true] at h3 h4
    exact ⟨hXe hx, ⟨hD h1, h4⟩, h3⟩
  have u11 : D1 r2 ∩ memOf X B2 B3 ⁻¹' {(true, (true, true))} ⊆
      Xe ∩ (disc (0, 0) r2 ∩ B2 ∩ B3) := by
    rintro q ⟨h1, h2⟩
    obtain ⟨hx, h3, h4⟩ := (mm q _ _).1 h2
    simp only [Bool.false_eq_true, iff_false, iff_true] at h3 h4
    exact ⟨hXe hx, ⟨hD h1, h3⟩, h4⟩
  refine ⟨hS.s23.mono (measureReal_mono (fun q ⟨h1, ⟨h2, h3⟩, h4⟩ => ⟨⟨⟨hXs h1, h4⟩, h2⟩, h3⟩)
      (fX _ fun q h => h.1.1.1)),
    hS.s2.mono (measureReal_mono (fun q ⟨h1, h2, h3⟩ =>
      ⟨⟨⟨hXs h1, fun h => h3 (Or.inr h)⟩, h2⟩, fun h => h3 (Or.inl h)⟩) (fX _ fun q h => h.1.1.1)),
    hS.s3.mono (measureReal_mono (fun q ⟨h1, h2, h3⟩ =>
      ⟨⟨⟨hXs h1, fun h => h3 (Or.inr h)⟩, fun h => h3 (Or.inl h)⟩, h2⟩) (fX _ fun q h => h.1.1.1)),
    lo_pat hS.l00 l00 hD hn fD, lo_pat hS.l10 l10 hD hn fD, lo_pat hS.l01 l01 hD hn fD,
    lo_pat hS.l11 l11 hD hn fD, hi_pat hS.u00 u00 (fE'' ∅ _), hi_pat hS.u10 u10 (fE' _ _),
    hi_pat hS.u01 u01 (fE' _ _), hi_pat hS.u11 u11 (fE3 _ _)⟩

end Real

/-! ## The count states -/

section States

/-- A status `v` agrees with the true bit `c`: a decided status is the bit, and the bit is `0` or
`1`. -/
def Agree (v c : Int) : Prop := (c = 0 ∨ c = 1) ∧ (0 ≤ v → c = v)

/-- The number whose binary digits are the true bits of the undecided entries. -/
def bitsNum : List Int → List Int → ℕ
  | v :: vs, c :: cs => if v < 0 then c.toNat + 2 * bitsNum vs cs else bitsNum vs cs
  | _, _ => 0

theorem bitsOf_bitsNum {sv b : List Int} (h : List.Forall₂ Agree sv b) :
    bitsOf sv (bitsNum sv b) = b := by
  induction h with
  | nil => rfl
  | @cons v c vs cs hvc _ ih =>
    obtain ⟨h01, hdec⟩ := hvc
    by_cases hv : v < 0
    · simp only [bitsOf, bitsNum, hv, if_true]
      have hc0 : 0 ≤ c := by rcases h01 with h | h <;> omega
      have e1 : (c.toNat + 2 * bitsNum vs cs) % 2 = c.toNat := by
        rcases h01 with h | h <;> subst h <;> omega
      have e2 : (c.toNat + 2 * bitsNum vs cs) / 2 = bitsNum vs cs := by
        rcases h01 with h | h <;> subst h <;> omega
      rw [e1, e2, ih, Int.toNat_of_nonneg hc0]
    · simp only [bitsOf, bitsNum, hv, if_false]
      rw [ih, hdec (by omega)]

theorem bitsNum_lt {sv b : List Int} (h : List.Forall₂ Agree sv b) :
    bitsNum sv b < 2 ^ (sv.filter (· < 0)).length := by
  induction h with
  | nil => simp [bitsNum]
  | @cons v c vs cs hvc _ ih =>
    obtain ⟨h01, -⟩ := hvc
    by_cases hv : v < 0
    · have hf : ((v :: vs).filter (· < 0)).length = (vs.filter (· < 0)).length + 1 := by
        simp [List.filter_cons, hv]
      simp only [bitsNum, hv, if_true, hf, pow_succ]
      have : c.toNat ≤ 1 := by rcases h01 with h | h <;> subst h <;> decide
      omega
    · have hf : ((v :: vs).filter (· < 0)).length = (vs.filter (· < 0)).length := by
        simp [List.filter_cons, hv]
      simp only [bitsNum, hv, if_false, hf]
      exact ih

/-- **The true count state is enumerated.** -/
theorem mem_statesOf {sv b : List Int} (h : List.Forall₂ Agree sv b) :
    stateOfBits b ∈ statesOf sv := by
  unfold statesOf
  simp only [Array.mem_map, Array.mem_range]
  exact ⟨bitsNum sv b, bitsNum_lt h, by rw [bitsOf_bitsNum h]⟩

theorem agree_stC (v c : Int) (h01 : c = 0 ∨ c = 1) (h : stC v = 0 ∨ stC v = 1 → stC v = c) :
    Agree (stC v) c := by
  refine ⟨h01, fun h0 => ?_⟩
  unfold stC at h0 h ⊢
  split_ifs at h0 h ⊢ <;> simp_all

theorem agree_of {v c : Int} (hv : v = 1 ∨ v = 0 ∨ v = -1) (h01 : c = 0 ∨ c = 1)
    (h1 : v = 1 → c = 1) (h0 : v = 0 → c = 0) : Agree v c := by
  refine ⟨h01, fun hv0 => ?_⟩
  rcases hv with rfl | rfl | rfl
  · exact h1 rfl
  · exact h0 rfl
  · omega

theorem stOf_cases' (dmin dmax rlo rhi : α × Bool) :
    stOf dmin dmax rlo rhi = 1 ∨ stOf dmin dmax rlo rhi = 0 ∨ stOf dmin dmax rlo rhi = -1 := by
  unfold stOf
  split_ifs <;> simp

end States

end Gap2.Ovl

end

end TSPConstantL2
