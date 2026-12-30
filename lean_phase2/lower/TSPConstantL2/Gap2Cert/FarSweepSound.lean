/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.ArcStep
import TSPConstantL2.Gap2Cert.PoisSound
import TSPCheckL2.Gap2.FarSweep

/-!
# Soundness of the angular sweep (`TSPCheckL2/Gap2/FarSweep.lean`), part 1: intervals and arcs

* `SureL L P ρa ρb`: every point `x` with `ρa < |x| ≤ ρb` whose argument lies in an interval of `L`
  (with finite ends) satisfies `P`; `PossL L P ρa ρb`: every such point with `P x` has its argument
  in an interval of `L`.
* `inside_sound`, `outside_sound`: the piece tests of the checker.
* `SureAng h P ψ`, `PossAng h P ψ`: the half-width `h` of an arc about the angle `ψ` (the form of
  `fam_mem_of_sure` and `inHw_of_fam_mem` of `ArcStep.lean`); `arc0S_sound`, `arc0P_sound`,
  `arcSure_sound`, `arcPoss_sound` turn them into interval lists.
* `sortedChk_sound`, `pairSum` with its index form `pairSum_eq_sum`.
-/

open Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (Hw AI aPiL aPiH aTpL aTpH angOk aiFull arc0S arc0P arcSure arcPoss inside
  outside sortedChk)
open TSPCheck.Elem (piLo piHi)
open BHHBounds (Pt)
open TSPConstantL2.Overlap (argPt)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Angle constants -/

/-- The angle constants and their meaning. -/
theorem angOk_spec (h : angOk (α := α) = true) :
    isFin (aPiL : α) = true ∧ isFin (aPiH : α) = true ∧ isFin (aTpL : α) = true ∧
      isFin (aTpH : α) = true ∧ val (aPiL : α) ≤ Real.pi ∧ Real.pi ≤ val (aPiH : α) ∧
      val (aTpL : α) ≤ 2 * Real.pi ∧ 2 * Real.pi ≤ val (aTpH : α) := by
  simp only [angOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := h
  have v1 : val (aPiL : α) ≤ Real.pi := (piLo_sound (α := α) f1).2
  have v2 : Real.pi ≤ val (aPiH : α) := (piHi_sound (α := α) f2).2
  have v3 := addDn_le (aPiL : α) aPiL f1 f1 f3
  have v4 := le_addUp (aPiH : α) aPiH f2 f2 f4
  exact ⟨f1, f2, f3, f4, v1, v2, by unfold aTpL; linarith, by unfold aTpH; linarith⟩

theorem val_neg_aPiH (h : isFin (aPiH : α) = true) :
    isFin (neg (aPiH : α)) = true ∧ val (neg (aPiH : α)) = -val (aPiH : α) := val_neg _ h

/-! ## Interval lists -/

/-- The argument of `x` lies in the closed interval. -/
def aiMem (I : AI α) (θ : ℝ) : Prop := val I.lo ≤ θ ∧ θ ≤ val I.hi

/-- The points of the step `ρa < |x| ≤ ρb`. -/
def InStep (ρa ρb : ℝ) (x : Pt) : Prop := ρa < nrm x ∧ nrm x ≤ ρb

/-- Sure list: every point of the step with its argument in an interval of `L` satisfies `P`. -/
def SureL (L : List (AI α)) (P : Pt → Prop) (ρa ρb : ℝ) : Prop :=
  ∀ I ∈ L, isFin I.lo = true → isFin I.hi = true → ∀ x, InStep ρa ρb x → aiMem I (argPt x) → P x

/-- Possible list: every point of the step with `P` has its argument in an interval of `L`. -/
def PossL (L : List (AI α)) (P : Pt → Prop) (ρa ρb : ℝ) : Prop :=
  ∀ x, InStep ρa ρb x → P x → ∃ I ∈ L, aiMem I (argPt x)

theorem inside_sound {L : List (AI α)} {p q : α} (h : inside L p q = true) {P : Pt → Prop}
    {ρa ρb : ℝ} (hL : SureL L P ρa ρb) {x : Pt} (hx : InStep ρa ρb x) (h1 : val p < argPt x)
    (h2 : argPt x < val q) : P x := by
  unfold inside at h
  obtain ⟨I, hI, hc⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨l1, l2, l3⟩ := leFin_sound hc.1
  obtain ⟨m1, m2, m3⟩ := leFin_sound hc.2
  exact hL I hI l1 m2 x hx ⟨by linarith, by linarith⟩

theorem outside_sound {L : List (AI α)} {p q : α} (h : outside L p q = true) {P : Pt → Prop}
    {ρa ρb : ℝ} (hL : PossL L P ρa ρb) {x : Pt} (hx : InStep ρa ρb x) (h1 : val p < argPt x)
    (h2 : argPt x < val q) : ¬ P x := by
  intro hP
  obtain ⟨I, hI, hm⟩ := hL x hx hP
  unfold outside at h
  have hc := List.all_eq_true.1 h I hI
  simp only [Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · obtain ⟨-, -, v⟩ := leFin_sound hc
    linarith [hm.1]
  · obtain ⟨-, -, v⟩ := leFin_sound hc
    linarith [hm.2]

/-! ## Half-widths as angle conditions -/

/-- The sure half-width `h` about `ψ`: every point of the step with some shifted angle in `h`
satisfies `P`. -/
def SureAng (h : Hw α) (P : Pt → Prop) (ψ ρa ρb : ℝ) : Prop :=
  ∀ x, InStep ρa ρb x → ∀ k : ℤ, InHw h (argPt x - ψ + k * (2 * Real.pi)) → P x

/-- The possible half-width `h` about `ψ`: every point of the step with `P` has every shifted
angle of absolute value at most `π` in `h`. -/
def PossAng (h : Hw α) (P : Pt → Prop) (ψ ρa ρb : ℝ) : Prop :=
  ∀ x, InStep ρa ρb x → P x → ∀ k : ℤ, |argPt x - ψ + k * (2 * Real.pi)| ≤ Real.pi →
    InHw h (argPt x - ψ + k * (2 * Real.pi))

theorem mem_aiFull (hA : angOk (α := α) = true) (x : Pt) : aiMem (aiFull : AI α) (argPt x) := by
  obtain ⟨-, f2, -, -, -, v2, -, -⟩ := angOk_spec hA
  have := val_neg_aPiH f2
  refine ⟨?_, ?_⟩
  · show val (neg (aPiH : α)) ≤ argPt x
    rw [this.2]; linarith [neg_pi_lt_argPt x]
  · show argPt x ≤ val (aPiH : α)
    linarith [argPt_le_pi x]

theorem arc0S_sound {h : Hw α} {P : Pt → Prop} {ρa ρb : ℝ} (hS : SureAng h P 0 ρa ρb) :
    SureL (arc0S h) P ρa ρb := by
  intro I hI f1 f2 x hx hm
  cases h with
  | empty => simp [arc0S] at hI
  | full => exact hS x hx 0 trivial
  | w a =>
    simp only [arc0S] at hI
    split_ifs at hI with ha
    · simp only [List.mem_singleton] at hI
      subst hI
      have hn := (val_neg a ha).2
      refine hS x hx 0 ?_
      show |argPt x - 0 + ((0 : ℤ) : ℝ) * (2 * Real.pi)| ≤ val a
      have h1 : val (neg a) ≤ argPt x := hm.1
      have h2 : argPt x ≤ val a := hm.2
      rw [hn] at h1
      simp only [sub_zero, Int.cast_zero, zero_mul, add_zero]
      exact abs_le.2 ⟨by linarith, h2⟩
    · simp at hI

theorem arc0P_sound (hA : angOk (α := α) = true) {h : Hw α} {P : Pt → Prop} {ρa ρb : ℝ}
    (hP : PossAng h P 0 ρa ρb) : PossL (arc0P h) P ρa ρb := by
  intro x hx hPx
  have h0 : |argPt x - 0 + ((0 : ℤ) : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
    simp only [sub_zero, Int.cast_zero, zero_mul, add_zero]
    exact abs_le.2 ⟨(neg_pi_lt_argPt x).le, argPt_le_pi x⟩
  have hin := hP x hx hPx 0 h0
  cases h with
  | empty => exact absurd hin id
  | full => exact ⟨aiFull, by simp [arc0P], mem_aiFull hA x⟩
  | w a =>
    simp only [arc0P]
    split_ifs with ha
    · refine ⟨⟨neg a, a⟩, List.mem_singleton_self _, ?_⟩
      have hn := (val_neg a ha).2
      have hin' : |argPt x - 0 + ((0 : ℤ) : ℝ) * (2 * Real.pi)| ≤ val a := hin
      simp only [sub_zero, Int.cast_zero, zero_mul, add_zero] at hin'
      refine ⟨?_, (abs_le.1 hin').2⟩
      show val (neg a) ≤ argPt x
      rw [hn]; linarith [(abs_le.1 hin').1]
    · exact ⟨aiFull, List.mem_singleton_self _, mem_aiFull hA x⟩

theorem arcSure_sound (hA : angOk (α := α) = true) {phl phh : α} {h : Hw α} {P : Pt → Prop}
    {φ ρa ρb : ℝ} (hφ : φ ∈ Icc (val phl) (val phh)) (hS : SureAng h P φ ρa ρb) :
    SureL (arcSure phl phh h) P ρa ρb := by
  obtain ⟨-, -, -, -, -, -, t1, t2⟩ := angOk_spec hA
  intro I hI f1 f2 x hx hm
  cases h with
  | empty => simp [arcSure] at hI
  | full => exact hS x hx 0 trivial
  | w w =>
    simp only [arcSure] at hI
    split_ifs at hI with hf hf2
    · simp only [Bool.and_eq_true] at hf hf2
      obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hf
      obtain ⟨⟨g6, g7⟩, g8⟩ := hf2
      have va := le_subUp phh w g2 g3 g4
      have vb' : val (addDn phl w) ≤ val phl + val w := addDn_le phl w g1 g3 g5
      have va2 := le_subUp (subUp phh w) aTpL g4 (angOk_spec hA).2.2.1 g6
      have vb2 := subDn_le (addDn phl w) aTpH g5 (angOk_spec hA).2.2.2.1 g7
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hI
      rcases hI with rfl | rfl
      · refine hS x hx 0 ?_
        show |argPt x - φ + ((0 : ℤ) : ℝ) * (2 * Real.pi)| ≤ val w
        have h1 : val (subUp phh w) ≤ argPt x := hm.1
        have h2 : argPt x ≤ val (addDn phl w) := hm.2
        simp only [Int.cast_zero, zero_mul, add_zero]
        exact abs_le.2 ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
      · refine hS x hx 1 ?_
        show |argPt x - φ + ((1 : ℤ) : ℝ) * (2 * Real.pi)| ≤ val w
        have h1 : val (subUp (subUp phh w) aTpL) ≤ argPt x := hm.1
        have h2 : argPt x ≤ val (subDn (addDn phl w) aTpH) := hm.2
        simp only [Int.cast_one, one_mul]
        exact abs_le.2 ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    · simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hf
      have va := le_subUp phh w g2 g3 g4
      have vb' : val (addDn phl w) ≤ val phl + val w := addDn_le phl w g1 g3 g5
      simp only [List.mem_singleton] at hI
      subst hI
      refine hS x hx 0 ?_
      show |argPt x - φ + ((0 : ℤ) : ℝ) * (2 * Real.pi)| ≤ val w
      have h1 : val (subUp phh w) ≤ argPt x := hm.1
      have h2 : argPt x ≤ val (addDn phl w) := hm.2
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact abs_le.2 ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    · simp at hI

/-- The shift `k ∈ {0, 1}` with `|θ - φ + 2πk| ≤ π` for `θ ∈ (-π, π]`, `φ ∈ [0, π]`. -/
theorem exists_shift {θ φ : ℝ} (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ Real.pi) :
    (-Real.pi ≤ θ - φ ∧ |θ - φ + ((0 : ℤ) : ℝ) * (2 * Real.pi)| ≤ Real.pi) ∨
      (θ - φ < -Real.pi ∧ |θ - φ + ((1 : ℤ) : ℝ) * (2 * Real.pi)| ≤ Real.pi) := by
  rcases le_or_gt (-Real.pi) (θ - φ) with h | h
  · left
    refine ⟨h, ?_⟩
    simp only [Int.cast_zero, zero_mul, add_zero]
    exact abs_le.2 ⟨h, by linarith⟩
  · right
    refine ⟨h, ?_⟩
    simp only [Int.cast_one, one_mul]
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem arcPoss_sound (hA : angOk (α := α) = true) {phl phh : α} {h : Hw α} {P : Pt → Prop}
    {φ ρa ρb : ℝ} (hφ : φ ∈ Icc (val phl) (val phh)) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi)
    (hP : PossAng h P φ ρa ρb) : PossL (arcPoss phl phh h) P ρa ρb := by
  obtain ⟨-, f2, -, -, -, v2, t1, t2⟩ := angOk_spec hA
  intro x hx hPx
  have hs := exists_shift (neg_pi_lt_argPt x) (argPt_le_pi x) hφ0 hφ1
  cases h with
  | empty =>
    rcases hs with ⟨-, hs⟩ | ⟨-, hs⟩
    · exact absurd (hP x hx hPx 0 hs) id
    · exact absurd (hP x hx hPx 1 hs) id
  | full => exact ⟨aiFull, by simp [arcPoss], mem_aiFull hA x⟩
  | w w =>
    simp only [arcPoss]
    split_ifs with hf hd
    · simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := hf
      have va := subDn_le phl w g1 g3 g4
      have vb := le_addUp phh w g2 g3 g5
      have vb2 := le_subUp (addUp phh w) aTpL g5 (angOk_spec hA).2.2.1 g7
      rcases hs with ⟨-, hs⟩ | ⟨hlt, hs⟩
      · have hin : |argPt x - φ + ((0 : ℤ) : ℝ) * (2 * Real.pi)| ≤ val w := hP x hx hPx 0 hs
        simp only [Int.cast_zero, zero_mul, add_zero] at hin
        refine ⟨⟨subDn phl w, addUp phh w⟩, List.mem_singleton_self _, ?_, ?_⟩
        · show val (subDn phl w) ≤ argPt x
          linarith [(abs_le.1 hin).1, hφ.1]
        · show argPt x ≤ val (addUp phh w)
          linarith [(abs_le.1 hin).2, hφ.2]
      · -- the shifted interval ends below `-π`
        have hin : |argPt x - φ + ((1 : ℤ) : ℝ) * (2 * Real.pi)| ≤ val w := hP x hx hPx 1 hs
        simp only [Int.cast_one, one_mul] at hin
        obtain ⟨hpos1, hpos2⟩ := isPos_sound hd
        have hn := val_neg (subUp (addUp phh w) aTpL) g7
        have := subDn_le (neg (subUp (addUp phh w) aTpL)) aPiH hn.1 f2 hpos1
        rw [hn.2] at this
        linarith [(abs_le.1 hin).2, hφ.2, neg_pi_lt_argPt x]
    · simp only [Bool.and_eq_true] at hf
      obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := hf
      have va := subDn_le phl w g1 g3 g4
      have vb := le_addUp phh w g2 g3 g5
      have va2 := subDn_le (subDn phl w) aTpH g4 (angOk_spec hA).2.2.2.1 g6
      have vb2 := le_subUp (addUp phh w) aTpL g5 (angOk_spec hA).2.2.1 g7
      rcases hs with ⟨-, hs⟩ | ⟨-, hs⟩
      · have hin : |argPt x - φ + ((0 : ℤ) : ℝ) * (2 * Real.pi)| ≤ val w := hP x hx hPx 0 hs
        simp only [Int.cast_zero, zero_mul, add_zero] at hin
        refine ⟨⟨subDn phl w, addUp phh w⟩, by simp, ?_, ?_⟩
        · show val (subDn phl w) ≤ argPt x
          linarith [(abs_le.1 hin).1, hφ.1]
        · show argPt x ≤ val (addUp phh w)
          linarith [(abs_le.1 hin).2, hφ.2]
      · have hin : |argPt x - φ + ((1 : ℤ) : ℝ) * (2 * Real.pi)| ≤ val w := hP x hx hPx 1 hs
        simp only [Int.cast_one, one_mul] at hin
        refine ⟨⟨subDn (subDn phl w) aTpH, subUp (addUp phh w) aTpL⟩, by simp, ?_, ?_⟩
        · show val (subDn (subDn phl w) aTpH) ≤ argPt x
          linarith [(abs_le.1 hin).1, hφ.1]
        · show argPt x ≤ val (subUp (addUp phh w) aTpL)
          linarith [(abs_le.1 hin).2, hφ.2]
    · exact ⟨aiFull, List.mem_singleton_self _, mem_aiFull hA x⟩

/-! ## Sorted lists and sums over consecutive pairs -/

/-- `P` holds for every consecutive pair. -/
def PairAll {β : Type*} (P : β → β → Prop) : List β → Prop
  | a :: b :: rest => P a b ∧ PairAll P (b :: rest)
  | _ => True

/-- The sum of `g` over consecutive pairs. -/
def pairSum {β : Type*} (g : β → β → ℝ) : List β → ℝ
  | a :: b :: rest => g a b + pairSum g (b :: rest)
  | _ => 0

theorem pairSum_eq_sum {β : Type*} (g : β → β → ℝ) (d : β) :
    ∀ L : List β, pairSum g L =
      ∑ i ∈ Finset.range (L.length - 1), g (L.getD i d) (L.getD (i + 1) d)
  | [] => by simp [pairSum]
  | [a] => by simp [pairSum]
  | a :: b :: rest => by
    rw [pairSum, pairSum_eq_sum g d (b :: rest)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_cons, Nat.add_sub_cancel]
    ring

theorem PairAll_getD {β : Type*} {P : β → β → Prop} (d : β) :
    ∀ {L : List β}, PairAll P L → ∀ i < L.length - 1, P (L.getD i d) (L.getD (i + 1) d)
  | [], _, i, hi => by simp at hi
  | [a], _, i, hi => by simp at hi
  | a :: b :: rest, h, i, hi => by
    cases i with
    | zero => exact h.1
    | succ i =>
      have := PairAll_getD d h.2 i (by simp at hi ⊢; omega)
      simpa using this

theorem sortedChk_sound : ∀ {L : List α}, sortedChk L = true →
    PairAll (fun a b => val a ≤ val b) L ∧ ∀ a ∈ L, isFin a = true
  | [], _ => ⟨trivial, by simp⟩
  | [a], h => ⟨trivial, by simpa [sortedChk] using h⟩
  | a :: b :: rest, h => by
    simp only [sortedChk, Bool.and_eq_true] at h
    obtain ⟨f1, f2, v⟩ := leFin_sound h.1
    obtain ⟨h1, h2⟩ := sortedChk_sound h.2
    refine ⟨⟨v, h1⟩, ?_⟩
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact f1
    · exact h2 c (List.mem_cons.2 hc)

theorem PairAll_mono {β : Type*} {P Q : β → β → Prop} (hPQ : ∀ a b, P a b → Q a b) :
    ∀ {L : List β}, PairAll P L → PairAll Q L
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: rest, h => ⟨hPQ a b h.1, PairAll_mono hPQ h.2⟩

theorem pairSum_le {β : Type*} {g g' : β → β → ℝ} :
    ∀ {L : List β}, PairAll (fun a b => g a b ≤ g' a b) L → pairSum g L ≤ pairSum g' L
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | a :: b :: rest, h => by
    simp only [pairSum]
    exact add_le_add h.1 (pairSum_le h.2)

theorem pairSum_nonneg {β : Type*} {g : β → β → ℝ} :
    ∀ {L : List β}, PairAll (fun a b => 0 ≤ g a b) L → 0 ≤ pairSum g L
  | [], _ => le_rfl
  | [_], _ => le_rfl
  | a :: b :: rest, h => by
    simp only [pairSum]
    exact add_nonneg h.1 (pairSum_nonneg h.2)

end Gap2

end

end TSPConstantL2
