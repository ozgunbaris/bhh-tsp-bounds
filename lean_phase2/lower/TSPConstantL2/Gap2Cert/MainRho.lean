/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainBase
import TSPConstantL2.Gap2Cert.Subcell
import TSPCheckL2.Gap2.MainCell

/-!
# G12 (iv): the columns `D^±` (`rhoBounds`, `rhoMaxD` of `TSPCheckL2/Gap2/MainCell.lean`)

* `centre_spec`, `ctr_mem_centreBox`: the tiny box `centreBox R` contains the centre of `R`;
  `widths_encl`: the width rows enclose `bᵢ - aᵢ`.
* `rhoBounds_lo`, `rhoBounds_hi`: for a region `R` of a cell `B` on which `r₃ ≥ 0` and `r₂ ≥ 0`,
  the two ends of `rhoBounds L (baseJets L B).rho R` bound `∫_{[R]} ρ` (gradient and Peano rule
  with the jets of `MainBase`).
* `integral_rho_eq`: on a region inside the support (`0 ≤ s`, `s ≤ r₃` at the corner, `0 ≤ φ`,
  `φ ≤ π`) the density `rho` of `Limit/Gap2.lean` integrates as `rhoF` over any set between the
  open and the closed box.
* `rhoMaxD_sound`: the upper bound `vol · max ρ` of a region on which `r₂ ≤ 0` may occur.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace MainCell

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPCheckL2.Gap2.MainCell (T3 Jet Box baseJets centre centreBox widths rhoBounds rhoMaxD
  l12Bounds raise0 fourPi2 piI)
open TSPCheckL2.Gap2 (LevelC expNegIv)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Centre and widths -/

omit [DirArithModel α] in
/-- The clamp of `centre`: `x` when `lo ≤ x ≤ hi` is certified, else `lo`. -/
theorem clamp_cases (lo hi x : α) :
    (if le x lo = true then lo else if (le lo x && le x hi) = true then x else lo) = lo ∨
      ((if le x lo = true then lo else if (le lo x && le x hi) = true then x else lo) = x ∧
        le lo x = true ∧ le x hi = true) := by
  split_ifs with h1 h2
  · exact Or.inl rfl
  · simp only [Bool.and_eq_true] at h2
    exact Or.inr ⟨rfl, h2.1, h2.2⟩
  · exact Or.inl rfl

omit [DirArithModel α] in
theorem clamp_cases' (lo hi x : α) :
    (if le hi x = true then hi else if (le lo x && le x hi) = true then x else hi) = hi ∨
      ((if le hi x = true then hi else if (le lo x && le x hi) = true then x else hi) = x ∧
        le lo x = true ∧ le x hi = true) := by
  split_ifs with h1 h2
  · exact Or.inl rfl
  · simp only [Bool.and_eq_true] at h2
    exact Or.inr ⟨rfl, h2.1, h2.2⟩
  · exact Or.inl rfl

theorem centre_spec {lo hi : α} (fl : isFin lo = true) (fh : isFin hi = true)
    (hle : val lo ≤ val hi) :
    isFin (centre lo hi).1 = true ∧ isFin (centre lo hi).2 = true ∧
      val (centre lo hi).1 ≤ (val lo + val hi) / 2 ∧ (val lo + val hi) / 2 ≤ val (centre lo hi).2 ∧
      val lo ≤ val (centre lo hi).1 ∧ val (centre lo hi).2 ≤ val hi := by
  unfold centre
  dsimp only
  by_cases hc : (isNonneg (addDn lo hi) && isNonneg (ofDyadicDn 1 1 : α) && isFin (addUp lo hi) &&
      isFin (ofDyadicUp 1 1 : α) && isFin (mulDn (addDn lo hi) (ofDyadicDn 1 1 : α)) &&
      isFin (mulUp (addUp lo hi) (ofDyadicUp 1 1 : α))) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hs0, hh0⟩, fs1⟩, fh1⟩, fa0⟩, fb0⟩ := hc
    obtain ⟨fs0, vs0⟩ := isNonneg_sound hs0
    obtain ⟨fh0, vh0⟩ := isNonneg_sound hh0
    have k1 := addDn_le lo hi fl fh fs0
    have k2 := le_addUp lo hi fl fh fs1
    have k3 := ofDyadicDn_le (α := α) 1 1 fh0
    have k4 := le_ofDyadicUp (α := α) 1 1 fh1
    norm_num at k3 k4
    have ka : val (mulDn (addDn lo hi) (ofDyadicDn 1 1 : α)) ≤ (val lo + val hi) / 2 :=
      (mulDn_le _ _ fs0 fh0 fa0).trans (by nlinarith)
    have kb : (val lo + val hi) / 2 ≤ val (mulUp (addUp lo hi) (ofDyadicUp 1 1 : α)) :=
      le_trans (by nlinarith) (le_mulUp _ _ fs1 fh1 fb0)
    rcases clamp_cases lo hi (mulDn (addDn lo hi) (ofDyadicDn 1 1 : α)) with ea | ⟨ea, la1, la2⟩ <;>
    rcases clamp_cases' lo hi (mulUp (addUp lo hi) (ofDyadicUp 1 1 : α)) with eb | ⟨eb, lb1, lb2⟩ <;>
    rw [ea, eb]
    · exact ⟨fl, fh, by linarith, by linarith, le_rfl, le_rfl⟩
    · exact ⟨fl, fb0, by linarith, kb, le_rfl, le_sound _ _ fb0 fh lb2⟩
    · exact ⟨fa0, fh, ka, by linarith, le_sound _ _ fl fa0 la1, le_rfl⟩
    · exact ⟨fa0, fb0, ka, kb, le_sound _ _ fl fa0 la1, le_sound _ _ fb0 fh lb2⟩
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.not_false, ↓reduceIte]
    exact ⟨fl, fh, by linarith, by linarith, le_rfl, le_rfl⟩

theorem centreBox_ok {R : Box α} (hR : BoxOK R) : BoxOK (centreBox R) ∧
    ctr (boxLo R) (boxHi R) ∈ cbox (boxLo (centreBox R)) (boxHi (centreBox R)) ∧
    SubBox (boxLo R) (boxHi R) (boxLo (centreBox R)) (boxHi (centreBox R)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := centre_spec hR.f0 hR.f1 (hR.le 0)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := centre_spec hR.f2 hR.f3 (hR.le 1)
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := centre_spec hR.f4 hR.f5 (hR.le 2)
  have hm : ctr (boxLo R) (boxHi R) ∈ cbox (boxLo (centreBox R)) (boxHi (centreBox R)) := by
    rw [mem_cbox_iff]
    intro i; rw [crd_ctr]
    fin_cases i
    · exact ⟨a3, a4⟩
    · exact ⟨b3, b4⟩
    · exact ⟨c3, c4⟩
  refine ⟨⟨a1, a2, b1, b2, c1, c2, fun i => ?_⟩, hm, fun i => ?_⟩
  · have := (mem_cbox_iff.1 hm) i
    exact this.1.trans this.2
  · fin_cases i
    · exact ⟨a5, a6⟩
    · exact ⟨b5, b6⟩
    · exact ⟨c5, c6⟩

theorem widths_encl {R : Box α} (hR : BoxOK R) (i : Fin 3) :
    Encl ((widths R).get i) (boxHi R i - boxLo R i) := by
  have h := hR.le i
  fin_cases i
  · exact raise0_encl ((Encl.point R.r3hi).sub (Encl.point R.r3lo)) (sub_nonneg.2 h)
  · exact raise0_encl ((Encl.point R.shi).sub (Encl.point R.slo)) (sub_nonneg.2 h)
  · exact raise0_encl ((Encl.point R.phhi).sub (Encl.point R.phlo)) (sub_nonneg.2 h)

/-! ## `D^±` from the jet of `ρ` -/

/-- Hypotheses on a region `R` of a cell `B` for the `ρ` bounds. -/
structure RhoRegion (B R : Box α) : Prop where
  okB : BoxOK B
  okR : BoxOK R
  sub : SubBox (boxLo B) (boxHi B) (boxLo R) (boxHi R)
  lt : ∀ i, boxLo R i < boxHi R i
  pos : ∀ q ∈ cbox (boxLo B) (boxHi B), 0 ≤ crd q 0 ∧ crd q 1 ≤ crd q 0

theorem rhoBounds_args {L : LevelC α} {B R : Box α} (h : RhoRegion B R) :
    Encl (baseJets L (centreBox R)).rho.v (rhoF (ctr (boxLo R) (boxHi R))) ∧
      JSem2 (baseJets L B).rho rhoF (boxLo R) (boxHi R) := by
  obtain ⟨hc, hm, -⟩ := centreBox_ok h.okR
  have hJ := rho0J_sem2 (centreBox R) hc
  have hpos := h.pos _ (cbox_mono h.sub (ctr_mem_cbox h.okR.le))
  refine ⟨?_, (rhoJ_sem2 L B h.okB h.pos).mono h.sub⟩
  rw [baseJets_rho]
  refine raise0_encl (hJ.1 _ hm) ?_
  unfold rhoF gaussF
  have : 0 ≤ (crd (ctr (boxLo R) (boxHi R)) 0 - crd (ctr (boxLo R) (boxHi R)) 1) ^ 3 :=
    pow_nonneg (by linarith [hpos.2]) 3
  have := hpos.1
  positivity

/-- **`D⁻`**: the lower end of `rhoBounds`. -/
theorem rhoBounds_lo {L : LevelC α} {B R : Box α} (h : RhoRegion B R)
    (hf : (rhoBounds L (baseJets L B).rho R).1.2 = true) :
    val (rhoBounds L (baseJets L B).rho R).1.1 ≤ ∫ q in cbox (boxLo R) (boxHi R), rhoF q := by
  obtain ⟨hc, hJ⟩ := rhoBounds_args (L := L) h
  exact l12Bounds_lo (fun i => (h.lt i).le) hc (widths_encl h.okR) (hJ.sem1 h.lt).2
    (fun _ => ⟨h.lt, hJ.line2⟩) hf

/-- **`D⁺`**: the upper end of `rhoBounds`. -/
theorem rhoBounds_hi {L : LevelC α} {B R : Box α} (h : RhoRegion B R)
    (hf : (rhoBounds L (baseJets L B).rho R).2.2 = true) :
    ∫ q in cbox (boxLo R) (boxHi R), rhoF q ≤ val (rhoBounds L (baseJets L B).rho R).2.1 := by
  obtain ⟨hc, hJ⟩ := rhoBounds_args (L := L) h
  exact l12Bounds_hi (fun i => (h.lt i).le) hc (widths_encl h.okR) (hJ.sem1 h.lt).2
    (fun _ => ⟨h.lt, hJ.line2⟩) hf

/-! ## The density of `Limit/Gap2.lean` -/

/-- A region inside the support of `ρ`. -/
structure InSupp (R : Box α) : Prop where
  s0 : 0 ≤ val R.slo
  sr : val R.shi ≤ val R.r3lo
  p0 : 0 ≤ val R.phlo
  ppi : val R.phhi ≤ Real.pi

theorem rho_eq_rhoF {R : Box α} (h : InSupp R) {q : P3} (hq : q ∈ obox (boxLo R) (boxHi R)) :
    rho q.1 q.2.1 q.2.2 = rhoF q := by
  rw [mem_obox_iff] at hq
  have h0 := hq 0
  have h1 := hq 1
  have h2 := hq 2
  have c : 0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < Real.pi := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt h.s0 h1.1
    · exact h1.2.trans_le (h.sr.trans h0.1.le)
    · exact lt_of_le_of_lt h.p0 h2.1
    · exact h2.2.trans_le h.ppi
  unfold rho rhoF gaussF
  rw [if_pos c]
  rfl

/-- **`∫_C ρ = ∫_{[R]} ρF`** for a region inside the support. -/
theorem integral_rho_eq {R : Box α} (h : InSupp R) {C : Set P3}
    (h1 : obox (boxLo R) (boxHi R) ⊆ C) (h2 : C ⊆ cbox (boxLo R) (boxHi R)) :
    ∫ q in C, rho q.1 q.2.1 q.2.2 = ∫ q in cbox (boxLo R) (boxHi R), rhoF q := by
  rw [setIntegral_eq_cbox h1 h2, ← setIntegral_obox_eq_cbox, ← setIntegral_obox_eq_cbox]
  exact setIntegral_congr_fun (measurableSet_obox _ _) fun q hq => rho_eq_rhoF h hq

/-! ## `rhoMaxD` -/

theorem integrableOn_rho_cbox {a b : Fin 3 → ℝ} {M : ℝ}
    (hb : ∀ q ∈ cbox a b, rho q.1 q.2.1 q.2.2 ≤ M) :
    IntegrableOn (fun q : P3 => rho q.1 q.2.1 q.2.2) (cbox a b) := by
  refine Measure.integrableOn_of_bounded (M := M) (isCompact_cbox a b).measure_lt_top.ne
    measurable_rho.aestronglyMeasurable ?_
  refine (ae_restrict_iff' (measurableSet_cbox a b)).2 (Filter.Eventually.of_forall fun q hq => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rho_nonneg _ _ _)]
  exact hb q hq

/-- **`D⁺` when `r₂ ≤ 0` may occur.** -/
theorem rhoMaxD_sound {R : Box α} (hR : BoxOK R) (h0 : 0 ≤ val R.r3lo) {C : Set P3}
    (h1 : obox (boxLo R) (boxHi R) ⊆ C) (h2 : C ⊆ cbox (boxLo R) (boxHi R))
    (hf : (rhoMaxD R).2 = true) :
    ∫ q in C, rho q.1 q.2.1 q.2.2 ≤ val (rhoMaxD R).1 := by
  rw [setIntegral_eq_cbox h1 h2]
  have hle : ∀ i, boxLo R i ≤ boxHi R i := hR.le
  have hq0 := le_subUp R.r3hi R.slo hR.f1 hR.f2
  unfold rhoMaxD at hf ⊢
  dsimp only at hf ⊢
  by_cases hz : leFin (subUp R.r3hi R.slo) zeroDn = true
  · simp only [hz, ↓reduceIte] at hf ⊢
    -- no point of the support in the box
    obtain ⟨-, fz, k⟩ := leFin_sound hz
    have kz := val_zeroDn_le fz
    have e : ∀ q ∈ cbox (boxLo R) (boxHi R), rho q.1 q.2.1 q.2.2 = 0 := by
      intro q hq
      rw [mem_cbox_iff] at hq
      have a0 := (hq 0).2
      have a1 := (hq 1).1
      have kq := hq0 (leFin_sound hz).1
      unfold rho
      rw [if_neg]
      rintro ⟨-, hs, -, -⟩
      have : crd q 0 ≤ val R.r3hi := a0
      have : val R.slo ≤ crd q 1 := a1
      simp only [crd] at *
      linarith
    rw [setIntegral_congr_fun (measurableSet_cbox _ _) e, integral_zero]
    exact (isNonneg_sound hf).2
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    have kq0 : ∀ qq : α, (if isNonneg (subUp R.r3hi R.slo) = true then subUp R.r3hi R.slo
        else if leFin (subUp R.r3hi R.slo) zeroUp = true then zeroUp else subUp R.r3hi R.slo) = qq →
        isFin (subUp R.r3hi R.slo) = true → val R.r3hi - val R.slo ≤ val qq := by
      intro qq hd fq0
      have k := hq0 fq0
      rw [← hd]
      split_ifs with c1 c2
      · exact k
      · exact k.trans (leFin_sound c2).2.2
      · exact k
    generalize hqdef : (if isNonneg (subUp R.r3hi R.slo) = true then subUp R.r3hi R.slo
      else if leFin (subUp R.r3hi R.slo) zeroUp = true then zeroUp else subUp R.r3hi R.slo) = qq
      at hf ⊢
    simp only [Bool.and_eq_true] at hf
    obtain ⟨⟨⟨hU, hm⟩, fq0⟩, hqn⟩ := hf
    obtain ⟨fqq, vqq⟩ := isNonneg_sound hqn
    have kq := kq0 qq hqdef fq0
    set Mv := 4 * Real.pi ^ 2 * (val qq ^ 3 * val R.r3hi * gaussF (val R.r3lo)) with hMv
    have em : Encl (fourPi2.mul ((((Ival.point qq).npow 3).mul (Ival.point R.r3hi)).mul
        (expNegIv (piI.mul (Ival.point R.r3lo).sqr)))) Mv := by
      refine (fourPi2_encl.mul ((((Encl.point qq).npow 3).mul (Encl.point R.r3hi)).mul
        (expNegIv_encl (piI_encl.mul (Encl.point R.r3lo).sqr) (by positivity)))).congr ?_
      rw [hMv]; unfold gaussF; ring
    obtain ⟨-, -, -, mh⟩ := em hm
    have hr3 : 0 ≤ val R.r3hi := h0.trans (hle 0)
    have hM0 : 0 ≤ Mv := by
      rw [hMv]
      have : 0 ≤ gaussF (val R.r3lo) := (Real.exp_pos _).le
      have : 0 ≤ val qq ^ 3 * val R.r3hi * gaussF (val R.r3lo) :=
        mul_nonneg (mul_nonneg (pow_nonneg vqq 3) hr3) this
      positivity
    have hb : ∀ q ∈ cbox (boxLo R) (boxHi R), rho q.1 q.2.1 q.2.2 ≤ Mv := by
      intro q hq
      rw [mem_cbox_iff] at hq
      have a0 := hq 0
      have a1 := hq 1
      unfold rho
      split_ifs with hs
      · obtain ⟨-, hsr, -, -⟩ := hs
        have r3lo : val R.r3lo ≤ q.1 := a0.1
        have r3hi : q.1 ≤ val R.r3hi := a0.2
        have slo : val R.slo ≤ q.2.1 := a1.1
        have hr2 : 0 ≤ q.1 - q.2.1 := by linarith
        have hr2' : q.1 - q.2.1 ≤ val qq := by linarith
        have hg : Real.exp (-(Real.pi * q.1 ^ 2)) ≤ gaussF (val R.r3lo) := by
          unfold gaussF
          apply Real.exp_le_exp.2
          have : val R.r3lo ^ 2 ≤ q.1 ^ 2 := by nlinarith
          nlinarith [Real.pi_pos]
        rw [hMv]
        have p3 : (q.1 - q.2.1) ^ 3 ≤ val qq ^ 3 := pow_le_pow_left₀ hr2 hr2' 3
        have hq1 : 0 ≤ q.1 := h0.trans r3lo
        have e1 : 0 ≤ Real.exp (-(Real.pi * q.1 ^ 2)) := (Real.exp_pos _).le
        have k1 : q.1 * (q.1 - q.2.1) ^ 3 ≤ val R.r3hi * val qq ^ 3 :=
          mul_le_mul r3hi p3 (pow_nonneg hr2 3) hr3
        have k2 : q.1 * (q.1 - q.2.1) ^ 3 * Real.exp (-(Real.pi * q.1 ^ 2)) ≤
            val R.r3hi * val qq ^ 3 * gaussF (val R.r3lo) :=
          mul_le_mul k1 hg e1 (mul_nonneg hr3 (pow_nonneg vqq 3))
        have hp : 0 ≤ 4 * Real.pi ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left k2 hp]
      · exact hM0
    have hint := integrableOn_rho_cbox hb
    have hI : ∫ q in cbox (boxLo R) (boxHi R), rho q.1 q.2.1 q.2.2 ≤
        ∫ q in cbox (boxLo R) (boxHi R), Mv :=
      setIntegral_mono_on hint (continuousOn_const.integrableOn_compact (isCompact_cbox _ _))
        (measurableSet_cbox _ _) hb
    rw [integral_cbox_const hle] at hI
    have eV := ((vol_encl (widths_encl hR)).mul (Encl.point _)) hU
    obtain ⟨-, -, -, uh⟩ := eV
    have hv := vol_nonneg' hle
    exact hI.trans ((mul_le_mul_of_nonneg_left mh hv).trans uh)

end MainCell

end

end Gap2

end TSPConstantL2
