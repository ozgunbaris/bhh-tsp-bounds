/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TailSound
import TSPCheckL2.Gap2.Bonus

/-!
# Soundness of the bonus tables (`bonusBin` of `TSPCheckL2/Gap2/Bonus.lean`)

**`bonusBin_sound`**: if `bonusOk` and the flag of the bin hold, then every configuration
`(r₃, s, φ)` of the box with `φ` in the bin, `0 ≤ φ ≤ π`, has `l_ab ≤ Ψ_ab` (the hypothesis
`Psm ≤ Ψ` of `TabC.Valid`).
-/

open MeasureTheory Set

namespace TSPConstantL2

noncomputable section

namespace Gap2

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel TSPConstant.Elem
open TSPCheckL2.Gap2 (LevelC Box AffIv gboxIv GboxRes haMinus Hw AI hwS famQ3 famQ2 famRB3 famRB2
  bonP bonRG bonusP bonusX bonW bonA BQ bq BArcs Acc4 bconst bAdd bPiece bSweep bacc0 bSweepL BStep
  bFac bStep bSteps bBinStep bAddF bStart bonusOk bonusBin areaLo inside sortedChk angOk aPiL arc0S
  arcSure ends sortA pgeLo boxOk)
open TSPCheck.Elem (withFlag zLo cUp cDn piHi chk)
open BHHBounds (Pt euclidDist)
open TSPConstantL2.Overlap (argPt)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Geometry -/

/-- `γ(ρ) ≤ max(γ(a), γ(b))` for `ρ ∈ [a, b]`, `a > 0`. -/
theorem gam_le_max {ρ a b r R : ℝ} (ha : 0 < a) (h1 : a ≤ ρ) (h2 : ρ ≤ b) (hr : 0 < r) :
    gam ρ r R ≤ max (gam a r R) (gam b r R) := by
  unfold gam
  have hρ : 0 < ρ := ha.trans_le h1
  have hb : 0 < b := hρ.trans_le h2
  rcases le_or_gt (r ^ 2 - R ^ 2) (ρ * b) with hK | hK
  · apply le_max_of_le_right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_nonneg (mul_nonneg hr.le (sub_nonneg.2 h2)) (sub_nonneg.2 hK)
    nlinarith
  · apply le_max_of_le_left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hK' : ρ * a ≤ r ^ 2 - R ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left (h1.trans h2) hρ.le]
    have := mul_nonneg (mul_nonneg hr.le (sub_nonneg.2 h1)) (sub_nonneg.2 hK')
    nlinarith

/-- The affine forms of the bonus families at `ρ = a`. -/
def bBox (κ c t a : ℝ) : Fam → AffBox
  | .R3 => ⟨a, 0, 0, 0, 1, 0, a / κ, -(1 / κ), 0⟩
  | .G3 => ⟨a, 0, 0, 0, 1, 0, (a - c - t) / κ, -1, 0⟩
  | .B3 => ⟨a, 0, 0, 0, 1, 0, (-c - t) / κ, 1 / κ - 1, 0⟩
  | .R2 => ⟨a, 0, 0, 0, 1, -1, a / κ, -(1 / κ), 1 / κ⟩
  | .G2 => ⟨a, 0, 0, 0, 1, -1, (a - c - t) / κ, -1, 0⟩
  | .B2 => ⟨a, 0, 0, 0, 1, -1, (-c - t) / κ, 1 / κ - 1, -(1 / κ)⟩

theorem bBox_G (κ c t a r3 s : ℝ) (F : Fam) :
    (bBox κ c t a F).G r3 s = gam a (famR r3 s F) (famRad κ c t r3 s a F) ∧
      (bBox κ c t a F).RR r3 s = famRad κ c t r3 s a F := by
  constructor
  · cases F <;> simp only [bBox, AffBox.G, AffBox.rho, AffBox.rr, AffBox.RR, famR, famRad, wR] <;>
      congr 1 <;> ring
  · cases F <;> simp only [bBox, AffBox.RR, famRad, wR] <;> ring

/-- The interval forms of the bonus families at `ρ = a`. -/
def bIv (L : LevelC α) (a : α) : Fam → AffIv α × AffIv α × AffIv α
  | .R3 => (bonP a, famQ3, ⟨(Ival.point a).mul L.ik, L.ik.neg, Ival.ofInt 0⟩)
  | .G3 => (bonP a, famQ3, bonRG L a)
  | .B3 => (bonP a, famQ3, famRB3 L)
  | .R2 => (bonP a, famQ2, ⟨(Ival.point a).mul L.ik, L.ik.neg, L.ik⟩)
  | .G2 => (bonP a, famQ2, bonRG L a)
  | .B2 => (bonP a, famQ2, famRB2 L)

variable {L : LevelC α} {B : Box α} {κ c t r3 s φ : ℝ}

theorem bIv_encl (hL : LevelValid L κ c t) (a : α) (F : Fam) :
    BoxEncl (bIv L a F).1 (bIv L a F).2.1 (bIv L a F).2.2 (bBox κ c t (val a) F) := by
  have hP : AffEncl (bonP a) (val a) 0 0 :=
    ⟨Encl.point a, encl_int 0 (by simp), encl_int 0 (by simp)⟩
  have hQ3 : AffEncl (famQ3 : AffIv α) 0 1 0 :=
    ⟨encl_int 0 (by simp), encl_int 1 (by simp), encl_int 0 (by simp)⟩
  have hQ2 : AffEncl (famQ2 : AffIv α) 0 1 (-1) :=
    ⟨encl_int 0 (by simp), encl_int 1 (by simp), encl_int (-1) (by simp)⟩
  have hU : Encl ((Ival.point a).mul L.ik) (val a / κ) :=
    ((Encl.point a).mul hL.1).congr (by ring)
  have hG : Encl (((Ival.point a).add L.ct).mul L.ik) ((val a - c - t) / κ) :=
    (((Encl.point a).add hL.2.2.1).mul hL.1).congr (by ring)
  cases F
  · exact ⟨hP, hQ3, hU, hL.1.neg, encl_int 0 (by simp [bBox])⟩
  · exact ⟨hP, hQ3, hG, encl_int (-1) (by simp [bBox]), encl_int 0 (by simp [bBox])⟩
  · exact ⟨hP, hQ3, hL.2.2.2, hL.2.1, encl_int 0 (by simp [bBox])⟩
  · exact ⟨hP, hQ2, hU, hL.1.neg, hL.1⟩
  · exact ⟨hP, hQ2, hG, encl_int (-1) (by simp [bBox]), encl_int 0 (by simp [bBox])⟩
  · exact ⟨hP, hQ2, hL.2.2.2, hL.2.1, hL.1.neg⟩

/-- **Sure arc of `p_i ∈ B(p₁', w₁)`** for the point `p₁'` of radius `a` on the ray of `x`. -/
theorem bonusG_sound (hL : LevelValid L κ c t) (hB : InBox B r3 s) {a : α} (ha : 0 < val a)
    (F : Fam) (ρa ρb : ℝ) :
    SureAng (hwS (gboxIv (bIv L a F).1 (bIv L a F).2.1 (bIv L a F).2.2 B.r3lo B.r3hi B.slo B.shi))
      (fun x => famMem κ c t r3 s φ F (ray (eθ (argPt x)) (val a))) (famAng φ F) ρa ρb := by
  intro x _ k hin
  unfold hwS at hin
  split_ifs at hin with hok
  · obtain ⟨-, fg, -, hb⟩ := gboxIv_sound (bIv_encl hL a F) hok
    obtain ⟨-, h2, h3⟩ := hb r3 hB.mr3 s hB.ms
    obtain ⟨e1, e2⟩ := bBox_G κ c t (val a) r3 s F
    rw [e1] at h2
    rw [e2] at h3
    obtain ⟨hS, hR⟩ := haMinus_sound fg h2 h3
    have hR0 := hR (fun he => by rw [he] at hin; exact hin)
    show famMem κ c t r3 s φ F (ray (eθ (argPt x)) (val a))
    rw [mem_fam_iff F ha hB.r3pos.le hB.r2pos.le]
    exact ray_mem_of_sure k ha (famR_pos hB.r3pos hB.r2pos F) hR0 hS hin
  · exact absurd hin id

/-- **Sure arc of `p₁ ∈ B₃, B₂`** over the step `a < |x| ≤ b` (the radius does not depend on `|x|`). -/
theorem bonusX_sound (hB : InBox B r3 s) {a b : α} (ha : 0 < val a) (F : Fam)
    (hRF : ∀ ρ ρ', famRad κ c t r3 s ρ F = famRad κ c t r3 s ρ' F) {Q R : AffIv α}
    (hEa : BoxEncl (bonP a) Q R (bBox κ c t (val a) F))
    (hEb : BoxEncl (bonP b) Q R (bBox κ c t (val b) F)) {ρa ρb : ℝ} (hρa : val a ≤ ρa)
    (hρb : ρb ≤ val b) :
    SureAng (bonusX B a b Q R) (famMem κ c t r3 s φ F) (famAng φ F) ρa ρb := by
  intro x hx k hin
  have hρ1 : val a ≤ nrm x := le_trans hρa hx.1.le
  have hρ2 : nrm x ≤ val b := le_trans hx.2 hρb
  have hρ0 : 0 < nrm x := lt_of_lt_of_le ha hρ1
  have hRe : famRad κ c t r3 s (nrm x) F = famRad κ c t r3 s (val a) F := hRF _ _
  have hRe' : famRad κ c t r3 s (val b) F = famRad κ c t r3 s (val a) F := hRF _ _
  have hmax := gam_le_max (R := famRad κ c t r3 s (val a) F) ha hρ1 hρ2
    (famR_pos hB.r3pos hB.r2pos F)
  -- the arc at `x` from a bound `G ≥ γ_max(a), γ_max(b)`
  have key : ∀ {G Rm : α}, isFin G = true →
      gam (val a) (famR r3 s F) (famRad κ c t r3 s (val a) F) ≤ val G →
      gam (val b) (famR r3 s F) (famRad κ c t r3 s (val a) F) ≤ val G →
      val Rm ≤ famRad κ c t r3 s (val a) F →
      InHw (haMinus G Rm) (argPt x - famAng φ F + k * (2 * Real.pi)) →
      famMem κ c t r3 s φ F x := by
    intro G Rm fG hGa hGb hRm hin'
    have hg : gam (nrm x) (famR r3 s F) (famRad κ c t r3 s (nrm x) F) ≤ val G := by
      rw [hRe]; exact hmax.trans (max_le hGa hGb)
    obtain ⟨hS, hR⟩ := haMinus_sound (R := famRad κ c t r3 s (nrm x) F) fG hg (by rw [hRe]; exact hRm)
    have hR0 := hR (fun he => by rw [he] at hin'; exact hin')
    rw [x_eq_ray x, mem_fam_iff F hρ0 hB.r3pos.le hB.r2pos.le]
    exact ray_mem_of_sure k hρ0 (famR_pos hB.r3pos hB.r2pos F) hR0 hS hin'
  unfold bonusX at hin
  simp only at hin
  split_ifs at hin with hok h1 h2
  · simp only [Bool.and_eq_true] at hok
    obtain ⟨-, fa, -, hba⟩ := gboxIv_sound hEa hok.1
    obtain ⟨-, fb, -, hbb⟩ := gboxIv_sound hEb hok.2
    obtain ⟨-, ga2, ga3⟩ := hba r3 hB.mr3 s hB.ms
    obtain ⟨-, gb2, -⟩ := hbb r3 hB.mr3 s hB.ms
    obtain ⟨ea1, ea2⟩ := bBox_G κ c t (val a) r3 s F
    obtain ⟨eb1, -⟩ := bBox_G κ c t (val b) r3 s F
    rw [ea1] at ga2; rw [ea2] at ga3; rw [eb1, hRe'] at gb2
    exact key fb (ga2.trans (leFin_sound h1).2.2) gb2 ga3 hin
  · simp only [Bool.and_eq_true] at hok
    obtain ⟨-, fa, -, hba⟩ := gboxIv_sound hEa hok.1
    obtain ⟨-, fb, -, hbb⟩ := gboxIv_sound hEb hok.2
    obtain ⟨-, ga2, ga3⟩ := hba r3 hB.mr3 s hB.ms
    obtain ⟨-, gb2, -⟩ := hbb r3 hB.mr3 s hB.ms
    obtain ⟨ea1, ea2⟩ := bBox_G κ c t (val a) r3 s F
    obtain ⟨eb1, -⟩ := bBox_G κ c t (val b) r3 s F
    rw [ea1] at ga2; rw [ea2] at ga3; rw [eb1, hRe'] at gb2
    exact key fa ga2 (gb2.trans (leFin_sound h2).2.2) ga3 hin
  · exact absurd hin id
  · exact absurd hin id

/-! ## The Poisson data of a step -/

/-- `A_x` decreases in `r₃` at a fixed point. -/
theorem Ax_anti_r3 {r3' : ℝ} (h0 : 0 ≤ r3) (h : r3 ≤ r3') (x : Pt) :
    Ax κ c t (pt3 r3') x ≤ Ax κ c t (pt3 r3) x := by
  unfold Ax
  have e1 := nrm_pt3' h0
  have e2 := nrm_pt3' (h0.trans h)
  refine area_le_area ?_ (ne_top_of_le_ne_top (volume_gdisk_ne_top _ _ _ _ _)
    (measure_mono diff_subset))
  rintro q ⟨hq1, hq2⟩
  refine ⟨?_, ?_⟩
  · have h1' : euclidDist q x ≤ wR κ c t (nrm x) (nrm (pt3 r3')) := hq1
    show euclidDist q x ≤ wR κ c t (nrm x) (nrm (pt3 r3))
    rw [e1]; rw [e2] at h1'; unfold wR at h1' ⊢; linarith
  · intro hq; apply hq2
    have h3 : euclidDist q (0, 0) ≤ nrm (pt3 r3) := hq
    show euclidDist q (0, 0) ≤ nrm (pt3 r3')
    rw [e2]; rw [e1] at h3; linarith

/-- The Poisson data of a bonus step at the radius `a`. -/
structure BQOK (Q : BQ α) (κ c t r3 a : ℝ) : Prop where
  p : ∀ (k : ℕ) (x : Pt), nrm x = a → Lo (Q.at k) (Sf (min k 3) (Ax κ c t (pt3 r3) x))
  ko : ∀ x : Pt, nrm x = a → Q.ko ≤ bit (gdisk κ c t r3 x) (0, 0)

theorem nrm_origin : nrm ((0, 0) : Pt) = 0 := by simp [nrm, BHHBounds.euclidDist, BHHBounds.sqDist]

theorem bq_ok (hL : LevelValid L κ c t) (hB : InBox B r3 s) {a : α} (ha : 0 < val a) :
    BQOK (bq L B a) κ c t r3 (val a) := by
  have hr3hi : 0 ≤ val B.r3hi := by linarith [hB.mr3.2, hB.r3pos]
  have hw : Encl (bonW L B a) (Overlap.gR κ c t (val B.r3hi) (val a)) :=
    ((((Encl.point a).add hL.2.2.1).mul hL.1).sub (Encl.point B.r3hi)).congr
      (by unfold Overlap.gR; ring)
  constructor
  · intro k x hx
    have e : Ax κ c t (pt3 (val B.r3hi)) x = Real.pi * max (Overlap.gR κ c t (val B.r3hi) (val a)) 0 ^ 2 -
        lens (max (Overlap.gR κ c t (val B.r3hi) (val a)) 0) (val B.r3hi) (val a) := by
      rw [Ax_eq_Aform, nrm_pt3' hr3hi, hx, Aform_eq,
        show val B.r3hi + (val a - val B.r3hi) = val a by ring]
    have hlo : Lo (TSPCheckL2.Gap2.AF.diffLoF ((bonW L B a).lo, (bonW L B a).ok) (B.r3hi, isFin B.r3hi)
        (a, isFin a)) (Ax κ c t (pt3 (val B.r3hi)) x) := by
      rw [e, AF.diffLoF_eq]
      exact Lens.diffLo_sound ((lo_of_encl hw).mono (le_max_left _ _)) (hi_chk _) (lo_chk a)
        (le_max_right _ _)
    have hA := hlo.mono (Ax_anti_r3 (c := c) (t := t) hB.r3pos.le hB.mr3.2 x)
    have hAx0 := Ax_nonneg κ c t (pt3 r3) x
    have hP : ∀ j, Lo (withFlag (bonA L B a).2 (pgeLo (bonA L B a).1 j))
        (Sf j (Ax κ c t (pt3 r3) x)) := fun j =>
      lo_withFlag_of _ fun hf => pgeLo_sound (areaLo_nonneg hf).2 j (areaLo_spec hAx0 hA hf).2.2
    rcases k with _ | _ | _ | k
    · rw [show min 0 3 = 0 from rfl]; exact hP 0
    · rw [show min 1 3 = 1 from rfl]; exact hP 1
    · rw [show min 2 3 = 2 from rfl]; exact hP 2
    · rw [show min (k + 3) 3 = 3 by omega]; exact hP 3
  · intro x hx
    show (((bonW L B a).sub (Ival.point a)).certNonneg).toNat ≤ _
    cases hko : ((bonW L B a).sub (Ival.point a)).certNonneg
    · simp
    · have h0 := Encl.nonneg_of_certNonneg (hw.sub (Encl.point a)) hko
      have hm : ((0, 0) : Pt) ∈ gdisk κ c t r3 x := by
        apply mem_gdisk_of_norm_add_le
        rw [nrm_origin, hx]
        unfold wR
        unfold Overlap.gR at h0
        linarith [hB.mr3.2]
      simpa using one_le_bit hm

/-! ## One piece -/

/-- The arc lists of a bonus step `ρ_a < |x| ≤ ρ_b` (`ρ_a = a`) and bin. -/
structure BArcsOK (X : BArcs α) (κ c t r3 s φ ρa ρb : ℝ) : Prop where
  sP3 : SureL X.sP3 (fun x => famMem κ c t r3 s φ .G3 (ray (eθ (argPt x)) ρa)) ρa ρb
  sP2 : SureL X.sP2 (fun x => famMem κ c t r3 s φ .G2 (ray (eθ (argPt x)) ρa)) ρa ρb
  sX3 : SureL X.sX3 (famMem κ c t r3 s φ .B3) ρa ρb
  sX2 : SureL X.sX2 (famMem κ c t r3 s φ .B2) ρa ρb

/-- The integrand of `Ψ_ab`. -/
def fPsi (κ c t r3 s φ : ℝ) (a b : Bool) (x : Pt) : ℝ :=
  PE1 κ c t x (pt2 r3 s φ) (pt3 r3) *
    patInd (gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ)) (gdisk κ c t (nrm (pt3 r3)) (pt3 r3)) a b x

theorem fPsi_nonneg (a b : Bool) (x : Pt) : 0 ≤ fPsi κ c t r3 s φ a b x :=
  mul_nonneg (PE1_nonneg _ _ _ _ _ _) (patInd_nonneg _ _ _ _ _)

/-- The real constant of a piece (`0` if it does not count). -/
def cB (Q : BQ α) (X : BArcs α) (a b : Bool) (p q : α) : ℝ :=
  if (bconst Q X a b p q).2 then val (bconst Q X a b p q).1 else 0

theorem cB_nonneg (Q : BQ α) (X : BArcs α) (a b : Bool) (p q : α) : 0 ≤ cB Q X a b p q := by
  unfold cB
  split_ifs with h
  · simp only [bconst, Bool.and_eq_true] at h
    exact (isNonneg_sound h.2).2
  · exact le_rfl

theorem cB_dom {Q : BQ α} {X : BArcs α} {a b : Bool} {p q : α} (h : 0 < cB Q X a b p q) :
    leFin (neg aPiL) p = true ∧ leFin q aPiL = true := by
  unfold cB at h
  split_ifs at h with hf
  · simp only [bconst, Bool.and_eq_true] at hf
    exact ⟨hf.1.1.1.1.1, hf.1.1.1.1.2⟩
  · exact absurd h (lt_irrefl 0)

theorem patInd_one {B2 B3 : Set Pt} {a b : Bool} {x : Pt} (h2 : a = true → x ∈ B2)
    (h3 : b = true → x ∈ B3) : patInd B2 B3 a b x = 1 := by
  unfold patInd
  rw [Set.indicator_of_mem]
  · rfl
  · refine ⟨?_, ?_⟩
    · cases a
      · simp
      · simpa using h2 rfl
    · cases b
      · simp
      · simpa using h3 rfl

/-- **One piece**: the constant is at most `P(E₁ | F) 1{x ∈ X_ab}` on the open piece. -/
theorem piece_bonus (hK : KapOk κ) (hB : InBox B r3 s) {Q : BQ α} {X : BArcs α} {ρa ρb : ℝ}
    (hQ : BQOK Q κ c t r3 ρa) (hX : BArcsOK X κ c t r3 s φ ρa ρb) (hρa : 0 < ρa) (a b : Bool)
    {p q : α} {x : Pt} (hx : ρa < nrm x) (hxb : nrm x ≤ ρb) (h1 : val p < argPt x)
    (h2 : argPt x < val q) : cB Q X a b p q ≤ fPsi κ c t r3 s φ a b x := by
  unfold cB
  split_ifs with hf
  swap
  · exact fPsi_nonneg a b x
  have hf' := hf
  simp only [bconst, Bool.and_eq_true] at hf'
  obtain ⟨⟨⟨⟨⟨-, -⟩, hda⟩, hdb⟩, hc2⟩, -⟩ := hf'
  have hxs : InStep ρa ρb x := ⟨hx, hxb⟩
  have hn3 := nrm_pt3' hB.r3pos.le
  set x' := ray (eθ (argPt x)) ρa with hx'def
  have hx' : nrm x' = ρa := nrm_ray (eθ_norm _) hρa.le
  have m3 : inside X.sP3 p q = true → pt3 r3 ∈ gdisk κ c t r3 x' := fun h =>
    inside_sound h hX.sP3 hxs h1 h2
  have m2 : inside X.sP2 p q = true → pt2 r3 s φ ∈ gdisk κ c t r3 x' := fun h =>
    inside_sound h hX.sP2 hxs h1 h2
  have hk : Q.ko + (inside X.sP3 p q).toNat + (inside X.sP2 p q).toNat ≤
      k0x κ c t (pt2 r3 s φ) (pt3 r3) x' := by
    rw [k0x_eq, hn3]
    have e0 := hQ.ko x' hx'
    have e2 := toNat_le_bit m2
    have e3 := toNat_le_bit m3
    omega
  have hc := (hQ.p _ x' hx' hc2).2
  have s1 := Sf_mono_k (le_trans (min_le_left _ 3) hk) (Ax κ c t (pt3 r3) x')
  have s2 : PE1 κ c t x' (pt2 r3 s φ) (pt3 r3) ≤ PE1 κ c t x (pt2 r3 s φ) (pt3 r3) := by
    have := PE1_ray_mono (c := c) (t := t) hK.pos hK.lt1.le (pt2 r3 s φ) (pt3 r3) (eθ_norm (argPt x)) hρa.le hx.le
    rwa [← x_eq_ray x] at this
  have hpat : patInd (gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ)) (gdisk κ c t (nrm (pt3 r3)) (pt3 r3))
      a b x = 1 := by
    rw [hn3]
    refine patInd_one (fun ha => ?_) (fun hb => ?_)
    · subst ha
      simp only [Bool.not_true, Bool.false_or] at hda
      exact inside_sound hda hX.sX2 hxs h1 h2
    · subst hb
      simp only [Bool.not_true, Bool.false_or] at hdb
      exact inside_sound hdb hX.sX3 hxs h1 h2
  unfold fPsi
  rw [hpat, mul_one]
  exact hc.trans (s1.trans s2)

/-! ## The angular sweep -/

theorem bAdd_sound {acc d : α} {c : α × Bool} {D : ℝ} (h : (bAdd acc d c).2 = true)
    (hd : val d ≤ D) (hc0 : c.2 = true → isFin c.1 = true ∧ 0 ≤ val c.1) :
    val (bAdd acc d c).1 ≤ val acc + (if c.2 then val c.1 else 0) * D := by
  unfold bAdd at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨fa, fd⟩, fm⟩, fs⟩ := h
    obtain ⟨fc, c0⟩ := hc0 hc
    have v1 := mulDn_le d c.1 fd fc fm
    have v2 := addDn_le acc (mulDn d c.1) fa fm fs
    have := mul_le_mul_of_nonneg_right hd c0
    nlinarith
  · simp

theorem bPiece_ok {Q : BQ α} {X : BArcs α} {A : Acc4 α} {p q : α}
    (h : (bPiece Q X A p q).ok = true) : A.ok = true := by
  unfold bPiece at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1

theorem bPiece_lower {Q : BQ α} {X : BArcs α} {A : Acc4 α} {p q : α}
    (h : (bPiece Q X A p q).ok = true) (hpq : val p ≤ val q) (a b : Bool) :
    val ((bPiece Q X A p q).l a b) ≤ val (A.l a b) + cB Q X a b p q * (val q - val p) := by
  unfold bPiece at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h00⟩, h10⟩, h01⟩, h11⟩, fp⟩, fq⟩, fd⟩ := h
  have hd : val (subDn q p) ≤ val q - val p := subDn_le q p fq fp fd
  have hc0 : ∀ a b, (bconst Q X a b p q).2 = true →
      isFin (bconst Q X a b p q).1 = true ∧ 0 ≤ val (bconst Q X a b p q).1 := by
    intro a b hf
    simp only [bconst, Bool.and_eq_true] at hf
    exact isNonneg_sound hf.2
  cases a <;> cases b
  · exact bAdd_sound h00 hd (hc0 _ _)
  · exact bAdd_sound h01 hd (hc0 _ _)
  · exact bAdd_sound h10 hd (hc0 _ _)
  · exact bAdd_sound h11 hd (hc0 _ _)

theorem bSweep_ok {Q : BQ α} {X : BArcs α} : ∀ (rest : List α) (p : α) (A : Acc4 α),
    (bSweep Q X p rest A).ok = true → A.ok = true
  | [], _, _, h => h
  | q :: rest, p, A, h => bPiece_ok (bSweep_ok rest q _ h)

theorem bSweep_lower {Q : BQ α} {X : BArcs α} (a b : Bool) :
    ∀ (rest : List α) (p : α) (A : Acc4 α), (bSweep Q X p rest A).ok = true →
      PairAll (fun p q : α => val p ≤ val q) (p :: rest) →
      val ((bSweep Q X p rest A).l a b) ≤
        val (A.l a b) + pairSum (fun p q => cB Q X a b p q * (val q - val p)) (p :: rest)
  | [], _, _, _, _ => by simp [pairSum, bSweep]
  | q :: rest, p, A, h, hs => by
    simp only [bSweep, pairSum] at h ⊢
    have h1 := bSweep_ok rest q _ h
    have e1 := bPiece_lower h1 hs.1 a b
    have e2 := bSweep_lower a b rest q _ h hs.2
    linarith

theorem bacc0_l_nonpos (h : (bacc0 : Acc4 α).ok = true) (a b : Bool) :
    val ((bacc0 : Acc4 α).l a b) ≤ 0 := by
  have h' : isFin (ofDyadicDn (α := α) 0 0) = true := h
  cases a <;> cases b <;> exact val_zeroDn_le h'

/-- The region of a bonus step: `D₁ ∩ {ρ_a < |x| ≤ ρ_b}`. -/
def bReg (r3 s φ ρa ρb : ℝ) : Set Pt :=
  {x | nrm x < nrm (pt2 r3 s φ)} ∩ {x | ρa < nrm x ∧ nrm x ≤ ρb}

theorem measurableSet_bReg {ρa ρb : ℝ} : MeasurableSet (bReg r3 s φ ρa ρb) :=
  (measurableSet_lt continuous_nrm.measurable measurable_const).inter
    ((measurableSet_lt measurable_const continuous_nrm.measurable).inter
      (measurableSet_le continuous_nrm.measurable measurable_const))

theorem intPsi_D1 (a b : Bool) :
    IntegrableOn (fPsi κ c t r3 s φ a b) {q : Pt | nrm q < nrm (pt2 r3 s φ)} := by
  refine integrableOn_of_bdd (volume_D1d_ne_top (pt2 r3 s φ))
    ((measurable_PE1 κ c t (pt2 r3 s φ) (pt3 r3)).mul
      (measurable_patInd' κ c t (pt2 r3 s φ) (pt3 r3) a b)) (C := 1) fun x => ?_
  unfold fPsi
  rw [abs_mul, abs_of_nonneg (PE1_nonneg _ _ _ _ _ _), abs_of_nonneg (patInd_nonneg _ _ _ _ _)]
  exact mul_le_one₀ ((abs_le.1 (abs_PE1_le κ c t x _ _)).2) (patInd_nonneg _ _ _ _ _)
    (patInd_le_one _ _ _ _ _)

/-- **The angular sweep of one step and bin.** -/
theorem bSweepL_lower (hK : KapOk κ) (hB : InBox B r3 s) {Q : BQ α} {X : BArcs α} {ρa ρb : ℝ}
    (hQ : BQOK Q κ c t r3 ρa) (hX : BArcsOK X κ c t r3 s φ ρa ρb) (hρa : 0 < ρa) (hρ : ρa ≤ ρb)
    (hρb : ρb ≤ r3 - s) {E : List α} (hok : (bSweepL Q X E).ok = true) (a b : Bool) :
    ((ρb ^ 2 - ρa ^ 2) / 2) * val ((bSweepL Q X E).l a b) ≤
      ∫ x in bReg r3 s φ ρa ρb, fPsi κ c t r3 s φ a b x := by
  cases E with
  | nil => simp [bSweepL] at hok
  | cons p rest =>
  have hl : ((bSweepL Q X (p :: rest)).l a b) = (bSweep Q X p rest bacc0).l a b := by
    cases a <;> cases b <;> rfl
  have hok' : ((bSweep Q X p rest bacc0).ok && angOk (α := α) && sortedChk (p :: rest)) = true :=
    hok
  simp only [Bool.and_eq_true] at hok'
  obtain ⟨⟨hA, hang⟩, hsort⟩ := hok'
  rw [hl]
  obtain ⟨hsorted, -⟩ := sortedChk_sound hsort
  obtain ⟨f1, -, -, -, v1, -, -, -⟩ := angOk_spec hang
  have hsum := bSweep_lower (Q := Q) (X := X) a b rest p bacc0 hA hsorted
  have hz := bacc0_l_nonpos (α := α) (bSweep_ok (Q := Q) (X := X) rest p _ hA) a b
  have hv : ∀ i < (p :: rest).length - 1,
      val ((p :: rest).getD i p) ≤ val ((p :: rest).getD (i + 1) p) := PairAll_getD p hsorted
  have hn2 : nrm (pt2 r3 s φ) = r3 - s := nrm_pt2' hB.r2pos.le
  have hint := sweep_le_setIntegral' (measurableSet_bReg (r3 := r3) (s := s) (φ := φ) (ρa := ρa)
    (ρb := ρb)) ((intPsi_D1 (c := c) (t := t) a b).mono_set inter_subset_left)
    (fun x _ => fPsi_nonneg a b x) hρa.le hρ (fun i => val ((p :: rest).getD i p)) hv
    (fun i => cB Q X a b ((p :: rest).getD i p) ((p :: rest).getD (i + 1) p))
    (fun i _ => cB_nonneg Q X a b _ _)
    (fun i _ hpos => by
      have hd := cB_dom hpos
      obtain ⟨-, -, w1⟩ := leFin_sound hd.1
      obtain ⟨-, -, w2⟩ := leFin_sound hd.2
      rw [(val_neg _ f1).2] at w1
      exact ⟨by linarith, by linarith⟩)
    (fun i _ hpos x h1 h2 h3 h4 => by
      refine ⟨⟨?_, h1, h2.le⟩, piece_bonus hK hB hQ hX hρa a b h1 h2.le h3 h4⟩
      show nrm x < nrm (pt2 r3 s φ)
      rw [hn2]; linarith)
  have heq := pairSum_eq_sum (fun p q => cB Q X a b p q * (val q - val p)) p (p :: rest)
  have hq : 0 ≤ (ρb ^ 2 - ρa ^ 2) / 2 := by nlinarith
  refine le_trans ?_ hint
  rw [← heq]
  exact mul_le_mul_of_nonneg_left (by linarith) hq

/-! ## One step and bin -/

variable {phl phh : α}

theorem bAddF_sound {T : α} {f : α × Bool} {A : α} (h : (bAddF T f A).2 = true) :
    val (bAddF T f A).1 ≤ val T + (if (f.2 && isNonneg A) = true then val f.1 * val A else 0) := by
  unfold bAddF at h ⊢
  split_ifs at h ⊢ with hc
  · simp only [Bool.and_eq_true] at h hc
    obtain ⟨⟨⟨fT, ff⟩, fm⟩, fs⟩ := h
    have fA := (isNonneg_sound hc.2).1
    have v1 := mulDn_le f.1 A ff fA fm
    have v2 := addDn_le T (mulDn f.1 A) fT fm fs
    linarith
  · simp

theorem bFac_sound (hB : InBox B r3 s) {a b : α} (ha : 0 ≤ val a) (hab : val a ≤ val b) :
    Lo (bFac B a b) ((1 / 2 * ((val b - val a) * (val a + val b))) /
      (Real.pi * ((val B.r3hi - val B.slo) * (val B.r3hi - val B.slo)))) := by
  have g1 : 0 ≤ val b - val a := by linarith
  have g2 : 0 ≤ val a + val b := by linarith
  have hr : 0 < val B.r3hi - val B.slo := by linarith [hB.mr3.2, hB.ms.1, hB.r2pos]
  unfold bFac
  refine lo_div (lo_mul lo_half (lo_mul (lo_sub (lo_chk b) (hi_chk a)) (lo_add (lo_chk a) (lo_chk b))
    g1 g2) (by norm_num) (mul_nonneg g1 g2))
    (hi_mul piHi_sound (hi_mul (hi_sub (hi_chk B.r3hi) (lo_chk B.slo))
      (hi_sub (hi_chk B.r3hi) (lo_chk B.slo)) hr.le hr.le) Real.pi_pos.le (by positivity))
    (by positivity) (by positivity)

theorem bSweepL_angOk {Q : BQ α} {X : BArcs α} {E : List α} (h : (bSweepL Q X E).ok = true) :
    angOk (α := α) = true := by
  cases E with
  | nil => simp [bSweepL] at h
  | cons p rest =>
    have h' : ((bSweep Q X p rest bacc0).ok && angOk (α := α) && sortedChk (p :: rest)) = true := h
    simp only [Bool.and_eq_true] at h'
    exact h'.1.2

/-- The configuration of a bin (as `CfgOK` of the far tables). -/
theorem bStep_arcsOK (hC : CfgOK L B phl phh κ c t r3 s φ) {a b : α} (ha : 0 < val a)
    (hA : angOk (α := α) = true) :
    BArcsOK ((bStep L B a b).arcs phl phh) κ c t r3 s φ (val a) (val b) := by
  have hL := hC.hL
  have hB := hC.hB
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact arc0S_sound (bonusG_sound hL hB ha .G3 (val a) (val b))
  · exact arcSure_sound hA hC.hφ (bonusG_sound hL hB ha .G2 (val a) (val b))
  · exact arc0S_sound (bonusX_sound hB ha .B3 (fun _ _ => rfl) (bIv_encl hL a .B3)
      (bIv_encl hL b .B3) le_rfl le_rfl)
  · exact arcSure_sound hA hC.hφ (bonusX_sound hB ha .B2 (fun _ _ => rfl) (bIv_encl hL a .B2)
      (bIv_encl hL b .B2) le_rfl le_rfl)

theorem bBinStep_ok {phl phh : α} {T : Acc4 α} {st : BStep α}
    (h : (bBinStep phl phh T st).ok = true) : T.ok = true := by
  unfold bBinStep at h
  split_ifs at h
  · simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1
  · exact h

theorem foldl_bBinStep_ok {phl phh : α} : ∀ (sts : List (BStep α)) (T : Acc4 α),
    (sts.foldl (bBinStep phl phh) T).ok = true → T.ok = true
  | [], _, h => h
  | st :: sts, T, h => bBinStep_ok (foldl_bBinStep_ok sts _ h)

/-- **One step and bin.** -/
theorem bBinStep_sound (hC : CfgOK L B phl phh κ c t r3 s φ) {a b : α} (ha : 0 < val a)
    (hab : val a ≤ val b) (hb : val b ≤ r3 - s) {T : Acc4 α}
    (h : (bBinStep phl phh T (bStep L B a b)).ok = true) (x y : Bool) :
    val ((bBinStep phl phh T (bStep L B a b)).l x y) ≤ val (T.l x y) +
      (Real.pi * (r3 - s) ^ 2)⁻¹ * ∫ z in bReg r3 s φ (val a) (val b), fPsi κ c t r3 s φ x y z := by
  have hB := hC.hB
  have hr2 : 0 < r3 - s := hB.r2pos
  have hI0 : 0 ≤ (Real.pi * (r3 - s) ^ 2)⁻¹ := by positivity
  have hint0 : 0 ≤ ∫ z in bReg r3 s φ (val a) (val b), fPsi κ c t r3 s φ x y z :=
    setIntegral_nonneg measurableSet_bReg fun z _ => fPsi_nonneg x y z
  unfold bBinStep at h ⊢
  split_ifs at h ⊢ with hu
  swap
  · have := mul_nonneg hI0 hint0
    linarith
  simp only [bSweepLF_eq] at h ⊢
  rw [show (bStep L B a b).Q = bq L B a from rfl] at h ⊢
  generalize hA : bSweepL (bq L B a) ((bStep L B a b).arcs phl phh)
    (List.merge (bStep L B a b).E0 (sortA (ends ((bStep L B a b).arcs phl phh).sP2 ++
      ends ((bStep L B a b).arcs phl phh).sX2)) fun a b => le a b) = A at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨-, hAok⟩, h00⟩, h10⟩, h01⟩, h11⟩ := h
  have hang : angOk (α := α) = true := by rw [← hA] at hAok; exact bSweepL_angOk hAok
  have hlow := bSweepL_lower hC.hK hB (bq_ok hC.hL hB ha) (bStep_arcsOK hC ha hang) ha hab hb
    (show (bSweepL (bq L B a) ((bStep L B a b).arcs phl phh) _).ok = true by
      rw [hA]; exact hAok) x y
  rw [hA] at hlow
  -- the value of the class `xy`
  have key : ∀ {Tv Av : α}, (bAddF Tv (bStep L B a b).fac Av).2 = true →
      ((val b) ^ 2 - (val a) ^ 2) / 2 * val Av ≤
        ∫ z in bReg r3 s φ (val a) (val b), fPsi κ c t r3 s φ x y z →
      val (bAddF Tv (bStep L B a b).fac Av).1 ≤ val Tv +
        (Real.pi * (r3 - s) ^ 2)⁻¹ * ∫ z in bReg r3 s φ (val a) (val b), fPsi κ c t r3 s φ x y z := by
    intro Tv Av hf hl
    refine (bAddF_sound hf).trans (add_le_add le_rfl ?_)
    split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨hf2, hA0⟩ := hc
      have hA0' := (isNonneg_sound hA0).2
      have hfac := (bFac_sound hB ha.le hab hf2).2
      have hr : r3 - s ≤ val B.r3hi - val B.slo := by linarith [hB.mr3.2, hB.ms.1]
      have hden : Real.pi * (r3 - s) ^ 2 ≤
          Real.pi * ((val B.r3hi - val B.slo) * (val B.r3hi - val B.slo)) := by
        have : (r3 - s) ^ 2 ≤ (val B.r3hi - val B.slo) * (val B.r3hi - val B.slo) := by nlinarith
        exact mul_le_mul_of_nonneg_left this Real.pi_pos.le
      have hpos : 0 < Real.pi * (r3 - s) ^ 2 := by positivity
      have hnum : 0 ≤ 1 / 2 * ((val b - val a) * (val a + val b)) := by
        have : 0 ≤ val b - val a := by linarith
        have : 0 ≤ val a + val b := by linarith
        positivity
      have hF : (1 / 2 * ((val b - val a) * (val a + val b))) /
          (Real.pi * ((val B.r3hi - val B.slo) * (val B.r3hi - val B.slo))) ≤
          (Real.pi * (r3 - s) ^ 2)⁻¹ * (((val b) ^ 2 - (val a) ^ 2) / 2) := by
        rw [div_eq_mul_inv, mul_comm]
        have e : 1 / 2 * ((val b - val a) * (val a + val b)) = ((val b) ^ 2 - (val a) ^ 2) / 2 := by
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hden) (by linarith)
      calc val (bStep L B a b).fac.1 * val Av
          ≤ (Real.pi * (r3 - s) ^ 2)⁻¹ * (((val b) ^ 2 - (val a) ^ 2) / 2) * val Av :=
            mul_le_mul_of_nonneg_right (hfac.trans hF) hA0'
        _ = (Real.pi * (r3 - s) ^ 2)⁻¹ * ((((val b) ^ 2 - (val a) ^ 2) / 2) * val Av) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hl hI0
    · exact mul_nonneg hI0 hint0
  cases x <;> cases y
  · exact key h00 hlow
  · exact key h01 hlow
  · exact key h10 hlow
  · exact key h11 hlow

/-! ## The steps of `r₁` -/

theorem integral_bReg_split (a b : Bool) {ρa ρb ρc : ℝ} (hab : ρa ≤ ρb) (hbc : ρb ≤ ρc) :
    ∫ x in bReg r3 s φ ρa ρc, fPsi κ c t r3 s φ a b x =
      (∫ x in bReg r3 s φ ρa ρb, fPsi κ c t r3 s φ a b x) +
        ∫ x in bReg r3 s φ ρb ρc, fPsi κ c t r3 s φ a b x := by
  have hU : bReg r3 s φ ρa ρc = bReg r3 s φ ρa ρb ∪ bReg r3 s φ ρb ρc := by
    ext x
    simp only [bReg, mem_inter_iff, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩
      rcases le_or_gt (nrm x) ρb with h | h
      · exact Or.inl ⟨h0, h1, h⟩
      · exact Or.inr ⟨h0, h, h2⟩
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨h0, h1, h2.trans hbc⟩
      · exact ⟨h0, lt_of_le_of_lt hab h1, h2⟩
  have hD : Disjoint (bReg r3 s φ ρa ρb) (bReg r3 s φ ρb ρc) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, -, h1⟩ ⟨-, h2, -⟩
    linarith
  have hf := (intPsi_D1 (κ := κ) (c := c) (t := t) (r3 := r3) (s := s) (φ := φ) a b)
  rw [hU]
  exact setIntegral_union hD measurableSet_bReg (hf.mono_set inter_subset_left)
    (hf.mono_set inter_subset_left)

theorem bSteps_succ (L : LevelC α) (B : Box α) (h1 r2lo : α) (n : ℕ) (u : α) :
    bSteps L B h1 r2lo (n + 1) u = if leFin r2lo u = true then ([], true) else
      ((bStep L B u (if leFin r2lo (addUp u h1) = true then r2lo else addUp u h1) ::
        (bSteps L B h1 r2lo n (if leFin r2lo (addUp u h1) = true then r2lo else addUp u h1)).1),
       (bSteps L B h1 r2lo n (if leFin r2lo (addUp u h1) = true then r2lo else addUp u h1)).2 &&
        isPos u && leFin u (if leFin r2lo (addUp u h1) = true then r2lo else addUp u h1) &&
        leFin (if leFin r2lo (addUp u h1) = true then r2lo else addUp u h1) r2lo) := rfl

/-- **The steps of `r₁`.** -/
theorem bSteps_sound (hC : CfgOK L B phl phh κ c t r3 s φ) {h1 r2lo : α}
    (hr2 : val r2lo ≤ r3 - s) (x y : Bool) :
    ∀ (n : ℕ) (u : α) (T : Acc4 α), (bSteps L B h1 r2lo n u).2 = true →
      ((bSteps L B h1 r2lo n u).1.foldl (bBinStep phl phh) T).ok = true →
      val (((bSteps L B h1 r2lo n u).1.foldl (bBinStep phl phh) T).l x y) ≤ val (T.l x y) +
        (Real.pi * (r3 - s) ^ 2)⁻¹ * ∫ z in bReg r3 s φ (val u) (val r2lo), fPsi κ c t r3 s φ x y z
  | 0, _, _, h, _ => by simp [bSteps] at h
  | n + 1, u, T, h, hok => by
    have hI0 : 0 ≤ (Real.pi * (r3 - s) ^ 2)⁻¹ := by have := hC.hB.r2pos; positivity
    rw [bSteps_succ] at h hok ⊢
    by_cases hR : leFin r2lo u = true
    · rw [if_pos hR] at hok ⊢
      have := mul_nonneg hI0 (setIntegral_nonneg (μ := volume)
        (f := fun z => fPsi κ c t r3 s φ x y z) (measurableSet_bReg (r3 := r3) (s := s) (φ := φ)
        (ρa := val u) (ρb := val r2lo)) fun z _ => fPsi_nonneg x y z)
      simp only [List.foldl_nil]
      linarith
    · rw [if_neg hR] at h hok ⊢
      generalize hb : (if leFin r2lo (addUp u h1) = true then r2lo else addUp u h1) = b at h hok ⊢
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hr, hu⟩, hub⟩, hbr⟩ := h
      simp only [List.foldl_cons] at hok ⊢
      have hu' := (isPos_sound hu).2
      have hub' := (leFin_sound hub).2.2
      have hbr' := (leFin_sound hbr).2.2
      have hst := foldl_bBinStep_ok _ _ hok
      have e1 := bBinStep_sound hC hu' hub' (hbr'.trans hr2) hst x y
      have e2 := bSteps_sound hC hr2 x y n b _ hr hok
      rw [integral_bReg_split x y hub' hbr']
      nlinarith

omit [DirArithModel α] in
theorem boxOk_fin {grid : List α} (h : boxOk B grid = true) :
    isFin B.r3lo = true ∧ isFin B.shi = true := by
  unfold boxOk at h
  constructor
  · cases hf : isFin B.r3lo
    · rw [hf] at h; simp at h
    · rfl
  · cases hf : isFin B.shi
    · rw [hf] at h; simp at h
    · rfl

/-- **Soundness of the bonus tables of one bin.** -/
theorem bonusBin_sound (hC : CfgOK L B phl phh κ c t r3 s φ) {h1 : α}
    (hok0 : bonusOk L B h1 = true) (hok : (bonusBin L B h1 phl phh).ok = true) (x y : Bool) :
    val ((bonusBin L B h1 phl phh).l x y) ≤ Psi κ c t (pt2 r3 s φ) (pt3 r3) x y := by
  have hB := hC.hB
  unfold bonusOk at hok0
  simp only [Bool.and_eq_true] at hok0
  obtain ⟨⟨hS, hbox⟩, hfr⟩ := hok0
  obtain ⟨f3, fs⟩ := boxOk_fin hbox
  have hr2 : val (subDn B.r3lo B.shi) ≤ r3 - s := by
    have := subDn_le B.r3lo B.shi f3 fs hfr
    linarith [hB.mr3.1, hB.ms.2]
  have h0 := bSteps_sound hC hr2 x y 100000 (bStart L B h1) bacc0 hS hok
  have hz := bacc0_l_nonpos (α := α) (foldl_bBinStep_ok _ _ hok) x y
  have hn2 : nrm (pt2 r3 s φ) = r3 - s := nrm_pt2' hB.r2pos.le
  have hmono : ∫ z in bReg r3 s φ (val (bStart L B h1)) (val (subDn B.r3lo B.shi)),
      fPsi κ c t r3 s φ x y z ≤ ∫ z in {q : Pt | nrm q < nrm (pt2 r3 s φ)}, fPsi κ c t r3 s φ x y z :=
    setIntegral_mono_set (intPsi_D1 x y) (ae_of_all _ fun z => fPsi_nonneg x y z)
      (ae_of_all _ fun z (hz : z ∈ bReg r3 s φ (val (bStart L B h1)) (val (subDn B.r3lo B.shi))) =>
        (hz.1 : z ∈ {q : Pt | nrm q < nrm (pt2 r3 s φ)}))
  have hI0 : 0 ≤ (Real.pi * (r3 - s) ^ 2)⁻¹ := by have := hB.r2pos; positivity
  show _ ≤ (Real.pi * (nrm (pt2 r3 s φ)) ^ 2)⁻¹ *
    ∫ p1 in {q : Pt | nrm q < nrm (pt2 r3 s φ)}, fPsi κ c t r3 s φ x y p1
  rw [hn2] at hmono ⊢
  unfold bonusBin
  have := mul_le_mul_of_nonneg_left hmono hI0
  linarith

end Gap2

end

end TSPConstantL2
