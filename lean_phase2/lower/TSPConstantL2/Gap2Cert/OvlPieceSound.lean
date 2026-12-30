/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlSubSound

/-!
# Soundness of the overlap checker: the data of an angle piece

For a far point `x` of an angle piece `[θ_a, θ_b]` of a `u` step of `corrBox` outside
`R₂ ∪ R₃`, the inputs of `c_state` (`pieceData`: the shared areas `ν`, the pattern inputs
`P(1, i)^±`, the factor tables; the step's box of means and the main areas) satisfy the
hypotheses of `cState_le_corrDens`:

* `piece_sound`: `c_state` of every count state is a valid lower bound of some number, and
  `c_state` of the true count state is a lower bound of `corrDens x`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPCheckL2.Gap2.Ovl TSPCheckL2.Gap2
open TSPConstantL2.Overlap (ed disc smulPt ePt gR D1 memOf Pw patReg polarPiece argPt bitZ Pat)
open BHHBounds (Pt euclidDist)
open Classical

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## Small rules -/

theorem v0_spec (hC : constOK α = true) {p : α × Bool} {V : ℝ} (hp : Lo p V) (hV : 0 ≤ V) :
    fin (v0 p) = true ∧ 0 ≤ vl (v0 p) ∧ vl (v0 p) ≤ V := by
  obtain ⟨fz, z0, -⟩ := constOK_spec hC
  unfold v0
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨f, v⟩ := DirArithModel.isNonneg_sound h.2
    exact ⟨f, v, (hp h.1).2⟩
  · exact ⟨fz, z0.ge, z0 ▸ hV⟩

theorem flOf_spec {denHi p : α × Bool} {V D : ℝ} (hp : Lo p V) (hD : Hi denHi D) (hV : 0 ≤ V)
    (hD0 : 0 < D) : Lo (flOf denHi p) (D⁻¹ * V) := by
  unfold flOf
  rw [inv_mul_eq_div]
  exact lo_lo0 (lo_div hp hD hV hD0) (div_nonneg hV hD0.le)

theorem fuOf_spec {denLo p : α × Bool} {V D : ℝ} (hp : Hi p V) (hD : Lo denLo D) (hV : 0 ≤ V)
    (h1 : D⁻¹ * V ≤ 1) : Hi (fuOf denLo p) (D⁻¹ * V) := by
  unfold fuOf
  dsimp only
  rw [inv_mul_eq_div] at h1 ⊢
  split_ifs with hpos
  · exact hi_div hp hD hV
  · -- `ratHi1`: the area raised to `2^-900` when it is below, then divided and capped at `1`
    have hp' : Hi (if p.2 && leC p.1 (ofDyadicDn 1 900) then withFlag p.2 (cUp 1 900) else p) V := by
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨hc1, hc2⟩ := hc
        obtain ⟨f1, f2, hle⟩ := leC_spec hc2
        have e1 := DirArithModel.ofDyadicDn_le (α := α) 1 900 f2
        have e2 := (hp hc1).2
        exact hi_withFlag _ ((hi_cUp (α := α) 1 900).mono (e2.trans (hle.trans e1)))
      · exact hp
    unfold ratHi1
    generalize (if p.2 && leC p.1 (ofDyadicDn 1 900) then withFlag p.2 (cUp 1 900) else p) = a'
      at hp' ⊢
    dsimp only
    split_ifs
    · exact hi_div hp' hD hV
    · exact hi_one.mono h1
  · exact hi_one.mono h1

theorem nn_le_area {ν : ℝ≥0} {S : Set Pt} (h : (ν : ℝ) ≤ volume.real S) :
    ν ≤ (area S).toNNReal := by
  rw [Real.le_toNNReal_iff_coe_le area_nonneg']; exact h

/-- The checks of `pieceData`. -/
theorem pieceData_some {X : Ctx α} {U : UStep α} {tha thb : α} {P : PieceD α}
    (h : pieceData X U tha thb = some P) :
    (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.1.2 = true ∧
      (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.2.2 = true ∧
      P = ⟨(preOf X (sweep (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.2 X.D X.ang X.CS)).fl,
        (preOf X (sweep (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.2 X.D X.ang X.CS)).fu,
        v0 (sweep (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.2 X.D X.ang X.CS).s2,
        v0 (sweep (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.2 X.D X.ang X.CS).s3,
        v0 (sweep (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.1
          (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.2 X.D X.ang X.CS).s23,
        buildCov U.M
          (v0 (sweep (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).1
            (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.1
            (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.1
            (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.2 X.D X.ang X.CS).s2)
          (v0 (sweep (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).1
            (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.1
            (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.1
            (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.2 X.D X.ang X.CS).s3)
          (v0 (sweep (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).1
            (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.1
            (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.1
            (xDiscs X.L X.r3lo X.r3hi U.ua U.ub tha thb).2.2.2 X.D X.ang X.CS).s23)⟩ := by
  unfold pieceData at h
  dsimp only at h
  split_ifs at h with c1 c2 <;> simp only [Option.some.injEq, reduceCtorEq] at h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at c1
  exact ⟨c1.1, c1.2, h.symm⟩

/-! ## The box of means -/

/-- The real box of a double box `M`. -/
def boxOf (M : MeanIv α) : Overlap.MeanBox :=
  ⟨(vl M.Alo).toNNReal, (vl M.Ahi).toNNReal, (vl M.a2lo).toNNReal, (vl M.a2hi).toNNReal,
    (vl M.a3lo).toNNReal, (vl M.a3hi).toNNReal, (vl M.Ulo).toNNReal, (vl M.Uhi).toNNReal⟩

theorem mIv_of {M : MeanIv α} {A a2 a3 U : ℝ} (f1 : fin M.Alo = true) (f2 : fin M.Ahi = true)
    (f3 : fin M.a2lo = true) (f4 : fin M.a2hi = true) (f5 : fin M.a3lo = true)
    (f6 : fin M.a3hi = true) (f7 : fin M.Ulo = true) (f8 : fin M.Uhi = true)
    (h1 : vl M.Alo ≤ A) (h2 : A ≤ vl M.Ahi) (h3 : vl M.a2lo ≤ a2) (h4 : a2 ≤ vl M.a2hi)
    (h5 : vl M.a3lo ≤ a3) (h6 : a3 ≤ vl M.a3hi) (h7 : vl M.Ulo ≤ U) (h8 : U ≤ vl M.Uhi)
    (hA : 0 ≤ A) (ha2 : 0 ≤ a2) (ha3 : 0 ≤ a3) (hU : 0 ≤ U) :
    MIv M (boxOf M) ∧ (boxOf M).Mem A.toNNReal a2.toNNReal a3.toNNReal U.toNNReal := by
  refine ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, Real.le_coe_toNNReal _,
    (Real.coe_toNNReal _ (hA.trans h2)).le, Real.le_coe_toNNReal _,
    (Real.coe_toNNReal _ (ha2.trans h4)).le, Real.le_coe_toNNReal _,
    (Real.coe_toNNReal _ (ha3.trans h6)).le, Real.le_coe_toNNReal _,
    (Real.coe_toNNReal _ (hU.trans h8)).le, Real.toNNReal_le_toNNReal (h1.trans h2),
    Real.toNNReal_le_toNNReal (h3.trans h4), Real.toNNReal_le_toNNReal (h5.trans h6),
    Real.toNNReal_le_toNNReal (h7.trans h8)⟩, Real.toNNReal_le_toNNReal h1,
    Real.toNNReal_le_toNNReal h2, Real.toNNReal_le_toNNReal h3, Real.toNNReal_le_toNNReal h4,
    Real.toNNReal_le_toNNReal h5, Real.toNNReal_le_toNNReal h6, Real.toNNReal_le_toNNReal h7,
    Real.toNNReal_le_toNNReal h8⟩

theorem pspec_of {L H : α} (hLH : vl L ≤ vl H) (h0 : 0 ≤ vl H) :
    PSpec (pTab L H) (vl L).toNNReal (vl H).toNNReal :=
  pTab_spec (fun _ => Real.le_coe_toNNReal _) (Real.toNNReal_le_toNNReal hLH)
    (fun _ => (Real.coe_toNNReal _ h0).le)

/-! ## An angle piece -/

/-- The data of a `u` step as `uStep` builds them. -/
def uOf (X : Ctx α) (ua ub : α) : UStep α :=
  mkU X ua ub (if (aLo X.L ua X.r3lo).2 then (aLo X.L ua X.r3lo).1 else zeroDn)
    (if (aHi X.L ub X.r3hi).2 then (aHi X.L ub X.r3hi).1 else ofDyadicUp 1 0)
    (aHi X.L ub X.r3hi).2

variable {Lv : OvlLevel α} {κ c t : ℝ} {r3lo r3hi slo shi phlo phhi : α} {ugrid : Array α}
  {nth nsub : Nat} {ang : Array α} {CS : Array (Ival α × Ival α)} {MA : MainBox α} {r3 s φ : ℝ}

/-- **The inputs of `c_state` on an angle piece** at a far point `x ∉ R₂ ∪ R₃` of the piece:
every state has a valid value, and the value of the true state is a lower bound of
`corrDens x`. -/
theorem piece_sound
    (F : Facts Lv κ c t r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA r3 s φ)
    {ua ub : α} (fua : fin ua = true) (fub : fin ub = true) (hua : 0 ≤ vl ua)
    (hAhi : (aHi Lv.L ub r3hi).2 = true) {tha thb : α} (ftha : fin tha = true)
    (fthb : fin thb = true) {P : PieceD α}
    (hP : pieceData (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
      (uOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) ua ub) tha thb = some P)
    {x : Pt} (hx : x ∈ polarPiece (r3 + vl ua) (r3 + vl ub) (vl tha) (vl thb))
    (hR2 : x ∉ regR κ (pt2 r3 s φ)) (hR3 : x ∉ regR κ (pt3 r3)) :
    (∀ st, ∃ Y, Lo (cOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
      (uOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) ua ub) P st) Y) ∧
    Lo (cOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
      (uOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) ua ub) P
      (k0Z κ c t (pt2 r3 s φ) (pt3 r3) x, m2eZ κ c t (pt2 r3 s φ) (pt3 r3) x,
        m3eZ κ c t (pt2 r3 s φ) (pt3 r3) x)) (corrDens κ c t (pt2 r3 s φ) (pt3 r3) x) := by
  obtain ⟨hgs, hge, hPe⟩ := pieceData_some hP
  subst hPe
  have H := F.H
  have hκ := H.hK.pos
  obtain ⟨fz, z0, -, -, -, piLle, -, piHge⟩ := constOK_spec F.hC
  obtain ⟨hr2lo, fr2hi, -, -, -, -, -, -⟩ := F.BH.okParts
  obtain ⟨fr2lo, -⟩ := pos_spec hr2lo
  obtain ⟨fr3lo, pr3lo⟩ := pos_spec F.hr3lo
  have fr3hi := F.BH.whyp.fhi
  have hr3 : 0 < r3 := lt_of_lt_of_le pr3lo H.r_lo
  have hr2 : 0 < r3 - s := H.r2pos
  have hx1 : r3 + vl ua < nrm x := hx.1
  have hx2 : nrm x ≤ r3 + vl ub := hx.2.1
  have hx3 : vl tha < argPt x := hx.2.2.1
  have hx4 : argPt x ≤ vl thb := hx.2.2.2
  have hp3n : nrm (pt3 r3) = r3 := nrm_pt3' hr3.le
  have hp2n : nrm (pt2 r3 s φ) = r3 - s := nrm_pt2' hr2.le
  -- the real sets
  have eX : gdisk κ c t (nrm (pt3 r3)) x = disc (smulPt (r3 + (nrm x - r3)) (ePt (argPt x)))
      (gR κ c t r3 (r3 + (nrm x - r3))) := by
    rw [add_sub_cancel, hp3n]
    unfold gdisk
    conv_lhs => rw [polar_eq_smulPt x]
    exact Overlap.cdisk_wR_polar κ c t r3 (nrm_nonneg x) (argPt x)
  have eB2 : gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ) =
      disc (smulPt (r3 - s) (ePt φ)) (gR κ c t r3 (r3 - s)) := by
    rw [hp3n]; exact Overlap.cdisk_wR_polar κ c t r3 hr2.le φ
  have eB3 : gdisk κ c t (nrm (pt3 r3)) (pt3 r3) = disc (smulPt r3 (ePt 0)) (gR κ c t r3 r3) := by
    rw [hp3n, Overlap.pt3_eq]; exact Overlap.cdisk_wR_polar κ c t r3 hr3.le 0
  have eO : Od (pt3 r3) = disc (0, 0) r3 := by unfold Od; rw [hp3n]; rfl
  -- the sweep
  have PH : PieceHyp Lv.L κ c t r3lo r3hi ua ub tha thb r3 (nrm x - r3) (argPt x) :=
    ⟨H.hL, kap_k1 H.hK, kap_k2 H.hK, fr3lo, fr3hi, fua, fub, ftha, fthb, H.r_lo, H.r_hi,
      by linarith, by linarith, hx3.le, hx4⟩
  have hXs := xs_sub PH hgs
  have hXe := sub_xe PH hge
  rw [← eX] at hXs hXe
  have hS := sweep_box F.BH F.hA H.hT (xDiscs Lv.L r3lo r3hi ua ub tha thb).1
    (xDiscs Lv.L r3lo r3hi ua ub tha thb).2.1 (xDiscs Lv.L r3lo r3hi ua ub tha thb).2.2.1
    (xDiscs Lv.L r3lo r3hi ua ub tha thb).2.2.2
  rw [← eB2, ← eB3, ← eO] at hS
  obtain ⟨l23, l2, l3, f00, f10, f01, f11, u00, u10, u01, u11⟩ :=
    sweep_real hS hXs hXe (volume_gdisk_ne_top κ c t _ x)
  dsimp only [cOf, uOf, mkU, mkCtx]
  rw [if_pos hAhi]
  generalize sweep (xDiscs Lv.L r3lo r3hi ua ub tha thb).1 (xDiscs Lv.L r3lo r3hi ua ub tha thb).2.1
    (xDiscs Lv.L r3lo r3hi ua ub tha thb).2.2.1 (xDiscs Lv.L r3lo r3hi ua ub tha thb).2.2.2
    (boxDiscs Lv.L r3lo r3hi slo shi phlo phhi) ang CS = sw at l23 l2 l3 f00 f10 f01 f11 u00 u10 u01 u11 ⊢
  have nn : ∀ S : Set Pt, 0 ≤ volume.real S := fun S => measureReal_nonneg
  obtain ⟨f23, n23, le23⟩ := v0_spec F.hC l23 (nn _)
  obtain ⟨f2, n2, le2⟩ := v0_spec F.hC l2 (nn _)
  obtain ⟨f3, n3, le3⟩ := v0_spec F.hC l3 (nn _)
  obtain ⟨ν2, hν2e⟩ : ∃ ν : ℝ≥0, (ν : ℝ) = vl (v0 sw.s2) := ⟨⟨_, n2⟩, rfl⟩
  obtain ⟨ν3, hν3e⟩ : ∃ ν : ℝ≥0, (ν : ℝ) = vl (v0 sw.s3) := ⟨⟨_, n3⟩, rfl⟩
  obtain ⟨ν23, hν23e⟩ : ∃ ν : ℝ≥0, (ν : ℝ) = vl (v0 sw.s23) := ⟨⟨_, n23⟩, rfl⟩
  have hν2 : ν2 ≤ sig κ c t (pt2 r3 s φ) (pt3 r3) x {0, 1} := by
    unfold sig atomM; rw [← venn_eq_01]; exact nn_le_area (by rw [hν2e]; exact le2)
  have hν3 : ν3 ≤ sig κ c t (pt2 r3 s φ) (pt3 r3) x {0, 2} := by
    unfold sig atomM; rw [← venn_eq_02]; exact nn_le_area (by rw [hν3e]; exact le3)
  have hν23 : ν23 ≤ sig κ c t (pt2 r3 s φ) (pt3 r3) x {0, 1, 2} := by
    unfold sig atomM; rw [← venn_eq_012]; exact nn_le_area (by rw [hν23e]; exact le23)
  obtain ⟨hA, h2a, h3a, h23a⟩ := atom_facts κ c t (pt2 r3 s φ) (pt3 r3) x
  -- the box of means
  have hAx := Ax_cfg κ c t r3 hr3.le x
  have hlo := Aform_box (c := c) (t := t) hκ H.hK.lt1.le H.hK.lemA H.hK.lt2 pr3lo H.r_lo hua
    (show vl ua ≤ nrm x - r3 by linarith)
  have hhi := Aform_box_hi (c := c) (t := t) hκ H.hK.lt1.le H.hK.lemA H.hK.lt2 hr3 H.r_hi
    (show 0 ≤ nrm x - r3 by linarith) (show nrm x - r3 ≤ vl ub by linarith)
  have hA0 : fin (if (aLo Lv.L ua r3lo).2 = true then (aLo Lv.L ua r3lo).1 else zeroDn) = true ∧
      vl (if (aLo Lv.L ua r3lo).2 = true then (aLo Lv.L ua r3lo).1 else zeroDn) ≤
        Ax κ c t (pt3 r3) x := by
    split_ifs with ha
    · obtain ⟨f, v⟩ := aLo_sound H.hL ua r3lo ha
      exact ⟨f, by rw [hAx]; linarith⟩
    · exact ⟨fz, by rw [z0]; exact Ax_nonneg _ _ _ _ _⟩
  obtain ⟨fAh, vAh⟩ := aHi_sound H.hL ub r3hi (by linarith [H.r_hi]) hAhi
  have hAh : Ax κ c t (pt3 r3) x ≤ vl (aHi Lv.L ub r3hi).1 := by rw [hAx]; linarith
  have MO := H.hMA
  obtain ⟨hM, hB⟩ := mIv_of (M := ⟨if (aLo Lv.L ua r3lo).2 = true then (aLo Lv.L ua r3lo).1
      else zeroDn, (aHi Lv.L ub r3hi).1, MA.a2lo, MA.a2hi, MA.a3lo, MA.a3hi, MA.Ulo, MA.Uhi⟩)
    hA0.1 fAh MO.fa2lo MO.fa2hi MO.fa3lo MO.fa3hi MO.fUlo MO.fUhi hA0.2 hAh MO.a2lo MO.a2hi
    MO.a3lo MO.a3hi MO.Ulo MO.Uhi (Ax_nonneg _ _ _ _ _) area_nonneg' area_nonneg' area_nonneg'
  have hC := buildCov_spec hM f2 f3 f23 hν2e.symm hν3e.symm hν23e.symm
    (le_trans (add_le_add (add_le_add hν2 hν3) hν23) (hA.trans hB.2.1))
    (hν2.trans (h2a.trans hB.2.2.2.1)) (hν3.trans (h3a.trans hB.2.2.2.2.2.1))
    (hν23.trans (h23a.trans hB.2.2.2.2.2.2.2))
  have hta := pspec_of (MO.a2lo.trans MO.a2hi) (area_nonneg'.trans MO.a2hi)
  have htb := pspec_of (MO.a3lo.trans MO.a3hi) (area_nonneg'.trans MO.a3hi)
  have htU := pspec_of (MO.Ulo.trans MO.Uhi) (area_nonneg'.trans MO.Uhi)
  -- the pattern inputs
  have hrhi : Hi (chk (subUp r3hi slo)) (r3 - s) := hi_chk_of fun h => by
    have := le_val_subUp fr3hi F.BH.fslo h; linarith [H.r_hi, H.s_lo]
  have hrlo : Lo (chk (subDn r3lo shi)) (r3 - s) := lo_chk_of fun h => by
    have := val_subDn_le fr3lo F.BH.fshi h; linarith [H.r_lo, H.s_hi]
  have hDpos : 0 < Real.pi * (r3 - s) ^ 2 := by positivity
  have hDhi : Hi (mulHi (chk (piH : α)) (mulHi (chk (subUp r3hi slo)) (chk (subUp r3hi slo))))
      (Real.pi * (r3 - s) ^ 2) := by
    rw [sq]
    exact hi_mul (hi_chk_of fun _ => piHge) (hi_mul hrhi hrhi hr2.le hr2.le) Real.pi_pos.le
      (mul_nonneg hr2.le hr2.le)
  have hDlo : Lo (lo0 (mulLo (chk (piL : α)) (lo0 (mulLo (chk (subDn r3lo shi))
      (chk (subDn r3lo shi)))))) (Real.pi * (r3 - s) ^ 2) := by
    rw [sq]
    exact lo_lo0 (lo_mul (lo_chk_of fun _ => piLle) (lo_lo0 (lo_mul hrlo hrlo hr2.le hr2.le)
      (mul_nonneg hr2.le hr2.le)) Real.pi_pos.le (mul_nonneg hr2.le hr2.le)) (by positivity)
  have hP1 : ∀ i : Pat, (Real.pi * (r3 - s) ^ 2)⁻¹ * volume.real (D1 (r3 - s) ∩
      memOf (gdisk κ c t (nrm (pt3 r3)) x) (gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ))
        (gdisk κ c t (nrm (pt3 r3)) (pt3 r3)) ⁻¹' {(true, i)}) ≤ 1 := fun i => by
    rw [inv_mul_le_iff₀ hDpos, mul_one, ← Overlap.volume_real_D1 hr2]
    exact measureReal_mono inter_subset_left (Overlap.volume_D1_ne_top _)
  have hfl : ∀ n < 4, Lo ((preOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
      sw).fl.get n) (wP κ c t (pt2 r3 s φ) (pt3 r3) x true (patOf n)) := by
    intro n hn
    unfold wP Pw
    rw [hp2n]
    interval_cases n
    · exact flOf_spec f00 hDhi (nn _) hDpos
    · exact flOf_spec f10 hDhi (nn _) hDpos
    · exact flOf_spec f01 hDhi (nn _) hDpos
    · exact flOf_spec f11 hDhi (nn _) hDpos
  have hfu : ∀ n < 4, Hi ((preOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
      sw).fu.get n) (wP κ c t (pt2 r3 s φ) (pt3 r3) x true (patOf n)) := by
    intro n hn
    unfold wP Pw
    rw [hp2n]
    interval_cases n
    · exact fuOf_spec u00 hDlo (nn _) (hP1 _)
    · exact fuOf_spec u10 hDlo (nn _) (hP1 _)
    · exact fuOf_spec u01 hDlo (nn _) (hP1 _)
    · exact fuOf_spec u11 hDlo (nn _) (hP1 _)
  have hπlo : ∀ n < 4, Lo (MA.pilo.get n) (wP κ c t (pt2 r3 s φ) (pt3 r3) x false (patOf n) +
      wP κ c t (pt2 r3 s φ) (pt3 r3) x true (patOf n)) := fun n hn => by
    rw [wP_add]; exact MO.pilo n hn
  have hπhi : ∀ n < 4, Hi (MA.pihi.get n) (wP κ c t (pt2 r3 s φ) (pt3 r3) x false (patOf n) +
      wP κ c t (pt2 r3 s φ) (pt3 r3) x true (patOf n)) := fun n hn => by
    rw [wP_add]; exact MO.pihi n hn
  have hr2' : 0 < nrm (pt2 r3 s φ) := by rw [hp2n]; exact hr2
  have hxf : nrm (pt3 r3) < nrm x := by rw [hp3n]; linarith
  have hsum : ∑ i, (wP κ c t (pt2 r3 s φ) (pt3 r3) x false i +
      wP κ c t (pt2 r3 s φ) (pt3 r3) x true i) = 1 := by
    have h := Overlap.sum_Pw hr2' (measurableSet_gdisk κ c t (nrm (pt3 r3)) x)
      (measurableSet_gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ))
      (measurableSet_gdisk κ c t (nrm (pt3 r3)) (pt3 r3))
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wP; ring
  refine ⟨fun st => ⟨_, cState_sound st.1 st.2.1 st.2.2 hM hB
    (le_trans (add_le_add (add_le_add hν2 hν3) hν23) hA) (hν2.trans h2a) (hν3.trans h3a)
    (hν23.trans h23a) hC hta htb htU _ _ _ (wP κ c t (pt2 r3 s φ) (pt3 r3) x)
    (fun a i => Overlap.Pw_nonneg _ _ _ _ a i) hsum hfl hfu hπlo hπhi⟩, ?_⟩
  exact cState_le_corrDens hr2' hxf hR2 hR3 hM hB hν2 hν3 hν23 hC hta htb htU _ _ _ hfl hfu hπlo
    hπhi

end Gap2.Ovl

end

end TSPConstantL2
