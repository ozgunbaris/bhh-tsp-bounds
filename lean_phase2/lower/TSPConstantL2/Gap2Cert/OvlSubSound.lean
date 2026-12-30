/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlPtSound

/-!
# Soundness of the overlap checker: the checks of `corrBox` and the statuses of a sub-piece

* `facts_of`: what the checks `gateOK`, `boxOK`, `ctxOK` of `corrBox` give at a configuration
  (`Facts`, with the hypotheses `CfgHyp` on the configuration);
* `sub_sound`: at a far point `x` of a kept sub-piece, the true count state is among the
  enumerated states, and `x ∉ R₂ ∪ R₃`.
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

/-! ## The hypotheses and the checks -/

/-- The real hypotheses at a configuration `(r₃, s, φ)` of the box: the level, `1 - κ`, the
sector table, the box, `r₂ > 0` and the main areas. -/
structure CfgHyp (Lv : OvlLevel α) (κ c t : ℝ) (r3lo r3hi slo shi phlo phhi : α)
    (ang : Array α) (CS : Array (Ival α × Ival α)) (MA : MainBox α) (r3 s φ : ℝ) : Prop where
  hK : KapOk κ
  hL : LevelValid Lv.L κ c t
  homk : Encl Lv.omk (1 - κ)
  hT : TableOK ang CS
  r_lo : vl r3lo ≤ r3
  r_hi : r3 ≤ vl r3hi
  s_lo : vl slo ≤ s
  s_hi : s ≤ vl shi
  ph_lo : vl phlo ≤ φ
  ph_hi : φ ≤ vl phhi
  r2pos : 0 < r3 - s
  s0 : 0 ≤ s
  hMA : MainOK MA κ c t (pt2 r3 s φ) (pt3 r3)

/-- What the checks of `corrBox` give at a configuration. -/
structure Facts (Lv : OvlLevel α) (κ c t : ℝ) (r3lo r3hi slo shi phlo phhi : α)
    (ugrid : Array α) (nth nsub : Nat) (ang : Array α) (CS : Array (Ival α × Ival α))
    (MA : MainBox α) (r3 s φ : ℝ) : Prop where
  H : CfgHyp Lv κ c t r3lo r3hi slo shi phlo phhi ang CS MA r3 s φ
  hC : constOK α = true
  h12 : isNonneg (ofDyadicDn 1 1 : α) = true
  hA : sectorOK ang = true
  ikok : Lv.L.ik.ok = true
  g2 : 2 ≤ ugrid.size
  g0 : isNonneg (ugrid.getD 0 zeroDn) = true
  ginc : ∀ q < ugrid.size - 1, ltC (ugrid.getD q zeroDn) (ugrid.getD (q + 1) zeroDn) = true
  hr3lo : pos r3lo = true
  hnth : 0 < nth
  hnsub : 0 < nsub
  BH : BoxHyp Lv.L κ c t r3lo r3hi slo shi phlo phhi r3 s φ
  hX : ctxOK (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) = true

theorem ltE_fin {a b : α} (h : ltE a b = true) : fin a = true ∧ fin b = true := by
  simp only [ltE, Bool.and_eq_true] at h
  exact h.1

theorem kap_k1 {κ : ℝ} (h : KapOk κ) : 1 ≤ 1 / κ := by
  rw [le_div_iff₀ h.pos]; linarith [h.lt1]

theorem kap_k2 {κ : ℝ} (h : KapOk κ) : 1 / κ ≤ 2 := by
  rw [div_le_iff₀ h.pos]; linarith [h.half]

variable {Lv : OvlLevel α} {κ c t : ℝ} {r3lo r3hi slo shi phlo phhi : α} {ugrid : Array α}
  {nth nsub : Nat} {ang : Array α} {CS : Array (Ival α × Ival α)} {MA : MainBox α} {r3 s φ : ℝ}

/-- **The checks of `corrBox`** at a configuration. -/
theorem facts_of (H : CfgHyp Lv κ c t r3lo r3hi slo shi phlo phhi ang CS MA r3 s φ)
    (hG : gateOK Lv r3lo ugrid nth nsub ang = true) (hB : boxOK r3lo r3hi slo shi phlo phhi = true)
    (hX : ctxOK (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) = true) :
    Facts Lv κ c t r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA r3 s φ := by
  simp only [gateOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hG
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z0, z1⟩, p1⟩, p2⟩, hh⟩, sec⟩, ok⟩, -⟩, -⟩, ⟨⟨g2, g0⟩, g3⟩⟩, ps⟩, nt⟩,
    ns⟩ := hG
  have hB' := hB
  simp only [boxOK, Bool.and_eq_true] at hB'
  obtain ⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, -⟩, -⟩, -⟩ := hB'
  have hC : constOK α = true := by simp [constOK, z0, z1, p1, p2]
  have hX' := hX
  simp only [ctxOK, Bool.and_eq_true] at hX'
  have dok : (boxDiscs Lv.L r3lo r3hi slo shi phlo phhi).ok = true := hX'.1.1.1.1.1.1.1
  refine ⟨H, hC, hh, sec, ok, g2, g0, g3, ps, nt, ns, ?_, hX⟩
  exact ⟨hC, H.hL, kap_k1 H.hK, kap_k2 H.hK, dok, (ltE_fin e2).1, (ltE_fin e2).2, (ltE_fin e3).1,
    (ltE_fin e3).2, H.r_lo, H.r_hi, H.s_lo, H.s_hi, H.ph_lo, H.ph_hi⟩

/-! ## Distances and discs in polar form -/

theorem ed_polar_eq (ρ1 ρ2 θ1 θ2 : ℝ) :
    ed (smulPt ρ1 (ePt θ1)) (smulPt ρ2 (ePt θ2)) =
      Real.sqrt (ρ1 ^ 2 + ρ2 ^ 2 - 2 * ρ1 * ρ2 * Real.cos (θ1 - θ2)) := by
  rw [← ed_polar_sq, Real.sqrt_sq (Overlap.ed_nonneg _ _)]

/-- `|x - q e(ψ)|` in the polar coordinates of `x`. -/
theorem dist_polar (x : Pt) (q ψ : ℝ) :
    euclidDist x (smulPt q (ePt ψ)) =
      Real.sqrt (nrm x ^ 2 + q ^ 2 - 2 * nrm x * q * Real.cos (argPt x - ψ)) := by
  have h := ed_polar_eq (nrm x) q (argPt x) ψ
  rw [← polar_eq_smulPt x] at h
  exact h

/-- `g_{r₃}` increases along the steps of the checker (`κ ≤ 1`). -/
theorem gR_mono {κ c t a b a' b' : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (ha : a ≤ a')
    (hb : b - a ≤ b' - a') : gR κ c t a b ≤ gR κ c t a' b' := by
  unfold gR
  have h0 : 0 ≤ b' - b := by linarith
  have h1 : b' - b ≤ (b' - b) / κ := by rw [le_div_iff₀ hκ]; nlinarith
  have e : (b' - c - t) / κ = (b - c - t) / κ + (b' - b) / κ := by ring
  linarith

/-- The sub-piece checks of `subOf`. -/
theorem subOf_some {X : Ctx α} {U : UStep α} {a0 a1 : α} {sts : Array (Int × Int × Int)}
    (h : (subOf X U a0 a1).1 = some sts) :
    isFin a0 = true ∧ isFin a1 = true ∧ isFin (subDn a0 X.phhi) = true ∧
      isFin (subUp a1 X.phlo) = true ∧ isNonneg U.rho0 = true ∧ isFin U.rho1 = true ∧
      (distRange U.rho0 U.rho1 X.r3lo X.r3hi a0 a1).1.2 = true ∧ U.r3x.2 = true ∧
      ltC U.r3x.1 (distRange U.rho0 U.rho1 X.r3lo X.r3hi a0 a1).1.1 = true ∧
      (distRange U.rho0 U.rho1 X.r2lo X.r2hi (subDn a0 X.phhi) (subUp a1 X.phlo)).1.2 = true ∧
      U.r2x.2 = true ∧
      ltC U.r2x.1
        (distRange U.rho0 U.rho1 X.r2lo X.r2hi (subDn a0 X.phhi) (subUp a1 X.phlo)).1.1 = true ∧
      sts = statesOf (svOf X U
        (distRange U.rho0 U.rho1 X.r2lo X.r2hi (subDn a0 X.phhi) (subUp a1 X.phlo))
        (distRange U.rho0 U.rho1 X.r3lo X.r3hi a0 a1)) := by
  unfold subOf at h
  dsimp only at h
  split_ifs at h with c1 c2 c3 c4 <;> simp only [Option.some.injEq, reduceCtorEq] at h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at c1 c2 c3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.symm⟩ <;> tauto

/-! ## The statuses of a sub-piece -/

/-- **The true count state of a far point of a kept sub-piece is enumerated**, and the point lies
outside `R₂ ∪ R₃`. -/
theorem sub_sound (F : Facts Lv κ c t r3lo r3hi slo shi phlo phhi ugrid nth nsub ang CS MA r3 s φ)
    {ua ub A0 Ahi : α} {Mok : Bool} (fua : fin ua = true) (fub : fin ub = true)
    (hua : 0 ≤ vl ua) {a0 a1 : α} {sts : Array (Int × Int × Int)}
    (hS : (subOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
      (mkU (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) ua ub A0 Ahi Mok)
        a0 a1).1 = some sts)
    {x : Pt} (hx : x ∈ polarPiece (r3 + vl ua) (r3 + vl ub) (vl a0) (vl a1)) :
    (k0Z κ c t (pt2 r3 s φ) (pt3 r3) x, m2eZ κ c t (pt2 r3 s φ) (pt3 r3) x,
        m3eZ κ c t (pt2 r3 s φ) (pt3 r3) x) ∈ sts ∧
      x ∉ regR κ (pt2 r3 s φ) ∧ x ∉ regR κ (pt3 r3) := by
  obtain ⟨fa0, fa1, fd0, fd1, nr0, fr1, d3ok, r3xok, d3lt, d2ok, r2xok, d2lt, hsts⟩ :=
    subOf_some hS
  dsimp only [mkU, mkCtx] at fd0 fd1 nr0 fr1 d3ok r3xok d3lt d2ok r2xok d2lt
  have H := F.H
  have hκ := H.hK.pos
  have hκ1 := H.hK.lt1
  obtain ⟨hr2lo, fr2hi, -, -, -, -, -, -⟩ := F.BH.okParts
  obtain ⟨fr2lo, pr2lo⟩ := pos_spec hr2lo
  obtain ⟨fr3lo, pr3lo⟩ := pos_spec F.hr3lo
  have W := F.BH.whyp
  have fr3hi := W.fhi
  have hr3 : 0 < r3 := lt_of_lt_of_le pr3lo H.r_lo
  have hx1 : r3 + vl ua < nrm x := hx.1
  have hx2 : nrm x ≤ r3 + vl ub := hx.2.1
  have hx3 : vl a0 < argPt x := hx.2.2.1
  have hx4 : argPt x ≤ vl a1 := hx.2.2.2
  obtain ⟨fr0, vr0⟩ := DirArithModel.isNonneg_sound nr0
  have r0le := DirArithModel.addDn_le r3lo ua fr3lo fua fr0
  have r1ge := DirArithModel.le_addUp r3hi ub fr3hi fub fr1
  have h11 : vl (addDn r3lo ua) ≤ nrm x := by linarith [H.r_lo]
  have h12 : nrm x ≤ vl (addUp r3hi ub) := by linarith [H.r_hi]
  have r2l := val_subDn_le fr3lo F.BH.fshi fr2lo
  have r2h := le_val_subUp fr3hi F.BH.fslo fr2hi
  have h21 : vl (subDn r3lo shi) ≤ r3 - s := by linarith [H.r_lo, H.s_hi]
  have h22 : r3 - s ≤ vl (subUp r3hi slo) := by linarith [H.r_hi, H.s_lo]
  have dl := val_subDn_le fa0 F.BH.fphhi fd0
  have dh := le_val_subUp fa1 F.BH.fphlo fd1
  have hd1 : vl (subDn a0 phhi) ≤ argPt x - φ := by linarith [H.ph_hi]
  have hd2 : argPt x - φ ≤ vl (subUp a1 phlo) := by linarith [H.ph_lo]
  -- the distances
  have d2e : euclidDist x (pt2 r3 s φ) = Real.sqrt (nrm x ^ 2 + (r3 - s) ^ 2 -
      2 * nrm x * (r3 - s) * Real.cos (argPt x - φ)) := dist_polar x _ _
  have d3e : euclidDist x (pt3 r3) = Real.sqrt (nrm x ^ 2 + r3 ^ 2 -
      2 * nrm x * r3 * Real.cos (argPt x - 0)) := by
    rw [Overlap.pt3_eq]; exact dist_polar x _ _
  have hd3 : vl a0 ≤ argPt x - 0 := by rw [sub_zero]; exact hx3.le
  have hd4 : argPt x - 0 ≤ vl a1 := by rw [sub_zero]; exact hx4
  have L3 := distRange_lo F.hC (nrm_nonneg x) h11 h12 pr3lo H.r_lo H.r_hi hd3 hd4
  have U3 := distRange_hi F.hC h11 h12 vr0 pr3lo.le H.r_lo H.r_hi hd3 hd4
  have L2 := distRange_lo F.hC (nrm_nonneg x) h11 h12 pr2lo h21 h22 hd1 hd2
  have U2 := distRange_hi F.hC h11 h12 vr0 pr2lo.le h21 h22 hd1 hd2
  rw [← d3e] at L3 U3
  rw [← d2e] at L2 U2
  -- `x ∉ R₂ ∪ R₃`
  have hik : Hi (chk Lv.L.ik.hi) (1 / κ) := fun h => ⟨h, H.hL.1.le_hi F.ikok⟩
  have hp3n : nrm (pt3 r3) = r3 := nrm_pt3' hr3.le
  have hp2n : nrm (pt2 r3 s φ) = r3 - s := nrm_pt2' H.r2pos.le
  have hR3 : x ∉ regR κ (pt3 r3) := by
    refine not_mem_regR_of ?_
    obtain ⟨-, v3x⟩ := hi_mul (hi_chk ub) hik (by linarith) (by positivity) r3xok
    obtain ⟨-, -, lt3⟩ := ltC_spec d3lt
    obtain ⟨-, v3⟩ := L3 d3ok
    rw [hp3n, div_eq_mul_one_div]
    have : (nrm x - r3) * (1 / κ) ≤ vl ub * (1 / κ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hR2 : x ∉ regR κ (pt2 r3 s φ) := by
    refine not_mem_regR_of ?_
    have hA : Hi (chk (addUp shi ub)) (s + vl ub) := hi_chk_of fun h => by
      have := DirArithModel.le_addUp shi ub F.BH.fshi fub h
      linarith [H.s_hi]
    obtain ⟨-, v2x⟩ := hi_mul hA hik (by linarith [H.s0]) (by positivity) r2xok
    obtain ⟨-, -, lt2⟩ := ltC_spec d2lt
    obtain ⟨-, v2⟩ := L2 d2ok
    rw [hp2n, div_eq_mul_one_div]
    have : (nrm x - (r3 - s)) * (1 / κ) ≤ (s + vl ub) * (1 / κ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine ⟨?_, hR2, hR3⟩
  -- the statuses
  have hκ1' := hκ1.le
  have hgl : Lo ((gPt Lv.L ua r3lo).lo, (gPt Lv.L ua r3lo).ok) (gR κ c t r3 (nrm x)) :=
    (lo_of_encl (gPt_encl H.hL ua r3lo)).mono (gR_mono hκ hκ1' H.r_lo (by linarith))
  have hgh : Hi ((gPt Lv.L ub r3hi).hi, (gPt Lv.L ub r3hi).ok) (gR κ c t r3 (nrm x)) :=
    (hi_of_encl (gPt_encl H.hL ub r3hi)).mono (gR_mono hκ hκ1' H.r_hi (by linarith))
  have hw2l : Lo ((wIv Lv.L r3lo ((Ival.point r3lo).sub (Ival.point shi))).lo,
      (wIv Lv.L r3lo ((Ival.point r3lo).sub (Ival.point shi))).ok) (gR κ c t r3 (r3 - s)) :=
    (lo_of_encl (wIv_encl H.hL r3lo ((Encl.point r3lo).sub (Encl.point shi)))).mono
      (gR_mono hκ hκ1' H.r_lo (by linarith [H.s_hi]))
  have hw2h : Hi ((wIv Lv.L r3hi ((Ival.point r3hi).sub (Ival.point slo))).hi,
      (wIv Lv.L r3hi ((Ival.point r3hi).sub (Ival.point slo))).ok) (gR κ c t r3 (r3 - s)) :=
    (hi_of_encl (wIv_encl H.hL r3hi ((Encl.point r3hi).sub (Encl.point slo)))).mono
      (gR_mono hκ hκ1' H.r_hi (by linarith [H.s_lo]))
  have w3e : ∀ r : α, Encl (((Lv.omk.mul (Ival.point r)).add Lv.L.ct).mul Lv.L.ik)
      (gR κ c t (vl r) (vl r)) := fun r =>
    (((H.homk.mul (Encl.point r)).add H.hL.2.2.1).mul H.hL.1).congr
      (by unfold gR; field_simp; ring)
  have hw3l := (lo_of_encl (w3e r3lo)).mono (gR_mono (c := c) (t := t) hκ hκ1' H.r_lo
    (b' := r3) (by linarith))
  have hw3h := (hi_of_encl (w3e r3hi)).mono (gR_mono (c := c) (t := t) hκ hκ1' H.r_hi
    (b := r3) (by linarith))
  have mX : ∀ p : Pt, p ∈ gdisk κ c t (nrm (pt3 r3)) x ↔ euclidDist x p ≤ gR κ c t r3 (nrm x) :=
    fun p => by
      rw [hp3n]
      show euclidDist p x ≤ _ ↔ _
      rw [BHHBounds.euclidDist_symm]; rfl
  have m2 : x ∈ gdisk κ c t (nrm (pt3 r3)) (pt2 r3 s φ) ↔
      euclidDist x (pt2 r3 s φ) ≤ gR κ c t r3 (r3 - s) := by
    show euclidDist _ _ ≤ _ ↔ _
    rw [hp3n, hp2n]; rfl
  have m3 : x ∈ gdisk κ c t (nrm (pt3 r3)) (pt3 r3) ↔
      euclidDist x (pt3 r3) ≤ gR κ c t r3 r3 := by
    show euclidDist _ _ ≤ _ ↔ _
    rw [hp3n]; rfl
  have hag : List.Forall₂ Agree
      (svOf (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA)
        (mkU (mkCtx Lv r3lo r3hi slo shi phlo phhi nth nsub ang CS MA) ua ub A0 Ahi Mok)
        (distRange (addDn r3lo ua) (addUp r3hi ub) (subDn r3lo shi) (subUp r3hi slo)
          (subDn a0 phhi) (subUp a1 phlo))
        (distRange (addDn r3lo ua) (addUp r3hi ub) r3lo r3hi a0 a1))
      (trueBits κ c t (pt2 r3 s φ) (pt3 r3) x) := by
    unfold svOf trueBits
    dsimp only [mkU, mkCtx]
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
      (.cons ?_ .nil))))))))
    · refine agree_of (by split_ifs <;> simp) (bitZ_01 _) (fun h => ?_) (fun h => ?_)
      · split_ifs at h with k1 k2
        · have := origin_mem_of_koSure H.hL H.hK k1 H.r_hi (x := x) (by linarith)
          rw [hp3n]; simp [bitZ, this]
        · exact absurd h (by decide)
      · split_ifs at h with k1 k2
        · exact absurd h (by decide)
        · have := origin_not_mem_of_koNever H.hL H.hK k2 H.r_lo (x := x) (by linarith)
          rw [hp3n]; simp [bitZ, this]
    · exact agree_stOf L2 U2 hgl hgh (mX _)
    · exact agree_stOf L3 U3 hgl hgh (mX _)
    · exact agree_stOf L2 U2 hw2l hw2h m2
    · exact agree_stOf L3 U3 hw3l hw3h m3
    · exact agree_stOK H.hMA.sO2
    · exact agree_stOK H.hMA.sP3
    · exact agree_stOK H.hMA.sO3
    · exact agree_stOK H.hMA.sP2
  have hm := mem_statesOf hag
  rw [stateOfBits_true] at hm
  rw [hsts]
  exact hm

end Gap2.Ovl

end

end TSPConstantL2
