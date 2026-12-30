/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsTrig

/-!
# G12 (v): the face jets of `baseJetsU`

* `Ctx.rank_le`, `Ctx.pw_nonneg`: the faces of a cell are ordered on the closed unit square
  (`φ_lo ≤ φ_hi`), so the face difference `pw` is nonnegative there;
* `faceU`, `ccU`: the face and its `cos` value as functions of `u`;
* **`Ctx.faceJet_sem`**: a certified `faceJet` of the leaf jets has first-order semantics and valid
  second-derivative rows for `faceU`, and its value outputs enclose `ccU` and `faceU`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox crd JVal JSem1 JDerH CentreOK boxLo boxHi jConst_sem
  jConst_derH)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (Box Jet)
open TSPCheckL2.Gap2.Cells (CellP Face CK cellConsts curveStates rankF linCorner corners faceJet
  St)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The face `Y` as a function of `u`. -/
def faceU (κ c t : ℝ) (X : CellR) (Y : FaceR) (u : MainCell.P3) : ℝ :=
  faceFn κ c t Y (r3U X u, sU κ c t X u)

/-- The `cos` value of the face `Y` (the constant itself for a constant face). -/
def ccU (κ c t : ℝ) (X : CellR) (Y : FaceR) (u : MainCell.P3) : ℝ :=
  match Y with
  | .const v => v
  | .c2 => ccR (w2U κ c t X u) (r3U X u) (sU κ c t X u)
  | .c3 => ccR (w3U κ c t X u) (r3U X u) (sU κ c t X u)

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

/-- The ranks order the faces on the closed unit square. -/
theorem rank_le {v w : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) {a b : Int}
    (ha : 0 ≤ a) (hb : b ≤ 3) (hab : a < b)
    (h2 : (a = 1 ∨ b = 1) → (curveStates L (cellConsts L P)).1 = 1)
    (h3 : (a = 2 ∨ b = 2) → (curveStates L (cellConsts L P)).2 = 1) :
    rankFn κ c t a (Rf X v, Sf κ c t X v w) ≤ rankFn κ c t b (Rf X v, Sf κ c t X v w) := by
  have hs := C.S_nonneg hv hw.1
  have c2 := fun h => C.curve_ok hs ((C.curve2 hv hw).one h)
  have c3 := fun h => C.curve_ok hs ((C.curve3 hv hw).one h)
  have hpi := Real.pi_pos
  have f23 := fun (x : (curveStates L (cellConsts L P)).1 = 1)
    (y : (curveStates L (cellConsts L P)).2 = 1) =>
    (face2_le_face3 C.hk hs ((C.curve2 hv hw).one x) ((C.curve3 hv hw).one y)).1
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl <;>
    simp only [rankFn_0, rankFn_1, rankFn_2, rankFn_3] <;> (try omega)
  all_goals first
    | exact (c2 (h2 (by simp))).1.le
    | exact (c3 (h3 (by simp))).1.le
    | exact hpi.le
    | exact f23 (h2 (by simp)) (h3 (by simp))
    | exact (c2 (h2 (by simp))).2.le
    | exact (c3 (h3 (by simp))).2.le

/-- **The face difference is nonnegative** on the closed unit square. -/
theorem pw_nonneg {v w : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    faceFn κ c t X.lo (Rf X v, Sf κ c t X v w) ≤ faceFn κ c t X.hi (Rf X v, Sf κ c t X v w) := by
  by_cases ha : P.aligned = true
  · have A := C.alignedF ha
    rw [C.faceVal C.hR.lo A.rl0, C.faceVal C.hR.hi A.rh0]
    have hb : rankF P.thi ≤ 3 := by
      cases e : P.thi with
      | const lo hi => rcases rankF_const lo hi with h | h | h <;> omega
      | c2 => rw [rankF_c2]; omega
      | c3 => rw [rankF_c3]; omega
    exact C.rank_le hv hw A.rl0 hb A.lt A.c2 A.c3
  · have hf := C.sf.faces
    rw [if_neg ha] at hf
    have lo := C.hR.lo
    have hi := C.hR.hi
    cases e1 : P.tlo with
    | c2 => rw [e1] at hf; simp at hf
    | c3 => rw [e1] at hf; simp at hf
    | const a0 a1 =>
      cases e2 : P.thi with
      | c2 => rw [e1, e2] at hf; simp at hf
      | c3 => rw [e1, e2] at hf; simp at hf
      | const b0 b1 =>
        rw [e1, e2] at hf
        rw [e1] at lo
        rw [e2] at hi
        simp only [Bool.and_eq_true] at hf
        have hlt := (ltC_spec' hf.1.1.2).2.2
        cases e3 : X.lo <;> cases e4 : X.hi <;> rw [e3] at lo <;> rw [e4] at hi <;>
          simp only [FaceRel] at lo hi <;> simp only [faceFn]
        linarith [lo.2.1, hi.1]

/-- The corner hull of a linear function of `(r₃, s)` on the image of a `u`-box. -/
theorem lc_encl {U : Box α} (hU : UOK U) (cw2 cw3 cr3 cs : ℤ) {u : MainCell.P3}
    (hu : u ∈ cbox (boxLo U) (boxHi U)) :
    Encl (linCorner L (corners (cellConsts L P) U) cw2 cw3 cr3 cs)
      (linR κ c t cw2 cw3 cr3 cs (r3U X u) (sU κ c t X u)) :=
  let ⟨m1, m2, _⟩ := hU.mem hu
  linCorner_encl C.hL C.hk C.ck hU.ub (fun _ h => C.sw_unit h) cw2 cw3 cr3 cs m1 m2

/-- **The face jets** of `baseJetsU`. -/
theorem faceJet_sem (hz : isFin (zeroDn : α) = true) {U : Box α} (hU : UOK U) {F : Face α}
    {Y : FaceR} (hF : FaceRel F Y) {cen : Option (Ival α × Ival α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α}
    (hcen : ∀ p, cen = some p →
      CentreOK (some p.1) (ccU κ c t X Y) (boxLo U) (boxHi U) hw ∧
      CentreOK (some p.2) (faceU κ c t X Y) (boxLo U) (boxHi U) hw)
    (hok : (faceJet L (r2J (cellConsts L P) U) (r3J (cellConsts L P) U) (w2J L (cellConsts L P) U)
      (w3J L (cellConsts L P) U) F (corners (cellConsts L P) U) cen hw).2 = St.ok) :
    JSem1 (faceJet L (r2J (cellConsts L P) U) (r3J (cellConsts L P) U) (w2J L (cellConsts L P) U)
        (w3J L (cellConsts L P) U) F (corners (cellConsts L P) U) cen hw).1.1
        (faceU κ c t X Y) (boxLo U) (boxHi U) ∧
      JDerH (faceJet L (r2J (cellConsts L P) U) (r3J (cellConsts L P) U)
        (w2J L (cellConsts L P) U) (w3J L (cellConsts L P) U) F (corners (cellConsts L P) U) cen
        hw).1.1 (faceU κ c t X Y) (boxLo U) (boxHi U) ∧
      ∀ u ∈ cbox (boxLo U) (boxHi U),
        Encl (faceJet L (r2J (cellConsts L P) U) (r3J (cellConsts L P) U)
          (w2J L (cellConsts L P) U) (w3J L (cellConsts L P) U) F (corners (cellConsts L P) U) cen
          hw).1.2.1 (ccU κ c t X Y u) ∧
        Encl (faceJet L (r2J (cellConsts L P) U) (r3J (cellConsts L P) U)
          (w2J L (cellConsts L P) U) (w3J L (cellConsts L P) U) F (corners (cellConsts L P) U) cen
          hw).1.2.2 (faceU κ c t X Y u) := by
  cases F with
  | const lo hi =>
    cases Y with
    | const v =>
      have hI : Encl (Ival.mkChk lo hi true : Ival α) v := Encl.mkChk fun _ _ _ => ⟨hF.1, hF.2.1⟩
      exact ⟨jConst_sem hI _ _, jConst_derH v _ _, fun u _ => ⟨hI, hI⟩⟩
    | c2 => simp [FaceRel] at hF
    | c3 => simp [FaceRel] at hF
  | c2 =>
    cases Y with
    | c2 =>
      exact curveJet_sem hz (C.r2J_sem1 hU) (C.r3J_sem1 hU) (C.w2J_sem1 hU) (C.r2J_derH hU)
        (C.r3J_derH U) (C.w2J_derH hU) (cw2 := 1) (cw3 := 0) (by simp) (by norm_num)
        (fun u hu => ⟨(C.lc_encl hU 1 0 0 (-1) hu).congr (by unfold linR; push_cast; ring),
          (C.lc_encl hU 1 0 0 1 hu).congr (by unfold linR; push_cast; ring),
          (C.lc_encl hU (-1) (-0) 2 (-1) hu).congr (by unfold linR; push_cast; ring),
          (C.lc_encl hU 1 0 2 (-1) hu).congr (by unfold linR; push_cast; ring)⟩) hcen hok
    | _ => simp [FaceRel] at hF
  | c3 =>
    cases Y with
    | c3 =>
      exact curveJet_sem hz (C.r2J_sem1 hU) (C.r3J_sem1 hU) (C.w3J_sem1 hU) (C.r2J_derH hU)
        (C.r3J_derH U) (C.w3J_derH U) (cw2 := 0) (cw3 := 1) (by simp) (by norm_num)
        (fun u hu => ⟨(C.lc_encl hU 0 1 0 (-1) hu).congr (by unfold linR; push_cast; ring),
          (C.lc_encl hU 0 1 0 1 hu).congr (by unfold linR; push_cast; ring),
          (C.lc_encl hU (-0) (-1) 2 (-1) hu).congr (by unfold linR; push_cast; ring),
          (C.lc_encl hU 0 1 2 (-1) hu).congr (by unfold linR; push_cast; ring)⟩) hcen hok
    | _ => simp [FaceRel] at hF

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
