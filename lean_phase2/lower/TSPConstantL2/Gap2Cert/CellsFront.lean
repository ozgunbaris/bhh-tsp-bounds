/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsBase2

/-!
# G12 (v): semantics of `baseJetsU` (all fields but `d₂₃`)

`bjU` is `baseJetsU` written with the named jets of `CellsJet`, `CellsBase2` (`baseJetsU_eq`, by
`rfl`). **`Ctx.front_sem`**: on a `u`-box in the unit cube with centre data `BCOK` (or none), a
certified `baseJetsU` has jets with first-order semantics and valid second-derivative rows
(`USem`) for `r₃, s, r₂, w₂, w₃`, the faces, `φ`, `cos φ`, `sin φ`, `p₂`, and (where `r₂ ≥ 0`)
`ρ · Jac`; the returned centre values enclose the face quantities (`FrontOK`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox crd JVal JSem1 JDerH CentreOK boxLo boxHi jAdd_sem jSub_sem
  jMul_sem jScale_sem jAdd_derH jSub_derH jMul_derH jScale_derH derH_of_rows raise0_encl gaussF
  piI_encl fourPi2_encl rhoF)
open TSPCheckL2.Gap2 (LevelC expNegIv)
open TSPCheckL2.Gap2.MainCell (Box Jet jSub jAdd jMul jScale raise0 twoI piI fourPi2)
open TSPCheckL2.Gap2.Cells (CellP Face CK cellConsts trigR fn1 isectV zeroPi St emptyI corners
  faceJet tightO BC BaseU baseJetsU d23U)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- `baseJetsU` with named jets. -/
def bjU (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (cen : Option (BC α))
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) : BaseU α × St :=
  let C := corners K U
  if emptyI C.r0 || emptyI C.r1 || emptyI C.s00 || emptyI C.s01 || emptyI C.s10 || emptyI C.s11
  then (BaseU.dummy, St.empty) else
  let FLr := faceJet L (r2J K U) (r3J K U) (w2J L K U) (w3J L K U) P.tlo C
    (cen.map fun c => (c.ccl, c.pl)) hw
  if FLr.2 != St.ok then (BaseU.dummy, FLr.2) else
  let FHr := faceJet L (r2J K U) (r3J K U) (w2J L K U) (w3J L K U) P.thi C
    (cen.map fun c => (c.cch, c.ph)) hw
  if FHr.2 != St.ok then (BaseU.dummy, FHr.2) else
  let PW := tightO (pw0J FLr.1.1 FHr.1.1) (cen.map (·.pw)) hw
  if emptyI PW.v then (BaseU.dummy, St.empty) else
  let PH1 := tightO (jAdd FLr.1.1 (jMul 2 (f3J K U) PW)) (cen.map (·.phi)) hw
  let ph := isectV PH1 zeroPi
  if emptyI ph.v then (BaseU.dummy, St.empty) else
  if !ph.v.ok then (BaseU.dummy, St.uncert) else
  let dj := d23U (r3J K U) (sJ K U) ph (r2J K U)
  if !dj.2 then (BaseU.dummy, St.empty) else
  if emptyI (jacJ K U PW).v then (BaseU.dummy, St.empty) else
  (⟨⟨r3J K U, sJ K U, ph, r2J K U, w2J L K U, w3J L K U, coJ ph, siJ ph, jMul 2 (r2J K U) (coJ ph),
    jMul 2 (r2J K U) (siJ ph), dj.1, rhoJacJ K U (r2J K U) (r3J K U) PW⟩, FLr.1.1, FHr.1.1,
    ⟨FLr.1.2.1, FLr.1.2.2, FHr.1.2.1, FHr.1.2.2, PW.v, PH1.v⟩⟩, St.ok)

theorem baseJetsU_eq (L : LevelC α) (P : CellP α) (K : CK α) (U : Box α) (cen : Option (BC α))
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) : baseJetsU L P K U cen hw = bjU L P K U cen hw := rfl

/-! ## Semantics records -/

/-- First-order semantics and valid second-derivative rows. -/
def USem (J : Jet α) (F : MainCell.P3 → ℝ) (a b : Fin 3 → ℝ) : Prop := JSem1 J F a b ∧ JDerH J F a b

section USemRules

variable {a b : Fin 3 → ℝ} {A B : Jet α} {f g : MainCell.P3 → ℝ}

theorem USem.add (hA : USem A f a b) (hB : USem B g a b) :
    USem (jAdd A B) (fun u => f u + g u) a b := ⟨jAdd_sem hA.1 hB.1, jAdd_derH hA.2 hB.2⟩

theorem USem.sub (hA : USem A f a b) (hB : USem B g a b) :
    USem (jSub A B) (fun u => f u - g u) a b := ⟨jSub_sem hA.1 hB.1, jSub_derH hA.2 hB.2⟩

theorem USem.mul (hA : USem A f a b) (hB : USem B g a b) :
    USem (jMul 2 A B) (fun u => f u * g u) a b :=
  ⟨jMul_sem 2 hA.1 hB.1, jMul_derH 2 hA.1.1 hB.1.1 hA.2 hB.2⟩

theorem USem.scale {c : Ival α} {κ : ℝ} (hc : Encl c κ) (hA : USem A f a b) :
    USem (jScale c A) (fun u => κ * f u) a b := ⟨jScale_sem hc hA.1, jScale_derH hc hA.2⟩

theorem USem.congr (hA : USem A f a b) (e : ∀ u, f u = g u) : USem A g a b :=
  ⟨(funext e : f = g) ▸ hA.1, hA.2.congr e⟩

end USemRules

/-- The centre values of `baseJetsU` as centre data on a box. -/
structure BCOK (bc : BC α) (κ c t : ℝ) (X : CellR) (a b : Fin 3 → ℝ)
    (hw : TSPCheckL2.Gap2.MainCell.T3 α) : Prop where
  ccl : CentreOK (some bc.ccl) (ccU κ c t X X.lo) a b hw
  pl : CentreOK (some bc.pl) (faceU κ c t X X.lo) a b hw
  cch : CentreOK (some bc.cch) (ccU κ c t X X.hi) a b hw
  ph : CentreOK (some bc.ph) (faceU κ c t X X.hi) a b hw
  pw : CentreOK (some bc.pw) (pwU κ c t X) a b hw
  phi : CentreOK (some bc.phi) (phU κ c t X) a b hw

/-- The semantics of the fields of `baseJetsU` but `d₂₃`. -/
structure FrontOK (B : BaseU α) (κ c t : ℝ) (X : CellR) (a b : Fin 3 → ℝ) : Prop where
  r3 : USem B.b.r3 (r3U X) a b
  s : USem B.b.s (sU κ c t X) a b
  r2 : USem B.b.r2 (r2U κ c t X) a b
  w2 : USem B.b.w2 (w2U κ c t X) a b
  w3 : USem B.b.w3 (w3U κ c t X) a b
  fl : USem B.fl (faceU κ c t X X.lo) a b
  fh : USem B.fh (faceU κ c t X X.hi) a b
  ph : USem B.b.ph (phU κ c t X) a b
  phok : B.b.ph.v.ok = true
  co : USem B.b.co (fun u => Real.cos (phU κ c t X u)) a b
  si : USem B.b.si (fun u => Real.sin (phU κ c t X u)) a b
  p2x : USem B.b.p2x (fun u => r2U κ c t X u * Real.cos (phU κ c t X u)) a b
  p2y : USem B.b.p2y (fun u => r2U κ c t X u * Real.sin (phU κ c t X u)) a b
  rho : (∀ u ∈ cbox a b, 0 ≤ r2U κ c t X u) → USem B.b.rho (rhoU κ c t X) a b
  bc : ∀ u ∈ cbox a b, Encl B.bc.ccl (ccU κ c t X X.lo u) ∧ Encl B.bc.pl (faceU κ c t X X.lo u) ∧
    Encl B.bc.cch (ccU κ c t X X.hi u) ∧ Encl B.bc.ph (faceU κ c t X X.hi u) ∧
    Encl B.bc.pw (pwU κ c t X u) ∧ Encl B.bc.phi (phU κ c t X u)

theorem rhoU_eq (κ c t : ℝ) (X : CellR) (u : MainCell.P3) :
    rhoU κ c t X u = 4 * Real.pi ^ 2 * r3U X u * (r3U X u - sU κ c t X u) ^ 3 * gaussF (r3U X u) *
      ((X.r3b - X.r3a) * swU κ c t X u * (((X.fhn / X.fhd : ℝ) - X.fln / X.fld) * pwU κ c t X u)) :=
  rfl

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem fU_mem {u : MainCell.P3} (h : u.2.2 ∈ Icc (0 : ℝ) 1) : 0 ≤ fU X u ∧ fU X u ≤ 1 := by
  have := C.df_pos; have := C.fl_nonneg; have := C.fh_le_one
  unfold fU
  constructor <;> nlinarith [h.1, h.2]

theorem pwU_nonneg {U : Box α} (hU : UOK U) {u : MainCell.P3} (hu : u ∈ cbox (boxLo U) (boxHi U)) :
    0 ≤ pwU κ c t X u := by
  obtain ⟨-, -, -, m1, m2, -⟩ := hU.mem hu
  exact sub_nonneg.2 (C.pw_nonneg m1 m2)

theorem phU_range {U : Box α} (hU : UOK U) {u : MainCell.P3} (hu : u ∈ cbox (boxLo U) (boxHi U)) :
    0 ≤ phU κ c t X u ∧ phU κ c t X u ≤ Real.pi := by
  obtain ⟨-, -, -, -, -, m3⟩ := hU.mem hu
  have hp := C.pwU_nonneg hU hu
  obtain ⟨f0, f1⟩ := C.fU_mem m3
  have l := C.face_range C.hR.lo (r3U X u, sU κ c t X u)
  have h := C.face_range C.hR.hi (r3U X u, sU κ c t X u)
  unfold phU
  unfold pwU faceU at *
  constructor <;> nlinarith

/-- **The fields of `baseJetsU` but `d₂₃`.** -/
theorem front_sem {U : Box α} (hU : UOK U) {cen : Option (BC α)}
    {hw : TSPCheckL2.Gap2.MainCell.T3 α}
    (hcen : ∀ bc, cen = some bc → BCOK bc κ c t X (boxLo U) (boxHi U) hw)
    (hok : (baseJetsU L P (cellConsts L P) U cen hw).2 = St.ok) :
    FrontOK (baseJetsU L P (cellConsts L P) U cen hw).1 κ c t X (boxLo U) (boxHi U) := by
  obtain ⟨hz, -⟩ := unitOK_spec C.hu
  have cOK : ∀ {F : MainCell.P3 → ℝ} (sel : BC α → Ival α),
      (∀ bc, cen = some bc → CentreOK (some (sel bc)) F (boxLo U) (boxHi U) hw) →
      CentreOK (cen.map sel) F (boxLo U) (boxHi U) hw := by
    intro F sel h cv hv
    obtain ⟨bc, hb, rfl⟩ := Option.map_eq_some_iff.1 hv
    exact h bc hb _ rfl
  have cL : ∀ p, cen.map (fun c => (c.ccl, c.pl)) = some p →
      CentreOK (some p.1) (ccU κ c t X X.lo) (boxLo U) (boxHi U) hw ∧
      CentreOK (some p.2) (faceU κ c t X X.lo) (boxLo U) (boxHi U) hw := by
    intro p hp
    obtain ⟨bc, hb, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨(hcen bc hb).ccl, (hcen bc hb).pl⟩
  have cH : ∀ p, cen.map (fun c => (c.cch, c.ph)) = some p →
      CentreOK (some p.1) (ccU κ c t X X.hi) (boxLo U) (boxHi U) hw ∧
      CentreOK (some p.2) (faceU κ c t X X.hi) (boxLo U) (boxHi U) hw := by
    intro p hp
    obtain ⟨bc, hb, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨(hcen bc hb).cch, (hcen bc hb).ph⟩
  rw [baseJetsU_eq] at hok ⊢
  unfold bjU at hok ⊢
  dsimp only at hok ⊢
  split_ifs at hok ⊢ with e0 e1 e2 e3 e4 e5 e6 e7
  all_goals try (simp only at hok; first
    | exact absurd hok (by decide)
    | exact absurd hok (by simpa using e1)
    | exact absurd hok (by simpa using e2))
  have hFL := by simpa using e1
  have hFH := by simpa using e2
  have SL := C.faceJet_sem hz hU C.hR.lo cL hFL
  have SH := C.faceJet_sem hz hU C.hR.hi cH hFH
  have s3 : USem (r3J (cellConsts L P) U) (r3U X) (boxLo U) (boxHi U) :=
    ⟨C.r3J_sem1 hU, C.r3J_derH U⟩
  have s2 : USem (r2J (cellConsts L P) U) (r2U κ c t X) (boxLo U) (boxHi U) :=
    ⟨C.r2J_sem1 hU, C.r2J_derH hU⟩
  have SPWs := USem.sub ⟨SH.1, SH.2.1⟩ ⟨SL.1, SL.2.1⟩
  have SPW0 := raise0J_sem SPWs.1 SPWs.2 (F := pwU κ c t X) (fun u hu => C.pwU_nonneg hU hu)
  have SPW := tightO_sem SPW0.1 SPW0.2 (cOK (·.pw) fun bc hb => (hcen bc hb).pw)
  have SPH0 := USem.add ⟨SL.1, SL.2.1⟩ (USem.mul ⟨C.f3J_sem1 hU, C.f3J_derH U⟩ SPW)
  have SPH1 := tightO_sem SPH0.1 SPH0.2 (F := phU κ c t X)
    (cOK (·.phi) fun bc hb => (hcen bc hb).phi)
  have Sph : USem _ (phU κ c t X) (boxLo U) (boxHi U) :=
    ⟨isectV_sem1 SPH1.1 fun u hu =>
      zeroPi_encl hz (C.phU_range hU hu).1 (C.phU_range hU hu).2, isectV_derH SPH1.2⟩
  obtain ⟨Sco, Ssi⟩ := trigJ_sem C.hu Sph.1 Sph.2 (by simpa [pw0J] using e5) fun u hu => C.phU_range hU hu
  refine ⟨s3, ⟨C.sJ_sem1 hU, C.sJ_derH hU⟩, s2, ⟨C.w2J_sem1 hU, C.w2J_derH hU⟩,
    ⟨C.w3J_sem1 hU, C.w3J_derH U⟩, ⟨SL.1, SL.2.1⟩, ⟨SH.1, SH.2.1⟩, Sph, (by simpa [pw0J] using e5), Sco, Ssi,
    s2.mul Sco, s2.mul Ssi, fun hr2 => ?_, fun u hu => ⟨(SL.2.2 u hu).1, (SL.2.2 u hu).2,
    (SH.2.2 u hu).1, (SH.2.2 u hu).2, SPW.1.1 u hu, SPH1.1.1 u hu⟩⟩
  -- `ρ · Jac`
  have g := gaussJ_sem s3.1 s3.2
  have SR := USem.scale fourPi2_encl (((s2.mul s2).mul s2).mul s3 |>.mul g)
  have SJ0 := USem.scale (C.ck.h1.mul C.ck.df) (USem.mul ⟨C.swJ_sem1 hU, C.swJ_derH U⟩ SPW)
  have SJ := raise0J_sem SJ0.1 SJ0.2 fun u hu => by
    obtain ⟨-, -, -, m1, -, -⟩ := hU.mem hu
    have := C.h_pos'; have := C.df_pos; have := C.sw_unit m1; have := C.pwU_nonneg hU hu
    unfold swU at *
    positivity
  have SRJ := raise0J_sem (SR.mul SJ).1 (SR.mul SJ).2 fun u hu => by
    have h2 := hr2 u hu
    obtain ⟨-, -, -, m1, m2, -⟩ := hU.mem hu
    have hs := C.S_nonneg m1 m2.1
    have h3 : 0 ≤ r3U X u := by
      have h2' := h2; unfold r2U sU at h2'; linarith
    have := C.h_pos'; have := C.df_pos; have := C.sw_unit m1; have := C.pwU_nonneg hU hu
    have : 0 ≤ gaussF (r3U X u) := (Real.exp_pos _).le
    unfold swU at *
    positivity
  exact USem.congr SRJ fun u => by rw [rhoU_eq]; unfold r2U; ring

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
