/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsSound
import TSPConstantL2.Gap2Cert.MainIdent
import TSPConstantL2.Gap2Cert.LensAngSound

/-!
# G12 (v): what `checkStructure` certifies, part 1

* Level constants: `rStar`, `sA0`, `sB0` enclose `r₃* = (-c - t)/(2κ - 1)`,
  `A₀ = (-c - t)/(1 - κ)`, `B₀ = (1 - 2κ)/(1 - κ)` (`1/2 < κ < 1`); `s*(r) = A₀ + B₀ r`.
* `CKRel`: the constants of `cellConsts` enclose the real coefficients of the cell map
  (`cellConsts_rel`).
* `SFacts`: the claims of `checkStructure` as propositions (`sfacts_of`).
* Corner enclosures: `r3At`, `sAt`, `w2Iv`, `w3Iv`, `linAt`; a function linear in `(r₃, s)` is
  bilinear in `(u₁, u₂)`, so `linCorner` encloses it on the image of the `u`-box (`linCorner_encl`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (P3 cbox obox crd mem_cbox_iff mem_obox_iff raise0_encl)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP Face CK cellConsts checkStructure curveStates rStar sA0 sB0 ratIv
  faceC pairIv rankF r3At sAt linK corners Corners linAt linCorner hull4 w2Iv w3Iv unitBox curveSt
  isZ isOne eqA fracOk alignedP fbP)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Level constants -/

/-- `A₀ = (-c - t)/(1 - κ)`. -/
def sA0R (κ c t : ℝ) : ℝ := (-c - t) / (1 - κ)

/-- `B₀ = (1 - 2κ)/(1 - κ)`. -/
def sB0R (κ : ℝ) : ℝ := (1 - 2 * κ) / (1 - κ)

theorem sStar_eq (κ c t r : ℝ) : sStar κ c t r = sA0R κ c t + sB0R κ * r := by
  unfold sStar sA0R sB0R; ring

/-- The level constants with `1/2 < κ < 1`. -/
structure KapR (κ : ℝ) : Prop where
  lo : 1 / 2 < κ
  hi : κ < 1

/-- A value that is `x/y` with `x` enclosed by a certified zero interval is enclosed by `0`. -/
theorem zeroCert_encl {I : Ival α} {x y : ℝ} (h : Encl I x)
    (hz : TSPCheckL2.Gap2.Cells.zeroCert I = true) (e : x = 0 → y = 0) :
    Encl (Ival.zero : Ival α) y := by
  simp only [TSPCheckL2.Gap2.Cells.zeroCert, Bool.and_eq_true] at hz
  obtain ⟨⟨hok, h1⟩, h2⟩ := hz
  have a := (isNonneg_sound h1).2
  have b := (isNonpos_sound h2).2
  have hx : x = 0 := by linarith [h.lo_le hok, h.le_hi hok]
  rw [e hx]
  exact (Encl.ofInt (α := α) 0).congr (by simp)

theorem rStar_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ) :
    Encl (rStar L) (rStarR κ c t) := by
  unfold rStar
  split_ifs with hz
  · exact zeroCert_encl hL.2.2.1 hz (fun h => by unfold rStarR; rw [h, zero_div])
  have h := hL.2.2.2.div (Encl.one.sub hL.2.1)
  refine h.congr ?_
  have := hk.lo
  have h0 : κ ≠ 0 := by linarith
  have h1 : 2 * κ - 1 ≠ 0 := by linarith
  have h2 : 1 - (1 / κ - 1) = (2 * κ - 1) / κ := by field_simp; ring
  rw [h2, rStarR]
  field_simp

theorem sA0_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ) :
    Encl (sA0 L) (sA0R κ c t) := by
  unfold sA0
  split_ifs with hz
  · exact zeroCert_encl hL.2.2.1 hz (fun h => by unfold sA0R; rw [h, zero_div])
  have h := hL.2.2.2.div hL.2.1
  refine h.congr ?_
  have := hk.lo
  have := hk.hi
  have h0 : κ ≠ 0 := by linarith
  have h1 : 1 - κ ≠ 0 := by linarith
  have h2 : 1 / κ - 1 = (1 - κ) / κ := by field_simp
  rw [h2, sA0R]
  field_simp

theorem sB0_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ) :
    Encl (sB0 L) (sB0R κ) := by
  have h := Encl.one.sub (Encl.one.div hL.2.1)
  refine h.congr ?_
  have := hk.lo
  have := hk.hi
  have h0 : κ ≠ 0 := by linarith
  have h1 : 1 - κ ≠ 0 := by linarith
  have h2 : 1 / κ - 1 = (1 - κ) / κ := by field_simp
  rw [h2, sB0R]
  field_simp
  ring

theorem sStar_rStar {κ c t : ℝ} (hk : KapR κ) : sStar κ c t (rStarR κ c t) = 0 := by
  have := hk.lo
  have := hk.hi
  have h1 : 2 * κ - 1 ≠ 0 := by linarith
  have h2 : 1 - κ ≠ 0 := by linarith
  unfold sStar rStarR
  field_simp
  ring

/-- `s*` is decreasing: `s*(r) - s*(r') = B₀ (r - r')`, `B₀ < 0`. -/
theorem sB0R_neg {κ : ℝ} (hk : KapR κ) : sB0R κ < 0 := by
  have := hk.lo
  have := hk.hi
  unfold sB0R
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

theorem sStar_pos {κ c t r : ℝ} (hk : KapR κ) (h : r < rStarR κ c t) : 0 < sStar κ c t r := by
  have e := sStar_rStar (c := c) (t := t) hk
  rw [sStar_eq] at e ⊢
  have := sB0R_neg hk
  nlinarith

theorem sStar_nonneg {κ c t r : ℝ} (hk : KapR κ) (h : r ≤ rStarR κ c t) : 0 ≤ sStar κ c t r := by
  have e := sStar_rStar (c := c) (t := t) hk
  rw [sStar_eq] at e ⊢
  have := sB0R_neg hk
  nlinarith

theorem sStar_neg {κ c t r : ℝ} (hk : KapR κ) (h : rStarR κ c t < r) : sStar κ c t r < 0 := by
  have e := sStar_rStar (c := c) (t := t) hk
  rw [sStar_eq] at e ⊢
  have := sB0R_neg hk
  nlinarith

/-! ## Rationals and faces -/

theorem ratIv_encl (n : ℤ) (d : ℕ) (hd : 0 < d) : Encl (ratIv n d : Ival α) ((n : ℝ) / d) := by
  unfold ratIv
  split_ifs with h0 h1
  · subst h0; exact Encl.zero.congr (by simp)
  · refine Encl.one.congr ?_
    rw [h1]
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    push_cast
    field_simp
  · exact (Encl.ofInt n).div (Encl.ofNat d)

theorem faceC_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ) (n : ℤ)
    (d : ℕ) (hd : 0 < d) {cc : Ival α} {x : ℝ} (hc : Encl cc x) :
    Encl (faceC L n d cc).1 ((n : ℝ) / d * sA0R κ c t + x) ∧
      Encl (faceC L n d cc).2 ((n : ℝ) / d * sB0R κ) :=
  ⟨((ratIv_encl n d hd).mul (sA0_encl hL hk)).add hc, (ratIv_encl n d hd).mul (sB0_encl hL hk)⟩

/-! ## The constants of a cell -/

/-- The constants `CK` enclose the real coefficients of the cell map. -/
structure CKRel (K : CK α) (κ c t : ℝ) (X : CellR) : Prop where
  h1 : Encl K.h1 (X.r3b - X.r3a)
  a0 : Encl K.a0 ((X.sln : ℝ) / X.sld * sA0R κ c t + X.slc)
  a1 : Encl K.a1 ((X.sln : ℝ) / X.sld * sB0R κ)
  b0 : Encl K.b0 ((X.shn : ℝ) / X.shd * sA0R κ c t + X.shc)
  b1 : Encl K.b1 ((X.shn : ℝ) / X.shd * sB0R κ)
  sw0 : Encl K.sw0 (((X.shn : ℝ) / X.shd - X.sln / X.sld) * sA0R κ c t + (X.shc - X.slc))
  sw1 : Encl K.sw1 (((X.shn : ℝ) / X.shd - X.sln / X.sld) * sB0R κ)
  flo : Encl K.flo ((X.fln : ℝ) / X.fld)
  fhi : Encl K.fhi ((X.fhn : ℝ) / X.fhd)
  df : Encl K.df ((X.fhn : ℝ) / X.fhd - X.fln / X.fld)
  r3a : Encl K.r3a X.r3a
  r3b : Encl K.r3b X.r3b

theorem pairIv_encl {p : α × α} {x : ℝ} (h : val p.1 ≤ x ∧ x ≤ val p.2) : Encl (pairIv p) x :=
  Encl.mkChk fun _ _ _ => h

theorem rat_sub (a b : ℕ) (c d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    (((c : ℤ) * b - (a : ℤ) * d : ℤ) : ℝ) / ((d * b : ℕ) : ℝ) = (c : ℝ) / d - (a : ℝ) / b := by
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

/-- **The constants of `cellConsts`.** -/
theorem cellConsts_rel {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    {P : CellP α} {X : CellR} (hR : CellRel κ c t P X) (hab : X.r3a ≤ X.r3b)
    (hsl : 0 < P.sld) (hsh : 0 < P.shd) (hfl : 0 < P.fld) (hfh : 0 < P.fhd) :
    CKRel (cellConsts L P) κ c t X := by
  obtain ⟨el1, el2, el3⟩ := hR.sl
  obtain ⟨eh1, eh2, eh3⟩ := hR.sh
  obtain ⟨ef1, ef2, ef3, ef4⟩ := hR.f
  have ra := pairIv_encl hR.r3a
  have rb := pairIv_encl hR.r3b
  have fl := faceC_encl hL hk P.sln P.sld hsl (Encl.point P.slc)
  have fh := faceC_encl hL hk P.shn P.shd hsh (Encl.point P.shc)
  have fw := faceC_encl hL hk ((P.shn : ℤ) * P.sld - (P.sln : ℤ) * P.shd) (P.shd * P.sld)
    (Nat.mul_pos hsh hsl) (Encl.zero (α := α))
  rw [rat_sub _ _ _ _ hsl hsh] at fw
  have ec := (Encl.point P.shc).sub (Encl.point P.slc)
  have rf := ratIv_encl (α := α) ((P.fhn : ℤ) * P.fld - (P.fln : ℤ) * P.fhd) (P.fhd * P.fld)
    (Nat.mul_pos hfh hfl)
  rw [rat_sub _ _ _ _ hfl hfh] at rf
  simp only [Int.cast_natCast] at fl fh
  refine ⟨raise0_encl (rb.sub ra) (by linarith), fl.1.congr (by rw [el1, el2, el3]),
    fl.2.congr (by rw [el1, el2]), fh.1.congr (by rw [eh1, eh2, eh3]), fh.2.congr (by rw [eh1, eh2]),
    (fw.1.add ec).congr (by rw [el1, el2, el3, eh1, eh2, eh3]; ring),
    fw.2.congr (by rw [el1, el2, eh1, eh2]), ?_, ?_, rf.congr (by rw [ef1, ef2, ef3, ef4]), ra, rb⟩
  · exact (ratIv_encl P.fln P.fld hfl).congr (by simp [ef1, ef2])
  · exact (ratIv_encl P.fhn P.fhd hfh).congr (by simp [ef3, ef4])

/-! ## The claims of `checkStructure` -/

theorem ite_ff {c : Prop} [Decidable c] {x : Bool} (h : (if c then false else x) = true) :
    ¬ c ∧ x = true := by
  by_cases hc : c <;> simp_all

/-- The claims of `checkStructure` with the curve states `st` of the cell. -/
structure SFacts (L : LevelC α) (P : CellP α) (st : Int × Int) : Prop where
  o3 : (P.o3 = 1 ∧ L.ct.certPos = true ∧
      (P.r3bStar = true ∨ ((rStar L).ok = true ∧ leFin P.r3b.2 (rStar L).lo = true))) ∨
    (P.o3 = 0 ∧ ((L.ct.certNonpos = true ∨ P.r3aStar = true) ∨
      ((rStar L).ok = true ∧ leFin (rStar L).hi P.r3a.1 = true)))
  r3a : leFin P.r3a.1 P.r3a.2 = true
  r3b : leFin P.r3b.1 P.r3b.2 = true
  r3lt : TSPCheckL2.Gap2.MainCell.ltC P.r3a.2 P.r3b.1 = true
  fsl : fracOk P.sln P.sld = true
  fsh : fracOk P.shn P.shd = true
  o2 : (P.o2 = 1 ∧ P.o3 = 1 ∧ eqA P.shc zeroDn = true) ∨
    (P.o2 = 0 ∧ isNonneg P.slc = true ∧ (P.sln = P.sld ∨ (P.sln = 0 ∧ P.o3 = 0)))
  slc : isNonneg P.slc = true
  slo3 : P.sln = 0 ∨ P.o3 = 1
  sOrd : (P.sln * P.shd = P.shn * P.sld ∧ TSPCheckL2.Gap2.MainCell.ltC P.slc P.shc = true) ∨
    (P.sln * P.shd < P.shn * P.sld ∧ P.o3 = 1 ∧ leFin P.slc P.shc = true)
  ffl : fracOk P.fln P.fld = true
  ffh : fracOk P.fhn P.fhd = true
  fo : P.fln * P.fhd < P.fhn * P.fld
  st2 : P.st2 = st.1
  st3 : P.st3 = st.2
  faces : (if P.aligned then
      let rl := rankF P.tlo
      let rh := rankF P.thi
      let isC2 (F : Face α) : Bool := match F with | .c2 => true | _ => false
      let isC3 (F : Face α) : Bool := match F with | .c3 => true | _ => false
      if !(0 ≤ st.1 && 0 ≤ st.2 && 0 ≤ rl && 0 ≤ rh && rl < rh && rl != 3 && rh != 0) then false
      else if rl = 0 && 2 ≤ rh && st.1 = 1 then false
      else if rl ≤ 1 && rh = 3 && st.2 = 1 then false
      else if (isC2 P.tlo || isC2 P.thi) && st.1 != 1 then false
      else if (isC3 P.tlo || isC3 P.thi) && st.2 != 1 then false
      else match alignedP st.1 st.2 rl rh with
        | some (a, b) => P.p32 = a && P.p23 = b && !(a = 1 && b = 0)
        | none => false
    else
      match P.tlo, P.thi with
      | .const a0 a1, .const b0 b1 =>
        isNonneg a0 && leFin b1 (TSPCheck.Elem.piHi : α × Bool).1 &&
          TSPCheckL2.Gap2.MainCell.ltC a1 b0 && fbP P.p32 st.1 && fbP P.p23 st.2
      | _, _ => false) = true
  o23 : ¬ (P.o2 = 1 ∧ P.o3 = 0)

theorem sfacts_of {L : LevelC α} {P : CellP α} {K : CK α} (h : checkStructure L P K = true) :
    SFacts L P (curveStates L K) := by
  unfold checkStructure at h
  dsimp only at h
  obtain ⟨h1, h⟩ := ite_ff h
  obtain ⟨-, h⟩ := ite_ff h
  obtain ⟨-, h⟩ := ite_ff h
  obtain ⟨h4, h⟩ := ite_ff h
  obtain ⟨h5, h⟩ := ite_ff h
  obtain ⟨h6, h⟩ := ite_ff h
  obtain ⟨h7, h⟩ := ite_ff h
  obtain ⟨h8, h⟩ := ite_ff h
  obtain ⟨h9, h⟩ := ite_ff h
  obtain ⟨h10, h⟩ := ite_ff h
  rw [Bool.and_eq_true] at h
  obtain ⟨hF, h11⟩ := h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true] at h4 h5 h7 h9 h10
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h11
  refine ⟨?_, h4.1.1, h4.1.2, h4.2, h5.1, h5.2, ?_, h7.1, h7.2, ?_, h9.1.1, h9.1.2, h9.2, h10.1,
    h10.2, hF, ?_⟩
  · simp only [Bool.not_eq_true', Bool.not_eq_false] at h1
    split_ifs at h1 with a b
    · left; simp only [Bool.and_eq_true, Bool.or_eq_true] at h1; exact ⟨a, h1⟩
    · right; simp only [Bool.or_eq_true, Bool.and_eq_true] at h1; exact ⟨b, h1⟩
  · simp only [Bool.not_eq_true', Bool.not_eq_false] at h6
    split_ifs at h6 with a b
    · left; simp only [Bool.and_eq_true, decide_eq_true_eq] at h6; exact ⟨a, h6⟩
    · right; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h6
      exact ⟨b, h6⟩
  · simp only [Bool.not_eq_true', Bool.not_eq_false] at h8
    split_ifs at h8 with a b
    · left; exact ⟨a, h8⟩
    · right; simp only [Bool.and_eq_true, decide_eq_true_eq] at h8; exact ⟨b, h8⟩
  · omega

end Cells

end

end Gap2

end TSPConstantL2
