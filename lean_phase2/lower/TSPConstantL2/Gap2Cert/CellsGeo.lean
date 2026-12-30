/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsSide

/-!
# G12 (v): the side conditions of the change of variables from `checkStructure`

Context `Ctx L κ c t P X`: `LevelValid`, `1/2 < κ < 1`, exact `0` and `1` (`UnitOK`), `CellRel` and
`checkStructure L P (cellConsts L P) = true`. Then:

* `Ctx.h_pos`, `Ctx.df_pos`, `Ctx.sw_pos` (on `(r₃a, r₃b)`), `Ctx.sw_nonneg`, `Ctx.sl_nonneg`
  (on `[r₃a, r₃b]`); `Ctx.o3_one`, `Ctx.o3_zero` (the side of `r₃*`);
* `Ctx.curve2`, `Ctx.curve3`: the curve states on the closed cell (`w - s > 0` and
  `r₂ + r₃ - w > 0` for state `1`, `w ≤ s` for `0`, `r₂ + r₃ ≤ w` for `2`); `cc_bounds`;
* `Ctx.faceVal`: the real faces of an aligned cell are `0, φ₂*, φ₃*, π` by rank;
* **`Ctx.side`**: `h > 0`, `df > 0`, `sw > 0` and `pw > 0` on the open unit cube, the map is
  differentiable on the closed cube (`SideOK`); **`Ctx.integral_sub_eq`**: for each row `k`,
  `∫_{subCellSet k} g = ∫_{[subLo k, subHi k]} jac · g ∘ x`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd mem_cbox_iff mem_obox_iff)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (Box)
open TSPCheckL2.Gap2.Cells (CellP Face CK cellConsts checkStructure curveStates rStar rankF
  linCorner corners unitBox curveSt eqA fracOk alignedP fbP)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Small facts -/

theorem ltC_spec' {x y : α} (h : TSPCheckL2.Gap2.MainCell.ltC x y = true) :
    isFin x = true ∧ isFin y = true ∧ val x < val y := by
  simp only [TSPCheckL2.Gap2.MainCell.ltC, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hy⟩, hp⟩ := h
  obtain ⟨hf, hv⟩ := isPos_sound hp
  have := subDn_le y x hy hx hf
  exact ⟨hx, hy, by linarith⟩

theorem eqA_spec {a b : α} (h : eqA a b = true) : val a = val b := by
  simp only [eqA, Bool.and_eq_true] at h
  obtain ⟨⟨⟨fa, fb⟩, h1⟩, h2⟩ := h
  have e1 := (leFin_sound (a := a) (b := b) (by simp [leFin, fa, fb, h1])).2.2
  have e2 := (leFin_sound (a := b) (b := a) (by simp [leFin, fa, fb, h2])).2.2
  linarith

theorem fracOk_spec {n d : ℕ} (h : fracOk n d = true) : 0 < d ∧ n ≤ d := by
  simp only [fracOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem frac_le_one {n d : ℕ} (hd : 0 < d) (h : n ≤ d) : (n : ℝ) / d ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast h

/-- The unit cube. -/
theorem subLo_zero : subLo 0 = fun _ => (0 : ℝ) := by funext i; fin_cases i <;> rfl

theorem subHi_zero : subHi 0 = fun _ => (1 : ℝ) := by funext i; fin_cases i <;> rfl

theorem subLo_nonneg (k : Fin 5) (i : Fin 3) : 0 ≤ subLo k i := by
  fin_cases k <;> fin_cases i <;> simp [subLo] <;> norm_num

theorem subHi_le_one (k : Fin 5) (i : Fin 3) : subHi k i ≤ 1 := by
  fin_cases k <;> fin_cases i <;> simp [subHi] <;> norm_num

theorem subLo_lt_subHi (k : Fin 5) (i : Fin 3) : subLo k i < subHi k i := by
  fin_cases k <;> fin_cases i <;> simp [subLo, subHi] <;> norm_num

theorem cbox_sub_unit {k : Fin 5} {u : MainCell.P3} (h : u ∈ cbox (subLo k) (subHi k)) :
    u ∈ cbox (subLo 0) (subHi 0) := by
  rw [mem_cbox_iff] at h ⊢
  intro i
  exact ⟨(subLo_nonneg k i).trans_eq' (by rw [subLo_zero]) |>.trans (h i).1,
    (h i).2.trans ((subHi_le_one k i).trans_eq (by rw [subHi_zero]))⟩

theorem obox_sub_unit {k : Fin 5} {u : MainCell.P3} (h : u ∈ obox (subLo k) (subHi k)) :
    u ∈ obox (subLo 0) (subHi 0) := by
  rw [mem_obox_iff] at h ⊢
  intro i
  exact ⟨lt_of_le_of_lt ((subLo_nonneg k i).trans_eq' (by rw [subLo_zero])) (h i).1,
    lt_of_lt_of_le (h i).2 ((subHi_le_one k i).trans_eq (by rw [subHi_zero]))⟩

theorem unit_cbox {u : MainCell.P3} (h : u ∈ cbox (subLo 0) (subHi 0)) :
    u.1 ∈ Icc (0 : ℝ) 1 ∧ u.2.1 ∈ Icc (0 : ℝ) 1 ∧ u.2.2 ∈ Icc (0 : ℝ) 1 := by
  rw [subLo_zero, subHi_zero] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem unit_obox {u : MainCell.P3} (h : u ∈ obox (subLo 0) (subHi 0)) :
    u.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2.1 ∈ Ioo (0 : ℝ) 1 ∧ u.2.2 ∈ Ioo (0 : ℝ) 1 := by
  rw [subLo_zero, subHi_zero] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem curveSt_spec {f1 f2 : Ival α} {x1 x2 : ℝ} (h1 : Encl f1 x1) (h2 : Encl f2 x2) :
    (curveSt f1 f2 = 1 → 0 < x1 ∧ 0 < x2) ∧ (curveSt f1 f2 = 0 → x1 ≤ 0) ∧
      (curveSt f1 f2 = 2 → x2 ≤ 0) := by
  unfold curveSt
  by_cases a : (TSPCheckL2.Gap2.MainCell.posI f1 && TSPCheckL2.Gap2.MainCell.posI f2) = true
  · rw [if_pos a]
    simp only [Bool.and_eq_true, TSPCheckL2.Gap2.MainCell.posI] at a
    refine ⟨fun _ => ⟨(isPos_sound a.1.2).2.trans_le (h1.lo_le a.1.1),
      (isPos_sound a.2.2).2.trans_le (h2.lo_le a.2.1)⟩, fun h => by omega, fun h => by omega⟩
  rw [if_neg a]
  by_cases b : (f1.ok && isNonpos f1.hi) = true
  · rw [if_pos b]
    simp only [Bool.and_eq_true] at b
    exact ⟨fun h => by omega, fun _ => (h1.le_hi b.1).trans (isNonpos_sound b.2).2,
      fun h => by omega⟩
  rw [if_neg b]
  by_cases d : (f2.ok && isNonpos f2.hi) = true
  · rw [if_pos d]
    simp only [Bool.and_eq_true] at d
    exact ⟨fun h => by omega, fun h => by omega, fun _ => (h2.le_hi d.1).trans (isNonpos_sound d.2).2⟩
  rw [if_neg d]
  exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

/-! ## The context -/

/-- The hypotheses on one aligned cell. -/
structure Ctx (L : LevelC α) (κ c t : ℝ) (P : CellP α) (X : CellR) : Prop where
  hL : LevelValid L κ c t
  hk : KapR κ
  hu : UnitOK α
  hR : CellRel κ c t P X
  hS : checkStructure L P (cellConsts L P) = true

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem sf : SFacts L P (curveStates L (cellConsts L P)) := sfacts_of C.hS

theorem fr : 0 < X.sld ∧ X.sln ≤ X.sld ∧ 0 < X.shd ∧ X.shn ≤ X.shd ∧ 0 < X.fld ∧
    X.fln ≤ X.fld ∧ 0 < X.fhd ∧ X.fhn ≤ X.fhd := by
  obtain ⟨a1, a2⟩ := fracOk_spec C.sf.fsl
  obtain ⟨b1, b2⟩ := fracOk_spec C.sf.fsh
  obtain ⟨c1, c2⟩ := fracOk_spec C.sf.ffl
  obtain ⟨d1, d2⟩ := fracOk_spec C.sf.ffh
  obtain ⟨e1, e2, -⟩ := C.hR.sl
  obtain ⟨e3, e4, -⟩ := C.hR.sh
  obtain ⟨e5, e6, e7, e8⟩ := C.hR.f
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]
  exact ⟨a1, a2, b1, b2, c1, c2, d1, d2⟩

theorem h_pos : X.r3a < X.r3b := by
  have := (ltC_spec' C.sf.r3lt).2.2
  linarith [C.hR.r3a.2, C.hR.r3b.1]

theorem df_pos : 0 < (X.fhn / X.fhd : ℝ) - X.fln / X.fld := by
  obtain ⟨-, -, -, -, h1, -, h2, -⟩ := C.fr
  have h := C.sf.fo
  obtain ⟨-, -, -, -⟩ := C.hR.f
  obtain ⟨e5, e6, e7, e8⟩ := C.hR.f
  rw [e5, e6, e7, e8] at h
  have a : (0 : ℝ) < X.fld := by exact_mod_cast h1
  have b : (0 : ℝ) < X.fhd := by exact_mod_cast h2
  have h' : (X.fln : ℝ) * X.fhd < X.fhn * X.fld := by exact_mod_cast h
  rw [sub_pos, div_lt_div_iff₀ a b]
  linarith

theorem fl_nonneg : 0 ≤ (X.fln / X.fld : ℝ) := by positivity

theorem fh_le_one : (X.fhn / X.fhd : ℝ) ≤ 1 := by
  obtain ⟨-, -, -, -, -, -, h1, h2⟩ := C.fr
  exact frac_le_one h1 h2

theorem ck : CKRel (cellConsts L P) κ c t X := by
  obtain ⟨e1, e2, -⟩ := C.hR.sl
  obtain ⟨e3, e4, -⟩ := C.hR.sh
  obtain ⟨e5, e6, e7, e8⟩ := C.hR.f
  obtain ⟨a1, -, b1, -, c1, -, d1, -⟩ := C.fr
  exact cellConsts_rel C.hL C.hk C.hR C.h_pos.le (e2 ▸ a1) (e4 ▸ b1) (e6 ▸ c1) (e8 ▸ d1)

theorem rStar_pos_iff : 0 < rStarR κ c t ↔ 0 < -c - t := by
  have : 0 < 2 * κ - 1 := by have := C.hk.lo; linarith
  unfold rStarR
  exact div_pos_iff_of_pos_right this

theorem o3_one (h : P.o3 = 1) : 0 < -c - t ∧ X.r3b ≤ rStarR κ c t := by
  rcases C.sf.o3 with ⟨-, hc, hb⟩ | ⟨h0, -⟩
  · refine ⟨Encl.pos_of_certPos C.hL.2.2.1 hc, ?_⟩
    rcases hb with hs | ⟨hok, hle⟩
    · exact (C.hR.r3bS hs).le
    · have e := rStar_encl C.hL C.hk
      have := (leFin_sound hle).2.2
      linarith [C.hR.r3b.2, e.lo_le hok]
  · omega

theorem o3_zero (h : P.o3 = 0) {r : ℝ} (hr : X.r3a < r) (h0 : 0 < r) : rStarR κ c t < r := by
  rcases C.sf.o3 with ⟨h1, -⟩ | ⟨-, hb⟩
  · omega
  rcases hb with (hc | hs) | ⟨hok, hle⟩
  · have := Encl.nonpos_of_certNonpos C.hL.2.2.1 hc
    have : rStarR κ c t ≤ 0 := by
      have : 0 < 2 * κ - 1 := by have := C.hk.lo; linarith
      unfold rStarR; exact div_nonpos_of_nonpos_of_nonneg (by linarith) this.le
    linarith
  · rw [← C.hR.r3aS hs]; exact hr
  · have e := rStar_encl C.hL C.hk
    have := (leFin_sound hle).2.2
    linarith [C.hR.r3a.1, e.le_hi hok]

theorem slc_nonneg : 0 ≤ X.slc := by
  rw [← C.hR.sl.2.2]
  obtain ⟨f, _, h⟩ := leFin_sound C.sf.slc
  exact (zero_le_val_zeroUp f).trans h

theorem sl_nonneg {r : ℝ} (hr : r ∈ Icc X.r3a X.r3b) : 0 ≤ slF κ c t X r := by
  unfold slF
  have := C.slc_nonneg
  rcases C.sf.slo3 with h | h
  · rw [← C.hR.sl.1, h]; simp; exact this
  · have := sStar_nonneg (c := c) (t := t) C.hk (hr.2.trans (C.o3_one h).2)
    have : 0 ≤ (X.sln / X.sld : ℝ) := by positivity
    positivity

theorem sw_cases : ((X.shn / X.shd : ℝ) - X.sln / X.sld = 0 ∧ X.slc < X.shc) ∨
    (0 < (X.shn / X.shd : ℝ) - X.sln / X.sld ∧ P.o3 = 1 ∧ X.slc ≤ X.shc) := by
  obtain ⟨e1, e2, e3⟩ := C.hR.sl
  obtain ⟨e4, e5, e6⟩ := C.hR.sh
  obtain ⟨a1, -, b1, -⟩ := C.fr
  have a : (0 : ℝ) < X.sld := by exact_mod_cast a1
  have b : (0 : ℝ) < X.shd := by exact_mod_cast b1
  rcases C.sf.sOrd with ⟨h, hl⟩ | ⟨h, ho, hl⟩
  · left
    rw [e1, e2, e4, e5] at h
    have h' : (X.sln : ℝ) * X.shd = X.shn * X.sld := by exact_mod_cast h
    refine ⟨?_, ?_⟩
    · rw [sub_eq_zero, div_eq_div_iff b.ne' a.ne']; linarith
    · rw [← e3, ← e6]; exact (ltC_spec' hl).2.2
  · right
    rw [e1, e2, e4, e5] at h
    have h' : (X.sln : ℝ) * X.shd < X.shn * X.sld := by exact_mod_cast h
    refine ⟨?_, ho, ?_⟩
    · rw [sub_pos, div_lt_div_iff₀ a b]; linarith
    · rw [← e3, ← e6]; exact (leFin_sound hl).2.2

theorem sw_pos {r : ℝ} (hr : r ∈ Ioo X.r3a X.r3b) : 0 < swF κ c t X r := by
  unfold swF
  rcases C.sw_cases with ⟨h, hl⟩ | ⟨h, ho, hl⟩
  · rw [h]; linarith
  · have := sStar_pos (c := c) (t := t) C.hk (hr.2.trans_le (C.o3_one ho).2)
    have := mul_pos h this
    linarith

theorem sw_nonneg {r : ℝ} (hr : r ∈ Icc X.r3a X.r3b) : 0 ≤ swF κ c t X r := by
  unfold swF
  rcases C.sw_cases with ⟨h, hl⟩ | ⟨h, ho, hl⟩
  · rw [h]; linarith
  · have := sStar_nonneg (c := c) (t := t) C.hk (hr.2.trans (C.o3_one ho).2)
    have := mul_nonneg h.le this
    linarith

theorem Rf_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : Rf X v ∈ Icc X.r3a X.r3b := by
  have := C.h_pos
  unfold Rf
  constructor <;> nlinarith [hv.1, hv.2]

theorem Rf_mem' {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : Rf X v ∈ Ioo X.r3a X.r3b := by
  have := C.h_pos
  unfold Rf
  constructor <;> nlinarith [hv.1, hv.2]

theorem sw_unit {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 0 ≤ swF κ c t X (Rf X v) :=
  C.sw_nonneg (C.Rf_mem hv)

theorem S_nonneg {v w : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hw : 0 ≤ w) : 0 ≤ Sf κ c t X v w := by
  unfold Sf
  have := C.sl_nonneg (C.Rf_mem hv)
  have := C.sw_unit hv
  positivity

theorem S_pos {v w : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hw : 0 < w) : 0 < Sf κ c t X v w := by
  unfold Sf
  have := C.sl_nonneg (C.Rf_mem ⟨hv.1.le, hv.2.le⟩)
  have := C.sw_pos (C.Rf_mem' hv)
  positivity

/-! ## Curve states on the closed cell -/

theorem unitBox_ok : UBox (unitBox : Box α) := by
  obtain ⟨a, b, -, -, -, -, f, g⟩ := unitOK_spec C.hu
  exact ⟨a, f, a, f, b.ge, g.le, b.ge, g.le⟩

theorem unit_icc {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    v ∈ Icc (val (unitBox : Box α).r3lo) (val (unitBox : Box α).r3hi) ∧
      v ∈ Icc (val (unitBox : Box α).slo) (val (unitBox : Box α).shi) := by
  obtain ⟨-, b, -, -, -, -, -, g⟩ := unitOK_spec C.hu
  simp only [unitBox, b, g]
  exact ⟨hv, hv⟩

theorem lin_unit (cw2 cw3 cr3 cs : ℤ) {v w : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    Encl (linCorner L (corners (cellConsts L P) unitBox) cw2 cw3 cr3 cs)
      (gLin κ c t X cw2 cw3 cr3 cs v w) :=
  linCorner_encl C.hL C.hk C.ck C.unitBox_ok (fun _ h => C.sw_unit h) cw2 cw3 cr3 cs
    (C.unit_icc hv).1 (C.unit_icc hw).2

/-- The curve facts of one curve with function `w`. -/
structure CurveF (st : Int) (r s w : ℝ) : Prop where
  one : st = 1 → 0 < w - s ∧ 0 < 2 * r - s - w
  zero : st = 0 → w - s ≤ 0
  two : st = 2 → 2 * r - s - w ≤ 0

theorem curve2 {v w : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    CurveF (curveStates L (cellConsts L P)).1 (Rf X v) (Sf κ c t X v w)
      (w2R κ c t (Rf X v) (Sf κ c t X v w)) := by
  have H := curveSt_spec (C.lin_unit 1 0 0 (-1) hv hw) (C.lin_unit (-1) 0 2 (-1) hv hw)
  simp only [gLin, linR] at H
  push_cast at H
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b⟩ := H.1 h; constructor <;> linarith
  · have := H.2.1 h; linarith
  · have := H.2.2 h; linarith

theorem curve3 {v w : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    CurveF (curveStates L (cellConsts L P)).2 (Rf X v) (Sf κ c t X v w)
      (w3R κ c t (Rf X v)) := by
  have H := curveSt_spec (C.lin_unit 0 1 0 (-1) hv hw) (C.lin_unit 0 (-1) 2 (-1) hv hw)
  simp only [gLin, linR] at H
  push_cast at H
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, b⟩ := H.1 h; constructor <;> linarith
  · have := H.2.1 h; linarith
  · have := H.2.2 h; linarith

end Ctx

/-! ## The curves -/

theorem cc_bounds {w r s : ℝ} (hs : 0 ≤ s) (h1 : 0 < w - s) (h2 : 0 < 2 * r - s - w) :
    0 < r - s ∧ 0 < r ∧ -1 < ccR w r s ∧ ccR w r s < 1 := by
  have hr2 : 0 < r - s := by linarith
  have hr : 0 < r := by linarith
  have hd : 0 < 2 * (r - s) * r := by positivity
  refine ⟨hr2, hr, ?_, ?_⟩
  · unfold ccR; rw [lt_div_iff₀ hd]; nlinarith
  · unfold ccR; rw [div_lt_iff₀ hd]; nlinarith

/-- `φ₂* ≤ φ₃*` (strict for `s > 0`) where both curves are defined. -/
theorem face2_le_face3 {κ c t r s : ℝ} (hk : KapR κ) (hs : 0 ≤ s)
    (h2 : 0 < w2R κ c t r s - s ∧ 0 < 2 * r - s - w2R κ c t r s)
    (h3 : 0 < w3R κ c t r - s ∧ 0 < 2 * r - s - w3R κ c t r) :
    face2 κ c t (r, s) ≤ face3 κ c t (r, s) ∧ (0 < s → face2 κ c t (r, s) < face3 κ c t (r, s)) := by
  obtain ⟨a1, a2, a3, a4⟩ := cc_bounds hs h2.1 h2.2
  obtain ⟨-, -, b3, b4⟩ := cc_bounds hs h3.1 h3.2
  have hκ : 0 < κ := by have := hk.lo; linarith
  have ew : w3R κ c t r - w2R κ c t r s = s / κ := by unfold w2R w3R; field_simp; ring
  have hd : 0 < 2 * (r - s) * r := by positivity
  have key : ∀ w w' : ℝ, 0 ≤ w → w ≤ w' → ccR w' r s ≤ ccR w r s := fun w w' h0 h1 => by
    unfold ccR; exact div_le_div_of_nonneg_right (by nlinarith) hd.le
  have key' : ∀ w w' : ℝ, 0 ≤ w → w < w' → ccR w' r s < ccR w r s := fun w w' h0 h1 => by
    unfold ccR; exact div_lt_div_of_pos_right (by nlinarith) hd
  have hw2 : 0 ≤ w2R κ c t r s := by linarith
  unfold face2 face3
  refine ⟨Real.arccos_le_arccos (key _ _ hw2 (by rw [← sub_nonneg, ew]; positivity)), fun h => ?_⟩
  exact Real.arccos_lt_arccos b3.le (key' _ _ hw2 (by rw [← sub_pos, ew]; positivity)) a4.le

end Cells

end

end Gap2

end TSPConstantL2
