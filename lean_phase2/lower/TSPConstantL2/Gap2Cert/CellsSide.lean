/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsStruct

/-!
# G12 (v): corner enclosures of an aligned cell

* `UnitOK`: the checker constants `0` and `1` are exact (`zeroOK` and `oneUp ≤ oneDn`).
* `r3At_encl`, `sAt_encl`, `w2Iv_encl`, `w3Iv_encl`, `linAt_encl`: the corner values of the cell
  map and of the linear functions `cw₂ w₂ + cw₃ w₃ + cr₃ r₃ + cs s`.
* `linCorner_encl`: such a function is bilinear in `(u₁, u₂)`, so `linCorner` (the hull of the four
  corner values) encloses it on the image of the `u`-box.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (P3 cbox obox crd mem_cbox_iff mem_obox_iff raise0_encl w2Pt_encl
  w3Pt_encl)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (Box)
open TSPCheckL2.Gap2.Cells (CellP Face CK cellConsts checkStructure curveStates rStar sA0 sB0 ratIv
  faceC pairIv rankF r3At sAt linK corners Corners linAt linCorner hull4 w2Iv w3Iv unitBox curveSt
  isZ isOne eqA fracOk alignedP fbP)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Exact `0` and `1` -/

/-- The checker constants `0` and `1` are exact. -/
def UnitOK (α : Type) [DirArith α] : Prop :=
  TSPCheckL2.Gap2.LensJ.zeroOK (α := α) = true ∧ leFin (oneUp : α) oneDn = true

theorem unitOK_spec (h : UnitOK α) :
    isFin (zeroDn : α) = true ∧ val (zeroDn : α) = 0 ∧ isFin (zeroUp : α) = true ∧
      val (zeroUp : α) = 0 ∧ isFin (oneDn : α) = true ∧ val (oneDn : α) = 1 ∧
      isFin (oneUp : α) = true ∧ val (oneUp : α) = 1 := by
  obtain ⟨a, b, c, d⟩ := TSPConstantL2.Gap2.Lens.zeroOK_spec h.1
  obtain ⟨f1, f2, hle⟩ := leFin_sound h.2
  have := val_oneDn_le f2
  have := one_le_val_oneUp f1
  exact ⟨a, b, c, d, f2, by linarith, f1, by linarith⟩

theorem isZ_spec {u : α} (h : isZ u = true) : isFin u = true ∧ val u = 0 := by
  simp only [isZ, Bool.and_eq_true] at h
  obtain ⟨fu, fz, h1⟩ := leFin_sound h.1
  obtain ⟨fz', fu', h2⟩ := leFin_sound h.2
  have := val_zeroDn_le fz
  have := zero_le_val_zeroUp fz'
  exact ⟨fu, by linarith⟩

theorem isOne_spec {u : α} (h : isOne u = true) : isFin u = true ∧ val u = 1 := by
  simp only [isOne, Bool.and_eq_true] at h
  obtain ⟨fu, fz, h1⟩ := leFin_sound h.1
  obtain ⟨fz', fu', h2⟩ := leFin_sound h.2
  have := val_oneDn_le fz
  have := one_le_val_oneUp fz'
  exact ⟨fu, by linarith⟩

/-! ## The real cell map in `(u₁, u₂)` -/

/-- `r₃(u₁)`. -/
def Rf (X : CellR) (u1 : ℝ) : ℝ := X.r3a + u1 * (X.r3b - X.r3a)

/-- The lower `s` face `sl(r)`. -/
def slF (κ c t : ℝ) (X : CellR) (r : ℝ) : ℝ := (X.sln / X.sld : ℝ) * sStar κ c t r + X.slc

/-- The `s` width `sw(r)`. -/
def swF (κ c t : ℝ) (X : CellR) (r : ℝ) : ℝ :=
  ((X.shn / X.shd : ℝ) - X.sln / X.sld) * sStar κ c t r + (X.shc - X.slc)

/-- `s(u₁, u₂)`. -/
def Sf (κ c t : ℝ) (X : CellR) (u1 u2 : ℝ) : ℝ :=
  slF κ c t X (Rf X u1) + u2 * swF κ c t X (Rf X u1)

theorem map_R (κ c t : ℝ) (X : CellR) (u : MainCell.P3) : (alignedMap κ c t X).R u = Rf X u.1 := rfl

theorem map_S (κ c t : ℝ) (X : CellR) (u : MainCell.P3) :
    (alignedMap κ c t X).S u = Sf κ c t X u.1 u.2.1 := rfl

theorem map_sw (κ c t : ℝ) (X : CellR) (r : ℝ) : (alignedMap κ c t X).sw r = swF κ c t X r := rfl

theorem map_sl (κ c t : ℝ) (X : CellR) (r : ℝ) : (alignedMap κ c t X).sl r = slF κ c t X r := rfl

/-! ## Corner values -/

theorem r3At_encl {K : CK α} {κ c t : ℝ} {X : CellR} (hK : CKRel K κ c t X) (u : α) :
    Encl (r3At K u) (Rf X (val u)) := by
  unfold r3At Rf
  split_ifs with h0 h1
  · rw [(isZ_spec h0).2]; exact hK.r3a.congr (by ring)
  · rw [(isOne_spec h1).2]; exact hK.r3b.congr (by ring)
  · exact (((Encl.one.sub (Encl.point u)).mul hK.r3a).add ((Encl.point u).mul hK.r3b)).congr
      (by ring)

theorem linK_sl {K : CK α} {κ c t : ℝ} {X : CellR} (hK : CKRel K κ c t X) {R : Ival α} {r : ℝ}
    (hR : Encl R r) : Encl (linK K.a0 K.a1 R) (slF κ c t X r) :=
  (hK.a0.add (hK.a1.mul hR)).congr (by unfold slF; rw [sStar_eq]; ring)

theorem linK_sh {K : CK α} {κ c t : ℝ} {X : CellR} (hK : CKRel K κ c t X) {R : Ival α} {r : ℝ}
    (hR : Encl R r) : Encl (linK K.b0 K.b1 R) (slF κ c t X r + swF κ c t X r) :=
  (hK.b0.add (hK.b1.mul hR)).congr (by unfold slF swF; rw [sStar_eq]; ring)

theorem linK_sw {K : CK α} {κ c t : ℝ} {X : CellR} (hK : CKRel K κ c t X) {R : Ival α} {r : ℝ}
    (hR : Encl R r) : Encl (linK K.sw0 K.sw1 R) (swF κ c t X r) :=
  (hK.sw0.add (hK.sw1.mul hR)).congr (by unfold swF; rw [sStar_eq]; ring)

theorem sAt_encl {K : CK α} {κ c t : ℝ} {X : CellR} (hK : CKRel K κ c t X) {R : Ival α} {r : ℝ}
    (hR : Encl R r) (u : α) (hsw : 0 ≤ swF κ c t X r) :
    Encl (sAt K R u) (slF κ c t X r + val u * swF κ c t X r) := by
  unfold sAt
  split_ifs with h0 h1
  · rw [(isZ_spec h0).2]; exact (linK_sl hK hR).congr (by ring)
  · rw [(isOne_spec h1).2]; exact (linK_sh hK hR).congr (by ring)
  · exact (linK_sl hK hR).add ((Encl.point u).mul (raise0_encl (linK_sw hK hR) hsw))

theorem w2R_mono {κ c t r r' s s' : ℝ} (hk : KapR κ) (hr : r ≤ r') (hs : s' ≤ s) :
    w2R κ c t r s ≤ w2R κ c t r' s' := by
  have := hk.lo
  have := hk.hi
  have h0 : 0 < κ := by linarith
  unfold w2R
  have e : ∀ x y : ℝ, (x - y - c - t) / κ - x = (1 / κ - 1) * x - y / κ - (c + t) / κ := by
    intro x y; field_simp; ring
  rw [e, e]
  have h1 : 0 ≤ 1 / κ - 1 := by rw [sub_nonneg, le_div_iff₀ h0]; linarith
  have h2 : s' / κ ≤ s / κ := div_le_div_of_nonneg_right hs h0.le
  nlinarith

theorem w2Iv_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    {R S : Ival α} {r s : ℝ} (hR : Encl R r) (hS : Encl S s) :
    Encl (w2Iv L R S) (w2R κ c t r s) := by
  unfold w2Iv
  apply Encl.mkChk
  intro hok _ _
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hRo, hSo⟩, hao⟩, hbo⟩ := hok
  obtain ⟨_, _, r1, r2⟩ := hR hRo
  obtain ⟨_, _, s1, s2⟩ := hS hSo
  have ea := w2Pt_encl hL R.lo S.hi
  have eb := w2Pt_encl hL R.hi S.lo
  have e : ∀ x y : ℝ, (x - y + (-c - t)) * (1 / κ) - x = w2R κ c t x y := by
    intro x y; unfold w2R; ring
  rw [e] at ea eb
  exact ⟨(ea.lo_le hao).trans (w2R_mono hk r1 s2), (w2R_mono hk r2 s1).trans (eb.le_hi hbo)⟩

theorem w3R_mono {κ c t r r' : ℝ} (hk : KapR κ) (hr : r ≤ r') : w3R κ c t r ≤ w3R κ c t r' := by
  have := w2R_mono (c := c) (t := t) hk hr (le_refl 0)
  unfold w2R at this
  unfold w3R
  simpa using this

theorem w3Iv_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    {R : Ival α} {r : ℝ} (hR : Encl R r) : Encl (w3Iv L R) (w3R κ c t r) := by
  unfold w3Iv
  apply Encl.mkChk
  intro hok _ _
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hRo, hao⟩, hbo⟩ := hok
  obtain ⟨_, _, r1, r2⟩ := hR hRo
  have ea := w3Pt_encl hL R.lo
  have eb := w3Pt_encl hL R.hi
  have hκ : κ ≠ 0 := by have := hk.lo; linarith
  have e : ∀ x : ℝ, (1 / κ - 1) * x + (-c - t) / κ = w3R κ c t x := by
    intro x; unfold w3R; field_simp; ring
  rw [e] at ea eb
  exact ⟨(ea.lo_le hao).trans (w3R_mono hk r1), (w3R_mono hk r2).trans (eb.le_hi hbo)⟩

/-- `cw₂ w₂ + cw₃ w₃ + cr₃ r₃ + cs s`. -/
def linR (κ c t : ℝ) (cw2 cw3 cr3 cs : ℤ) (r s : ℝ) : ℝ :=
  cw2 * w2R κ c t r s + cw3 * w3R κ c t r + cr3 * r + cs * s

theorem linAt_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    {R S : Ival α} {r s : ℝ} (hR : Encl R r) (hS : Encl S s) (cw2 cw3 cr3 cs : ℤ) :
    Encl (linAt L R S cw2 cw3 cr3 cs) (linR κ c t cw2 cw3 cr3 cs r s) := by
  unfold linAt linR
  have h0 : Encl (Ival.zero : Ival α) 0 := Encl.zero
  have h1 : Encl (if cw2 = 0 then (Ival.zero : Ival α)
      else Ival.zero.add ((Ival.ofInt cw2).mul (w2Iv L R S))) (cw2 * w2R κ c t r s) := by
    split_ifs with h
    · rw [h]; exact h0.congr (by simp)
    · exact (h0.add ((Encl.ofInt cw2).mul (w2Iv_encl hL hk hR hS))).congr (by ring)
  have h2 := fun (I : Ival α) (x : ℝ) (hI : Encl I x) =>
    (show Encl (if cw3 = 0 then I else I.add ((Ival.ofInt cw3).mul (w3Iv L R)))
      (x + cw3 * w3R κ c t r) by
      split_ifs with h
      · rw [h]; exact hI.congr (by simp)
      · exact hI.add ((Encl.ofInt cw3).mul (w3Iv_encl hL hk hR)))
  have h3 := fun (I : Ival α) (x : ℝ) (hI : Encl I x) =>
    (show Encl (if cr3 = 0 then I else I.add ((Ival.ofInt cr3).mul R)) (x + cr3 * r) by
      split_ifs with h
      · rw [h]; exact hI.congr (by simp)
      · exact hI.add ((Encl.ofInt cr3).mul hR))
  have h4 := fun (I : Ival α) (x : ℝ) (hI : Encl I x) =>
    (show Encl (if cs = 0 then I else I.add ((Ival.ofInt cs).mul S)) (x + cs * s) by
      split_ifs with h
      · rw [h]; exact hI.congr (by simp)
      · exact hI.add ((Encl.ofInt cs).mul hS))
  exact h4 _ _ (h3 _ _ (h2 _ _ h1))

/-! ## Hulls of corners -/

theorem hull_spec {I J : Ival α} (hok : (I.hull J).ok = true) :
    I.ok = true ∧ J.ok = true ∧ isFin (I.hull J).lo = true ∧ isFin (I.hull J).hi = true ∧
      val (I.hull J).lo = min (val I.lo) (val J.lo) ∧
      val (I.hull J).hi = max (val I.hi) (val J.hi) := by
  have hok' := hok
  simp only [Ival.hull, Ival.mkChk, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨hI, hJ⟩, hl⟩, hh⟩, fl⟩, fh⟩ := hok'
  obtain ⟨_, _, _, vl⟩ := minChk_spec hl
  obtain ⟨_, _, _, vh⟩ := maxChk_spec hh
  exact ⟨hI, hJ, fl, fh, vl, vh⟩

/-- The hull of two intervals encloses every number between numbers they enclose. -/
theorem hull_between {I J : Ival α} {y z x : ℝ} (hI : Encl I y) (hJ : Encl J z)
    (h1 : min y z ≤ x) (h2 : x ≤ max y z) : Encl (I.hull J) x := by
  intro hok
  obtain ⟨oI, oJ, fl, fh, vl, vh⟩ := hull_spec hok
  obtain ⟨_, _, a, b⟩ := hI oI
  obtain ⟨_, _, c, d⟩ := hJ oJ
  refine ⟨fl, fh, ?_, ?_⟩
  · rw [vl]; exact (min_le_min a c).trans h1
  · rw [vh]; exact h2.trans (max_le_max b d)

theorem hull4_encl {a b c d : Ival α} {ya yb yc yd x : ℝ} (ha : Encl a ya) (hb : Encl b yb)
    (hc : Encl c yc) (hd : Encl d yd) (h1 : min (min ya yb) (min yc yd) ≤ x)
    (h2 : x ≤ max (max ya yb) (max yc yd)) : Encl (hull4 a b c d) x := by
  unfold hull4
  intro hok
  obtain ⟨oab, ocd, fl, fh, vl, vh⟩ := hull_spec hok
  obtain ⟨oa, ob, -, -, vl1, vh1⟩ := hull_spec oab
  obtain ⟨oc, od, -, -, vl2, vh2⟩ := hull_spec ocd
  obtain ⟨_, _, a1, a2⟩ := ha oa
  obtain ⟨_, _, b1, b2⟩ := hb ob
  obtain ⟨_, _, c1, c2⟩ := hc oc
  obtain ⟨_, _, d1, d2⟩ := hd od
  refine ⟨fl, fh, ?_, ?_⟩
  · rw [vl, vl1, vl2]; exact (min_le_min (min_le_min a1 b1) (min_le_min c1 d1)).trans h1
  · rw [vh, vh1, vh2]; exact h2.trans (max_le_max (max_le_max a2 b2) (max_le_max c2 d2))

/-- An affine function on `[p, q]` lies between its end values. -/
theorem aff_between (φ : ℝ → ℝ) (h : ∀ x, φ x = φ 0 + x * (φ 1 - φ 0)) {p q x : ℝ}
    (hp : p ≤ x) (hq : x ≤ q) : min (φ p) (φ q) ≤ φ x ∧ φ x ≤ max (φ p) (φ q) := by
  rw [h x, h p, h q]
  rcases le_total 0 (φ 1 - φ 0) with hd | hd
  · exact ⟨(min_le_left _ _).trans (by nlinarith), (by nlinarith : _ ≤ _).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (by nlinarith), (by nlinarith : _ ≤ _).trans (le_max_left _ _)⟩

/-- A function linear in `(r₃, s)` on the image of the `u`-box. -/
def gLin (κ c t : ℝ) (X : CellR) (cw2 cw3 cr3 cs : ℤ) (u1 u2 : ℝ) : ℝ :=
  linR κ c t cw2 cw3 cr3 cs (Rf X u1) (Sf κ c t X u1 u2)

theorem gLin_aff2 (κ c t : ℝ) (X : CellR) (cw2 cw3 cr3 cs : ℤ) (u1 u2 : ℝ) :
    gLin κ c t X cw2 cw3 cr3 cs u1 u2 = gLin κ c t X cw2 cw3 cr3 cs u1 0 +
      u2 * (gLin κ c t X cw2 cw3 cr3 cs u1 1 - gLin κ c t X cw2 cw3 cr3 cs u1 0) := by
  unfold gLin linR Sf w2R w3R; ring

theorem gLin_aff1 (κ c t : ℝ) (X : CellR) (cw2 cw3 cr3 cs : ℤ) (u1 u2 : ℝ) :
    gLin κ c t X cw2 cw3 cr3 cs u1 u2 = gLin κ c t X cw2 cw3 cr3 cs 0 u2 +
      u1 * (gLin κ c t X cw2 cw3 cr3 cs 1 u2 - gLin κ c t X cw2 cw3 cr3 cs 0 u2) := by
  unfold gLin linR Sf slF swF Rf w2R w3R sStar; ring

/-- The real `u`-box of a checker box: the ends of `u₁`, `u₂` lie in `[0, 1]`. -/
structure UBox (U : Box α) : Prop where
  f0 : isFin U.r3lo = true
  f1 : isFin U.r3hi = true
  f2 : isFin U.slo = true
  f3 : isFin U.shi = true
  l0 : 0 ≤ val U.r3lo
  h0 : val U.r3hi ≤ 1
  l1 : 0 ≤ val U.slo
  h1 : val U.shi ≤ 1

/-- **Linear functions on the image of a `u`-box.** -/
theorem linCorner_encl {L : LevelC α} {κ c t : ℝ} (hL : LevelValid L κ c t) (hk : KapR κ)
    {K : CK α} {X : CellR} (hK : CKRel K κ c t X) {U : Box α} (hU : UBox U)
    (hsw : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ swF κ c t X (Rf X v)) (cw2 cw3 cr3 cs : ℤ) {u1 u2 : ℝ}
    (h1 : u1 ∈ Icc (val U.r3lo) (val U.r3hi)) (h2 : u2 ∈ Icc (val U.slo) (val U.shi)) :
    Encl (linCorner L (corners K U) cw2 cw3 cr3 cs) (gLin κ c t X cw2 cw3 cr3 cs u1 u2) := by
  have e0 := r3At_encl hK U.r3lo
  have e1 := r3At_encl hK U.r3hi
  have p0 : val U.r3lo ∈ Icc (0 : ℝ) 1 := ⟨hU.l0, h1.1.trans (h1.2.trans hU.h0)⟩
  have p1 : val U.r3hi ∈ Icc (0 : ℝ) 1 := ⟨hU.l0.trans (h1.1.trans h1.2), hU.h0⟩
  have s00 := sAt_encl hK e0 U.slo (hsw _ p0)
  have s01 := sAt_encl hK e0 U.shi (hsw _ p0)
  have s10 := sAt_encl hK e1 U.slo (hsw _ p1)
  have s11 := sAt_encl hK e1 U.shi (hsw _ p1)
  have g := fun {R S : Ival α} {r s : ℝ} (hR : Encl R r) (hS : Encl S s) =>
    linAt_encl hL hk hR hS cw2 cw3 cr3 cs
  set G := gLin κ c t X cw2 cw3 cr3 cs with hG
  have b2 := aff_between (G u1) (fun x => gLin_aff2 κ c t X cw2 cw3 cr3 cs u1 x) h2.1 h2.2
  have b10 := aff_between (fun v => G v (val U.slo))
    (fun x => gLin_aff1 κ c t X cw2 cw3 cr3 cs x _) h1.1 h1.2
  have b11 := aff_between (fun v => G v (val U.shi))
    (fun x => gLin_aff1 κ c t X cw2 cw3 cr3 cs x _) h1.1 h1.2
  apply hull4_encl (g e0 s00) (g e0 s01) (g e1 s10) (g e1 s11)
  · have : min (min (G (val U.r3lo) (val U.slo)) (G (val U.r3lo) (val U.shi)))
        (min (G (val U.r3hi) (val U.slo)) (G (val U.r3hi) (val U.shi))) ≤ G u1 u2 := by
      have := b2.1; have := b10.1; have := b11.1
      simp only [min_le_iff] at *
      rcases b2.1 with h | h <;> [rcases b10.1 with h' | h'; rcases b11.1 with h' | h'] <;>
        first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) |
          (right; right; linarith)
    exact this
  · have : G u1 u2 ≤ max (max (G (val U.r3lo) (val U.slo)) (G (val U.r3lo) (val U.shi)))
        (max (G (val U.r3hi) (val U.slo)) (G (val U.r3hi) (val U.shi))) := by
      simp only [le_max_iff] at *
      rcases b2.2 with h | h <;> [rcases b10.2 with h' | h'; rcases b11.2 with h' | h'] <;>
        first | (left; left; linarith) | (left; right; linarith) | (right; left; linarith) |
          (right; right; linarith)
    exact this

end Cells

end

end Gap2

end TSPConstantL2
