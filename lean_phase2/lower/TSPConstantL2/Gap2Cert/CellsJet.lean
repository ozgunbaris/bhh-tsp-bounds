/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsDisj
import TSPConstantL2.Gap2Cert.CellsRule

/-!
# G12 (v): the leaf `u`-jets of `baseJetsU`

On a `u`-box `U` inside the unit cube (`UOK U`) of an aligned cell with context `Ctx`, the jets
`r₃, s, r₂, w₂, w₃` (value rows from the corners, gradient rows from the cell constants), the jet
`F(u₃)` of the face fraction and the jet of the `s` width have first-order semantics (`JSem1`)
and valid second-derivative rows (`JDerH`) for the functions `F ∘ x` of `u`:

* `r3U X u = r₃(u₁)`, `sU κ c t X u = s(u₁, u₂)`, `r2U = r3U - sU`, `w2U`, `w3U`, `fU X u`,
  `swU κ c t X u = sw(r₃(u₁))`.

Every one of these functions is affine along each coordinate line (`affLeaf_sem1`,
`affLeaf_derH`); the value rows of `s`, `r₂`, `w₂` are hulls of four corner values of a bilinear
function (`gLin_hull4`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd upd mem_cbox_iff mem_obox_iff JVal JSem1 JDerH
  JSlopes boxLo boxHi BoxOK zero3_get hasDerivAt_affine raise0_encl jSub_sem)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.MainCell (Box Jet zero3 jSub raise0)
open TSPCheckL2.Gap2.Cells (CellP Face CK cellConsts checkStructure curveStates rankF linCorner
  corners Corners unitBox r3At sAt fAt linK hull4 w2Iv w3Iv isZ isOne)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Functions affine along coordinate lines -/

/-- **Leaf jets, first order**: a function affine along each coordinate line with slope `θ i q`
enclosed by the gradient row `i`. -/
theorem affLeaf_sem1 {J : Jet α} {F : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ} (hv : JVal J F a b)
    (θ : Fin 3 → MainCell.P3 → ℝ) (hl : ∀ q i x, F (upd q i x) = F q + θ i q * (x - crd q i))
    (hθ : ∀ q ∈ cbox a b, ∀ i, Encl (J.g.get i) (θ i q)) : JSem1 J F a b :=
  ⟨hv, fun q hq i v _ => ⟨θ i q, hθ q hq i, by rw [hl]; ring⟩⟩

/-- **Leaf jets, second order**: along each line the derivative is the constant slope and the
second derivative is `0`. -/
theorem affLeaf_derH {J : Jet α} {F : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ}
    (θ : Fin 3 → MainCell.P3 → ℝ) (hl : ∀ q i x, F (upd q i x) = F q + θ i q * (x - crd q i))
    (hθ : ∀ q ∈ cbox a b, ∀ i, Encl (J.g.get i) (θ i q)) (hh : ∀ i, Encl (J.h.get i) 0) :
    JDerH J F a b := by
  intro i _ q hq
  refine ⟨fun _ => θ i q, fun _ => 0, fun t _ => ⟨?_, hasDerivAt_const _ _, hθ q hq i, hh i⟩⟩
  have e : (fun x => F (upd q i x)) = fun x => θ i q * x + (F q - θ i q * crd q i) := by
    funext x; rw [hl]; ring
  rw [e]; exact hasDerivAt_affine _ _ _

theorem zero3_encl (i : Fin 3) : Encl ((zero3 : TSPCheckL2.Gap2.MainCell.T3 (Ival α)).get i) 0 := by
  rw [zero3_get]; exact Encl.zero

/-- A jet with the same gradient and second-derivative rows and a value row enclosing the
function has the same first-order semantics. -/
theorem JSem1.revalue {J K : Jet α} {F : MainCell.P3 → ℝ} {a b : Fin 3 → ℝ} (h : JSem1 J F a b)
    (hv : JVal K F a b) (hg : K.g = J.g) : JSem1 K F a b :=
  ⟨hv, fun q hq i v hv' => by rw [hg]; exact h.2 q hq i v hv'⟩

/-! ## The `u`-box -/

/-- A checker `u`-box inside the unit cube. -/
structure UOK (U : Box α) : Prop where
  ok : BoxOK U
  ub : UBox U
  l2 : 0 ≤ val U.phlo
  h2 : val U.phhi ≤ 1

theorem UOK.mem {U : Box α} (hU : UOK U) {u : MainCell.P3} (hu : u ∈ cbox (boxLo U) (boxHi U)) :
    u.1 ∈ Icc (val U.r3lo) (val U.r3hi) ∧ u.2.1 ∈ Icc (val U.slo) (val U.shi) ∧
      u.2.2 ∈ Icc (val U.phlo) (val U.phhi) ∧ u.1 ∈ Icc (0 : ℝ) 1 ∧ u.2.1 ∈ Icc (0 : ℝ) 1 ∧
      u.2.2 ∈ Icc (0 : ℝ) 1 := by
  have h0 := (mem_cbox_iff.1 hu) 0
  have h1 := (mem_cbox_iff.1 hu) 1
  have h2 := (mem_cbox_iff.1 hu) 2
  simp only [crd, boxLo, boxHi] at h0 h1 h2
  refine ⟨h0, h1, h2, ⟨hU.ub.l0.trans h0.1, h0.2.trans hU.ub.h0⟩,
    ⟨hU.ub.l1.trans h1.1, h1.2.trans hU.ub.h1⟩, ⟨hU.l2.trans h2.1, h2.2.trans hU.h2⟩⟩

/-! ## The functions of `u` -/

/-- `r₃(u)`. -/
def r3U (X : CellR) (u : MainCell.P3) : ℝ := Rf X u.1

/-- `s(u)`. -/
def sU (κ c t : ℝ) (X : CellR) (u : MainCell.P3) : ℝ := Sf κ c t X u.1 u.2.1

/-- `r₂(u) = r₃(u) - s(u)`. -/
def r2U (κ c t : ℝ) (X : CellR) (u : MainCell.P3) : ℝ := r3U X u - sU κ c t X u

/-- `w₂(u)`. -/
def w2U (κ c t : ℝ) (X : CellR) (u : MainCell.P3) : ℝ := w2R κ c t (r3U X u) (sU κ c t X u)

/-- `w₃(u)`. -/
def w3U (κ c t : ℝ) (X : CellR) (u : MainCell.P3) : ℝ := w3R κ c t (r3U X u)

/-- The face fraction `F(u₃) = f_lo + u₃ (f_hi - f_lo)`. -/
def fU (X : CellR) (u : MainCell.P3) : ℝ :=
  (X.fln / X.fld : ℝ) + u.2.2 * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)

/-- The `s` width `sw(r₃(u))`. -/
def swU (κ c t : ℝ) (X : CellR) (u : MainCell.P3) : ℝ := swF κ c t X (Rf X u.1)

/-- Slope of `sl` in `r`. -/
def dslR (κ : ℝ) (X : CellR) : ℝ := (X.sln / X.sld : ℝ) * sB0R κ

/-- Slope of `sw` in `r`. -/
def dswR (κ : ℝ) (X : CellR) : ℝ := ((X.shn / X.shd : ℝ) - X.sln / X.sld) * sB0R κ

theorem slF_aff (κ c t : ℝ) (X : CellR) (r x : ℝ) :
    slF κ c t X x = slF κ c t X r + dslR κ X * (x - r) := by
  unfold slF dslR; rw [sStar_eq, sStar_eq]; ring

theorem swF_aff (κ c t : ℝ) (X : CellR) (r x : ℝ) :
    swF κ c t X x = swF κ c t X r + dswR κ X * (x - r) := by
  unfold swF dswR; rw [sStar_eq, sStar_eq]; ring

theorem Rf_aff (X : CellR) (v x : ℝ) : Rf X x = Rf X v + (X.r3b - X.r3a) * (x - v) := by
  unfold Rf; ring

/-! ## Slopes along the lines -/

/-- Slopes of `r₃(u)`. -/
def r3Th (X : CellR) : Fin 3 → MainCell.P3 → ℝ := fun i _ => if i = 0 then X.r3b - X.r3a else 0

/-- Slopes of `s(u)`. -/
def sTh (κ c t : ℝ) (X : CellR) : Fin 3 → MainCell.P3 → ℝ := fun i q =>
  if i = 0 then (X.r3b - X.r3a) * (dslR κ X + q.2.1 * dswR κ X)
  else if i = 1 then swF κ c t X (Rf X q.1) else 0

theorem r3U_line (X : CellR) (q : MainCell.P3) (i : Fin 3) (x : ℝ) :
    r3U X (upd q i x) = r3U X q + r3Th X i q * (x - crd q i) := by
  fin_cases i <;> simp [r3U, r3Th, upd, crd, Rf] <;> ring

theorem sU_line (κ c t : ℝ) (X : CellR) (q : MainCell.P3) (i : Fin 3) (x : ℝ) :
    sU κ c t X (upd q i x) = sU κ c t X q + sTh κ c t X i q * (x - crd q i) := by
  fin_cases i
  · simp only [sU, sTh, upd, crd, Sf, Fin.zero_eta, ↓reduceIte]
    rw [slF_aff κ c t X (Rf X q.1) (Rf X x), swF_aff κ c t X (Rf X q.1) (Rf X x),
      Rf_aff X q.1 x]
    ring
  · simp [sU, sTh, upd, crd, Sf]; ring
  · simp [sU, sTh, upd, crd, Sf]

theorem r2U_line (κ c t : ℝ) (X : CellR) (q : MainCell.P3) (i : Fin 3) (x : ℝ) :
    r2U κ c t X (upd q i x) =
      r2U κ c t X q + (r3Th X i q - sTh κ c t X i q) * (x - crd q i) := by
  unfold r2U; rw [r3U_line, sU_line]; ring

theorem w2U_line {κ c t : ℝ} (hk : KapR κ) (X : CellR) (q : MainCell.P3) (i : Fin 3) (x : ℝ) :
    w2U κ c t X (upd q i x) = w2U κ c t X q +
      ((1 / κ - 1) * r3Th X i q - 1 / κ * sTh κ c t X i q) * (x - crd q i) := by
  have : κ ≠ 0 := by have := hk.lo; linarith
  unfold w2U w2R; rw [r3U_line, sU_line]; field_simp; ring

theorem w3U_line {κ c t : ℝ} (hk : KapR κ) (X : CellR) (q : MainCell.P3) (i : Fin 3) (x : ℝ) :
    w3U κ c t X (upd q i x) = w3U κ c t X q + ((1 / κ - 1) * r3Th X i q) * (x - crd q i) := by
  have : κ ≠ 0 := by have := hk.lo; linarith
  unfold w3U w3R; rw [r3U_line]; field_simp; ring

/-- Slopes of `F(u₃)`. -/
def fTh (X : CellR) : Fin 3 → MainCell.P3 → ℝ := fun i _ =>
  if i = 2 then (X.fhn / X.fhd : ℝ) - X.fln / X.fld else 0

theorem fU_line (X : CellR) (q : MainCell.P3) (i : Fin 3) (x : ℝ) :
    fU X (upd q i x) = fU X q + fTh X i q * (x - crd q i) := by
  fin_cases i <;> simp [fU, fTh, upd, crd] <;> ring

/-- Slopes of `sw(r₃(u))`. -/
def swTh (κ : ℝ) (X : CellR) : Fin 3 → MainCell.P3 → ℝ := fun i _ =>
  if i = 0 then dswR κ X * (X.r3b - X.r3a) else 0

theorem swU_line (κ c t : ℝ) (X : CellR) (q : MainCell.P3) (i : Fin 3) (x : ℝ) :
    swU κ c t X (upd q i x) = swU κ c t X q + swTh κ X i q * (x - crd q i) := by
  fin_cases i
  · simp only [swU, swTh, upd, crd, Fin.zero_eta, ↓reduceIte]
    rw [swF_aff κ c t X (Rf X q.1) (Rf X x), Rf_aff X q.1 x]; ring
  · simp [swU, swTh, upd, crd]
  · simp [swU, swTh, upd, crd]

/-! ## Bilinear functions on the image of a `u`-box -/

/-- **Hull of four corners**: a function `gLin` (affine in `u₁` and in `u₂`) on `[u₁lo, u₁hi] ×
[u₂lo, u₂hi]` lies in the hull of intervals enclosing its four corner values. -/
theorem gLin_hull4 {κ c t : ℝ} {X : CellR} {cw2 cw3 cr3 cs : ℤ} {U : Box α}
    {A B C D : Ival α}
    (hA : Encl A (gLin κ c t X cw2 cw3 cr3 cs (val U.r3lo) (val U.slo)))
    (hB : Encl B (gLin κ c t X cw2 cw3 cr3 cs (val U.r3lo) (val U.shi)))
    (hC : Encl C (gLin κ c t X cw2 cw3 cr3 cs (val U.r3hi) (val U.slo)))
    (hD : Encl D (gLin κ c t X cw2 cw3 cr3 cs (val U.r3hi) (val U.shi))) {u1 u2 : ℝ}
    (h1 : u1 ∈ Icc (val U.r3lo) (val U.r3hi)) (h2 : u2 ∈ Icc (val U.slo) (val U.shi)) :
    Encl (hull4 A B C D) (gLin κ c t X cw2 cw3 cr3 cs u1 u2) := by
  set G := gLin κ c t X cw2 cw3 cr3 cs with hG
  have b2 := aff_between (G u1) (fun x => gLin_aff2 κ c t X cw2 cw3 cr3 cs u1 x) h2.1 h2.2
  have b10 := aff_between (fun v => G v (val U.slo))
    (fun x => gLin_aff1 κ c t X cw2 cw3 cr3 cs x _) h1.1 h1.2
  have b11 := aff_between (fun v => G v (val U.shi))
    (fun x => gLin_aff1 κ c t X cw2 cw3 cr3 cs x _) h1.1 h1.2
  apply hull4_encl hA hB hC hD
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

theorem gLin_s (κ c t : ℝ) (X : CellR) (u1 u2 : ℝ) :
    gLin κ c t X 0 0 0 1 u1 u2 = Sf κ c t X u1 u2 := by
  unfold gLin linR; push_cast; ring

theorem gLin_r2 (κ c t : ℝ) (X : CellR) (u1 u2 : ℝ) :
    gLin κ c t X 0 0 1 (-1) u1 u2 = Rf X u1 - Sf κ c t X u1 u2 := by
  unfold gLin linR; push_cast; ring

theorem gLin_w2 (κ c t : ℝ) (X : CellR) (u1 u2 : ℝ) :
    gLin κ c t X 1 0 0 0 u1 u2 = w2R κ c t (Rf X u1) (Sf κ c t X u1 u2) := by
  unfold gLin linR; push_cast; ring

/-! ## The leaf jets of `baseJetsU` -/

section Leaves

variable (L : LevelC α) (K : CK α) (U : Box α)

/-- The jet `r₃` of `baseJetsU`. -/
def r3J : Jet α :=
  ⟨Ival.mkChk (corners K U).r0.lo (corners K U).r1.hi ((corners K U).r0.ok && (corners K U).r1.ok),
    ⟨K.h1, Ival.zero, Ival.zero⟩, zero3⟩

/-- The slope interval of `s` in `u₁` at `u₂ = u`. -/
def glI (u : α) : Ival α := ((Ival.one.sub (Ival.point u)).mul K.a1).add ((Ival.point u).mul K.b1)

/-- The jet `s` of `baseJetsU`. -/
def sJ : Jet α :=
  ⟨hull4 (corners K U).s00 (corners K U).s01 (corners K U).s10 (corners K U).s11,
    ⟨((glI K U.slo).hull (glI K U.shi)).mul K.h1, raise0 (linK K.sw0 K.sw1 (r3J K U).v),
      Ival.zero⟩, zero3⟩

/-- The jet `r₂` of `baseJetsU`. -/
def r2J : Jet α :=
  ⟨hull4 ((corners K U).r0.sub (corners K U).s00) ((corners K U).r0.sub (corners K U).s01)
    ((corners K U).r1.sub (corners K U).s10) ((corners K U).r1.sub (corners K U).s11),
    (jSub (r3J K U) (sJ K U)).g, (jSub (r3J K U) (sJ K U)).h⟩

/-- The jet `w₂` of `baseJetsU`. -/
def w2J : Jet α :=
  ⟨hull4 (w2Iv L (corners K U).r0 (corners K U).s00) (w2Iv L (corners K U).r0 (corners K U).s01)
    (w2Iv L (corners K U).r1 (corners K U).s10) (w2Iv L (corners K U).r1 (corners K U).s11),
    TSPCheckL2.Gap2.MainCell.T3.ofFn fun i => (L.k1.mul ((r3J K U).g.get i)).sub (L.ik.mul ((sJ K U).g.get i)), zero3⟩

/-- The jet `w₃` of `baseJetsU`. -/
def w3J : Jet α :=
  ⟨w3Iv L (r3J K U).v, TSPCheckL2.Gap2.MainCell.T3.ofFn fun i => L.k1.mul ((r3J K U).g.get i), zero3⟩

/-- The jet of `F(u₃)`. -/
def f3J : Jet α :=
  ⟨Ival.mkChk (fAt K U.phlo).lo (fAt K U.phhi).hi ((fAt K U.phlo).ok && (fAt K U.phhi).ok),
    ⟨Ival.zero, Ival.zero, K.df⟩, zero3⟩

/-- The jet of `sw(r₃)`. -/
def swJ : Jet α :=
  ⟨raise0 (linK K.sw0 K.sw1 (r3J K U).v), ⟨K.sw1.mul K.h1, Ival.zero, Ival.zero⟩, zero3⟩

end Leaves

/-! ## Semantics of the leaves -/

/-- An interval from the lower end of `A` and the upper end of `B` encloses every number between
numbers they enclose. -/
theorem mkChk_between {A B : Ival α} {y z x : ℝ} (hA : Encl A y) (hB : Encl B z) (h1 : y ≤ x)
    (h2 : x ≤ z) : Encl (Ival.mkChk A.lo B.hi (A.ok && B.ok)) x := by
  apply Encl.mkChk
  intro hok _ _
  simp only [Bool.and_eq_true] at hok
  exact ⟨(hA.lo_le hok.1).trans h1, h2.trans (hB.le_hi hok.2)⟩

theorem fAt_encl {K : CK α} {κ c t : ℝ} {X : CellR} (hK : CKRel K κ c t X) (u : α) :
    Encl (fAt K u) ((X.fln / X.fld : ℝ) + val u * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) := by
  unfold fAt
  split_ifs with h0 h1
  · rw [(isZ_spec h0).2]; exact hK.flo.congr (by ring)
  · rw [(isOne_spec h1).2]; exact hK.fhi.congr (by ring)
  · exact hK.flo.add ((Encl.point u).mul hK.df)

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

/-- The corner enclosures of a `u`-box. -/
theorem corner_encl {U : Box α} (hU : UOK U) :
    Encl (corners (cellConsts L P) U).r0 (Rf X (val U.r3lo)) ∧
    Encl (corners (cellConsts L P) U).r1 (Rf X (val U.r3hi)) ∧
    Encl (corners (cellConsts L P) U).s00 (Sf κ c t X (val U.r3lo) (val U.slo)) ∧
    Encl (corners (cellConsts L P) U).s01 (Sf κ c t X (val U.r3lo) (val U.shi)) ∧
    Encl (corners (cellConsts L P) U).s10 (Sf κ c t X (val U.r3hi) (val U.slo)) ∧
    Encl (corners (cellConsts L P) U).s11 (Sf κ c t X (val U.r3hi) (val U.shi)) := by
  have hK := C.ck
  have e0 := r3At_encl hK U.r3lo
  have e1 := r3At_encl hK U.r3hi
  have le := hU.ok.le 0
  simp only [boxLo, boxHi] at le
  have p0 : val U.r3lo ∈ Icc (0 : ℝ) 1 := ⟨hU.ub.l0, le.trans hU.ub.h0⟩
  have p1 : val U.r3hi ∈ Icc (0 : ℝ) 1 := ⟨hU.ub.l0.trans le, hU.ub.h0⟩
  exact ⟨e0, e1, sAt_encl hK e0 U.slo (C.sw_unit p0), sAt_encl hK e0 U.shi (C.sw_unit p0),
    sAt_encl hK e1 U.slo (C.sw_unit p1), sAt_encl hK e1 U.shi (C.sw_unit p1)⟩

theorem h_pos' : 0 < X.r3b - X.r3a := sub_pos.2 C.h_pos

theorem r3J_val {U : Box α} (hU : UOK U) :
    JVal (r3J (cellConsts L P) U) (r3U X) (boxLo U) (boxHi U) := by
  intro u hu
  obtain ⟨m1, -, -, -, -, -⟩ := hU.mem hu
  obtain ⟨e0, e1, -⟩ := C.corner_encl hU
  have h := C.h_pos'
  exact mkChk_between e0 e1 (by unfold r3U Rf; nlinarith [m1.1]) (by unfold r3U Rf; nlinarith [m1.2])

theorem r3J_g (U : Box α) : ∀ q ∈ cbox (boxLo U) (boxHi U), ∀ i,
    Encl ((r3J (cellConsts L P) U).g.get i) (r3Th X i q) := by
  intro q _ i
  fin_cases i
  · exact C.ck.h1
  · exact Encl.zero
  · exact Encl.zero

theorem r3J_sem1 {U : Box α} (hU : UOK U) :
    JSem1 (r3J (cellConsts L P) U) (r3U X) (boxLo U) (boxHi U) :=
  affLeaf_sem1 (C.r3J_val hU) _ (r3U_line X) (C.r3J_g U)

theorem r3J_derH (U : Box α) : JDerH (r3J (cellConsts L P) U) (r3U X) (boxLo U) (boxHi U) :=
  affLeaf_derH _ (r3U_line X) (C.r3J_g U) zero3_encl

theorem sJ_val {U : Box α} (hU : UOK U) :
    JVal (sJ (cellConsts L P) U) (sU κ c t X) (boxLo U) (boxHi U) := by
  intro u hu
  obtain ⟨m1, m2, -⟩ := hU.mem hu
  obtain ⟨-, -, a, b, c', d⟩ := C.corner_encl hU
  rw [← gLin_s] at a b c' d
  have := gLin_hull4 a b c' d m1 m2
  rw [gLin_s] at this
  exact this

theorem glI_encl (u : α) :
    Encl (glI (cellConsts L P) u) (dslR κ X + val u * dswR κ X) := by
  have hK := C.ck
  refine (((Encl.one.sub (Encl.point u)).mul hK.a1).add ((Encl.point u).mul hK.b1)).congr ?_
  unfold dslR dswR; ring

theorem sJ_g {U : Box α} (hU : UOK U) : ∀ q ∈ cbox (boxLo U) (boxHi U), ∀ i,
    Encl ((sJ (cellConsts L P) U).g.get i) (sTh κ c t X i q) := by
  intro q hq i
  obtain ⟨m1, m2, -, u1, -⟩ := hU.mem hq
  fin_cases i
  · show Encl ((((glI (cellConsts L P) U.slo).hull (glI (cellConsts L P) U.shi)).mul
      (cellConsts L P).h1)) _
    have hb := aff_between (fun v => dslR κ X + v * dswR κ X) (fun x => by ring) m2.1 m2.2
    refine ((hull_between (C.glI_encl U.slo) (C.glI_encl U.shi) hb.1 hb.2).mul C.ck.h1).congr ?_
    simp only [sTh]; simp; ring
  · show Encl (raise0 (linK (cellConsts L P).sw0 (cellConsts L P).sw1 (r3J (cellConsts L P) U).v)) _
    exact (raise0_encl (linK_sw C.ck (C.r3J_val hU q hq)) (C.sw_unit u1)).congr (by simp [sTh, r3U])
  · exact Encl.zero

theorem sJ_sem1 {U : Box α} (hU : UOK U) :
    JSem1 (sJ (cellConsts L P) U) (sU κ c t X) (boxLo U) (boxHi U) :=
  affLeaf_sem1 (C.sJ_val hU) _ (sU_line κ c t X) (C.sJ_g hU)

theorem sJ_derH {U : Box α} (hU : UOK U) :
    JDerH (sJ (cellConsts L P) U) (sU κ c t X) (boxLo U) (boxHi U) :=
  affLeaf_derH _ (sU_line κ c t X) (C.sJ_g hU) zero3_encl

theorem r2J_sem1 {U : Box α} (hU : UOK U) :
    JSem1 (r2J (cellConsts L P) U) (r2U κ c t X) (boxLo U) (boxHi U) := by
  refine JSem1.revalue (jSub_sem (C.r3J_sem1 hU) (C.sJ_sem1 hU)) (fun u hu => ?_) rfl
  obtain ⟨m1, m2, -⟩ := hU.mem hu
  obtain ⟨e0, e1, a, b, c', d⟩ := C.corner_encl hU
  have := gLin_hull4 (cw2 := 0) (cw3 := 0) (cr3 := 1) (cs := -1) (U := U)
    ((e0.sub a).congr (gLin_r2 κ c t X _ _).symm) ((e0.sub b).congr (gLin_r2 κ c t X _ _).symm)
    ((e1.sub c').congr (gLin_r2 κ c t X _ _).symm) ((e1.sub d).congr (gLin_r2 κ c t X _ _).symm)
    m1 m2
  rw [gLin_r2] at this
  exact this

theorem r2J_derH {U : Box α} (hU : UOK U) :
    JDerH (r2J (cellConsts L P) U) (r2U κ c t X) (boxLo U) (boxHi U) :=
  MainCell.derH_of_rows (MainCell.jSub_derH (C.r3J_derH U) (C.sJ_derH hU)) rfl rfl

theorem w2J_g {U : Box α} (hU : UOK U) : ∀ q ∈ cbox (boxLo U) (boxHi U), ∀ i,
    Encl ((w2J L (cellConsts L P) U).g.get i)
      ((1 / κ - 1) * r3Th X i q - 1 / κ * sTh κ c t X i q) := by
  intro q hq i
  show Encl ((TSPCheckL2.Gap2.MainCell.T3.ofFn fun i => (L.k1.mul ((r3J (cellConsts L P) U).g.get i)).sub
    (L.ik.mul ((sJ (cellConsts L P) U).g.get i))).get i) _
  rw [MainCell.T3.get_ofFn]
  exact (C.hL.2.1.mul (C.r3J_g U q hq i)).sub (C.hL.1.mul (C.sJ_g hU q hq i))

theorem w2J_sem1 {U : Box α} (hU : UOK U) :
    JSem1 (w2J L (cellConsts L P) U) (w2U κ c t X) (boxLo U) (boxHi U) := by
  refine affLeaf_sem1 (fun u hu => ?_) _ (w2U_line C.hk X) (C.w2J_g hU)
  obtain ⟨m1, m2, -⟩ := hU.mem hu
  obtain ⟨e0, e1, a, b, c', d⟩ := C.corner_encl hU
  have w := fun {R S : Ival α} {r s : ℝ} (hR : Encl R r) (hS : Encl S s) =>
    w2Iv_encl C.hL C.hk hR hS
  have := gLin_hull4 (cw2 := 1) (cw3 := 0) (cr3 := 0) (cs := 0) (U := U)
    ((w e0 a).congr (gLin_w2 κ c t X _ _).symm) ((w e0 b).congr (gLin_w2 κ c t X _ _).symm)
    ((w e1 c').congr (gLin_w2 κ c t X _ _).symm) ((w e1 d).congr (gLin_w2 κ c t X _ _).symm)
    m1 m2
  rw [gLin_w2] at this
  exact this

theorem w2J_derH {U : Box α} (hU : UOK U) :
    JDerH (w2J L (cellConsts L P) U) (w2U κ c t X) (boxLo U) (boxHi U) :=
  affLeaf_derH _ (w2U_line C.hk X) (C.w2J_g hU) zero3_encl

theorem w3J_g (U : Box α) : ∀ q ∈ cbox (boxLo U) (boxHi U), ∀ i,
    Encl ((w3J L (cellConsts L P) U).g.get i) ((1 / κ - 1) * r3Th X i q) := by
  intro q hq i
  show Encl ((TSPCheckL2.Gap2.MainCell.T3.ofFn fun i => L.k1.mul ((r3J (cellConsts L P) U).g.get i)).get i) _
  rw [MainCell.T3.get_ofFn]
  exact C.hL.2.1.mul (C.r3J_g U q hq i)

theorem w3J_sem1 {U : Box α} (hU : UOK U) :
    JSem1 (w3J L (cellConsts L P) U) (w3U κ c t X) (boxLo U) (boxHi U) :=
  affLeaf_sem1 (fun u hu => w3Iv_encl C.hL C.hk (C.r3J_val hU u hu)) _ (w3U_line C.hk X)
    (C.w3J_g U)

theorem w3J_derH (U : Box α) :
    JDerH (w3J L (cellConsts L P) U) (w3U κ c t X) (boxLo U) (boxHi U) :=
  affLeaf_derH _ (w3U_line C.hk X) (C.w3J_g U) zero3_encl

theorem f3J_g (U : Box α) : ∀ q ∈ cbox (boxLo U) (boxHi U), ∀ i,
    Encl ((f3J (cellConsts L P) U).g.get i) (fTh X i q) := by
  intro q _ i
  fin_cases i
  · exact Encl.zero
  · exact Encl.zero
  · exact C.ck.df

theorem f3J_sem1 {U : Box α} (hU : UOK U) :
    JSem1 (f3J (cellConsts L P) U) (fU X) (boxLo U) (boxHi U) := by
  refine affLeaf_sem1 (fun u hu => ?_) _ (fU_line X) (C.f3J_g U)
  obtain ⟨-, -, m3, -⟩ := hU.mem hu
  have h := C.df_pos
  exact mkChk_between (fAt_encl C.ck U.phlo) (fAt_encl C.ck U.phhi)
    (by unfold fU; nlinarith [m3.1]) (by unfold fU; nlinarith [m3.2])

theorem f3J_derH (U : Box α) : JDerH (f3J (cellConsts L P) U) (fU X) (boxLo U) (boxHi U) :=
  affLeaf_derH _ (fU_line X) (C.f3J_g U) zero3_encl

theorem swJ_g (U : Box α) : ∀ q ∈ cbox (boxLo U) (boxHi U), ∀ i,
    Encl ((swJ (cellConsts L P) U).g.get i) (swTh κ X i q) := by
  intro q _ i
  fin_cases i
  · exact (C.ck.sw1.mul C.ck.h1).congr (by simp [swTh, dswR])
  · exact Encl.zero
  · exact Encl.zero

theorem swJ_sem1 {U : Box α} (hU : UOK U) :
    JSem1 (swJ (cellConsts L P) U) (swU κ c t X) (boxLo U) (boxHi U) := by
  refine affLeaf_sem1 (fun u hu => ?_) _ (swU_line κ c t X) (C.swJ_g U)
  obtain ⟨-, -, -, u1, -⟩ := hU.mem hu
  exact raise0_encl (linK_sw C.ck (C.r3J_val hU u hu)) (C.sw_unit u1)

theorem swJ_derH (U : Box α) : JDerH (swJ (cellConsts L P) U) (swU κ c t X) (boxLo U) (boxHi U) :=
  affLeaf_derH _ (swU_line κ c t X) (C.swJ_g U) zero3_encl

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
