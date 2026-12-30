/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsCov

/-!
# G12 (v): the count statuses of an aligned cell

**`Ctx.status`** (`StatusOK`): at every point `q = x(u)` of the open cell with `r₂ > 0`, the
membership bits of `k₂c = bit(r₂ - w₂) + bit(d₂₃ - w₂)` and `k₃c = bit(r₃ - w₃) + bit(d₂₃ - w₃)`
(`MainIdent.k2c_eq`, `k3c_eq`) are the statuses written in `P`: `o2`, `o3` always, `p32`, `p23` for
an aligned cell, and for a fallback cell the `p` bits forced by the curve states `0` and `2`.

The geometric facts: `d₂₃² - w² = 2 r₂ r₃ (cc - cos φ)` (`QF_sub`), so `φ < arccos cc` gives
`d₂₃ < w` and `φ > arccos cc` gives `d₂₃ > w` (`d23_lt`, `d23_gt`); `s < d₂₃ ≤ r₂ + r₃` for
`0 < φ < 2π` (`s_lt_d23`, `d23_le`).
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd mem_cbox_iff mem_obox_iff r2F w2F w3F d23F QF sigF
  bitF)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP Face CK cellConsts checkStructure curveStates curveSt rankF eqA
  alignedP fbP)

variable {α : Type} [DirArith α] [DirArithModel α]

/-! ## Geometry of `d₂₃` -/

theorem cos_eq_sig (φ : ℝ) : Real.cos φ = 1 - 2 * sigF φ := by
  unfold sigF
  have h1 := Real.cos_sq_add_sin_sq (φ / 2)
  have h2 := Real.cos_two_mul (φ / 2)
  rw [show 2 * (φ / 2) = φ by ring] at h2
  linarith

theorem QF_sub {r s φ w : ℝ} (h0 : r - s ≠ 0) (h1 : r ≠ 0) :
    QF (r, s, φ) - w ^ 2 = 2 * (r - s) * r * (ccR w r s - Real.cos φ) := by
  unfold QF ccR
  simp only [crd]
  rw [cos_eq_sig]
  field_simp
  ring

theorem d23_lt {r s φ w : ℝ} (h0 : 0 < r - s) (h1 : 0 < r) (hc1 : -1 ≤ ccR w r s)
    (hc2 : ccR w r s ≤ 1) (hφ : 0 ≤ φ) (hlt : φ < Real.arccos (ccR w r s)) (hw : 0 ≤ w) :
    d23F (r, s, φ) < w := by
  have hcos : ccR w r s < Real.cos φ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hφ (Real.arccos_le_pi _) hlt
    rwa [Real.cos_arccos hc1 hc2] at this
  have e := QF_sub (φ := φ) (w := w) h0.ne' h1.ne'
  have hq : QF (r, s, φ) < w ^ 2 := by
    have : 2 * (r - s) * r * (ccR w r s - Real.cos φ) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  unfold d23F
  rw [show w = Real.sqrt (w ^ 2) by rw [Real.sqrt_sq hw]]
  exact Real.sqrt_lt_sqrt (by unfold QF sigF; simp only [crd]; positivity) hq

theorem d23_gt {r s φ w : ℝ} (h0 : 0 < r - s) (h1 : 0 < r) (hc1 : -1 ≤ ccR w r s)
    (hc2 : ccR w r s ≤ 1) (hφ : φ ≤ Real.pi) (hlt : Real.arccos (ccR w r s) < φ) (hw : 0 ≤ w) :
    w < d23F (r, s, φ) := by
  have hcos : Real.cos φ < ccR w r s := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hφ hlt
    rwa [Real.cos_arccos hc1 hc2] at this
  have e := QF_sub (φ := φ) (w := w) h0.ne' h1.ne'
  have hq : w ^ 2 < QF (r, s, φ) := by
    have : 0 < 2 * (r - s) * r * (ccR w r s - Real.cos φ) :=
      mul_pos (by positivity) (by linarith)
    linarith
  unfold d23F
  exact (Real.lt_sqrt hw).2 hq

theorem s_lt_d23 {r s φ : ℝ} (hs : 0 ≤ s) (h0 : 0 < r - s) (h1 : 0 < r) (hφ0 : 0 < φ)
    (hφ : φ ≤ Real.pi) : s < d23F (r, s, φ) := by
  have hsin : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hq : s ^ 2 < QF (r, s, φ) := by
    unfold QF sigF; simp only [crd]
    have : 0 < 4 * (r - s) * r * Real.sin (φ / 2) ^ 2 := by positivity
    linarith
  unfold d23F
  exact (Real.lt_sqrt hs).2 hq

theorem d23_le {r s φ : ℝ} (h0 : 0 ≤ r - s) (h1 : 0 ≤ r) (h2 : 0 ≤ 2 * r - s) :
    d23F (r, s, φ) ≤ 2 * r - s := by
  have hq : QF (r, s, φ) ≤ (2 * r - s) ^ 2 := by
    unfold QF sigF; simp only [crd]
    have := Real.sin_sq_le_one (φ / 2)
    have : 0 ≤ (r - s) * r := mul_nonneg h0 h1
    nlinarith
  unfold d23F
  rw [show 2 * r - s = Real.sqrt ((2 * r - s) ^ 2) by rw [Real.sqrt_sq h2]]
  exact Real.sqrt_le_sqrt hq

theorem bitF_one {x : ℝ} (h : x ≤ 0) : bitF x = 1 := by unfold bitF; simp [h]

theorem bitF_zero {x : ℝ} (h : 0 < x) : bitF x = 0 := by unfold bitF; simp [not_le.2 h]

theorem curveSt_range (f1 f2 : Ival α) :
    curveSt f1 f2 = 1 ∨ curveSt f1 f2 = 0 ∨ curveSt f1 f2 = 2 ∨ curveSt f1 f2 = -1 := by
  unfold curveSt; split_ifs <;> simp

theorem curveStates_range (L : LevelC α) (K : CK α) :
    ((curveStates L K).1 = 1 ∨ (curveStates L K).1 = 0 ∨ (curveStates L K).1 = 2 ∨
      (curveStates L K).1 = -1) ∧
    ((curveStates L K).2 = 1 ∨ (curveStates L K).2 = 0 ∨ (curveStates L K).2 = 2 ∨
      (curveStates L K).2 = -1) :=
  ⟨curveSt_range _ _, curveSt_range _ _⟩

theorem alignedP_spec {s1 s2 rl rh a b : Int} (h : alignedP s1 s2 rl rh = some (a, b)) :
    (s1 = 0 → a = 0) ∧ (s1 = 2 → a = 1) ∧ (s1 = 1 → rh = 1 → a = 1) ∧
    (s1 = 1 → rh ≠ 1 → 1 ≤ rl ∧ a = 0) ∧ (s2 = 0 → b = 0) ∧ (s2 = 2 → b = 1) ∧
    (s2 = 1 → rh ≤ 2 → b = 1) ∧ (s2 = 1 → ¬ rh ≤ 2 → 2 ≤ rl ∧ b = 0) := by
  unfold alignedP at h
  split_ifs at h <;> simp_all <;> omega

/-! ## The statuses -/

/-- The count statuses of `P` on the open cell (at points with `r₂ > 0`). -/
structure StatusOK (κ c t : ℝ) (P : CellP α) (X : CellR) : Prop where
  o2 : ∀ u ∈ obox (subLo 0) (subHi 0), 0 < r2F ((alignedMap κ c t X).map u) →
    bitF (r2F ((alignedMap κ c t X).map u) - w2F κ c t ((alignedMap κ c t X).map u)) =
      if P.o2 = 1 then 1 else 0
  o3 : ∀ u ∈ obox (subLo 0) (subHi 0), 0 < r2F ((alignedMap κ c t X).map u) →
    bitF (crd ((alignedMap κ c t X).map u) 0 - w3F κ c t ((alignedMap κ c t X).map u)) =
      if P.o3 = 1 then 1 else 0
  p32 : ∀ u ∈ obox (subLo 0) (subHi 0), 0 < r2F ((alignedMap κ c t X).map u) →
    P.aligned = true →
    bitF (d23F ((alignedMap κ c t X).map u) - w2F κ c t ((alignedMap κ c t X).map u)) =
      if P.p32 = 1 then 1 else 0
  p23 : ∀ u ∈ obox (subLo 0) (subHi 0), 0 < r2F ((alignedMap κ c t X).map u) →
    P.aligned = true →
    bitF (d23F ((alignedMap κ c t X).map u) - w3F κ c t ((alignedMap κ c t X).map u)) =
      if P.p23 = 1 then 1 else 0
  f32 : ∀ u ∈ obox (subLo 0) (subHi 0), 0 < r2F ((alignedMap κ c t X).map u) →
    P.aligned = false →
    (P.st2 = 0 → bitF (d23F ((alignedMap κ c t X).map u) -
      w2F κ c t ((alignedMap κ c t X).map u)) = 0) ∧
    (P.st2 = 2 → bitF (d23F ((alignedMap κ c t X).map u) -
      w2F κ c t ((alignedMap κ c t X).map u)) = 1)
  f23 : ∀ u ∈ obox (subLo 0) (subHi 0), 0 < r2F ((alignedMap κ c t X).map u) →
    P.aligned = false →
    (P.st3 = 0 → bitF (d23F ((alignedMap κ c t X).map u) -
      w3F κ c t ((alignedMap κ c t X).map u)) = 0) ∧
    (P.st3 = 2 → bitF (d23F ((alignedMap κ c t X).map u) -
      w3F κ c t ((alignedMap κ c t X).map u)) = 1)

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem map_eq (u : MainCell.P3) : (alignedMap κ c t X).map u =
    (Rf X u.1, Sf κ c t X u.1 u.2.1, faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1) +
      (X.fln / X.fld + u.2.2 * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) *
        (faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
          faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1))) := rfl

/-- `φ` lies strictly between the faces on the open cell. -/
theorem phi_between {u : MainCell.P3} (hu : u ∈ obox (subLo 0) (subHi 0)) :
    faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1) < ((alignedMap κ c t X).map u).2.2 ∧
      ((alignedMap κ c t X).map u).2.2 < faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) := by
  have hp := C.side.pw u hu
  have hd := C.df_pos
  have h0 := C.fl_nonneg
  have h1 := C.fh_le_one
  obtain ⟨-, -, hw⟩ := unit_obox hu
  rw [C.map_eq]
  change 0 < faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
    faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1) at hp
  set D := faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
    faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1)
  have a : 0 < (X.fln / X.fld + u.2.2 * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) := by
    nlinarith [hw.1]
  have b : (X.fln / X.fld + u.2.2 * ((X.fhn / X.fhd : ℝ) - X.fln / X.fld)) < 1 := by
    nlinarith [hw.2]
  constructor
  · nlinarith
  · simp only [D] at *; nlinarith

theorem face_range {F : Face α} {Y : FaceR} (hF : FaceRel F Y) (p : ℝ × ℝ) :
    0 ≤ faceFn κ c t Y p ∧ faceFn κ c t Y p ≤ Real.pi := by
  cases Y with
  | const v =>
    cases F <;> simp only [FaceRel] at hF
    exact ⟨hF.2.2.1, hF.2.2.2.1⟩
  | c2 => exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  | c3 => exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- **The count statuses** of `checkStructure` hold on the open cell. -/
theorem status : StatusOK κ c t P X := by
  have hk := C.hk
  -- common data at a point of the open cell
  have pt : ∀ u ∈ obox (subLo 0) (subHi 0), 0 < r2F ((alignedMap κ c t X).map u) →
      0 < Rf X u.1 - Sf κ c t X u.1 u.2.1 ∧ 0 < Rf X u.1 ∧ 0 ≤ Sf κ c t X u.1 u.2.1 ∧
      0 < ((alignedMap κ c t X).map u).2.2 ∧ ((alignedMap κ c t X).map u).2.2 < Real.pi := by
    intro u hu h2
    obtain ⟨hv, hw, -⟩ := unit_obox hu
    have hs := C.S_nonneg ⟨hv.1.le, hv.2.le⟩ hw.1.le
    have hb := C.phi_between hu
    have f1 := C.face_range C.hR.lo (Rf X u.1, Sf κ c t X u.1 u.2.1)
    have f2 := C.face_range C.hR.hi (Rf X u.1, Sf κ c t X u.1 u.2.1)
    have e : r2F ((alignedMap κ c t X).map u) = Rf X u.1 - Sf κ c t X u.1 u.2.1 := rfl
    rw [e] at h2
    exact ⟨h2, by linarith, hs, by linarith, by linarith⟩
  refine ⟨fun u hu h2 => ?_, fun u hu h2 => ?_, fun u hu h2 ha => ?_, fun u hu h2 ha => ?_,
    fun u hu h2 ha => ?_, fun u hu h2 ha => ?_⟩
  all_goals
    obtain ⟨hv, hw, -⟩ := unit_obox hu
    obtain ⟨pr2, pr, ps, pφ0, pφ⟩ := pt u hu h2
    have hv' : u.1 ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
    have hw' : u.2.1 ∈ Icc (0 : ℝ) 1 := ⟨hw.1.le, hw.2.le⟩
    have K2 := C.curve2 hv' hw'
    have K3 := C.curve3 hv' hw'
  · -- o2: `r₂ ≤ w₂ ⟺ s ≤ s*(r)`
    have key : r2F ((alignedMap κ c t X).map u) - w2F κ c t ((alignedMap κ c t X).map u) =
        (1 - κ) / κ * (Sf κ c t X u.1 u.2.1 - sStar κ c t (Rf X u.1)) := by
      show Rf X u.1 - Sf κ c t X u.1 u.2.1 - ((Rf X u.1 - Sf κ c t X u.1 u.2.1 - c - t) / κ -
        Rf X u.1) = _
      have : κ ≠ 0 := by linarith [hk.lo]
      have : 1 - κ ≠ 0 := by linarith [hk.hi]
      unfold sStar; field_simp; ring
    have hc : 0 < (1 - κ) / κ := div_pos (by linarith [hk.hi]) (by linarith [hk.lo])
    rw [key]
    have hsw := C.sw_pos (C.Rf_mem' hv)
    have hs1 : Sf κ c t X u.1 u.2.1 < slF κ c t X (Rf X u.1) + swF κ c t X (Rf X u.1) := by
      unfold Sf; nlinarith [hw.2]
    have hs0 : slF κ c t X (Rf X u.1) < Sf κ c t X u.1 u.2.1 := by
      unfold Sf; nlinarith [hw.1]
    rcases C.sf.o2 with ⟨h1, h3, hz⟩ | ⟨h0, -, hl⟩
    · rw [if_pos h1]
      apply bitF_one
      have hshc : X.shc = 0 := by
        rw [← C.hR.sh.2.2, eqA_spec hz]; exact (unitOK_spec C.hu).2.1
      have hss := sStar_nonneg (c := c) (t := t) hk
        ((C.Rf_mem' hv).2.le.trans (C.o3_one h3).2)
      obtain ⟨a1, -, b1, b2, -⟩ := C.fr
      have hq := frac_le_one b1 b2
      have : slF κ c t X (Rf X u.1) + swF κ c t X (Rf X u.1) ≤ sStar κ c t (Rf X u.1) := by
        unfold slF swF; rw [hshc]; nlinarith
      nlinarith
    · rw [if_neg (by omega)]
      apply bitF_zero
      rcases hl with he | ⟨hn, ho⟩
      · have : slF κ c t X (Rf X u.1) = sStar κ c t (Rf X u.1) + X.slc := by
          unfold slF
          rw [← C.hR.sl.1, ← C.hR.sl.2.1, he]
          obtain ⟨a1, -⟩ := C.fr
          have : (P.sld : ℝ) ≠ 0 := by
            rw [C.hR.sl.2.1]; exact_mod_cast a1.ne'
          rw [div_self this, one_mul]
        have := C.slc_nonneg
        nlinarith
      · have := sStar_neg (c := c) (t := t) hk (C.o3_zero ho (C.Rf_mem' hv).1 pr)
        have : slF κ c t X (Rf X u.1) = X.slc := by
          unfold slF; rw [← C.hR.sl.1, hn]; simp
        have := C.slc_nonneg
        nlinarith
  · -- o3: `r₃ ≤ w₃ ⟺ r₃ ≤ r₃*`
    have key : crd ((alignedMap κ c t X).map u) 0 - w3F κ c t ((alignedMap κ c t X).map u) =
        (2 * κ - 1) / κ * (Rf X u.1 - rStarR κ c t) := by
      show Rf X u.1 - ((Rf X u.1 - c - t) / κ - Rf X u.1) = _
      have : κ ≠ 0 := by linarith [hk.lo]
      have : 2 * κ - 1 ≠ 0 := by linarith [hk.lo]
      unfold rStarR
      have e : (2 * κ - 1) / κ * ((-c - t) / (2 * κ - 1)) = (-c - t) / κ := by
        rw [div_mul_div_comm, mul_comm (2 * κ - 1) (-c - t), mul_div_mul_right _ _ this]
      rw [mul_sub, e]
      field_simp
      ring
    have hc : 0 < (2 * κ - 1) / κ := div_pos (by linarith [hk.lo]) (by linarith [hk.lo])
    rw [key]
    rcases C.sf.o3 with ⟨h1, -⟩ | ⟨h0, -⟩
    · rw [if_pos h1]
      apply bitF_one
      have := (C.o3_one h1).2
      have := (C.Rf_mem' hv).2
      nlinarith
    · rw [if_neg (by omega)]
      apply bitF_zero
      have := C.o3_zero h0 (C.Rf_mem' hv).1 pr
      nlinarith
  all_goals
    set R := Rf X u.1 with hR
    set S := Sf κ c t X u.1 u.2.1 with hS
    set φ := ((alignedMap κ c t X).map u).2.2 with hφ
    have eq : (alignedMap κ c t X).map u = (R, S, φ) := rfl
    have rng := curveStates_range L (cellConsts L P)
  · -- p32 of an aligned cell
    have A := C.alignedF ha
    have hb3 : rankF P.thi ≤ 3 := by
      cases e : P.thi with
      | const lo hi => rcases rankF_const lo hi with h | h | h <;> omega
      | c2 => rw [rankF_c2]; omega
      | c3 => rw [rankF_c3]; omega
    obtain ⟨q1, q2, q3, q4, -⟩ := alignedP_spec A.p
    rw [eq]
    change bitF (d23F (R, S, φ) - w2R κ c t R S) = _
    rcases rng.1 with h | h | h | h
    · have hc := K2.one h
      obtain ⟨-, -, c1, c2⟩ := cc_bounds ps hc.1 hc.2
      by_cases hrh : rankF P.thi = 1
      · rw [q3 h hrh, if_pos rfl]
        apply bitF_one
        have hb := (C.phi_between hu).2
        rw [C.faceVal C.hR.hi A.rh0, hrh, rankFn_1] at hb
        exact sub_nonpos.2 (d23_lt pr2 pr c1.le c2.le pφ0.le hb (by linarith)).le
      · obtain ⟨hrl, ha0⟩ := q4 h hrh
        rw [ha0, if_neg (by norm_num)]
        apply bitF_zero
        have hb := (C.phi_between hu).1
        rw [C.faceVal C.hR.lo A.rl0] at hb
        have : face2 κ c t (R, S) ≤ rankFn κ c t (rankF P.tlo) (R, S) := by
          rcases (show rankF P.tlo = 1 ∨ rankF P.tlo = 2 by have := A.rl3; have := A.lt; omega)
            with e | e
          · rw [e, rankFn_1]
          · rw [e, rankFn_2]
            exact (face2_le_face3 hk ps hc (K3.one (A.c3 (Or.inl e)))).1
        exact sub_pos.2 (d23_gt pr2 pr c1.le c2.le pφ.le (lt_of_le_of_lt this hb) (by linarith))
    · rw [q1 h, if_neg (by norm_num)]
      apply bitF_zero
      have := K2.zero h
      have := s_lt_d23 ps pr2 pr pφ0 pφ.le
      linarith
    · rw [q2 h, if_pos rfl]
      apply bitF_one
      have := K2.two h
      have := d23_le (φ := φ) pr2.le pr.le (by linarith)
      linarith
    · have := A.st1; omega
  · -- p23 of an aligned cell
    have A := C.alignedF ha
    obtain ⟨-, -, -, -, q5, q6, q7, q8⟩ := alignedP_spec A.p
    rw [eq]
    change bitF (d23F (R, S, φ) - w3R κ c t R) = _
    have hb3 : rankF P.thi ≤ 3 := by
      cases e : P.thi with
      | const lo hi => rcases rankF_const lo hi with h | h | h <;> omega
      | c2 => rw [rankF_c2]; omega
      | c3 => rw [rankF_c3]; omega
    rcases rng.2 with h | h | h | h
    · have hc := K3.one h
      obtain ⟨-, -, c1, c2⟩ := cc_bounds ps hc.1 hc.2
      by_cases hrh : rankF P.thi ≤ 2
      · rw [q7 h hrh, if_pos rfl]
        apply bitF_one
        have hb := (C.phi_between hu).2
        rw [C.faceVal C.hR.hi A.rh0] at hb
        have : rankFn κ c t (rankF P.thi) (R, S) ≤ face3 κ c t (R, S) := by
          rcases (show rankF P.thi = 1 ∨ rankF P.thi = 2 by have := A.rl0; have := A.lt; omega)
            with e | e
          · rw [e, rankFn_1]
            exact (face2_le_face3 hk ps (K2.one (A.c2 (Or.inr e))) hc).1
          · rw [e, rankFn_2]
        exact sub_nonpos.2 (d23_lt pr2 pr c1.le c2.le pφ0.le (lt_of_lt_of_le hb this)
          (by linarith)).le
      · obtain ⟨hrl, hb0⟩ := q8 h hrh
        rw [hb0, if_neg (by norm_num)]
        apply bitF_zero
        have hb := (C.phi_between hu).1
        have e : rankF P.tlo = 2 := by have := A.rl3; have := A.lt; omega
        rw [C.faceVal C.hR.lo A.rl0, e, rankFn_2] at hb
        exact sub_pos.2 (d23_gt pr2 pr c1.le c2.le pφ.le hb (by linarith))
    · rw [q5 h, if_neg (by norm_num)]
      apply bitF_zero
      have := K3.zero h
      have := s_lt_d23 ps pr2 pr pφ0 pφ.le
      linarith
    · rw [q6 h, if_pos rfl]
      apply bitF_one
      have := K3.two h
      have := d23_le (φ := φ) pr2.le pr.le (by linarith)
      linarith
    · have := A.st2; omega
  · -- p32 of a fallback cell
    rw [eq, C.sf.st2]
    change (_ = 0 → bitF (d23F (R, S, φ) - w2R κ c t R S) = 0) ∧
      (_ = 2 → bitF (d23F (R, S, φ) - w2R κ c t R S) = 1)
    refine ⟨fun h => bitF_zero ?_, fun h => bitF_one ?_⟩
    · have := K2.zero h
      have := s_lt_d23 ps pr2 pr pφ0 pφ.le
      linarith
    · have := K2.two h
      have := d23_le (φ := φ) pr2.le pr.le (by linarith)
      linarith
  · -- p23 of a fallback cell
    rw [eq, C.sf.st3]
    change (_ = 0 → bitF (d23F (R, S, φ) - w3R κ c t R) = 0) ∧
      (_ = 2 → bitF (d23F (R, S, φ) - w3R κ c t R) = 1)
    refine ⟨fun h => bitF_zero ?_, fun h => bitF_one ?_⟩
    · have := K3.zero h
      have := s_lt_d23 ps pr2 pr pφ0 pφ.le
      linarith
    · have := K3.two h
      have := d23_le (φ := φ) pr2.le pr.le (by linarith)
      linarith

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
