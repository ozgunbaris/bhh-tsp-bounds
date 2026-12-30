/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsGeo

/-!
# G12 (v): the faces of an aligned cell and the change of variables

* `rankFn`: the real face of rank `0, 1, 2, 3` (`0, φ₂*, φ₃*, π`); `Ctx.faceVal`: the faces of an
  aligned cell are `rankFn` of their checker ranks; `AlignedF`: the face claims of
  `checkStructure` for an aligned cell (`Ctx.alignedF`).
* **`Ctx.side`** (`SideOK`): `h > 0`, `df > 0`, `sw > 0` and `pw > 0` on the open unit cube, the map
  is differentiable on the closed cube.
* **`Ctx.integral_sub_eq`**: `∫_{subCellSet k} g = ∫_{[subLo k, subHi k]} jac · g ∘ x`.
* `Ctx.injOn`: the map is injective on the open unit cube.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd mem_cbox_iff mem_obox_iff)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP Face CK cellConsts checkStructure curveStates rankF eqA alignedP
  fbP)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The real face of rank `k`. -/
def rankFn (κ c t : ℝ) (k : Int) : ℝ × ℝ → ℝ :=
  if k = 0 then fun _ => 0 else if k = 1 then face2 κ c t else if k = 2 then face3 κ c t
  else fun _ => Real.pi

theorem rankFn_0 (κ c t : ℝ) : rankFn κ c t 0 = fun _ => 0 := by simp [rankFn]

theorem rankFn_1 (κ c t : ℝ) : rankFn κ c t 1 = face2 κ c t := by simp [rankFn]

theorem rankFn_2 (κ c t : ℝ) : rankFn κ c t 2 = face3 κ c t := by simp [rankFn]

theorem rankFn_3 (κ c t : ℝ) : rankFn κ c t 3 = fun _ => Real.pi := by simp [rankFn]

theorem rankF_c2 : rankF (Face.c2 : Face α) = 1 := rfl

theorem rankF_c3 : rankF (Face.c3 : Face α) = 2 := rfl

theorem rankF_const (lo hi : α) :
    rankF (Face.const lo hi) = 0 ∨ rankF (Face.const lo hi) = 3 ∨ rankF (Face.const lo hi) = -1 := by
  simp only [rankF]; split_ifs <;> simp

theorem rank_one_iff {F : Face α} : rankF F = 1 ↔ F = .c2 := by
  cases F with
  | const lo hi => rcases rankF_const lo hi with h | h | h <;> simp [h]
  | c2 => simp [rankF_c2]
  | c3 => simp [rankF_c3]

theorem rank_two_iff {F : Face α} : rankF F = 2 ↔ F = .c3 := by
  cases F with
  | const lo hi => rcases rankF_const lo hi with h | h | h <;> simp [h]
  | c2 => simp [rankF_c2]
  | c3 => simp [rankF_c3]

/-- The face claims of `checkStructure` for an aligned cell. -/
structure AlignedF (st : Int × Int) (P : CellP α) : Prop where
  st1 : 0 ≤ st.1
  st2 : 0 ≤ st.2
  rl0 : 0 ≤ rankF P.tlo
  rh0 : 0 ≤ rankF P.thi
  lt : rankF P.tlo < rankF P.thi
  rl3 : rankF P.tlo ≠ 3
  ex1 : ¬ (rankF P.tlo = 0 ∧ 2 ≤ rankF P.thi ∧ st.1 = 1)
  ex2 : ¬ (rankF P.tlo ≤ 1 ∧ rankF P.thi = 3 ∧ st.2 = 1)
  c2 : (rankF P.tlo = 1 ∨ rankF P.thi = 1) → st.1 = 1
  c3 : (rankF P.tlo = 2 ∨ rankF P.thi = 2) → st.2 = 1
  p : alignedP st.1 st.2 (rankF P.tlo) (rankF P.thi) = some (P.p32, P.p23)

theorem alignedF_of {L : LevelC α} {P : CellP α} {st : Int × Int} (h : SFacts L P st)
    (ha : P.aligned = true) : AlignedF st P := by
  have hf := h.faces
  rw [if_pos ha] at hf
  dsimp only at hf
  obtain ⟨h1, hf⟩ := ite_ff hf
  obtain ⟨h2, hf⟩ := ite_ff hf
  obtain ⟨h3, hf⟩ := ite_ff hf
  obtain ⟨h4, hf⟩ := ite_ff hf
  obtain ⟨h5, hf⟩ := ite_ff hf
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h1
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h2 h3
  have k2 : (rankF P.tlo = 1 ∨ rankF P.thi = 1) → st.1 = 1 := by
    intro hr
    by_contra hn
    apply h4
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨?_, hn⟩
    rcases hr with hr | hr
    · left; rw [rank_one_iff.1 hr]
    · right; rw [rank_one_iff.1 hr]
  have k3 : (rankF P.tlo = 2 ∨ rankF P.thi = 2) → st.2 = 1 := by
    intro hr
    by_contra hn
    apply h5
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨?_, hn⟩
    rcases hr with hr | hr
    · left; rw [rank_two_iff.1 hr]
    · right; rw [rank_two_iff.1 hr]
  refine ⟨a1, a2, a3, a4, a5, a6, fun ⟨x, y, z⟩ => h2 ⟨x, y⟩ z, fun ⟨x, y, z⟩ => h3 ⟨x, y⟩ z, k2, k3, ?_⟩
  revert hf
  rcases e : alignedP st.1 st.2 (rankF P.tlo) (rankF P.thi) with _ | ⟨a, b⟩
  · simp
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    rintro ⟨⟨x, y⟩, -⟩
    rw [x, y]

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

theorem alignedF (ha : P.aligned = true) : AlignedF (curveStates L (cellConsts L P)) P :=
  alignedF_of C.sf ha

/-- The faces of an aligned cell are the faces of their ranks. -/
theorem faceVal {F : Face α} {Y : FaceR} (hF : FaceRel F Y) (h0 : 0 ≤ rankF F) :
    faceFn κ c t Y = rankFn κ c t (rankF F) := by
  obtain ⟨-, hz, -, -, -, -, -, -⟩ := unitOK_spec C.hu
  cases F with
  | c2 => cases Y <;> simp_all [FaceRel, faceFn, rankFn, rankF_c2]
  | c3 => cases Y <;> simp_all [FaceRel, faceFn, rankFn, rankF_c3]
  | const lo hi =>
    cases Y with
    | c2 => simp [FaceRel] at hF
    | c3 => simp [FaceRel] at hF
    | const v =>
      obtain ⟨l, u, -, -, hpi⟩ := hF
      rcases rankF_const lo hi with h | h | h
      · have q : (eqA lo zeroDn && eqA hi zeroDn) = true := by
          by_contra q
          have h'' := h
          simp only [rankF] at h''
          rw [if_neg q] at h''
          split_ifs at h'' <;> omega
        rw [h]
        simp only [Bool.and_eq_true] at q
        have e1 := eqA_spec q.1
        have e2 := eqA_spec q.2
        have : v = 0 := by linarith
        funext p; simp [faceFn, rankFn, this]
      · rw [h, hpi h]; funext p; simp [faceFn, rankFn]
      · omega

/-- A curve of state `1` on the closed cell: `0 < φ* < π`, differentiable. -/
theorem curve_ok {r s w : ℝ} (hs : 0 ≤ s) (h : 0 < w - s ∧ 0 < 2 * r - s - w) :
    0 < Real.arccos (ccR w r s) ∧ Real.arccos (ccR w r s) < Real.pi := by
  obtain ⟨-, -, a, b⟩ := cc_bounds hs h.1 h.2
  exact ⟨Real.arccos_pos.2 b, Real.arccos_lt_pi.2 a⟩

theorem rank_lt {v w : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) {a b : Int}
    (ha : 0 ≤ a) (hb : b ≤ 3) (hab : a < b)
    (h2 : (a = 1 ∨ b = 1) → (curveStates L (cellConsts L P)).1 = 1)
    (h3 : (a = 2 ∨ b = 2) → (curveStates L (cellConsts L P)).2 = 1) :
    rankFn κ c t a (Rf X v, Sf κ c t X v w) < rankFn κ c t b (Rf X v, Sf κ c t X v w) := by
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hw' : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1.le, hw.2.le⟩
  have hs := C.S_pos hv hw.1
  have c2 := fun h => C.curve_ok hs.le ((C.curve2 hv' hw').one h)
  have c3 := fun h => C.curve_ok hs.le ((C.curve3 hv' hw').one h)
  have e2 : ∀ p : ℝ × ℝ, face2 κ c t p = Real.arccos (ccR (w2R κ c t p.1 p.2) p.1 p.2) :=
    fun _ => rfl
  have e3 : ∀ p : ℝ × ℝ, face3 κ c t p = Real.arccos (ccR (w3R κ c t p.1) p.1 p.2) :=
    fun _ => rfl
  have hpi := Real.pi_pos
  have f23 := fun (x : (curveStates L (cellConsts L P)).1 = 1)
    (y : (curveStates L (cellConsts L P)).2 = 1) =>
    (face2_le_face3 C.hk hs.le ((C.curve2 hv' hw').one x) ((C.curve3 hv' hw').one y)).2 hs
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl <;>
    simp only [rankFn_0, rankFn_1, rankFn_2, rankFn_3] <;> (try omega)
  all_goals first
    | exact (c2 (h2 (by simp))).1
    | exact (c3 (h3 (by simp))).1
    | exact hpi
    | exact f23 (h2 (by simp)) (h3 (by simp))
    | exact (c2 (h2 (by simp))).2
    | exact (c3 (h3 (by simp))).2

/-- The side conditions of the change of variables. -/
structure SideOK (κ c t : ℝ) (X : CellR) : Prop where
  h : 0 < (alignedMap κ c t X).h
  df : 0 < (alignedMap κ c t X).df
  sw : ∀ u ∈ obox (subLo 0) (subHi 0), 0 < (alignedMap κ c t X).sw ((alignedMap κ c t X).R u)
  pw : ∀ u ∈ obox (subLo 0) (subHi 0),
    0 < (alignedMap κ c t X).pw ((alignedMap κ c t X).R u, (alignedMap κ c t X).S u)
  diff : ∀ u ∈ cbox (subLo 0) (subHi 0), CMap.DiffAt (alignedMap κ c t X) u

theorem face_diff {F : Face α} {Y : FaceR} (hF : FaceRel F Y) {v w : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (h2 : F = .c2 → (curveStates L (cellConsts L P)).1 = 1)
    (h3 : F = .c3 → (curveStates L (cellConsts L P)).2 = 1) :
    DifferentiableAt ℝ (faceFn κ c t Y) (Rf X v, Sf κ c t X v w) := by
  have hs := C.S_nonneg hv hw.1
  cases F with
  | const lo hi =>
    cases Y with
    | const x => exact differentiableAt_faceConst κ c t x _
    | c2 => simp [FaceRel] at hF
    | c3 => simp [FaceRel] at hF
  | c2 =>
    cases Y with
    | c2 =>
      obtain ⟨a, b, l, u⟩ := cc_bounds hs ((C.curve2 hv hw).one (h2 rfl)).1
        ((C.curve2 hv hw).one (h2 rfl)).2
      exact differentiableAt_face2 a.ne' b.ne' l u
    | _ => simp [FaceRel] at hF
  | c3 =>
    cases Y with
    | c3 =>
      obtain ⟨a, b, l, u⟩ := cc_bounds hs ((C.curve3 hv hw).one (h3 rfl)).1
        ((C.curve3 hv hw).one (h3 rfl)).2
      exact differentiableAt_face3 a.ne' b.ne' l u
    | _ => simp [FaceRel] at hF

/-- **The side conditions** from `checkStructure`. -/
theorem side : SideOK κ c t X := by
  refine ⟨by show 0 < X.r3b - X.r3a; linarith [C.h_pos], C.df_pos, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_⟩
  · exact C.sw_pos (C.Rf_mem' (unit_obox hu).1)
  · obtain ⟨hv, hw, -⟩ := unit_obox hu
    show 0 < faceFn κ c t X.hi (Rf X u.1, Sf κ c t X u.1 u.2.1) -
      faceFn κ c t X.lo (Rf X u.1, Sf κ c t X u.1 u.2.1)
    rw [sub_pos]
    by_cases ha : P.aligned = true
    · have A := C.alignedF ha
      rw [C.faceVal C.hR.lo A.rl0, C.faceVal C.hR.hi A.rh0]
      have hb : rankF P.thi ≤ 3 := by
        cases e : P.thi with
        | const lo hi => rcases rankF_const lo hi with h | h | h <;> omega
        | c2 => rw [rankF_c2]; omega
        | c3 => rw [rankF_c3]; omega
      exact C.rank_lt hv hw A.rl0 hb A.lt A.c2 A.c3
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
  · obtain ⟨hv, hw, -⟩ := unit_cbox hu
    refine alignedMap_diffAt (C.face_diff C.hR.lo hv hw ?_ ?_) (C.face_diff C.hR.hi hv hw ?_ ?_)
    all_goals intro e
    all_goals
      have ha : P.aligned = true := by
        by_contra ha
        have hf := C.sf.faces
        rw [if_neg ha] at hf
        revert hf; simp [e]
      have A := C.alignedF ha
    · exact A.c2 (Or.inl (rank_one_iff.2 e))
    · exact A.c3 (Or.inl (rank_two_iff.2 e))
    · exact A.c2 (Or.inr (rank_one_iff.2 e))
    · exact A.c3 (Or.inr (rank_two_iff.2 e))

/-- **Change of variables on the rows of an aligned cell.** -/
theorem integral_sub_eq (k : Fin 5) (g : MainCell.P3 → ℝ) :
    ∫ q in subCellSet κ c t X k, g q =
      ∫ u in cbox (subLo k) (subHi k), (alignedMap κ c t X).jac u * g ((alignedMap κ c t X).map u) :=
  have S := C.side
  CMap.integral_cell_eq (subset_refl _)
    (image_mono (TSPConstantL2.Gap2.MainCell.obox_subset_cbox _ _))
    (fun u hu => S.diff u (cbox_sub_unit hu)) S.h S.df (fun u hu => S.sw u (obox_sub_unit hu))
    (fun u hu => S.pw u (obox_sub_unit hu)) g

theorem injOn : InjOn (alignedMap κ c t X).map (obox (subLo 0) (subHi 0)) :=
  have S := C.side
  CMap.injOn_map S.h.ne' S.df.ne' (fun u hu => (S.sw u hu).ne') (fun u hu => (S.pw u hu).ne')

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
