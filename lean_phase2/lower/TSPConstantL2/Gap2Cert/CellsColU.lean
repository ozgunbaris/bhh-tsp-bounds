/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.CellsRowsC
import TSPConstantL2.Gap2Cert.CellsStateU

/-!
# G12 (v): the column integrals `colIU` of parameter boxes

For an aligned cell (`Ctx`) and a parameter box `[a, b]` inside the unit cube:

* `Ctx.colIU_eq`: `colIU` is `MainCell.colI` of the image of the open box (change of variables
  `CMap.integral_cell_eq`); hence its signs (`colIU_G_nonneg`, …, `colIU_E_le_R`);
* `Ctx.integrableOn_u`: `Jac · g ∘ x` is integrable on the unit cube for integrable `g`
  (`integrableOn_image_iff_integrableOn_abs_det_fderiv_smul`);
* `colIW` (column integrals of `Jac · (ρ h) ∘ x` cut off outside the unit cube) is additive over
  sets meeting in null sets (`Ctx.colIW_split`), so over the eight halves of a box
  (`Ctx.colIW_halves`); `Ctx.colIU_eq_W` identifies it with `colIU` on boxes in the cube.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open TSPConstantL2.Gap2.MainCell (cbox obox crd boxLo boxHi BoxOK SubBox ColI colI colI_G_nonneg
  colI_D_nonneg colI_E_le_R colI_R_nonneg measurableSet_cbox measurableSet_obox obox_subset_cbox
  volume_cbox_sdiff_obox split_x split_y split_z halves_eq cbox_eq midIn_spec mem_cbox_iff
  mem_obox_iff wIdx)
open TSPCheckL2.Gap2.MainCell (Box halves midIn mIdx)
open TSPCheckL2.Gap2 (LevelC)
open TSPCheckL2.Gap2.Cells (CellP)

variable {α : Type} [DirArith α] [DirArithModel α]

/-- The unit cube of parameters. -/
abbrev U01 : Set MainCell.P3 := cbox (subLo 0) (subHi 0)

/-- A parameter box with ends in `[0, 1]`. -/
def InUnit (a b : Fin 3 → ℝ) : Prop := ∀ i, 0 ≤ a i ∧ b i ≤ 1

theorem InUnit.cbox_sub {a b : Fin 3 → ℝ} (h : InUnit a b) : cbox a b ⊆ U01 := by
  intro u hu
  rw [mem_cbox_iff] at hu ⊢
  intro i
  rw [subLo_zero, subHi_zero]
  exact ⟨(h i).1.trans (hu i).1, (hu i).2.trans (h i).2⟩

theorem InUnit.obox_sub {a b : Fin 3 → ℝ} (h : InUnit a b) : obox a b ⊆ obox (subLo 0) (subHi 0) := by
  intro u hu
  rw [mem_obox_iff] at hu ⊢
  intro i
  rw [subLo_zero, subHi_zero]
  exact ⟨lt_of_le_of_lt (h i).1 (hu i).1, lt_of_lt_of_le (hu i).2 (h i).2⟩

theorem InUnit.mono {a b a' b' : Fin 3 → ℝ} (h : InUnit a b) (hs : SubBox a b a' b') :
    InUnit a' b' := fun i => ⟨(h i).1.trans (hs i).1, (hs i).2.trans (h i).2⟩

theorem UOK.inUnit {U : Box α} (hU : UOK U) : InUnit (boxLo U) (boxHi U) := by
  intro i
  fin_cases i
  · exact ⟨hU.ub.l0, hU.ub.h0⟩
  · exact ⟨hU.ub.l1, hU.ub.h1⟩
  · exact ⟨hU.l2, hU.h2⟩

theorem cbox_ae_eq_obox (a b : Fin 3 → ℝ) : (cbox a b : Set MainCell.P3) =ᵐ[volume] obox a b := by
  refine ae_eq_set.2 ⟨volume_cbox_sdiff_obox a b, ?_⟩
  rw [diff_eq_empty.2 (obox_subset_cbox a b), measure_empty]

/-- Column integrals of `Jac · (ρ h) ∘ x` over a set of parameters, cut off outside the unit cube. -/
def colIW (κ c t : ℝ) (m : CMap) (S : Set MainCell.P3) : ColI :=
  (∫ u in S, U01.indicator (fun u => m.jac u *
      (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * GmQ κ c t (m.map u))) u,
    fun i => ∫ u in S, U01.indicator (fun u => m.jac u *
      (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * DltQ κ c t (m.map u) (wIdx i).1 (wIdx i).2)) u,
    fun v => ∫ u in S, U01.indicator (fun u => m.jac u *
      (rho (m.map u).1 (m.map u).2.1 (m.map u).2.2 * EvQ κ c t (m.map u) (mIdx v).1 (mIdx v).2)) u,
    ∫ u in S, U01.indicator (fun u => m.jac u * rho (m.map u).1 (m.map u).2.1 (m.map u).2.2) u)

namespace Ctx

variable {L : LevelC α} {κ c t : ℝ} {P : CellP α} {X : CellR} (C : Ctx L κ c t P X)
include C

/-- **Change of variables for a parameter box in the cube.** -/
theorem integral_box_eq {a b : Fin 3 → ℝ} (hab : InUnit a b) (g : MainCell.P3 → ℝ) :
    ∫ u in cbox a b, (alignedMap κ c t X).jac u * g ((alignedMap κ c t X).map u) =
      ∫ q in (alignedMap κ c t X).map '' obox a b, g q :=
  have S := C.side
  (CMap.integral_cell_eq subset_rfl (image_mono (obox_subset_cbox a b))
    (fun u hu => S.diff u (hab.cbox_sub hu)) S.h S.df (fun u hu => S.sw u (hab.obox_sub hu))
    (fun u hu => S.pw u (hab.obox_sub hu)) g).symm

/-- `colIU` of a parameter box in the cube is `colI` of the image of the open box. -/
theorem colIU_eq {a b : Fin 3 → ℝ} (hab : InUnit a b) :
    colIU κ c t (alignedMap κ c t X) a b =
      colI κ c t ((alignedMap κ c t X).map '' obox a b) := by
  have E := C.integral_box_eq hab
  unfold colIU colI
  exact Prod.ext (E fun q => rho q.1 q.2.1 q.2.2 * GmQ κ c t q)
    (Prod.ext (funext fun i => E fun q => rho q.1 q.2.1 q.2.2 * DltQ κ c t q (wIdx i).1 (wIdx i).2)
      (Prod.ext (funext fun v => E fun q => rho q.1 q.2.1 q.2.2 * EvQ κ c t q (mIdx v).1 (mIdx v).2)
        (E fun q => rho q.1 q.2.1 q.2.2)))

theorem colIU_G_nonneg {a b : Fin 3 → ℝ} (hab : InUnit a b) :
    0 ≤ (colIU κ c t (alignedMap κ c t X) a b).1 := by
  rw [C.colIU_eq hab]; exact colI_G_nonneg κ c t _

theorem colIU_D_nonneg {a b : Fin 3 → ℝ} (hab : InUnit a b) (i : Fin 4) :
    0 ≤ (colIU κ c t (alignedMap κ c t X) a b).2.1 i := by
  rw [C.colIU_eq hab]; exact colI_D_nonneg κ c t _ i

theorem colIU_E_le_R {a b : Fin 3 → ℝ} (hab : InUnit a b) (v : Fin 3) :
    (colIU κ c t (alignedMap κ c t X) a b).2.2.1 v ≤ (colIU κ c t (alignedMap κ c t X) a b).2.2.2 := by
  rw [C.colIU_eq hab]; exact colI_E_le_R κ c t _ v

theorem colIU_R_nonneg {a b : Fin 3 → ℝ} (hab : InUnit a b) :
    0 ≤ (colIU κ c t (alignedMap κ c t X) a b).2.2.2 := by
  rw [C.colIU_eq hab]; exact colI_R_nonneg κ c t _

/-- **Integrability on the cube** of `Jac · g ∘ x` for integrable `g`. -/
theorem integrableOn_u {g : MainCell.P3 → ℝ} (hg : Integrable g) :
    IntegrableOn (fun u => (alignedMap κ c t X).jac u * g ((alignedMap κ c t X).map u)) U01 := by
  have S := C.side
  have : (volume : Measure MainCell.P3).IsAddHaarMeasure := by
    rw [show (volume : Measure MainCell.P3) =
      (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume) from rfl]
    infer_instance
  have hD : ∀ u ∈ obox (subLo 0) (subHi 0), ∃ D : MainCell.P3 →L[ℝ] MainCell.P3,
      HasFDerivAt (alignedMap κ c t X).map D u ∧ D.det = (alignedMap κ c t X).jac u := by
    intro u hu
    have hd := S.diff u (obox_subset_cbox _ _ hu)
    obtain ⟨D, hD, a1, a2, a3, a4, a5, a6⟩ := CMap.hasFDerivAt_map hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
    exact ⟨D, hD, CMap.det_map a1 a2 a3 a4 a5 a6⟩
  choose! D hDf hDd using hD
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
    (measurableSet_obox _ _) (fun u hu => (hDf u hu).hasFDerivWithinAt) C.injOn g).1
    hg.integrableOn
  have h2 : IntegrableOn (fun u => (alignedMap κ c t X).jac u * g ((alignedMap κ c t X).map u))
      (obox (subLo 0) (subHi 0)) := by
    refine hI.congr_fun (fun u hu => ?_) (measurableSet_obox _ _)
    simp only
    rw [hDd u hu, abs_of_pos, smul_eq_mul]
    unfold CMap.jac
    exact mul_pos (mul_pos S.h (S.sw u hu)) (mul_pos S.df (S.pw u hu))
  exact h2.congr_set_ae (cbox_ae_eq_obox _ _)

/-- The cut-off integrand is integrable. -/
theorem integrable_W {g : MainCell.P3 → ℝ} (hg : Integrable g) :
    Integrable (U01.indicator fun u =>
      (alignedMap κ c t X).jac u * g ((alignedMap κ c t X).map u)) :=
  (integrable_indicator_iff (measurableSet_cbox _ _)).2 (C.integrableOn_u hg)

/-- **Additivity of `colIW`.** -/
theorem colIW_split {S T V : Set MainCell.P3}
    (h : ∀ f : MainCell.P3 → ℝ, Integrable f → ∫ q in S, f q = (∫ q in T, f q) + ∫ q in V, f q) :
    colIW κ c t (alignedMap κ c t X) S =
      colIW κ c t (alignedMap κ c t X) T + colIW κ c t (alignedMap κ c t X) V := by
  unfold colIW
  simp only [Prod.mk_add_mk]
  refine Prod.ext (h _ (C.integrable_W (integrable_rho_GmQ κ c t))) (Prod.ext (funext fun i => ?_)
    (Prod.ext (funext fun v => ?_) (h _ (C.integrable_W integrable_rho))))
  · exact h _ (C.integrable_W (integrable_rho_DltQ κ c t _ _))
  · exact h _ (C.integrable_W (integrable_rho_EvQ κ c t _ _))

/-- `colIU` of a box in the cube is `colIW` of the closed box. -/
theorem colIU_eq_W {a b : Fin 3 → ℝ} (hab : InUnit a b) :
    colIU κ c t (alignedMap κ c t X) a b = colIW κ c t (alignedMap κ c t X) (cbox a b) := by
  have e : ∀ g : MainCell.P3 → ℝ, ∫ u in cbox a b, (alignedMap κ c t X).jac u *
      g ((alignedMap κ c t X).map u) = ∫ u in cbox a b, U01.indicator (fun u =>
        (alignedMap κ c t X).jac u * g ((alignedMap κ c t X).map u)) u := fun g => by
    rw [setIntegral_indicator (measurableSet_cbox _ _), inter_eq_left.2 hab.cbox_sub]
  unfold colIU colIW
  exact Prod.ext (e fun q => rho q.1 q.2.1 q.2.2 * GmQ κ c t q)
    (Prod.ext (funext fun i => e fun q => rho q.1 q.2.1 q.2.2 * DltQ κ c t q (wIdx i).1 (wIdx i).2)
      (Prod.ext (funext fun v => e fun q => rho q.1 q.2.1 q.2.2 * EvQ κ c t q (mIdx v).1 (mIdx v).2)
        (e fun q => rho q.1 q.2.1 q.2.2)))

/-- **`colIW` over the eight halves of a box.** -/
theorem colIW_halves {B : Box α} (hB : BoxOK B) :
    (halves B).foldl (fun I H => I + colIW κ c t (alignedMap κ c t X) (cbox (boxLo H) (boxHi H))) 0 =
      colIW κ c t (alignedMap κ c t X) (cbox (boxLo B) (boxHi B)) := by
  obtain ⟨-, la, ua⟩ := midIn_spec hB.f0 hB.f1 (hB.le 0)
  obtain ⟨-, lb, ub⟩ := midIn_spec hB.f2 hB.f3 (hB.le 1)
  obtain ⟨-, lc, uc⟩ := midIn_spec hB.f4 hB.f5 (hB.le 2)
  rw [halves_eq]
  simp only [List.foldl_cons, List.foldl_nil, cbox_eq]
  have m := fun x y : ℝ => (measurableSet_Icc : MeasurableSet (Icc x y))
  have sx := C.colIW_split fun f hf =>
    split_x hf la ua _ ((m (val B.slo) (val B.shi)).prod (m (val B.phlo) (val B.phhi)))
  have sy0 := C.colIW_split fun f hf =>
    split_y hf _ (m (val B.r3lo) (val (midIn B.r3lo B.r3hi))) lb ub _ (m (val B.phlo) (val B.phhi))
  have sy1 := C.colIW_split fun f hf =>
    split_y hf _ (m (val (midIn B.r3lo B.r3hi)) (val B.r3hi)) lb ub _ (m (val B.phlo) (val B.phhi))
  have sz00 := C.colIW_split fun f hf =>
    split_z hf _ _ (m (val B.r3lo) (val (midIn B.r3lo B.r3hi)))
      (m (val B.slo) (val (midIn B.slo B.shi))) lc uc
  have sz01 := C.colIW_split fun f hf =>
    split_z hf _ _ (m (val B.r3lo) (val (midIn B.r3lo B.r3hi)))
      (m (val (midIn B.slo B.shi)) (val B.shi)) lc uc
  have sz10 := C.colIW_split fun f hf =>
    split_z hf _ _ (m (val (midIn B.r3lo B.r3hi)) (val B.r3hi))
      (m (val B.slo) (val (midIn B.slo B.shi))) lc uc
  have sz11 := C.colIW_split fun f hf =>
    split_z hf _ _ (m (val (midIn B.r3lo B.r3hi)) (val B.r3hi))
      (m (val (midIn B.slo B.shi)) (val B.shi)) lc uc
  rw [sx, sy0, sy1, sz00, sz01, sz10, sz11]
  abel

end Ctx

end Cells

end

end Gap2

end TSPConstantL2
