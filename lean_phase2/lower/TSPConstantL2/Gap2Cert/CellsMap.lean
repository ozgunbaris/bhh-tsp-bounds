/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.MainIntegral

/-!
# G12 (v): the cell map of an aligned cell and the change of variables

An aligned cell of `gap2/verified_proto/vp_cells.py` is the image of a box of parameters
`u = (u₁, u₂, u₃)` under a triangular map (`CMap`):
`r = r₃a + u₁ h`, `s = sl(r) + u₂ sw(r)`, `φ = pl(r, s) + (fl + u₃ df) pw(r, s)`.
Its Jacobian is `jac u = h · sw(r) · (df · pw(r, s))` (the derivative is lower triangular,
`det_lowerTri`).

* `integral_image_map`: on a measurable set `U` of parameters where the map is differentiable and
  `h`, `df`, `sw`, `pw` are positive, `∫_{x(U)} g = ∫_U jac · g ∘ x` (Mathlib's
  `integral_image_eq_integral_abs_det_fderiv_smul`; the map is injective there, `injOn_map`).
* `integral_cell_eq`: for a set `C` between the images of the open and the closed parameter box
  `[a, b]`, `∫_C g = ∫_{[a, b]} jac · g ∘ x`; the image of the boundary of the box is a null set
  (the map is differentiable on the closed box).
* `alignedMap`: the map of an aligned cell with real parameters (`CellR`): `s` faces
  `(n/d) s*(r) + d₀`, `s*(r) = ((-c - t) + (1 - 2κ) r)/(1 - κ)`, `φ` faces constants or
  `φ₂* = arccos(cc₂)`, `φ₃* = arccos(cc₃)`, `cc_k = (r₂² + r² - w_k²)/(2 r₂ r)`;
  `differentiableAt_faceFn`: a curve face is differentiable where `-1 < cc_k < 1`, `r₂ ≠ 0`,
  `r ≠ 0`.
-/

open MeasureTheory Set

namespace TSPConstantL2

namespace Gap2

noncomputable section

namespace Cells

open TSPConstantL2.Gap2.MainCell (P3 cbox obox)

/-- Coordinates of `ℝ × ℝ × ℝ` as a function on `Fin 3`. -/
def e3 : P3 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The determinant of a lower triangular map is the product of its diagonal entries. -/
theorem det_lowerTri (D : P3 →L[ℝ] P3) (h01 : (D (0, 1, 0)).1 = 0) (h02 : (D (0, 0, 1)).1 = 0)
    (h12 : (D (0, 0, 1)).2.1 = 0) :
    D.det = (D (1, 0, 0)).1 * (D (0, 1, 0)).2.1 * (D (0, 0, 1)).2.2 := by
  let b := Module.Basis.ofEquivFun e3
  have hb : ∀ j : Fin 3, b j = e3.symm (Pi.single j 1) := fun j => by
    simp [b, Module.Basis.coe_ofEquivFun]
  have key : ∀ i j : Fin 3, LinearMap.toMatrix b b (D : P3 →ₗ[ℝ] P3) i j = e3 (D (e3.symm (Pi.single j 1))) i := by
    intro i j
    rw [LinearMap.toMatrix_apply, hb]
    simp [b, Module.Basis.ofEquivFun_repr_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp only [key]
  have s0 : e3.symm (Pi.single 0 1) = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
    simp [e3]
  have s1 : e3.symm (Pi.single 1 1) = ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := by
    simp [e3]
  have s2 : e3.symm (Pi.single 2 1) = ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    simp [e3]
  rw [s0, s1, s2]
  simp [e3, h01, h02, h12]

/-- A triangular cell map: `r = r₃a + u₁ h`, `s = sl(r) + u₂ sw(r)`,
`φ = pl(r, s) + (fl + u₃ df) pw(r, s)`. -/
structure CMap where
  r3a : ℝ
  h : ℝ
  sl : ℝ → ℝ
  sw : ℝ → ℝ
  pl : ℝ × ℝ → ℝ
  pw : ℝ × ℝ → ℝ
  fl : ℝ
  df : ℝ

namespace CMap

variable (m : CMap)

def R (u : P3) : ℝ := m.r3a + u.1 * m.h
def S (u : P3) : ℝ := m.sl (m.R u) + u.2.1 * m.sw (m.R u)
def F (u : P3) : ℝ := m.fl + u.2.2 * m.df
def map (u : P3) : P3 := (m.R u, m.S u, m.pl (m.R u, m.S u) + m.F u * m.pw (m.R u, m.S u))
def jac (u : P3) : ℝ := m.h * m.sw (m.R u) * (m.df * m.pw (m.R u, m.S u))

variable {m}

theorem hasFDerivAt_map {u : P3} (hsl : DifferentiableAt ℝ m.sl (m.R u))
    (hsw : DifferentiableAt ℝ m.sw (m.R u)) (hpl : DifferentiableAt ℝ m.pl (m.R u, m.S u))
    (hpw : DifferentiableAt ℝ m.pw (m.R u, m.S u)) :
    ∃ D : P3 →L[ℝ] P3, HasFDerivAt m.map D u ∧ (D (0, 1, 0)).1 = 0 ∧ (D (0, 0, 1)).1 = 0 ∧
      (D (0, 0, 1)).2.1 = 0 ∧ (D (1, 0, 0)).1 = m.h ∧ (D (0, 1, 0)).2.1 = m.sw (m.R u) ∧
      (D (0, 0, 1)).2.2 = m.df * m.pw (m.R u, m.S u) := by
  have hR : HasFDerivAt m.R (m.h • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) u :=
    ((hasFDerivAt_fst).mul_const m.h).const_add m.r3a
  have hu2 : HasFDerivAt (fun v : P3 => v.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) u :=
    hasFDerivAt_snd.fst
  have hu3 : HasFDerivAt (fun v : P3 => v.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) u :=
    hasFDerivAt_snd.snd
  have hSl := hsl.hasFDerivAt.comp u hR
  have hSw := hsw.hasFDerivAt.comp u hR
  have hS : HasFDerivAt m.S _ u := hSl.add (hu2.mul hSw)
  have hRS : HasFDerivAt (fun v => (m.R v, m.S v)) _ u := hR.prodMk hS
  have hPl := hpl.hasFDerivAt.comp u hRS
  have hPw := hpw.hasFDerivAt.comp u hRS
  have hF : HasFDerivAt m.F _ u := (hu3.mul_const m.df).const_add m.fl
  have hPhi := hPl.add (hF.mul hPw)
  have hmap := hR.prodMk (hS.prodMk hPhi)
  refine ⟨_, hmap, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [F, Prod.mk_zero_zero, mul_comm]

theorem det_map {u : P3} {D : P3 →L[ℝ] P3} (h01 : (D (0, 1, 0)).1 = 0) (h02 : (D (0, 0, 1)).1 = 0)
    (h12 : (D (0, 0, 1)).2.1 = 0) (h00 : (D (1, 0, 0)).1 = m.h) (h11 : (D (0, 1, 0)).2.1 = m.sw (m.R u))
    (h22 : (D (0, 0, 1)).2.2 = m.df * m.pw (m.R u, m.S u)) : D.det = m.jac u := by
  rw [det_lowerTri D h01 h02 h12, h00, h11, h22]; rfl

/-- The map is injective where its diagonal factors do not vanish. -/
theorem injOn_map {U : Set P3} (hh : m.h ≠ 0) (hdf : m.df ≠ 0) (hw : ∀ u ∈ U, m.sw (m.R u) ≠ 0)
    (hp : ∀ u ∈ U, m.pw (m.R u, m.S u) ≠ 0) : InjOn m.map U := by
  intro u hu v hv e
  have e1 : m.R u = m.R v := congrArg Prod.fst e
  have e2 : m.S u = m.S v := congrArg (fun q : P3 => q.2.1) e
  have e3' := congrArg (fun q : P3 => q.2.2) e
  simp only [map] at e3'
  have a1 : u.1 = v.1 := by
    simp only [R] at e1; exact mul_right_cancel₀ hh (by linarith)
  have hRv : m.R u = m.R v := e1
  have a2 : u.2.1 = v.2.1 := by
    have : u.2.1 * m.sw (m.R u) = v.2.1 * m.sw (m.R u) := by
      simp only [S] at e2; rw [hRv] at e2 ⊢; linarith
    exact mul_right_cancel₀ (hw u hu) this
  rw [e1, e2] at e3'
  have a3 : m.F u = m.F v := by
    have : m.F u * m.pw (m.R v, m.S v) = m.F v * m.pw (m.R v, m.S v) := by linarith
    exact mul_right_cancel₀ (by rw [← e1, ← e2]; exact hp u hu) this
  have a3' : u.2.2 = v.2.2 := by
    simp only [F] at a3; exact mul_right_cancel₀ hdf (by linarith)
  exact Prod.ext a1 (Prod.ext a2 a3')

/-- **Change of variables** for a triangular cell map: on a measurable set `U` of parameters where
the map is differentiable and its four diagonal factors are positive,
`∫_{x(U)} g = ∫_U Jac · g ∘ x`. -/
theorem integral_image_map {U : Set P3} (hU : MeasurableSet U)
    (hsl : ∀ u ∈ U, DifferentiableAt ℝ m.sl (m.R u)) (hsw : ∀ u ∈ U, DifferentiableAt ℝ m.sw (m.R u))
    (hpl : ∀ u ∈ U, DifferentiableAt ℝ m.pl (m.R u, m.S u))
    (hpw : ∀ u ∈ U, DifferentiableAt ℝ m.pw (m.R u, m.S u)) (hh : 0 < m.h) (hdf : 0 < m.df)
    (hw : ∀ u ∈ U, 0 < m.sw (m.R u)) (hp : ∀ u ∈ U, 0 < m.pw (m.R u, m.S u)) (g : P3 → ℝ) :
    ∫ q in m.map '' U, g q = ∫ u in U, m.jac u * g (m.map u) := by
  have : (volume : Measure P3).IsAddHaarMeasure := by
    rw [show (volume : Measure P3) = (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)
      from rfl]
    infer_instance
  have hD : ∀ u ∈ U, ∃ D : P3 →L[ℝ] P3, HasFDerivAt m.map D u ∧ D.det = m.jac u := by
    intro u hu
    obtain ⟨D, hD, a, b, c, d, e, f⟩ := hasFDerivAt_map (hsl u hu) (hsw u hu) (hpl u hu) (hpw u hu)
    exact ⟨D, hD, det_map a b c d e f⟩
  choose! D hDf hDd using hD
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU
    (fun u hu => (hDf u hu).hasFDerivWithinAt)
    (injOn_map hh.ne' hdf.ne' (fun u hu => (hw u hu).ne') (fun u hu => (hp u hu).ne')) g]
  refine setIntegral_congr_fun hU fun u hu => ?_
  rw [hDd u hu, abs_of_pos, smul_eq_mul]
  unfold jac
  exact mul_pos (mul_pos hh (hw u hu)) (mul_pos hdf (hp u hu))

/-- Differentiability of the four functions of the map at the point of `u`. -/
def DiffAt (m : CMap) (u : P3) : Prop :=
  DifferentiableAt ℝ m.sl (m.R u) ∧ DifferentiableAt ℝ m.sw (m.R u) ∧
    DifferentiableAt ℝ m.pl (m.R u, m.S u) ∧ DifferentiableAt ℝ m.pw (m.R u, m.S u)

theorem differentiableAt_map {u : P3} (hd : DiffAt m u) : DifferentiableAt ℝ m.map u := by
  obtain ⟨D, hD, -⟩ := hasFDerivAt_map hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  exact hD.differentiableAt

/-- **The integral over a cell** between the images of the open and the closed parameter box is
the integral over the closed box of `jac · g ∘ x`. -/
theorem integral_cell_eq {a b : Fin 3 → ℝ} {C : Set P3} (h1 : m.map '' obox a b ⊆ C)
    (h2 : C ⊆ m.map '' cbox a b) (hd : ∀ u ∈ cbox a b, DiffAt m u) (hh : 0 < m.h)
    (hdf : 0 < m.df) (hw : ∀ u ∈ obox a b, 0 < m.sw (m.R u))
    (hp : ∀ u ∈ obox a b, 0 < m.pw (m.R u, m.S u)) (g : P3 → ℝ) :
    ∫ q in C, g q = ∫ u in cbox a b, m.jac u * g (m.map u) := by
  have : (volume : Measure P3).IsAddHaarMeasure := by
    rw [show (volume : Measure P3) = (volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume)
      from rfl]
    infer_instance
  have hnull : volume (m.map '' (cbox a b \ obox a b)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun u hu => (differentiableAt_map (hd u hu.1)).differentiableWithinAt)
      (TSPConstantL2.Gap2.MainCell.volume_cbox_sdiff_obox a b)
  have hC : C =ᵐ[volume] m.map '' obox a b := by
    refine ae_eq_set.2 ⟨measure_mono_null (fun q hq => ?_) hnull, ?_⟩
    · obtain ⟨u, hu, rfl⟩ := h2 hq.1
      exact ⟨u, ⟨hu, fun h => hq.2 ⟨u, h, rfl⟩⟩, rfl⟩
    · have : m.map '' obox a b \ C = ∅ := by
        ext q; simp only [mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
        exact fun hq => h1 hq
      rw [this, measure_empty]
  have ho : ∀ u ∈ obox a b, DiffAt m u := fun u hu =>
    hd u (TSPConstantL2.Gap2.MainCell.obox_subset_cbox a b hu)
  rw [setIntegral_congr_set hC,
    integral_image_map (TSPConstantL2.Gap2.MainCell.measurableSet_obox a b) (fun u hu => (ho u hu).1)
      (fun u hu => (ho u hu).2.1) (fun u hu => (ho u hu).2.2.1) (fun u hu => (ho u hu).2.2.2) hh hdf
      hw hp g, TSPConstantL2.Gap2.MainCell.setIntegral_obox_eq_cbox]

end CMap

/-! ## The map of an aligned cell -/

/-- A real `φ` face: a constant, or the curves `φ₂*`, `φ₃*`. -/
inductive FaceR where
  | const (v : ℝ)
  | c2
  | c3

/-- `w₂ = (r - s - c - t)/κ - r`. -/
def w2R (κ c t r s : ℝ) : ℝ := (r - s - c - t) / κ - r

/-- `w₃ = (r - c - t)/κ - r`. -/
def w3R (κ c t r : ℝ) : ℝ := (r - c - t) / κ - r

/-- `cc = ((r - s)² + r² - w²)/(2 (r - s) r)`. -/
def ccR (w r s : ℝ) : ℝ := ((r - s) ^ 2 + r ^ 2 - w ^ 2) / (2 * (r - s) * r)

/-- `φ₂*(r, s) = arccos cc₂`. -/
def face2 (κ c t : ℝ) (p : ℝ × ℝ) : ℝ := Real.arccos (ccR (w2R κ c t p.1 p.2) p.1 p.2)

/-- `φ₃*(r, s) = arccos cc₃`. -/
def face3 (κ c t : ℝ) (p : ℝ × ℝ) : ℝ := Real.arccos (ccR (w3R κ c t p.1) p.1 p.2)

/-- The face as a function of `(r₃, s)`. -/
def faceFn (κ c t : ℝ) (F : FaceR) : ℝ × ℝ → ℝ :=
  match F with
  | .const v => fun _ => v
  | .c2 => face2 κ c t
  | .c3 => face3 κ c t

/-- `s*(r) = ((-c - t) + (1 - 2κ) r)/(1 - κ)` (`o ∈ B₂` for `s < s*`). -/
def sStar (κ c t r : ℝ) : ℝ := ((-c - t) + (1 - 2 * κ) * r) / (1 - κ)

/-- The real parameters of an aligned cell. -/
structure CellR where
  r3a : ℝ
  r3b : ℝ
  sln : ℕ
  sld : ℕ
  slc : ℝ
  shn : ℕ
  shd : ℕ
  shc : ℝ
  lo : FaceR
  hi : FaceR
  fln : ℕ
  fld : ℕ
  fhn : ℕ
  fhd : ℕ

/-- The cell map of an aligned cell. -/
def alignedMap (κ c t : ℝ) (X : CellR) : CMap where
  r3a := X.r3a
  h := X.r3b - X.r3a
  sl := fun r => (X.sln / X.sld : ℝ) * sStar κ c t r + X.slc
  sw := fun r => ((X.shn / X.shd : ℝ) - X.sln / X.sld) * sStar κ c t r + (X.shc - X.slc)
  pl := faceFn κ c t X.lo
  pw := fun p => faceFn κ c t X.hi p - faceFn κ c t X.lo p
  fl := X.fln / X.fld
  df := (X.fhn / X.fhd : ℝ) - X.fln / X.fld

theorem differentiable_sStar (κ c t : ℝ) : Differentiable ℝ (sStar κ c t) := by
  unfold sStar; fun_prop

theorem differentiableAt_cc2 (κ c t : ℝ) {p : ℝ × ℝ} (hden : 2 * (p.1 - p.2) * p.1 ≠ 0) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => ccR (w2R κ c t q.1 q.2) q.1 q.2) p := by
  have h1 : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => (q.1 - q.2) ^ 2 + q.1 ^ 2 - ((q.1 - q.2 - c - t) / κ - q.1) ^ 2) p := by
    fun_prop
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => 2 * (q.1 - q.2) * q.1) p := by fun_prop
  have h3 : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
      ((q.1 - q.2) ^ 2 + q.1 ^ 2 - ((q.1 - q.2 - c - t) / κ - q.1) ^ 2) / (2 * (q.1 - q.2) * q.1)) p := by
    fun_prop (disch := exact hden)
  have e : (fun q : ℝ × ℝ => ccR (w2R κ c t q.1 q.2) q.1 q.2) =
      fun q : ℝ × ℝ => ((q.1 - q.2) ^ 2 + q.1 ^ 2 - ((q.1 - q.2 - c - t) / κ - q.1) ^ 2) / (2 * (q.1 - q.2) * q.1) := by
    funext q; rfl
  rw [e]; exact h3

theorem differentiableAt_cc3 (κ c t : ℝ) {p : ℝ × ℝ} (hden : 2 * (p.1 - p.2) * p.1 ≠ 0) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => ccR (w3R κ c t q.1) q.1 q.2) p := by
  have h1 : DifferentiableAt ℝ
      (fun q : ℝ × ℝ => (q.1 - q.2) ^ 2 + q.1 ^ 2 - ((q.1 - c - t) / κ - q.1) ^ 2) p := by
    fun_prop
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => 2 * (q.1 - q.2) * q.1) p := by fun_prop
  have h3 : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
      ((q.1 - q.2) ^ 2 + q.1 ^ 2 - ((q.1 - c - t) / κ - q.1) ^ 2) / (2 * (q.1 - q.2) * q.1)) p := by
    fun_prop (disch := exact hden)
  have e : (fun q : ℝ × ℝ => ccR (w3R κ c t q.1) q.1 q.2) =
      fun q : ℝ × ℝ => ((q.1 - q.2) ^ 2 + q.1 ^ 2 - ((q.1 - c - t) / κ - q.1) ^ 2) / (2 * (q.1 - q.2) * q.1) := by
    funext q; rfl
  rw [e]; exact h3

theorem differentiableAt_arccos_comp {p : ℝ × ℝ} {f : ℝ × ℝ → ℝ} (hc : DifferentiableAt ℝ f p)
    (l : -1 < f p) (u : f p < 1) : DifferentiableAt ℝ (fun q => Real.arccos (f q)) p :=
  ((Real.differentiableAt_arccos (x := f p)).2 ⟨l.ne', u.ne⟩).comp p hc

/-- `φ₂*` is differentiable at `p = (r, s)` when `r - s ≠ 0`, `r ≠ 0` and `-1 < cc₂ < 1`. -/
theorem differentiableAt_face2 {κ c t : ℝ} {p : ℝ × ℝ} (h2 : p.1 - p.2 ≠ 0) (h3 : p.1 ≠ 0)
    (l : -1 < ccR (w2R κ c t p.1 p.2) p.1 p.2) (u : ccR (w2R κ c t p.1 p.2) p.1 p.2 < 1) :
    DifferentiableAt ℝ (faceFn κ c t .c2) p := by
  have e : faceFn κ c t .c2 = face2 κ c t := by simp only [faceFn]
  rw [e]
  exact differentiableAt_arccos_comp
    (differentiableAt_cc2 κ c t (mul_ne_zero (mul_ne_zero two_ne_zero h2) h3)) l u

/-- `φ₃*` is differentiable at `p = (r, s)` when `r - s ≠ 0`, `r ≠ 0` and `-1 < cc₃ < 1`. -/
theorem differentiableAt_face3 {κ c t : ℝ} {p : ℝ × ℝ} (h2 : p.1 - p.2 ≠ 0) (h3 : p.1 ≠ 0)
    (l : -1 < ccR (w3R κ c t p.1) p.1 p.2) (u : ccR (w3R κ c t p.1) p.1 p.2 < 1) :
    DifferentiableAt ℝ (faceFn κ c t .c3) p := by
  have e : faceFn κ c t .c3 = face3 κ c t := by simp only [faceFn]
  rw [e]
  exact differentiableAt_arccos_comp
    (differentiableAt_cc3 κ c t (mul_ne_zero (mul_ne_zero two_ne_zero h2) h3)) l u

/-- A constant face is differentiable. -/
theorem differentiableAt_faceConst (κ c t v : ℝ) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (faceFn κ c t (.const v)) p := by
  have e : faceFn κ c t (.const v) = fun _ => v := by simp only [faceFn]
  rw [e]; exact differentiableAt_const v

/-- The aligned map is differentiable at `u` when both faces are. -/
theorem alignedMap_diffAt {κ c t : ℝ} {X : CellR} {u : P3}
    (hl : DifferentiableAt ℝ (faceFn κ c t X.lo) ((alignedMap κ c t X).R u, (alignedMap κ c t X).S u))
    (hh : DifferentiableAt ℝ (faceFn κ c t X.hi) ((alignedMap κ c t X).R u, (alignedMap κ c t X).S u)) :
    CMap.DiffAt (alignedMap κ c t X) u := by
  refine ⟨?_, ?_, hl, hh.sub hl⟩
  · exact (((differentiable_sStar κ c t) _).const_mul _).add_const _
  · exact (((differentiable_sStar κ c t) _).const_mul _).add_const _

end Cells

end

end Gap2

end TSPConstantL2
