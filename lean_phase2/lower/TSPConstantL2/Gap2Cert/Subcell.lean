/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.Far

/-!
# G13 and O9: the value of a sub-cell (Proposition 3.9 with Theorem O9)

Stage S2 of `lean_lower2/PLAN.md`. A sub-cell `C` of a level `t` carries

* table constants `TabC` (Lemma 3.11; `vp_run.gather_z`): `IQp a b` (`T₀₀⁺` at `ab = 00`,
  `IQ_ab⁺` else), `Km a b` (`K_ab⁻`), `Psm a b` (`Ψ_X⁻`, with `X = B(o, r₂), B₂, B₃, B₂ ∩ B₃`
  for `ab = 00, 10, 01, 11`), the tail `tau` (`τ`) and the overlap constant `corr`
  (`Corr⁻` of Proposition O8, `0` without the correction); `TabC.Valid` states what they bound at
  one configuration `(p₂, p₃)`, with far integrals up to `r₃ + U`;
* main-cell bounds `MainC` (Proposition 3.13; the 13 columns of `vp_main` and `D⁻` of
  `ovl_dlow.py`): `M ≤ ∫_C ρ G`, `W a b ≤ ∫_C ρ v_ab(00)`, `I a b ≤ ∫_C ρ Δ_X` (the same integrand,
  `vp_run.lk_float`), `∫_C ρ Ē v_ab ≤ V a b` (`ab ≠ 00`), `∫_C ρ ≤ Dp`, `Dm ≤ ∫_C ρ`.

`Lval T B = (1/2)[(1 - T₀₀⁺) M + ∑ K⁻ W + ∑ Ψ⁻ I - ∑_{ab ≠ 00} IQ⁺ V - τ Dp + Corr⁻ Dm]` is `L_k`
of Proposition 3.9 plus `Δ_k = (1/2) Corr⁻ D⁻` of Theorem O9 (`vp_run.lk_verified` with the
overlap term). `Lval_le_cellVal` proves `Lval ≤ cellVal κ c t C` when the signs of
`TabC.Signs` hold (the checks of `lk_verified` and `gather_z`), the table constants are valid at
every configuration of `C` in the support of `ρ`, and the main bounds hold. A sub-cell whose
checks fail (the validity bit of PLAN Section 9, item 1) is left out of the list of the level,
which Lemma 3.2 allows. `TabC.Valid` with `corr = 0` needs no overlap statement
(`farCorr_zero`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- Table constants of a sub-cell (Lemma 3.11 and Proposition O8). -/
structure TabC where
  IQp : Bool → Bool → ℝ
  Km : Bool → Bool → ℝ
  Psm : Bool → Bool → ℝ
  tau : ℝ
  corr : ℝ

/-- The sign checks of `lk_verified` (`T₀₀⁺ ≤ 1`) and `gather_z` (upper table values `≥ 0`,
lower ones clamped at `0`, `τ ≥ 0`), and `Corr⁻ ≥ 0`. -/
def TabC.Signs (T : TabC) : Prop :=
  T.IQp false false ≤ 1 ∧ (∀ a b, 0 ≤ T.IQp a b) ∧ (∀ a b, 0 ≤ T.Km a b) ∧
    (∀ a b, 0 ≤ T.Psm a b) ∧ 0 ≤ T.tau ∧ 0 ≤ T.corr

/-- The overlap statement at one configuration: the far term is at most the bound of Lemma 3.6
minus `corr` (Lemma O2 and Proposition O8). -/
def FarCorr (κ c t : ℝ) (p2 p3 : Pt) (corr : ℝ) : Prop :=
  p1Avg (nrm p2) (fun p1 => farTerm κ c t p1 p2 p3) ≤
    ∑ a : Bool, ∑ b : Bool,
      (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) - corr

/-- The table constants bound the far and bonus quantities at the configuration `(p₂, p₃)`. -/
def TabC.Valid (T : TabC) (κ c t U : ℝ) (p2 p3 : Pt) : Prop :=
  (∀ a b, IQin κ c t p2 p3 U a b ≤ T.IQp a b) ∧ (∀ a b, T.Km a b ≤ Kin κ c t p2 p3 U a b) ∧
    (∀ a b, T.Psm a b ≤ Psi κ c t p2 p3 a b) ∧ tailQ κ c t p2 p3 U ≤ T.tau ∧
    FarCorr κ c t p2 p3 T.corr

/-- Without the overlap correction the statement `FarCorr` is Lemma 3.6. -/
theorem farCorr_zero {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {p2 p3 : Pt} (hr2 : 0 < nrm p2) :
    FarCorr κ c t p2 p3 0 := by
  unfold FarCorr
  rw [sub_zero]
  exact p1Avg_farTerm_le' hκ hκ1 hr2

/-- The pointwise lower bound of `E_{p₁}[P(E₂E₃|F) + P(E₁E₂E₃|F) - farTerm]` in the table
constants. -/
def hval (T : TabC) (κ c t : ℝ) (p2 p3 : Pt) : ℝ :=
  Gmain κ c t p2 p3 * (1 - T.IQp false false) +
    ∑ a : Bool, ∑ b : Bool, (T.Km a b + T.Psm a b) * Dlt κ c t p2 p3 a b -
    (T.IQp true false * Ev κ c t p2 p3 true false + T.IQp false true * Ev κ c t p2 p3 false true +
      T.IQp true true * Ev κ c t p2 p3 true true) - T.tau + T.corr

/-- The `p₁` average of the integrand of `cellVal`, with the far bound given by `FarCorr`. -/
theorem p1Avg_cell_ge_corr {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {p2 p3 : Pt}
    {corr : ℝ} (hfar : FarCorr κ c t p2 p3 corr) :
    Gmain κ c t p2 p3 + ∑ a : Bool, ∑ b : Bool, Dlt κ c t p2 p3 a b * Psi κ c t p2 p3 a b -
        (∑ a : Bool, ∑ b : Bool,
          (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) -
            corr) ≤
      p1Avg (nrm p2) (fun p1 =>
        pE23 κ c t p1 p2 p3 + pE123 κ c t p1 p2 p3 - farTerm κ c t p1 p2 p3) := by
  have hf : IntegrableOn (fun p1 => pE23 κ c t p1 p2 p3) (D1d p2) := by
    refine integrableOn_of_bdd (volume_D1d_ne_top p2) ?_ (C := 1) fun p1 => ?_
    · simp_rw [pE23_eq_Jg]; exact measurable_J_bits κ c t p2 p3
    · rw [pE23_eq_Jg, abs_of_nonneg (Jg_nonneg _ _ _ _ _ _ _)]
      exact Jg_le_one _ _ _ _ _ _ _
  have hm123 : Measurable fun p1 => pE123 κ c t p1 p2 p3 :=
    (measurable_pE123 κ c t).comp (f := fun p1 : Pt => ((p1, p2, p3) : P3))
      (measurable_id.prodMk measurable_const)
  have hg : IntegrableOn (fun p1 => pE123 κ c t p1 p2 p3) (D1d p2) :=
    integrableOn_of_bdd (volume_D1d_ne_top p2) hm123 (C := 1) fun p1 => by
      rw [abs_of_nonneg (pE123_nonneg_of_atom κ c t p1 p2 p3)]
      exact pE123_le_one_of_atom κ c t p1 p2 p3
  have hmB : Measurable fun z : Pt × Pt => pBad23 κ c t z.1 p2 p3 z.2 :=
    (measurable_pBad23 κ c t).comp (f := fun z : Pt × Pt => (((z.1, p2, p3) : P3), z.2))
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hh := integrableOn_farTerm κ c t p2 p3 hκ hκ1 hmB
  have hsplit : p1Avg (nrm p2) (fun p1 =>
      pE23 κ c t p1 p2 p3 + pE123 κ c t p1 p2 p3 - farTerm κ c t p1 p2 p3) =
      p1Avg (nrm p2) (fun p1 => pE23 κ c t p1 p2 p3) +
        p1Avg (nrm p2) (fun p1 => pE123 κ c t p1 p2 p3) -
          p1Avg (nrm p2) (fun p1 => farTerm κ c t p1 p2 p3) :=
    p1Avg_add_sub hf hg hh
  rw [hsplit, p1Avg_pE23_eq_Gmain]
  have hB := p1Avg_pE123_ge κ c t p2 p3
    (fun p1 _ => PE1_mul_Jg_le_pE123' κ c t p1 p2 p3) hg
  unfold FarCorr at hfar
  linarith

/-- **Pointwise step of Proposition 3.9 with Theorem O9**: valid table constants with the sign
checks give `hval ≤ E_{p₁}[P(E₂E₃|F) + P(E₁E₂E₃|F) - farTerm]` at a configuration with
`r₂ > 0`. -/
theorem hval_le_p1Avg {κ c t U : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hU : 0 ≤ U) {p2 p3 : Pt}
    (T : TabC) (hS : T.Signs) (hV : T.Valid κ c t U p2 p3) :
    hval T κ c t p2 p3 ≤ p1Avg (nrm p2) (fun p1 =>
      pE23 κ c t p1 p2 p3 + pE123 κ c t p1 p2 p3 - farTerm κ c t p1 p2 p3) := by
  obtain ⟨hIQ, hK, hPs, hτ, hfar⟩ := hV
  obtain ⟨_, hIQ0, _, _, _, _⟩ := hS
  refine le_trans ?_ (p1Avg_cell_ge_corr hκ hκ1 hfar)
  have hsplit := sum_far_le_split (c := c) (t := t) (p2 := p2) (p3 := p3) hκ hκ1 hU
  have hD := Dlt_nonneg κ c t p2 p3
  have hE := Ev_nonneg κ c t p2 p3
  have hGm : Ev κ c t p2 p3 false false = Gmain κ c t p2 p3 := rfl
  unfold hval
  simp only [Fintype.sum_bool] at hsplit ⊢
  rw [hGm] at hsplit ⊢
  have e1 := mul_le_mul_of_nonneg_left (hIQ true true) (hE true true)
  have e2 := mul_le_mul_of_nonneg_left (hIQ true false) (hE true false)
  have e3 := mul_le_mul_of_nonneg_left (hIQ false true) (hE false true)
  have e4 := mul_le_mul_of_nonneg_left (hIQ false false) (hE false false)
  rw [hGm] at e4
  have f1 := mul_le_mul_of_nonneg_left (hK true true) (hD true true)
  have f2 := mul_le_mul_of_nonneg_left (hK true false) (hD true false)
  have f3 := mul_le_mul_of_nonneg_left (hK false true) (hD false true)
  have f4 := mul_le_mul_of_nonneg_left (hK false false) (hD false false)
  have g1 := mul_le_mul_of_nonneg_left (hPs true true) (hD true true)
  have g2 := mul_le_mul_of_nonneg_left (hPs true false) (hD true false)
  have g3 := mul_le_mul_of_nonneg_left (hPs false true) (hD false true)
  have g4 := mul_le_mul_of_nonneg_left (hPs false false) (hD false false)
  nlinarith

/-! ## Integration over the sub-cell -/

/-- Main-cell bounds of a sub-cell (Proposition 3.13; `vp_main` columns and `D⁻`). -/
structure MainC where
  M : ℝ
  W : Bool → Bool → ℝ
  I : Bool → Bool → ℝ
  V : Bool → Bool → ℝ
  Dp : ℝ
  Dm : ℝ

/-- The main bounds hold for the set `C` of cell coordinates. -/
def MainC.Valid (B : MainC) (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) : Prop :=
  B.M ≤ ∫ q in C, rho q.1 q.2.1 q.2.2 * GmQ κ c t q ∧
    (∀ a b, B.W a b ≤ ∫ q in C, rho q.1 q.2.1 q.2.2 * DltQ κ c t q a b) ∧
    (∀ a b, B.I a b ≤ ∫ q in C, rho q.1 q.2.1 q.2.2 * DltQ κ c t q a b) ∧
    (∀ a b, ∫ q in C, rho q.1 q.2.1 q.2.2 * EvQ κ c t q a b ≤ B.V a b) ∧
    ∫ q in C, rho q.1 q.2.1 q.2.2 ≤ B.Dp ∧ B.Dm ≤ ∫ q in C, rho q.1 q.2.1 q.2.2

/-- `L_k + Δ_k` of Proposition 3.9 and Theorem O9. -/
def Lval (T : TabC) (B : MainC) : ℝ :=
  (1 / 2) * ((1 - T.IQp false false) * B.M +
    ∑ a : Bool, ∑ b : Bool, (T.Km a b * B.W a b + T.Psm a b * B.I a b) -
    (T.IQp true false * B.V true false + T.IQp false true * B.V false true +
      T.IQp true true * B.V true true) - T.tau * B.Dp + T.corr * B.Dm)

/-- The support of `ρ`. -/
def RhoSupp (q : ℝ × ℝ × ℝ) : Prop := 0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < Real.pi

/-- The integrand of `cellVal` is at least `ρ · hval` at every point where the table constants
are valid (on the support of `ρ`; off it both sides vanish). -/
theorem rho_hval_le_cellIntegrand {κ c t U : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hU : 0 ≤ U)
    (T : TabC) (hS : T.Signs) {q : ℝ × ℝ × ℝ}
    (hV : RhoSupp q → T.Valid κ c t U (cfg q).1 (cfg q).2) :
    rho q.1 q.2.1 q.2.2 * hval T κ c t (cfg q).1 (cfg q).2 ≤ cellIntegrand κ c t q := by
  by_cases h : RhoSupp q
  · have hr : nrm (pt2 q.1 q.2.1 q.2.2) = q.1 - q.2.1 := nrm_pt2 h.2.1.le _
    unfold cellIntegrand
    refine mul_le_mul_of_nonneg_left ?_ (rho_nonneg _ _ _)
    have := hval_le_p1Avg hκ hκ1 hU T hS (hV h)
    simp only [cfg] at this
    rwa [hr] at this
  · unfold cellIntegrand
    rw [rho_eq_zero_of_not h, zero_mul, zero_mul]

theorem setIntegral_lin5 {C : Set (ℝ × ℝ × ℝ)} (f1 f2 f3 f4 f5 : ℝ × ℝ × ℝ → ℝ)
    (i1 : IntegrableOn f1 C) (i2 : IntegrableOn f2 C) (i3 : IntegrableOn f3 C)
    (i4 : IntegrableOn f4 C) (i5 : IntegrableOn f5 C) :
    ∫ q in C, (f1 q + f2 q - f3 q - f4 q + f5 q) =
      (∫ q in C, f1 q) + (∫ q in C, f2 q) - (∫ q in C, f3 q) - (∫ q in C, f4 q) +
        ∫ q in C, f5 q := by
  rw [integral_add (f := fun q => f1 q + f2 q - f3 q - f4 q) (by exact ((i1.add i2).sub i3).sub i4)
      i5, integral_sub (f := fun q => f1 q + f2 q - f3 q) (by exact (i1.add i2).sub i3) i4,
    integral_sub (f := fun q => f1 q + f2 q) (by exact i1.add i2) i3, integral_add i1 i2]

theorem setIntegral_lin3 {C : Set (ℝ × ℝ × ℝ)} (f1 f2 f3 : ℝ × ℝ × ℝ → ℝ)
    (i1 : IntegrableOn f1 C) (i2 : IntegrableOn f2 C) (i3 : IntegrableOn f3 C) :
    ∫ q in C, (f1 q + f2 q + f3 q) = (∫ q in C, f1 q) + (∫ q in C, f2 q) + ∫ q in C, f3 q := by
  rw [integral_add (f := fun q => f1 q + f2 q) (by exact i1.add i2) i3, integral_add i1 i2]

/-- **G13 with O9 (Proposition 3.9 and Theorem O9 for one sub-cell)**: `L_k + Δ_k ≤ cellVal`. -/
theorem Lval_le_cellVal {κ c t U : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hU : 0 ≤ U)
    {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) (T : TabC) (B : MainC) (hS : T.Signs)
    (hT : ∀ q ∈ C, RhoSupp q → T.Valid κ c t U (cfg q).1 (cfg q).2)
    (hB : B.Valid κ c t C) :
    Lval T B ≤ cellVal κ c t C := by
  obtain ⟨hT1, hIQ0, hK0, hPs0, hτ0, hc0⟩ := id hS
  obtain ⟨hM, hW, hI, hVV, hDp, hDm⟩ := hB
  set ρf : ℝ × ℝ × ℝ → ℝ := fun q => rho q.1 q.2.1 q.2.2
  have iρ : IntegrableOn ρf C := integrable_rho.integrableOn
  have iG : IntegrableOn (fun q => ρf q * GmQ κ c t q) C := (integrable_rho_GmQ κ c t).integrableOn
  have iD : ∀ a b, IntegrableOn (fun q => ρf q * DltQ κ c t q a b) C := fun a b =>
    (integrable_rho_DltQ κ c t a b).integrableOn
  have iE : ∀ a b, IntegrableOn (fun q => ρf q * EvQ κ c t q a b) C := fun a b =>
    (integrable_rho_EvQ κ c t a b).integrableOn
  -- the pointwise bound, integrated
  have hpt : ∫ q in C, ρf q * hval T κ c t (cfg q).1 (cfg q).2 ≤
      ∫ q in C, cellIntegrand κ c t q := by
    refine setIntegral_mono_on ?_ (integrable_cellIntegrand hκ hκ1).integrableOn hC
      fun q hq => rho_hval_le_cellIntegrand hκ hκ1 hU T hS (hT q hq)
    have e : (fun q => ρf q * hval T κ c t (cfg q).1 (cfg q).2) = fun q =>
        (1 - T.IQp false false) * (ρf q * GmQ κ c t q) +
          ∑ a : Bool, ∑ b : Bool, (T.Km a b + T.Psm a b) * (ρf q * DltQ κ c t q a b) -
          (T.IQp true false * (ρf q * EvQ κ c t q true false) +
            T.IQp false true * (ρf q * EvQ κ c t q false true) +
            T.IQp true true * (ρf q * EvQ κ c t q true true)) -
          T.tau * ρf q + T.corr * ρf q := by
      funext q
      simp only [hval, GmQ, DltQ, EvQ, Fintype.sum_bool]
      ring
    rw [e]
    refine ((((iG.const_mul _).add ?_).sub ?_).sub (iρ.const_mul _)).add (iρ.const_mul _)
    · exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        (iD a b).const_mul _
    · exact (((iE true false).const_mul _).add ((iE false true).const_mul _)).add
        ((iE true true).const_mul _)
  -- linearity of the integral
  have hlin : ∫ q in C, ρf q * hval T κ c t (cfg q).1 (cfg q).2 =
      (1 - T.IQp false false) * (∫ q in C, ρf q * GmQ κ c t q) +
        ∑ a : Bool, ∑ b : Bool, (T.Km a b + T.Psm a b) * (∫ q in C, ρf q * DltQ κ c t q a b) -
        (T.IQp true false * (∫ q in C, ρf q * EvQ κ c t q true false) +
          T.IQp false true * (∫ q in C, ρf q * EvQ κ c t q false true) +
          T.IQp true true * (∫ q in C, ρf q * EvQ κ c t q true true)) -
        T.tau * (∫ q in C, ρf q) + T.corr * (∫ q in C, ρf q) := by
    have e : (fun q => ρf q * hval T κ c t (cfg q).1 (cfg q).2) = fun q =>
        (1 - T.IQp false false) * (ρf q * GmQ κ c t q) +
          ∑ a : Bool, ∑ b : Bool, (T.Km a b + T.Psm a b) * (ρf q * DltQ κ c t q a b) -
          (T.IQp true false * (ρf q * EvQ κ c t q true false) +
            T.IQp false true * (ρf q * EvQ κ c t q false true) +
            T.IQp true true * (ρf q * EvQ κ c t q true true)) -
          T.tau * ρf q + T.corr * ρf q := by
      funext q
      simp only [hval, GmQ, DltQ, EvQ, Fintype.sum_bool]
      ring
    rw [e]
    have i2 : IntegrableOn (fun q => ∑ a : Bool, ∑ b : Bool,
        (T.Km a b + T.Psm a b) * (ρf q * DltQ κ c t q a b)) C :=
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (iD a b).const_mul _
    have i3 : IntegrableOn (fun q => T.IQp true false * (ρf q * EvQ κ c t q true false) +
        T.IQp false true * (ρf q * EvQ κ c t q false true) +
        T.IQp true true * (ρf q * EvQ κ c t q true true)) C := by
      exact (((iE true false).const_mul _).add ((iE false true).const_mul _)).add
        ((iE true true).const_mul _)
    rw [setIntegral_lin5 (fun q => (1 - T.IQp false false) * (ρf q * GmQ κ c t q))
      (fun q => ∑ a : Bool, ∑ b : Bool, (T.Km a b + T.Psm a b) * (ρf q * DltQ κ c t q a b))
      (fun q => T.IQp true false * (ρf q * EvQ κ c t q true false) +
        T.IQp false true * (ρf q * EvQ κ c t q false true) +
        T.IQp true true * (ρf q * EvQ κ c t q true true))
      (fun q => T.tau * ρf q) (fun q => T.corr * ρf q) (iG.const_mul _) i2 i3
      (iρ.const_mul _) (iρ.const_mul _),
      setIntegral_lin3 (fun q => T.IQp true false * (ρf q * EvQ κ c t q true false))
        (fun q => T.IQp false true * (ρf q * EvQ κ c t q false true))
        (fun q => T.IQp true true * (ρf q * EvQ κ c t q true true))
        ((iE true false).const_mul _) ((iE false true).const_mul _) ((iE true true).const_mul _),
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (iD a b).const_mul _]
    simp_rw [integral_finsetSum _ fun b _ => (iD _ b).const_mul _, integral_const_mul]
  unfold cellVal Lval
  rw [hlin] at hpt
  have a1 := mul_le_mul_of_nonneg_left hM (sub_nonneg.2 hT1)
  have b1 := mul_le_mul_of_nonneg_left (hW true true) (hK0 true true)
  have b2 := mul_le_mul_of_nonneg_left (hW true false) (hK0 true false)
  have b3 := mul_le_mul_of_nonneg_left (hW false true) (hK0 false true)
  have b4 := mul_le_mul_of_nonneg_left (hW false false) (hK0 false false)
  have c1 := mul_le_mul_of_nonneg_left (hI true true) (hPs0 true true)
  have c2 := mul_le_mul_of_nonneg_left (hI true false) (hPs0 true false)
  have c3 := mul_le_mul_of_nonneg_left (hI false true) (hPs0 false true)
  have c4 := mul_le_mul_of_nonneg_left (hI false false) (hPs0 false false)
  have d1 := mul_le_mul_of_nonneg_left (hVV true false) (hIQ0 true false)
  have d2 := mul_le_mul_of_nonneg_left (hVV false true) (hIQ0 false true)
  have d3 := mul_le_mul_of_nonneg_left (hVV true true) (hIQ0 true true)
  have e1 := mul_le_mul_of_nonneg_left hDp hτ0
  have e2 := mul_le_mul_of_nonneg_left hDm hc0
  simp only [Fintype.sum_bool] at hpt ⊢
  linarith

end Gap2

end

end TSPConstantL2
