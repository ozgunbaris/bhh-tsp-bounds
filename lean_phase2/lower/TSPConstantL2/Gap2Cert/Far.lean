/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Cell
import TSPConstantL2.Gap2Prob.Marg
import TSPConstantL2.Gap2Prob.Integrable

/-!
# The far term split at `U_max` and the tail `τ` (stage S2, input of G13)

Proposition 3.9 of `paper/proof_note_lower_06690_v3.md` uses far integrals over
`r₃ < |x| ≤ r₃ + U_max` and a tail bound `τ` for `|x| > r₃ + U_max`. This file splits the class
integrals `IQ_ab`, `K_ab` of `Gap2/Defs.lean` at the radius `nrm p₃ + U` and proves
`∑_ab (Ē v_ab IQ_ab - v_ab(00) K_ab) ≤ ∑_ab (Ē v_ab IQ_ab^in - v_ab(00) K_ab^in) + tailQ`
(`sum_far_le_split`), where `tailQ = ∫_{|x| > r₃ + U, x ∉ R₂ ∪ R₃} Q(k₀, A_x) dx`. The step uses
`∑_ab Ē v_ab 1{x ∈ pattern ab} = E_{p₁}[J(e(x), i(p₁))] ≤ 1` (`sum_Ev_patInd_le_one`) and
`K_ab^out ≥ 0`.

It also gives the measurability of `J`, `v_ab(00)`, `Ē v_ab` in the configuration
(`measurable_DltQ`, `measurable_EvQ`), which the integration step of G13 needs, and the far
bound of G8 with the Harris step closed by G5 (`p1Avg_farTerm_le'`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Regions of the split -/

/-- Class `ab` with `|x| ≤ r₃ + U`. -/
def clsIn (κ c t : ℝ) (p2 p3 : Pt) (U : ℝ) (a b : Bool) : Set Pt :=
  cls κ c t p2 p3 a b ∩ {x | nrm x ≤ nrm p3 + U}

/-- Class `ab` with `|x| > r₃ + U`. -/
def clsOut (κ c t : ℝ) (p2 p3 : Pt) (U : ℝ) (a b : Bool) : Set Pt :=
  cls κ c t p2 p3 a b ∩ {x | nrm p3 + U < nrm x}

/-- The far points beyond `r₃ + U` outside `R₂ ∪ R₃`. -/
def baseOut (κ : ℝ) (p2 p3 : Pt) (U : ℝ) : Set Pt :=
  {x | nrm p3 + U < nrm x ∧ x ∉ regR κ p2 ∧ x ∉ regR κ p3}

/-- `IQ_ab` over `r₃ < |x| ≤ r₃ + U` (the table quantity of Lemma 3.11). -/
def IQin (κ c t : ℝ) (p2 p3 : Pt) (U : ℝ) (a b : Bool) : ℝ :=
  ∫ x in clsIn κ c t p2 p3 U a b, Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)

/-- `K_ab` over `r₃ < |x| ≤ r₃ + U`. -/
def Kin (κ c t : ℝ) (p2 p3 : Pt) (U : ℝ) (a b : Bool) : ℝ :=
  ∫ x in clsIn κ c t p2 p3 U a b, fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)

/-- The tail `∫_{|x| > r₃ + U, x ∉ R₂ ∪ R₃} Q(k₀, A_x) dx` (bounded by `τ` of Lemma 3.11(b)). -/
def tailQ (κ c t : ℝ) (p2 p3 : Pt) (U : ℝ) : ℝ :=
  ∫ x in baseOut κ p2 p3 U, Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)

variable {κ c t : ℝ} {p2 p3 : Pt} {U : ℝ}

theorem measurableSet_le_rad (p3 : Pt) (U : ℝ) : MeasurableSet {x : Pt | nrm x ≤ nrm p3 + U} :=
  measurableSet_le continuous_nrm.measurable measurable_const

theorem measurableSet_gt_rad (p3 : Pt) (U : ℝ) : MeasurableSet {x : Pt | nrm p3 + U < nrm x} :=
  measurableSet_lt measurable_const continuous_nrm.measurable

theorem measurableSet_clsIn (a b : Bool) : MeasurableSet (clsIn κ c t p2 p3 U a b) :=
  (measurableSet_cls κ c t p2 p3 a b).inter (measurableSet_le_rad p3 U)

theorem measurableSet_clsOut (a b : Bool) : MeasurableSet (clsOut κ c t p2 p3 U a b) :=
  (measurableSet_cls κ c t p2 p3 a b).inter (measurableSet_gt_rad p3 U)

theorem measurableSet_baseOut : MeasurableSet (baseOut κ p2 p3 U) := by
  have h : baseOut κ p2 p3 U =
      {x : Pt | nrm p3 + U < nrm x} ∩ ((regR κ p2)ᶜ ∩ (regR κ p3)ᶜ) := by
    ext x; simp [baseOut]
  rw [h]
  exact (measurableSet_gt_rad p3 U).inter
    ((measurableSet_regR κ p2).compl.inter (measurableSet_regR κ p3).compl)

theorem cls_eq_union (a b : Bool) :
    cls κ c t p2 p3 a b = clsIn κ c t p2 p3 U a b ∪ clsOut κ c t p2 p3 U a b := by
  ext x
  simp only [clsIn, clsOut, mem_union, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro hx
    rcases le_or_gt (nrm x) (nrm p3 + U) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx

theorem disjoint_clsIn_clsOut (a b : Bool) :
    Disjoint (clsIn κ c t p2 p3 U a b) (clsOut κ c t p2 p3 U a b) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, h1⟩ ⟨_, h2⟩
  have h1' : nrm x ≤ nrm p3 + U := h1
  have h2' : nrm p3 + U < nrm x := h2
  linarith

/-- For `U ≥ 0`, `clsOut ab = baseOut ∩ pattern ab`. -/
theorem clsOut_eq (hU : 0 ≤ U) (a b : Bool) :
    clsOut κ c t p2 p3 U a b =
      baseOut κ p2 p3 U ∩ patSet (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b := by
  ext x
  simp only [clsOut, baseOut, cls, mem_inter_iff, mem_ofPred_eq, mem_patSet]
  constructor
  · rintro ⟨⟨_, h2, h3, ha, hb⟩, hU'⟩
    exact ⟨⟨hU', h2, h3⟩, ha, hb⟩
  · rintro ⟨⟨hU', h2, h3⟩, ha, hb⟩
    exact ⟨⟨by linarith, h2, h3, ha, hb⟩, hU'⟩

theorem baseOut_subset_cls (hU : 0 ≤ U) : baseOut κ p2 p3 U ⊆ cls κ c t p2 p3 false false := by
  rintro x ⟨h1, h2, h3⟩
  exact ⟨by linarith, h2, h3, by simp, by simp⟩

/-! ## Integrability -/

theorem integrableOn_Qx_sub {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) {S : Set Pt}
    (hS : S ⊆ cls κ c t p2 p3 a b) :
    IntegrableOn (fun x => Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)) S :=
  (integrableOn_Qx_cls c t p2 p3 hκ hκ1 a b).mono_set hS

theorem integrableOn_fc_dQ_sub {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) {S : Set Pt}
    (hS : S ⊆ cls κ c t p2 p3 a b) :
    IntegrableOn (fun x => fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)) S :=
  (integrableOn_fc_dQ_cls c t p2 p3 hκ hκ1 a b).mono_set hS

/-- `IQ_ab = IQ_ab^in + ∫_{clsOut} Q`. -/
theorem IQ_eq_split {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) :
    IQ κ c t p2 p3 a b = IQin κ c t p2 p3 U a b +
      ∫ x in clsOut κ c t p2 p3 U a b, Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) := by
  unfold IQ IQin
  rw [cls_eq_union (U := U) a b]
  exact setIntegral_union (disjoint_clsIn_clsOut a b) (measurableSet_clsOut a b)
    (integrableOn_Qx_sub hκ hκ1 a b inter_subset_left)
    (integrableOn_Qx_sub hκ hκ1 a b inter_subset_left)

/-- `K_ab = K_ab^in + ∫_{clsOut} fc dQ`. -/
theorem Kc_eq_split {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) :
    Kc κ c t p2 p3 a b = Kin κ c t p2 p3 U a b +
      ∫ x in clsOut κ c t p2 p3 U a b,
        fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) := by
  unfold Kc Kin
  rw [cls_eq_union (U := U) a b]
  exact setIntegral_union (disjoint_clsIn_clsOut a b) (measurableSet_clsOut a b)
    (integrableOn_fc_dQ_sub hκ hκ1 a b inter_subset_left)
    (integrableOn_fc_dQ_sub hκ hκ1 a b inter_subset_left)

theorem fcx_nonneg (x : Pt) : 0 ≤ fcx κ c t p2 p3 x :=
  mul_nonneg (inv_nonneg.2 (by positivity)) (area_nonneg _)

/-! ## `∑_ab Ē v_ab 1{x ∈ pattern ab} ≤ 1` -/

theorem Ev_nonneg (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : 0 ≤ Ev κ c t p2 p3 a b :=
  p1Avg_nonneg_of_bonus fun p => vab_nonneg κ c t p2 p3 _ _ a b

/-- `∑_ab Ē v_ab 1{x ∈ pattern ab} = E_{p₁}[J(e(x), i(p₁))] ∈ [0, 1]` (Lemma 3.6 and the proof of
Proposition 3.9: `∑_i π_i J(e, i) ≤ 1`). -/
theorem sum_Ev_patInd_le_one (κ c t : ℝ) (p2 p3 : Pt) (x : Pt) :
    ∑ a : Bool, ∑ b : Bool, Ev κ c t p2 p3 a b *
      patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b x ≤ 1 := by
  set B2 := gdisk κ c t (nrm p3) p2
  set B3 := gdisk κ c t (nrm p3) p3
  have hI : ∀ a b, IntegrableOn (fun p1 => vab κ c t p2 p3 (bit B2 p1) (bit B3 p1) a b *
      patInd B2 B3 a b x) {q : Pt | nrm q < nrm p2} := fun a b =>
    (integrableOn_vab_bits κ c t p2 p3 a b).mul_const _
  have hsum : ∑ a : Bool, ∑ b : Bool, Ev κ c t p2 p3 a b * patInd B2 B3 a b x =
      p1Avg (nrm p2) fun p1 => Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit B2 p1 + bit B2 x)
        (k3c κ c t p2 p3 + bit B3 p1 + bit B3 x) := by
    have hJ : ∀ p1, Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit B2 p1 + bit B2 x)
        (k3c κ c t p2 p3 + bit B3 p1 + bit B3 x) =
        ∑ a : Bool, ∑ b : Bool, vab κ c t p2 p3 (bit B2 p1) (bit B3 p1) a b *
          patInd B2 B3 a b x := fun p1 => by
      unfold vab
      rw [eq_sum_mob_bit (Jg κ c t p2 p3) (k2c κ c t p2 p3 + bit B2 p1)
        (k3c κ c t p2 p3 + bit B3 p1) B2 B3 x]
    simp_rw [hJ]
    unfold p1Avg Ev p1Avg
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI a b,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hI a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_mul_const]
    ring
  rw [hsum]
  have h := abs_p1Avg_le (r2 := nrm p2) zero_le_one (h := fun p1 => Jg κ c t p2 p3
    (k2c κ c t p2 p3 + bit B2 p1 + bit B2 x) (k3c κ c t p2 p3 + bit B3 p1 + bit B3 x))
    fun p1 _ => by
      rw [abs_of_nonneg (Jg_nonneg _ _ _ _ _ _ _)]
      exact Jg_le_one _ _ _ _ _ _ _
  exact (abs_le.1 h).2

/-- **The tail step**: `∑_ab Ē v_ab ∫_{clsOut ab} Q(k₀, A_x) dx ≤ tailQ`. -/
theorem sum_Ev_out_le_tail {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hU : 0 ≤ U) :
    ∑ a : Bool, ∑ b : Bool, Ev κ c t p2 p3 a b *
      ∫ x in clsOut κ c t p2 p3 U a b, Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) ≤
      tailQ κ c t p2 p3 U := by
  set B2 := gdisk κ c t (nrm p3) p2
  set B3 := gdisk κ c t (nrm p3) p3
  set Qx : Pt → ℝ := fun x => Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)
  have hQI : IntegrableOn Qx (baseOut κ p2 p3 U) :=
    integrableOn_Qx_sub hκ hκ1 false false (baseOut_subset_cls hU)
  have hIab : ∀ a b, IntegrableOn (fun x => Qx x * patInd B2 B3 a b x) (baseOut κ p2 p3 U) :=
    fun a b => by
      refine Integrable.mono' hQI.norm ((hQI.1.mul ((measurable_const.indicator
        (measurableSet_patSet (measurableSet_gdisk _ _ _ _ _) (measurableSet_gdisk _ _ _ _ _)
          a b)).aestronglyMeasurable))) (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, Real.norm_eq_abs (patInd B2 B3 a b x),
        abs_of_nonneg (patInd_nonneg B2 B3 a b x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (patInd_le_one B2 B3 a b x)
  have hout : ∀ a b, ∫ x in clsOut κ c t p2 p3 U a b, Qx x =
      ∫ x in baseOut κ p2 p3 U, Qx x * patInd B2 B3 a b x := fun a b => by
    rw [clsOut_eq hU a b, ← setIntegral_indicator
      (measurableSet_patSet (measurableSet_gdisk _ _ _ _ _) (measurableSet_gdisk _ _ _ _ _) a b)]
    refine setIntegral_congr_fun measurableSet_baseOut fun x _ => ?_
    simp only [patInd, indicator, Pi.one_apply]
    split_ifs <;> simp
  have hlin : ∑ a : Bool, ∑ b : Bool, Ev κ c t p2 p3 a b *
      ∫ x in baseOut κ p2 p3 U, Qx x * patInd B2 B3 a b x =
      ∫ x in baseOut κ p2 p3 U, Qx x * ∑ a : Bool, ∑ b : Bool,
        Ev κ c t p2 p3 a b * patInd B2 B3 a b x := by
    have hI2 : ∀ a b, IntegrableOn (fun x => Ev κ c t p2 p3 a b * (Qx x * patInd B2 B3 a b x))
        (baseOut κ p2 p3 U) := fun a b => (hIab a b).const_mul _
    rw [show (fun x => Qx x * ∑ a : Bool, ∑ b : Bool, Ev κ c t p2 p3 a b * patInd B2 B3 a b x) =
        fun x => ∑ a : Bool, ∑ b : Bool, Ev κ c t p2 p3 a b * (Qx x * patInd B2 B3 a b x) by
      funext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hI2 a b]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hI2 a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]
  simp_rw [hout]
  rw [hlin]
  unfold tailQ
  refine setIntegral_mono_on ?_ hQI measurableSet_baseOut fun x _ => ?_
  · refine Integrable.mono' hQI.norm (hQI.1.mul ?_) (Filter.Eventually.of_forall fun x => ?_)
    · refine (Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
        measurable_const.mul (measurable_const.indicator (measurableSet_patSet
          (measurableSet_gdisk _ _ _ _ _) (measurableSet_gdisk _ _ _ _ _) a b))).aestronglyMeasurable
    · have h0 : 0 ≤ ∑ a : Bool, ∑ b : Bool, Ev κ c t p2 p3 a b * patInd B2 B3 a b x :=
        Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (Ev_nonneg κ c t p2 p3 a b) (patInd_nonneg B2 B3 a b x)
      rw [norm_mul, Real.norm_eq_abs (∑ a : Bool, ∑ b : Bool, _), abs_of_nonneg h0]
      exact mul_le_of_le_one_right (norm_nonneg _) (sum_Ev_patInd_le_one κ c t p2 p3 x)
  · have h0 : 0 ≤ ∑ a : Bool, ∑ b : Bool, Ev κ c t p2 p3 a b * patInd B2 B3 a b x :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (Ev_nonneg κ c t p2 p3 a b) (patInd_nonneg B2 B3 a b x)
    exact mul_le_of_le_one_right (Qf_nonneg _ _) (sum_Ev_patInd_le_one κ c t p2 p3 x)

/-- **Split of the far bound of Lemma 3.6 at `r₃ + U`** (input of Proposition 3.9):
`∑_ab (Ē v_ab IQ_ab - v_ab(00) K_ab) ≤ ∑_ab (Ē v_ab IQ_ab^in - v_ab(00) K_ab^in) + tailQ`. -/
theorem sum_far_le_split {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hU : 0 ≤ U) :
    ∑ a : Bool, ∑ b : Bool,
        (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) ≤
      ∑ a : Bool, ∑ b : Bool, (Ev κ c t p2 p3 a b * IQin κ c t p2 p3 U a b -
        Dlt κ c t p2 p3 a b * Kin κ c t p2 p3 U a b) + tailQ κ c t p2 p3 U := by
  have hT := sum_Ev_out_le_tail (c := c) (t := t) (p2 := p2) (p3 := p3) hκ hκ1 hU
  have hK : ∀ a b, 0 ≤ ∫ x in clsOut κ c t p2 p3 U a b,
      fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) := fun a b =>
    setIntegral_nonneg (measurableSet_clsOut a b) fun x _ =>
      mul_nonneg (fcx_nonneg x) (dQf_nonneg _ _)
  have hD := Dlt_nonneg κ c t p2 p3
  simp only [IQ_eq_split (U := U) hκ hκ1, Kc_eq_split (U := U) hκ hκ1, Fintype.sum_bool] at hT ⊢
  nlinarith [mul_nonneg (hD true true) (hK true true), mul_nonneg (hD true false) (hK true false),
    mul_nonneg (hD false true) (hK false true), mul_nonneg (hD false false) (hK false false)]

/-- G8 with G7(b) closed by the G5 marginal identities: no hypotheses beyond `0 < κ < 1`, `r₂ > 0`. -/
theorem p1Avg_farTerm_le' {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hr2 : 0 < nrm p2) :
    p1Avg (nrm p2) (fun p1 => farTerm κ c t p1 p2 p3) ≤
      ∑ a : Bool, ∑ b : Bool,
        (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) :=
  p1Avg_farTerm_le c t p2 p3 hκ hκ1 hr2 fun p1 x _ _ _ _ => pBad23_le_Qf_mul_Jg' κ c t p1 p2 p3 x

/-! ## Measurability in the configuration -/

/-- `F x (f x) (g x)` is measurable for measurable counts `f`, `g`. -/
theorem measurable_nat2_param {X : Type*} [MeasurableSpace X] {F : X → ℕ → ℕ → ℝ}
    (hF : ∀ n m, Measurable fun x => F x n m) {f g : X → ℕ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => F x (f x) (g x) := by
  have h : Measurable fun z : X × (ℕ × ℕ) => F z.1 z.2.1 z.2.2 :=
    measurable_from_prod_countable_left fun nm => hF nm.1 nm.2
  exact h.comp (measurable_id.prodMk (hf.prodMk hg))

/-- `J(n₂, n₃)` is measurable in `(p₂, p₃)`. -/
theorem measurable_Jg_param (κ c t : ℝ) (n2 n3 : ℕ) :
    Measurable fun P : Pt × Pt => Jg κ c t P.1 P.2 n2 n3 := by
  have h1 : Continuous fun P : Pt × Pt => P.1 := continuous_fst
  have h2 : Continuous fun P : Pt × Pt => P.2 := continuous_snd
  refine measurable_atomProb_param (X := Pt × Pt)
    (fun P => ![cdisk P.1 (wR κ c t (nrm P.1) (nrm P.2)), cdisk P.2 (wR κ c t (nrm P.2) (nrm P.2))])
    (fun P => cdisk (0, 0) (nrm P.2)) (fun _ N => 3 ≤ N 0 + n2 ∧ 3 ≤ N 1 + n3) ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact measurableSet_mem_wdisk κ c t continuous_snd (h1.comp continuous_fst)
        (h2.comp continuous_fst)
    · exact measurableSet_mem_wdisk κ c t continuous_snd (h2.comp continuous_fst)
        (h2.comp continuous_fst)
  · exact measurableSet_mem_Odisk continuous_snd (h2.comp continuous_fst)
  · intro N; exact MeasurableSet.const _

/-- The Möbius coefficients of a measurable family `J` at measurable counts. -/
theorem measurable_mob_param {X : Type*} [MeasurableSpace X] {J : X → ℕ → ℕ → ℝ}
    (hJ : ∀ n m, Measurable fun x => J x n m) {f g : X → ℕ} (hf : Measurable f)
    (hg : Measurable g) (a b : Bool) : Measurable fun x => mob (J x) (f x) (g x) a b := by
  refine measurable_nat2_param (F := fun x n m => mob (J x) n m a b) (fun n m => ?_) hf hg
  cases a <;> cases b <;> simp only [mob]
  · exact hJ n m
  · exact (hJ n (m + 1)).sub (hJ n m)
  · exact (hJ (n + 1) m).sub (hJ n m)
  · exact (((hJ (n + 1) (m + 1)).sub (hJ (n + 1) m)).sub (hJ n (m + 1))).add (hJ n m)

theorem measurable_k2c_param (κ c t : ℝ) : Measurable fun P : Pt × Pt => k2c κ c t P.1 P.2 := by
  have h := measurable_known_list (X := Pt × Pt) [fun _ => (0, 0), fun P => P.2]
    (fun P => cdisk P.1 (wR κ c t (nrm P.1) (nrm P.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const continuous_fst continuous_snd
      · exact measurableSet_mem_wdisk κ c t continuous_snd continuous_fst continuous_snd)
  exact h

theorem measurable_k3c_param (κ c t : ℝ) : Measurable fun P : Pt × Pt => k3c κ c t P.1 P.2 := by
  have h := measurable_known_list (X := Pt × Pt) [fun _ => (0, 0), fun P => P.1]
    (fun P => cdisk P.2 (wR κ c t (nrm P.2) (nrm P.2))) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact measurableSet_mem_wdisk κ c t continuous_const continuous_snd continuous_snd
      · exact measurableSet_mem_wdisk κ c t continuous_fst continuous_snd continuous_snd)
  exact h

/-- The configuration `(p₂, p₃)` of the cell coordinates `q = (r₃, s, φ)`. -/
def cfg (q : ℝ × ℝ × ℝ) : Pt × Pt := (pt2 q.1 q.2.1 q.2.2, pt3 q.1)

theorem continuous_cfg : Continuous cfg := continuous_pt2.prodMk continuous_pt3

/-- `G` at the cell coordinates. -/
def GmQ (κ c t : ℝ) (q : ℝ × ℝ × ℝ) : ℝ := Gmain κ c t (cfg q).1 (cfg q).2

/-- `v_ab(00) = Δ_X` at the cell coordinates. -/
def DltQ (κ c t : ℝ) (q : ℝ × ℝ × ℝ) (a b : Bool) : ℝ := Dlt κ c t (cfg q).1 (cfg q).2 a b

/-- `Ē v_ab` at the cell coordinates. -/
def EvQ (κ c t : ℝ) (q : ℝ × ℝ × ℝ) (a b : Bool) : ℝ := Ev κ c t (cfg q).1 (cfg q).2 a b

theorem measurable_DltQ (κ c t : ℝ) (a b : Bool) : Measurable fun q => DltQ κ c t q a b := by
  have hc := continuous_cfg.measurable
  have h := measurable_mob_param (X := Pt × Pt) (J := fun P n m => Jg κ c t P.1 P.2 n m)
    (fun n m => measurable_Jg_param κ c t n m) (measurable_k2c_param κ c t)
    (measurable_k3c_param κ c t) a b
  exact h.comp hc

theorem measurable_EvQ (κ c t : ℝ) (a b : Bool) : Measurable fun q => EvQ κ c t q a b := by
  have hc : Continuous fun z : (ℝ × ℝ × ℝ) × Pt => cfg z.1 := continuous_cfg.comp continuous_fst
  have hb2 : Measurable fun z : (ℝ × ℝ × ℝ) × Pt =>
      bit (gdisk κ c t (nrm (cfg z.1).2) (cfg z.1).1) z.2 := by
    have := measurable_known_list (X := (ℝ × ℝ × ℝ) × Pt) [fun z => z.2]
      (fun z => cdisk (cfg z.1).1 (wR κ c t (nrm (cfg z.1).1) (nrm (cfg z.1).2))) (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl
        exact measurableSet_mem_wdisk κ c t continuous_snd (continuous_fst.comp hc)
          (continuous_snd.comp hc))
    exact this
  have hb3 : Measurable fun z : (ℝ × ℝ × ℝ) × Pt =>
      bit (gdisk κ c t (nrm (cfg z.1).2) (cfg z.1).2) z.2 := by
    have := measurable_known_list (X := (ℝ × ℝ × ℝ) × Pt) [fun z => z.2]
      (fun z => cdisk (cfg z.1).2 (wR κ c t (nrm (cfg z.1).2) (nrm (cfg z.1).2))) (by
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl
        exact measurableSet_mem_wdisk κ c t continuous_snd (continuous_snd.comp hc)
          (continuous_snd.comp hc))
    exact this
  have hk2 : Measurable fun z : (ℝ × ℝ × ℝ) × Pt => k2c κ c t (cfg z.1).1 (cfg z.1).2 :=
    (measurable_k2c_param κ c t).comp hc.measurable
  have hk3 : Measurable fun z : (ℝ × ℝ × ℝ) × Pt => k3c κ c t (cfg z.1).1 (cfg z.1).2 :=
    (measurable_k3c_param κ c t).comp hc.measurable
  have hv := measurable_mob_param (X := (ℝ × ℝ × ℝ) × Pt)
    (J := fun z n m => Jg κ c t (cfg z.1).1 (cfg z.1).2 n m)
    (fun n m => (measurable_Jg_param κ c t n m).comp hc.measurable) (hk2.add hb2) (hk3.add hb3)
    a b
  exact measurable_p1Avg_param (r := fun q => nrm (cfg q).1)
    ((continuous_nrm.comp (continuous_fst.comp continuous_cfg)).measurable) hv

theorem abs_DltQ_le (κ c t : ℝ) (q : ℝ × ℝ × ℝ) (a b : Bool) : |DltQ κ c t q a b| ≤ 4 :=
  abs_Dlt_le κ c t _ _ a b

theorem abs_EvQ_le (κ c t : ℝ) (q : ℝ × ℝ × ℝ) (a b : Bool) : |EvQ κ c t q a b| ≤ 4 :=
  abs_p1Avg_le (by norm_num) fun p1 _ => abs_vab_le κ c t _ _ _ _ a b

/-- `ρ G = mainPart` at every point (both vanish off the support of `ρ`). -/
theorem rho_mul_GmQ (κ c t : ℝ) (q : ℝ × ℝ × ℝ) :
    rho q.1 q.2.1 q.2.2 * GmQ κ c t q = mainPart κ c t q := by
  unfold mainPart GmQ cfg
  by_cases h : 0 < q.2.1 ∧ q.2.1 < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < Real.pi
  · rw [← p1Avg_pE23_eq_Gmain, nrm_pt2 h.2.1.le]
  · rw [rho_eq_zero_of_not h, zero_mul, zero_mul]

theorem integrable_rho_mul_bdd {f : ℝ × ℝ × ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ q, |f q| ≤ M) : Integrable fun q => rho q.1 q.2.1 q.2.2 * f q := by
  refine Integrable.mono' (integrable_rho.const_mul M)
    (measurable_rho.mul hf).aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rho_nonneg _ _ _), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hb q) (rho_nonneg _ _ _)

theorem integrable_rho_DltQ (κ c t : ℝ) (a b : Bool) :
    Integrable fun q => rho q.1 q.2.1 q.2.2 * DltQ κ c t q a b :=
  integrable_rho_mul_bdd (measurable_DltQ κ c t a b) fun q => abs_DltQ_le κ c t q a b

theorem integrable_rho_EvQ (κ c t : ℝ) (a b : Bool) :
    Integrable fun q => rho q.1 q.2.1 q.2.2 * EvQ κ c t q a b :=
  integrable_rho_mul_bdd (measurable_EvQ κ c t a b) fun q => abs_EvQ_le κ c t q a b

theorem integrable_rho_GmQ (κ c t : ℝ) :
    Integrable fun q => rho q.1 q.2.1 q.2.2 * GmQ κ c t q := by
  simp_rw [rho_mul_GmQ]
  exact integrable_mainPart κ c t

end Gap2

end

end TSPConstantL2
