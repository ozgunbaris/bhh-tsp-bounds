/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.Pathwise
import TSPConstantL2.Gap2Prob.Integrable

/-!
# The term theorem of the gap term from the limit statements G3 and G4

Theorem 3.10 of the proof note in the form of `le_liminf_gapSum2` (`Terms.lean`), with the two
limit statements as hypotheses:

* `G3Stmt κ c t C`: the lower limit of the mean per point `Pn2` of the main and bonus parts of the
  cell `C` is at least `(1/2) (∫_C mainPart + ∫_C bonusPart)` (Lemma 3.3: three nearest points
  with positions);
* `G4Stmt κ c t C`: the upper limit of the mean per point `Qn2` of the far part is at most
  `∫_C farPart` (Lemma 3.3, last identity: four marked points).

`le_liminf_gapSum2_of` proves the conclusion of `le_liminf_gapSum2` from `G3Stmt` and `G4Stmt` for
the measurable cells and the levels of the data. The steps are those of the phase-1 proof
(`Terms/Gap.lean`): the cells of a level, which are pairwise disjoint up to null sets, are made
pairwise disjoint (`dCell`) without changing `cellVal` (`cellVal_congr_ae`); the weight of a cell
is `t_j - t_{j-1}` when its bound is positive and `0` otherwise; the finite-`n` inequality is
`perPoint_ineq2` (from G1 and G2, `pathwise`); the limit step is `WP_T6.le_liminf_of_parts`; and
`cellVal = (1/2)(∫ main + ∫ bonus - ∫ far)` (`cellVal_eq_parts`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

/-! ## The means per point and the limit statements -/

/-- The mean per point of the main and bonus parts of the cell `C` at level `t`. -/
def Pn2 (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (n : ℕ) : ℝ≥0∞ :=
  (∫⁻ x, ∑ τ : Tuple 3 n, ENNReal.ofReal (Pval κ c t C (Dn x) τ) ∂torPi n) / n

/-- The mean per point of the far part of the cell `C` at level `t`. -/
def Qn2 (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (n : ℕ) : ℝ≥0∞ :=
  (∫⁻ x, ∑ τ : Tuple 3 n, ENNReal.ofReal (Qval κ c t C (Dn x) τ) ∂torPi n) / n

/-- **G3** (statement): the lower limit of the main and bonus parts. -/
def G3Stmt (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) : Prop :=
  ENNReal.ofReal ((1 / 2) * ((∫ q in C, mainPart κ c t q) + ∫ q in C, bonusPart κ c t q)) ≤
    liminf (fun n => Pn2 κ c t C n) atTop

/-- **G4** (statement): the upper limit of the far part. -/
def G4Stmt (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) : Prop :=
  limsup (fun n => Qn2 κ c t C n) atTop ≤ ENNReal.ofReal (∫ q in C, farPart κ c t q)

/-! ## The finite-`n` inequality in `ℝ≥0∞` -/

theorem sum_ofReal_mul {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    ∑ i, ENNReal.ofReal (a i) * ENNReal.ofReal (b i) = ENNReal.ofReal (∑ i, a i * b i) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha i) (hb i)]
  exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_mul (ha i)).symm

theorem ennreal_step {ι T : Type*} [Fintype ι] [Fintype T] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (P Q : ι → T → ℝ) (hP : ∀ i τ, 0 ≤ P i τ) (hQ : ∀ i τ, 0 ≤ Q i τ) (A : ℝ)
    (h : ∑ i, w i * ∑ τ, P i τ ≤ A + ∑ i, w i / 2 * ∑ τ, Q i τ) :
    ∑ i, ENNReal.ofReal (w i) * ∑ τ, ENNReal.ofReal (P i τ) ≤
      ENNReal.ofReal A + ∑ i, ENNReal.ofReal (w i / 2) * ∑ τ, ENNReal.ofReal (Q i τ) := by
  have eP : ∀ i, ∑ τ, ENNReal.ofReal (P i τ) = ENNReal.ofReal (∑ τ, P i τ) := fun i =>
    (ENNReal.ofReal_sum_of_nonneg fun τ _ => hP i τ).symm
  have eQ : ∀ i, ∑ τ, ENNReal.ofReal (Q i τ) = ENNReal.ofReal (∑ τ, Q i τ) := fun i =>
    (ENNReal.ofReal_sum_of_nonneg fun τ _ => hQ i τ).symm
  simp only [eP, eQ]
  rw [sum_ofReal_mul w _ hw fun i => Finset.sum_nonneg fun τ _ => hP i τ,
    sum_ofReal_mul (fun i => w i / 2) _ (fun i => by linarith [hw i])
      fun i => Finset.sum_nonneg fun τ _ => hQ i τ]
  exact (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le

theorem measurable_sum_Pval (κ c t : ℝ) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) (n : ℕ) :
    Measurable fun x : Fin n → Tor =>
      ∑ τ : Tuple 3 n, ENNReal.ofReal (Pval κ c t C (Dn x) τ) :=
  Finset.measurable_sum _ fun τ _ =>
    ENNReal.measurable_ofReal.comp ((measurable_Pval κ c t hC τ).comp measurable_Dn)

theorem measurable_sum_Qval (κ c t : ℝ) {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) (n : ℕ) :
    Measurable fun x : Fin n → Tor =>
      ∑ τ : Tuple 3 n, ENNReal.ofReal (Qval κ c t C (Dn x) τ) :=
  Finset.measurable_sum _ fun τ _ =>
    ENNReal.measurable_ofReal.comp ((measurable_Qval κ c t hC τ).comp measurable_Dn)

/-- **The finite-`n` form of Theorem 3.10** before the limit: for weights in `[0, t_j - t_{j-1}]`
and pairwise disjoint measurable cells at each level,
`∑ w P_n(C) ≤ (1/2) E_n[A] + ∑ (w/2) Q_n(C)` per point. -/
theorem perPoint_ineq2 (κ c : ℝ) {n : ℕ} (hn : 3 ≤ n) {nlev : ℕ} (ξ : Fin nlev → ℝ)
    (hξ0 : ∀ j, 0 < ξ j) (hξ : StrictMono ξ) {E : Fin nlev → Type*} [∀ j, Fintype (E j)]
    (box : ∀ j, E j → Set (ℝ × ℝ × ℝ)) (hbox : ∀ j e, MeasurableSet (box j e))
    (hdisj : ∀ j, Pairwise (Function.onFun Disjoint (box j)))
    (w : ∀ j, E j → ℝ) (hw0 : ∀ j e, 0 ≤ w j e) (hwΔ : ∀ j e, w j e ≤ WP_T6.dξ ξ j) :
    ∑ i : (Σ j, E j), ENNReal.ofReal (w i.1 i.2) * Pn2 κ c (ξ i.1) (box i.1 i.2) n ≤
      perPoint n (fun x => (1 / 2) * gapSum κ c (Dn x)) +
        ∑ i : (Σ j, E j), ENNReal.ofReal (w i.1 i.2 / 2) * Qn2 κ c (ξ i.1) (box i.1 i.2) n := by
  have hdiv : ∀ a b : ℝ≥0∞, a / b = a * b⁻¹ := fun a b => div_eq_mul_inv a b
  have hassoc : ∀ a b d : ℝ≥0∞, a * (b * d) = a * b * d := fun a b d => (mul_assoc a b d).symm
  simp only [Pn2, Qn2, perPoint, hdiv, hassoc, ← Finset.sum_mul, ← add_mul]
  refine mul_le_mul' ?_ le_rfl
  have hmP := fun i : (Σ j, E j) => measurable_sum_Pval κ c (ξ i.1) (hbox i.1 i.2) n
  have hmQ := fun i : (Σ j, E j) => measurable_sum_Qval κ c (ξ i.1) (hbox i.1 i.2) n
  have hL : ∑ i : (Σ j, E j), ENNReal.ofReal (w i.1 i.2) *
      ∫⁻ x, ∑ τ : Tuple 3 n, ENNReal.ofReal (Pval κ c (ξ i.1) (box i.1 i.2) (Dn x) τ) ∂torPi n =
      ∫⁻ x, ∑ i : (Σ j, E j), ENNReal.ofReal (w i.1 i.2) *
        ∑ τ : Tuple 3 n, ENNReal.ofReal (Pval κ c (ξ i.1) (box i.1 i.2) (Dn x) τ) ∂torPi n := by
    rw [lintegral_finsetSum _ fun i _ => (hmP i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => (lintegral_const_mul _ (hmP i)).symm
  have hR : ∫⁻ x, ENNReal.ofReal ((1 / 2) * gapSum κ c (Dn x)) ∂torPi n +
      ∑ i : (Σ j, E j), ENNReal.ofReal (w i.1 i.2 / 2) *
        ∫⁻ x, ∑ τ : Tuple 3 n, ENNReal.ofReal (Qval κ c (ξ i.1) (box i.1 i.2) (Dn x) τ)
          ∂torPi n =
      ∫⁻ x, ENNReal.ofReal ((1 / 2) * gapSum κ c (Dn x)) +
        ∑ i : (Σ j, E j), ENNReal.ofReal (w i.1 i.2 / 2) *
          ∑ τ : Tuple 3 n, ENNReal.ofReal (Qval κ c (ξ i.1) (box i.1 i.2) (Dn x) τ)
            ∂torPi n := by
    have hmA : Measurable fun x : Fin n → Tor =>
        ENNReal.ofReal ((1 / 2) * gapSum κ c (Dn x)) :=
      ENNReal.measurable_ofReal.comp ((measurable_gapSum_Dn κ c).const_mul _)
    rw [lintegral_add_left hmA]
    congr 1
    rw [lintegral_finsetSum _ fun i _ => (hmQ i).const_mul _]
    exact Finset.sum_congr rfl fun i _ => (lintegral_const_mul _ (hmQ i)).symm
  rw [hL, hR]
  refine lintegral_mono fun x => ?_
  refine ennreal_step (fun i : (Σ j, E j) => w i.1 i.2) (fun i => hw0 i.1 i.2)
    (fun i τ => Pval κ c (ξ i.1) (box i.1 i.2) (Dn x) τ)
    (fun i τ => Qval κ c (ξ i.1) (box i.1 i.2) (Dn x) τ)
    (fun i τ => Pval_nonneg _ _ _ _ _ τ) (fun i τ => Qval_nonneg _ _ _ _ _ τ) _ ?_
  have hpt := pathwise κ c hn (Dn x) ξ hξ0 hξ box hdisj w hw0 hwΔ
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  exact hpt

/-! ## Disjoint cells with the same values -/

/-- The cell `e` minus the cells before it. -/
def dCell {β : Type*} {m : ℕ} (f : Fin m → Set β) (e : Fin m) : Set β :=
  f e \ ⋃ (e' : Fin m) (_ : e' < e), f e'

theorem measurableSet_dCell {β : Type*} [MeasurableSpace β] {m : ℕ} {f : Fin m → Set β}
    (hf : ∀ e, MeasurableSet (f e)) (e : Fin m) : MeasurableSet (dCell f e) :=
  (hf e).diff (MeasurableSet.iUnion fun e' => MeasurableSet.iUnion fun _ => hf e')

theorem dCell_subset {β : Type*} {m : ℕ} (f : Fin m → Set β) (e : Fin m) : dCell f e ⊆ f e :=
  sdiff_subset

theorem pairwise_disjoint_dCell {β : Type*} {m : ℕ} (f : Fin m → Set β) :
    Pairwise (Function.onFun Disjoint (dCell f)) := by
  intro e e' hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact Set.disjoint_left.mpr fun q hq hq' =>
      hq'.2 (mem_iUnion₂.mpr ⟨e, h, dCell_subset f e hq⟩)
  · exact Set.disjoint_left.mpr fun q hq hq' =>
      hq.2 (mem_iUnion₂.mpr ⟨e', h, dCell_subset f e' hq'⟩)

theorem dCell_ae_eq {β : Type*} [MeasurableSpace β] {μ : Measure β} {m : ℕ} {f : Fin m → Set β}
    (h : ∀ e e', e' < e → μ (f e ∩ f e') = 0) (e : Fin m) : dCell f e =ᵐ[μ] f e := by
  refine sdiff_ae_eq_self.mpr ?_
  rw [inter_iUnion₂]
  exact measure_iUnion_null fun e' => measure_iUnion_null fun he' => h e e' he'

/-! ## The term theorem from G3 and G4 -/

variable {κ c : ℝ}

/-- The disjoint cells of a level of the data. -/
def cellD (cA : GapData2 κ c) (j : Fin cA.nlev) : Fin (cA.cells j).length → Set (ℝ × ℝ × ℝ) :=
  dCell fun e => ((cA.cells j)[e.1]).C

theorem measurableSet_cellD (cA : GapData2 κ c) (j : Fin cA.nlev)
    (e : Fin (cA.cells j).length) : MeasurableSet (cellD cA j e) :=
  measurableSet_dCell (fun e => ((cA.cells j)[e.1]).meas) e

theorem cellD_ae_eq (cA : GapData2 κ c) (j : Fin cA.nlev) (e : Fin (cA.cells j).length) :
    cellD cA j e =ᵐ[volume] ((cA.cells j)[e.1]).C := by
  refine dCell_ae_eq (fun e e' he' => ?_) e
  have hp := List.pairwise_iff_getElem.mp (cA.disj j) e'.1 e.1 e'.isLt e.isLt he'
  have h : AEDisjoint volume ((cA.cells j)[e'.1]).C ((cA.cells j)[e.1]).C := hp
  rw [inter_comm]
  exact h

/-- The weight of a cell: `t_j - t_{j-1}` when its bound is positive, `0` otherwise. -/
def wD (cA : GapData2 κ c) (j : Fin cA.nlev) (e : Fin (cA.cells j).length) : ℝ :=
  if 0 < ((cA.cells j)[e.1]).L then WP_T6.dξ cA.t j else 0

theorem wD_nonneg (cA : GapData2 κ c) (j : Fin cA.nlev) (e : Fin (cA.cells j).length) :
    0 ≤ wD cA j e := by
  unfold wD
  split_ifs
  · exact (WP_T6.dξ_pos cA.t_pos cA.t_mono j).le
  · exact le_rfl

theorem wD_le (cA : GapData2 κ c) (j : Fin cA.nlev) (e : Fin (cA.cells j).length) :
    wD cA j e ≤ WP_T6.dξ cA.t j := by
  unfold wD
  split_ifs
  · exact le_rfl
  · exact (WP_T6.dξ_pos cA.t_pos cA.t_mono j).le

theorem farPart_nonneg (κ c t : ℝ) (q : ℝ × ℝ × ℝ) : 0 ≤ farPart κ c t q := by
  unfold farPart p1Avg
  refine mul_nonneg (rho_nonneg _ _ _) (mul_nonneg (inv_nonneg.mpr ?_) ?_)
  · exact mul_nonneg Real.pi_pos.le (sq_nonneg _)
  · exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun p1 => farTerm_nonneg _ _ _ _ _ _)

/-- The value of the data is at most the weighted sum of the cell values of the disjoint cells. -/
theorem value_le (hκ : 0 < κ) (hκ1 : κ < 1) (cA : GapData2 κ c) :
    cA.value ≤ ∑ i : (Σ j, Fin (cA.cells j).length), wD cA i.1 i.2 *
      ((1 / 2) * ((∫ q in cellD cA i.1 i.2, mainPart κ c (cA.t i.1) q) +
        ∫ q in cellD cA i.1 i.2, bonusPart κ c (cA.t i.1) q) -
        (∫ q in cellD cA i.1 i.2, farPart κ c (cA.t i.1) q) / 2) := by
  rw [Fintype.sum_sigma]
  unfold GapData2.value
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Fin.sum_univ_fun_getElem, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hval : (1 / 2) * ((∫ q in cellD cA j e, mainPart κ c (cA.t j) q) +
      ∫ q in cellD cA j e, bonusPart κ c (cA.t j) q) -
      (∫ q in cellD cA j e, farPart κ c (cA.t j) q) / 2 =
      cellVal κ c (cA.t j) ((cA.cells j)[e.1]).C := by
    rw [← cellVal_congr_ae κ c (cA.t j) (cellD_ae_eq cA j e), cellVal_eq_parts hκ hκ1]
    ring
  rw [hval]
  have hdξ : (cA.t j - if h : (j : ℕ) = 0 then 0 else cA.t ⟨j - 1, by omega⟩) =
      WP_T6.dξ cA.t j := rfl
  rw [hdξ]
  unfold wD
  split_ifs with hL
  · rw [max_eq_left hL.le]
    exact mul_le_mul_of_nonneg_left ((cA.cells j)[e.1]).L_le
      (WP_T6.dξ_pos cA.t_pos cA.t_mono j).le
  · rw [max_eq_right (not_lt.mp hL), mul_zero, zero_mul]

/-- **The term theorem of the gap term from G3 and G4**: the conclusion of `le_liminf_gapSum2`
holds when the limit statements hold for the measurable cells at the levels of the data. -/
theorem le_liminf_gapSum2_of (hκ : 0 < κ) (hκ1 : κ < 1) (cA : GapData2 κ c)
    (h3 : ∀ j C, MeasurableSet C → G3Stmt κ c (cA.t j) C)
    (h4 : ∀ j C, MeasurableSet C → G4Stmt κ c (cA.t j) C) :
    ENNReal.ofReal cA.value ≤
      liminf (fun n => perPoint n fun x => (1 / 2) * gapSum κ c (Dn x)) atTop := by
  refine (ENNReal.ofReal_le_ofReal (value_le hκ hκ1 cA)).trans ?_
  refine WP_T6.le_liminf_of_parts (ι := Σ j, Fin (cA.cells j).length)
    (fun n => perPoint n fun x => (1 / 2) * gapSum κ c (Dn x)) (fun i => wD cA i.1 i.2)
    (fun i => (1 / 2) * ((∫ q in cellD cA i.1 i.2, mainPart κ c (cA.t i.1) q) +
      ∫ q in cellD cA i.1 i.2, bonusPart κ c (cA.t i.1) q))
    (fun i => ∫ q in cellD cA i.1 i.2, farPart κ c (cA.t i.1) q)
    (fun i => wD_nonneg cA i.1 i.2)
    (fun i => integral_nonneg fun q => farPart_nonneg _ _ _ q)
    (fun i => Pn2 κ c (cA.t i.1) (cellD cA i.1 i.2))
    (fun i => Qn2 κ c (cA.t i.1) (cellD cA i.1 i.2))
    (fun i => h3 i.1 _ (measurableSet_cellD cA i.1 i.2))
    (fun i => h4 i.1 _ (measurableSet_cellD cA i.1 i.2)) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact perPoint_ineq2 κ c hn cA.t cA.t_pos cA.t_mono (cellD cA) (measurableSet_cellD cA)
    (fun j => pairwise_disjoint_dCell _) (wD cA) (wD_nonneg cA) (wD_le cA)

end Gap2

end

end TSPConstantL2
