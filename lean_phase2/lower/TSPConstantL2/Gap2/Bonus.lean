/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Monotone

/-!
# G10: bonus decomposition (Lemma 3.8 of the proof note, DESIGN Lemma 8), and the main term

* `p1Avg_mul_J_eq`: for any `J`, any integrable weight `e` on `D₁` and measurable `B₂, B₃`,
  `E_{p₁}[e(p₁) J(n₂ + i₂(p₁), n₃ + i₃(p₁))] = ∑_{ab} mob J n₂ n₃ a b · E_{p₁}[e 1{p₁ ∈ X_ab}]`
  (from `J(00, i) = Δ_all + i₂Δ_{B₂} + i₃Δ_{B₃} + i₂i₃Δ_{B₂₃}`).
* `p1Avg_PE1_mul_J_eq` (**G10**): `E_{p₁}[P(E₁|F) J(00, i(p₁))] = ∑_X Δ_X Ψ_X`, with
  `Δ_X = Dlt … a b ≥ 0` (`Dlt_nonneg`) and `Ψ_X = Psi … a b ≥ 0` (`Psi_nonneg`).
* `p1Avg_pE123_ge`: with the Harris step `P(E₁E₂E₃|F) ≥ P(E₁|F) J(00, i(p₁))` (G7(c) with the
  marginal identities of G5) as hypothesis, `E_{p₁}[P(E₁E₂E₃|F)] ≥ ∑_X Δ_X Ψ_X`.
* Main term: `pE23_eq_Jg` (`P(E₂E₃|F) = J(00, i(p₁))`) and `p1Avg_pE23_eq_Gmain`
  (`E_{p₁}[P(E₂E₃|F)] = G`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-! ## Helpers: measurability and integrability -/

theorem measurable_nat2 {X : Type*} [MeasurableSpace X] (F : ℕ → ℕ → ℝ) {f g : X → ℕ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => F (f x) (g x) :=
  (measurable_of_countable (fun z : ℕ × ℕ => F z.1 z.2)).comp (hf.prodMk hg)

theorem integrableOn_of_bdd {s : Set Pt} (hs : volume s ≠ ∞) {f : Pt → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ p, |f p| ≤ C) : IntegrableOn f s :=
  Measure.integrableOn_of_bounded hs hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hC p)

theorem atomProb_congr {m : ℕ} {S : Fin m → Set Pt} {O : Set Pt} {E E' : (Fin m → ℕ) → Prop}
    (h : ∀ N, E N ↔ E' N) : atomProb S O E = atomProb S O E' := by
  have : E = E' := funext fun N => propext (h N)
  rw [this]

theorem abs_vab_le (κ c t : ℝ) (p2 p3 : Pt) (i2 i3 : ℕ) (a b : Bool) :
    |vab κ c t p2 p3 i2 i3 a b| ≤ 4 :=
  abs_mob_le (Jg_nonneg κ c t p2 p3) (Jg_le_one κ c t p2 p3) _ _ a b

theorem abs_Dlt_le (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : |Dlt κ c t p2 p3 a b| ≤ 4 :=
  abs_vab_le κ c t p2 p3 0 0 a b

theorem vab_nonneg (κ c t : ℝ) (p2 p3 : Pt) (i2 i3 : ℕ) (a b : Bool) :
    0 ≤ vab κ c t p2 p3 i2 i3 a b := mob_Jg_nonneg κ c t p2 p3 _ _ a b

/-- `Δ_X ≥ 0` (Lemma 3.5(d)). -/
theorem Dlt_nonneg (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : 0 ≤ Dlt κ c t p2 p3 a b :=
  vab_nonneg κ c t p2 p3 0 0 a b

theorem measurable_PE1 (κ c t : ℝ) (p2 p3 : Pt) : Measurable fun p1 => PE1 κ c t p1 p2 p3 := by
  have h1 : Measurable fun p1 : Pt => known [(0, 0), p2, p3] (gdisk κ c t (nrm p3) p1) :=
    measurable_known_param [(0, 0), p2, p3] (fun p1 => gdisk κ c t (nrm p3) p1)
      fun q _ => measurableSet_mem_gdisk κ c t (nrm p3) q
  have h2 := measurable_Ax κ c t p3
  show Measurable ((fun z : ℕ × ℝ => Sf z.1 z.2) ∘
    fun p1 => (known [(0, 0), p2, p3] (gdisk κ c t (nrm p3) p1), Ax κ c t p3 p1))
  exact measurable_Sf_uncurry.comp (h1.prodMk h2)

theorem PE1_nonneg (κ c t : ℝ) (p1 p2 p3 : Pt) : 0 ≤ PE1 κ c t p1 p2 p3 := Sf_nonneg _ _

theorem abs_PE1_le (κ c t : ℝ) (p1 p2 p3 : Pt) : |PE1 κ c t p1 p2 p3| ≤ 1 := by
  have h0 := PE1_nonneg κ c t p1 p2 p3
  have h1 : PE1 κ c t p1 p2 p3 ≤ 1 := Sf_le_one _ _
  exact abs_le.2 ⟨by linarith, h1⟩

theorem patInd_nonneg (B2 B3 : Set Pt) (a b : Bool) (p : Pt) : 0 ≤ patInd B2 B3 a b p :=
  indicator_nonneg (fun _ _ => zero_le_one) p

theorem patInd_le_one (B2 B3 : Set Pt) (a b : Bool) (p : Pt) : patInd B2 B3 a b p ≤ 1 := by
  unfold patInd; by_cases h : p ∈ patSet B2 B3 a b <;> simp [h]

theorem p1Avg_nonneg_of_bonus {r2 : ℝ} {h : Pt → ℝ} (hh : ∀ p, 0 ≤ h p) : 0 ≤ p1Avg r2 h :=
  mul_nonneg (inv_nonneg.2 (by positivity))
    (setIntegral_nonneg (measurableSet_lt continuous_nrm.measurable measurable_const)
      fun p _ => hh p)

/-- `Ψ_X ≥ 0`. -/
theorem Psi_nonneg (κ c t : ℝ) (p2 p3 : Pt) (a b : Bool) : 0 ≤ Psi κ c t p2 p3 a b :=
  p1Avg_nonneg_of_bonus fun p => mul_nonneg (PE1_nonneg κ c t p p2 p3) (patInd_nonneg _ _ a b p)

/-! ## The decomposition -/

/-- **Möbius decomposition of a `p₁` average.** -/
theorem p1Avg_mul_J_eq (J : ℕ → ℕ → ℝ) (n2 n3 : ℕ) (r2 : ℝ) (e : Pt → ℝ) {B2 B3 : Set Pt}
    (hB2 : MeasurableSet B2) (hB3 : MeasurableSet B3) (he : IntegrableOn e {q | nrm q < r2}) :
    p1Avg r2 (fun p1 => e p1 * J (n2 + bit B2 p1) (n3 + bit B3 p1)) =
      ∑ a : Bool, ∑ b : Bool,
        mob J n2 n3 a b * p1Avg r2 (fun p1 => e p1 * patInd B2 B3 a b p1) := by
  have hpt : ∀ p1, e p1 * J (n2 + bit B2 p1) (n3 + bit B3 p1) =
      ∑ a : Bool, ∑ b : Bool, mob J n2 n3 a b * (e p1 * patInd B2 B3 a b p1) := by
    intro p1
    rw [eq_sum_mob_bit J n2 n3 B2 B3 p1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hint : ∀ a b, IntegrableOn (fun p1 => e p1 * patInd B2 B3 a b p1) {q | nrm q < r2} := by
    intro a b
    have he' : (fun p1 => e p1 * patInd B2 B3 a b p1) = (patSet B2 B3 a b).indicator e := by
      funext p1
      by_cases h : p1 ∈ patSet B2 B3 a b <;> simp [patInd, h]
    rw [he']
    exact he.indicator (measurableSet_patSet hB2 hB3 a b)
  simp_rw [hpt]
  unfold p1Avg
  simp only []
  rw [integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => (hint a b).const_mul (mob J n2 n3 a b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hint a b).const_mul (mob J n2 n3 a b), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  ring

/-- **G10 (Lemma 3.8).** `E_{p₁}[P(E₁ | F) J(00, i(p₁))] = ∑_X Δ_X Ψ_X`. -/
theorem p1Avg_PE1_mul_J_eq (κ c t : ℝ) (p2 p3 : Pt) :
    p1Avg (nrm p2) (fun p1 => PE1 κ c t p1 p2 p3 *
        Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p1)
          (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1)) =
      ∑ a : Bool, ∑ b : Bool, Dlt κ c t p2 p3 a b * Psi κ c t p2 p3 a b :=
  p1Avg_mul_J_eq _ _ _ _ _ (measurableSet_gdisk _ _ _ _ _) (measurableSet_gdisk _ _ _ _ _)
    (integrableOn_of_bdd (volume_D1d_ne_top p2) (measurable_PE1 κ c t p2 p3)
      (abs_PE1_le κ c t · p2 p3))

theorem measurable_J_bits (κ c t : ℝ) (p2 p3 : Pt) :
    Measurable fun p1 => Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p1)
      (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1) :=
  measurable_nat2 (fun n2 n3 => Jg κ c t p2 p3 (k2c κ c t p2 p3 + n2) (k3c κ c t p2 p3 + n3))
    (measurable_bit (measurableSet_gdisk _ _ _ _ _)) (measurable_bit (measurableSet_gdisk _ _ _ _ _))

/-- **G10 with the Harris step.** If `P(E₁E₂E₃|F) ≥ P(E₁|F) J(00, i(p₁))` for `p₁ ∈ D₁` (G7(c)
with the marginal identities of G5) and `p₁ ↦ P(E₁E₂E₃|F)` is integrable on `D₁`, then
`E_{p₁}[P(E₁E₂E₃|F)] ≥ ∑_X Δ_X Ψ_X`. -/
theorem p1Avg_pE123_ge (κ c t : ℝ) (p2 p3 : Pt)
    (hE : ∀ p1, nrm p1 < nrm p2 → PE1 κ c t p1 p2 p3 *
        Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p1)
          (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1) ≤ pE123 κ c t p1 p2 p3)
    (hint : IntegrableOn (fun p1 => pE123 κ c t p1 p2 p3) (D1d p2)) :
    ∑ a : Bool, ∑ b : Bool, Dlt κ c t p2 p3 a b * Psi κ c t p2 p3 a b ≤
      p1Avg (nrm p2) (fun p1 => pE123 κ c t p1 p2 p3) := by
  rw [← p1Avg_PE1_mul_J_eq]
  unfold p1Avg
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
  refine setIntegral_mono_on ?_ hint (measurableSet_D1d p2) fun p1 hp1 => hE p1 hp1
  refine integrableOn_of_bdd (volume_D1d_ne_top p2)
    ((measurable_PE1 κ c t p2 p3).mul (measurable_J_bits κ c t p2 p3)) (C := 1) fun p => ?_
  rw [abs_mul]
  have h1 := abs_PE1_le κ c t p p2 p3
  have h2 : |Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p)
      (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p)| ≤ 1 :=
    abs_le.2 ⟨by linarith [Jg_nonneg κ c t p2 p3 (k2c κ c t p2 p3 +
      bit (gdisk κ c t (nrm p3) p2) p) (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p)],
      Jg_le_one _ _ _ _ _ _ _⟩
  nlinarith [abs_nonneg (PE1 κ c t p p2 p3)]

/-! ## The main term -/

/-- `P(E₂E₃ | F) = J(00, i(p₁))`: the known counts of `B₂`, `B₃` are `k₂' + i₂`, `k₃' + i₃`. -/
theorem pE23_eq_Jg (κ c t : ℝ) (p1 p2 p3 : Pt) :
    pE23 κ c t p1 p2 p3 =
      Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) p1)
        (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) p1) := by
  show atomProb ![gdisk κ c t (nrm p3) p2, gdisk κ c t (nrm p3) p3] (Od p3)
      (fun N => 3 ≤ N 0 + known [(0, 0), p1, p3] (gdisk κ c t (nrm p3) p2) ∧
        3 ≤ N 1 + known [(0, 0), p1, p2] (gdisk κ c t (nrm p3) p3)) = _
  unfold Jg k2c k3c
  refine atomProb_congr fun N => ?_
  rw [known_three, known_three, known_two, known_two]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- `E_{p₁}[P(E₂E₃ | F)] = G`. -/
theorem p1Avg_pE23_eq_Gmain (κ c t : ℝ) (p2 p3 : Pt) :
    p1Avg (nrm p2) (fun p1 => pE23 κ c t p1 p2 p3) = Gmain κ c t p2 p3 := by
  simp_rw [pE23_eq_Jg]
  rfl

end Gap2

end

end TSPConstantL2
