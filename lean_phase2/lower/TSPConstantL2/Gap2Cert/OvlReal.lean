/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.Subcell
import TSPConstantL2.Gap2.JgBridge
import TSPConstantL2.Overlap.Mixing
import TSPConstantL2.Overlap.Bridge
import TSPConstantL2.Overlap.Mixture
import TSPConstantL2.Overlap.Table

/-!
# O8, O9 with `Corr > 0`: the statement `FarCorr` from the overlap density

Stage S2 of `lean_lower2/PLAN.md` (Section 3.3, open item 3 of `RECORD_S2_gap.md`). The overlap
density at a far point `x` of the configuration `(p₂, p₃)` is

`corrDens x = E_{p₁}[farBd(p₁, x) - P(x bad, E₂, E₃ | F, x)]`,

the `p₁` average of the gap between the bound `farBd` of Lemma 3.6 (`Gap2/Coupling.lean`) and the
exact far integrand. The file proves

* `sum_sub_p1Avg_farTerm`: `∑_ab (Ē v_ab IQ_ab - Δ_ab K_ab) - E_{p₁} farTerm = ∫_{|x| > r₃} corrDens`
  (Fubini on `D₁ × {|x| > r₃}`), with `corrDens` integrable and `≥ 0` there;
* `farCorr_of_pieces` (Proposition O8 with the statement `FarCorr` of `Subcell.lean`): pairwise
  disjoint measurable pieces `P_k` of `{|x| > r₃}`, constants `c_k ≥ 0` with `c_k ≤ corrDens` on
  `P_k` and `a_k ≤ |P_k|` give `FarCorr κ c t p₂ p₃ (∑ c_k a_k)`;
* `corrDens_ge_gamma` (Lemmas O0, O1, O2 at one far point `x ∉ R₂ ∪ R₃`): with the exact Venn
  atom areas `σ` of `(X, B₂, B₃)` outside `O` and any `ν ≤ σ`,
  `γ_cpl + γ_ovl(ν) ≤ corrDens x` for the count state `(k₀, m₂ᵉ, m₃ᵉ)` and the means
  `(A, a₂, a₃, U)` of `x`, with the weights `P(a, i)` of `Overlap/Mixture.lean`;
* `gammaLo_le_corrDens` (Lemma O7 at one far point): the lower bound `gammaLo` of `c_state`
  (`Overlap/Mixing.lean`) under the hypotheses that a checker certifies (a box of means, shared
  areas below the atoms, bounds of the weights) is at most `corrDens x`.

Bridges between the two forms of the Poisson probabilities: `Qf_eq_Qk`, `dQf_eq_dQk`
(`Q(k, A)`), `sf_nat_eq` (tails), `Jf_eq_Jexp`, `Jg_eq_Jf` (`J` with the atom areas `a₂, a₃, U`),
`farBd_eq` (the class sum at one point), `means7Of_eq` (the seven atom means as `meansAt` of
`A, a₂, a₃, U, σ`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2.Ovl

open TSPConstantL2.Overlap

/-! ## Fubini: the far bound minus the far term is the integral of the density -/

/-- The overlap density `c_x`: the `p₁` average of `farBd - pBad23` at the far point `x`. -/
def corrDens (κ c t : ℝ) (p2 p3 x : Pt) : ℝ :=
  p1Avg (nrm p2) fun p1 => farBd κ c t p2 p3 p1 x - pBad23 κ c t p1 p2 p3 x

theorem measurable_pBad23_pair (κ c t : ℝ) (p2 p3 : Pt) :
    Measurable fun z : Pt × Pt => pBad23 κ c t z.1 p2 p3 z.2 :=
  (measurable_pBad23 κ c t).comp (f := fun z : Pt × Pt => (((z.1, p2, p3) : P3), z.2))
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

section Fubini

variable {κ c t : ℝ} {p2 p3 : Pt}

theorem integrable_pBad23_prod (hκ : 0 < κ) (hκ1 : κ < 1) :
    Integrable (fun z : Pt × Pt => pBad23 κ c t z.1 p2 p3 z.2)
      ((volume.restrict (D1d p2)).prod (volume.restrict (farSet p3))) := by
  have : IsFiniteMeasure (volume.restrict (D1d p2)) :=
    isFiniteMeasure_restrict.2 (volume_D1d_ne_top p2)
  have hfin : (volume.restrict (farSet p3)) (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)) ≠ ∞ :=
    ne_top_of_le_ne_top (volume_cdisk_ne_top (0, 0) ((1 + κ) / (1 - κ) * nrm p2))
      (Measure.restrict_apply_le (farSet p3) (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)))
  have h1 : Integrable (fun _ : Pt => (1 : ℝ)) (volume.restrict (D1d p2)) := integrable_const _
  have hind : Integrable ((cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)).indicator (1 : Pt → ℝ))
      (volume.restrict (farSet p3)) := by
    rw [integrable_indicator_iff (measurableSet_cdisk' _ _)]
    exact integrableOn_const hfin
  have hg := Integrable.mul_prod h1 hind
  refine hg.mono' (measurable_pBad23_pair κ c t p2 p3).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pBad23_nonneg κ c t _ _ _ _), one_mul]
  exact pBad23_le_indicator κ c t z.1 p2 p3 z.2 hκ hκ1

/-- `∫_{|x| > r₃} ∫_{D₁} farBd = π r₂² ∑_ab (Ē v_ab IQ_ab - Δ_ab K_ab)`. -/
theorem setIntegral_setIntegral_farBd (hκ : 0 < κ) (hκ1 : κ < 1) (hr2 : 0 < nrm p2) :
    ∫ x in farSet p3, ∫ p1 in D1d p2, farBd κ c t p2 p3 p1 x =
      (Real.pi * nrm p2 ^ 2) * ∑ a : Bool, ∑ b : Bool,
        (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) := by
  rw [integral_congr_ae (Filter.Eventually.of_forall fun x =>
    setIntegral_farBd κ c t p2 p3 hr2 x)]
  have hQ := integrableOn_Qx_cls c t p2 p3 hκ hκ1
  have hF := integrableOn_fc_dQ_cls c t p2 p3 hκ hκ1
  have hG : ∀ a b, IntegrableOn (fun x =>
      Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) * Ev κ c t p2 p3 a b -
        Dlt κ c t p2 p3 a b * (fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)))
      (cls κ c t p2 p3 a b) := fun a b =>
    ((hQ a b).mul_const _).sub ((hF a b).const_mul _)
  have hind : ∀ a b, Integrable ((cls κ c t p2 p3 a b).indicator (fun x =>
      Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) * Ev κ c t p2 p3 a b -
        Dlt κ c t p2 p3 a b * (fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x))))
      (volume.restrict (farSet p3)) := fun a b =>
    (integrable_indicator_iff (measurableSet_cls κ c t p2 p3 a b)).2
      ((hG a b).mono_measure Measure.restrict_le_self)
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    hind a b]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hind a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [setIntegral_indicator (measurableSet_cls κ c t p2 p3 a b),
    inter_eq_right.2 (cls_subset_farSet κ c t p2 p3 a b)]
  rw [integral_sub ((hQ a b).mul_const _) ((hF a b).const_mul _), integral_mul_const,
    integral_const_mul]
  unfold IQ Kc
  ring

theorem integrableOn_farBd_p1 (hκ : 0 < κ) (hκ1 : κ < 1) (x : Pt) :
    IntegrableOn (fun p1 => farBd κ c t p2 p3 p1 x) (D1d p2) := by
  have hm : Measurable fun p1 => farBd κ c t p2 p3 p1 x :=
    (measurable_farBd_uncurry κ c t p2 p3).comp (f := fun p1 : Pt => (p1, x))
      (measurable_id.prodMk measurable_const)
  refine integrableOn_of_bdd (volume_D1d_ne_top p2) hm (C := 32) fun p1 => ?_
  refine (abs_farBd_le c t p2 p3 hκ hκ1 p1 x).trans ?_
  have : (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)).indicator (1 : Pt → ℝ) x ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le_one) x
  linarith

theorem integrableOn_pBad23_p1 (x : Pt) :
    IntegrableOn (fun p1 => pBad23 κ c t p1 p2 p3 x) (D1d p2) := by
  have hm : Measurable fun p1 => pBad23 κ c t p1 p2 p3 x :=
    (measurable_pBad23_pair κ c t p2 p3).comp (f := fun p1 : Pt => (p1, x))
      (measurable_id.prodMk measurable_const)
  refine integrableOn_of_bdd (volume_D1d_ne_top p2) hm (C := 1) fun p1 => ?_
  rw [abs_of_nonneg (pBad23_nonneg κ c t _ _ _ _)]
  exact pBad23_le_one κ c t _ _ _ _

/-- **Fubini for the overlap density**: `∑_ab (Ē v_ab IQ_ab - Δ_ab K_ab) - E_{p₁} farTerm` is the
integral of `corrDens` over `{|x| > r₃}`, and `corrDens` is integrable there. -/
theorem sum_sub_p1Avg_farTerm (hκ : 0 < κ) (hκ1 : κ < 1) (hr2 : 0 < nrm p2) :
    (∑ a : Bool, ∑ b : Bool,
        (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b)) -
      p1Avg (nrm p2) (fun p1 => farTerm κ c t p1 p2 p3) =
      ∫ x in farSet p3, corrDens κ c t p2 p3 x ∧
    IntegrableOn (corrDens κ c t p2 p3) (farSet p3) := by
  have hcst : 0 < Real.pi * nrm p2 ^ 2 := by positivity
  have hF := integrable_farBd c t p2 p3 hκ hκ1
  have hG := integrable_pBad23_prod (c := c) (t := t) (p2 := p2) (p3 := p3) hκ hκ1
  have iF : Integrable (fun x => ∫ p1 in D1d p2, farBd κ c t p2 p3 p1 x)
      (volume.restrict (farSet p3)) := hF.integral_prod_right
  have iG : Integrable (fun x => ∫ p1 in D1d p2, pBad23 κ c t p1 p2 p3 x)
      (volume.restrict (farSet p3)) := hG.integral_prod_right
  have hcd : corrDens κ c t p2 p3 = fun x => (Real.pi * nrm p2 ^ 2)⁻¹ *
      ((∫ p1 in D1d p2, farBd κ c t p2 p3 p1 x) - ∫ p1 in D1d p2, pBad23 κ c t p1 p2 p3 x) := by
    funext x
    unfold corrDens p1Avg
    congr 1
    exact integral_sub (integrableOn_farBd_p1 hκ hκ1 x) (integrableOn_pBad23_p1 x)
  have hint : IntegrableOn (corrDens κ c t p2 p3) (farSet p3) := by
    rw [hcd]
    exact (iF.sub iG).const_mul _
  refine ⟨?_, hint⟩
  have hswap : ∫ x in farSet p3, ∫ p1 in D1d p2, pBad23 κ c t p1 p2 p3 x =
      ∫ p1 in D1d p2, farTerm κ c t p1 p2 p3 :=
    (integral_integral_swap hG).symm
  rw [hcd, integral_const_mul, integral_sub iF iG, setIntegral_setIntegral_farBd hκ hκ1 hr2,
    hswap]
  unfold p1Avg
  have e : {q : Pt | nrm q < nrm p2} = D1d p2 := rfl
  rw [e, mul_sub, ← mul_assoc, inv_mul_cancel₀ hcst.ne', one_mul]

theorem corrDens_nonneg (hr2 : 0 < nrm p2) {x : Pt} (hx : nrm p3 < nrm x) :
    0 ≤ corrDens κ c t p2 p3 x := by
  have hcst : 0 < Real.pi * nrm p2 ^ 2 := by positivity
  unfold corrDens p1Avg
  refine mul_nonneg (inv_nonneg.2 hcst.le) (setIntegral_nonneg (measurableSet_D1d p2)
    fun p1 hp1 => ?_)
  exact sub_nonneg.2 (pBad23_le_farBd κ c t p2 p3
    (fun p1 x _ _ _ _ => pBad23_le_Qf_mul_Jg' κ c t p1 p2 p3 x) p1 x hp1 hx)

/-- **Proposition O8 with `FarCorr`**: pieces of `{|x| > r₃}` with `c_k ≤ corrDens` give the
overlap statement with `Corr = ∑ c_k a_k`. -/
theorem farCorr_of_pieces {ι : Type*} (hκ : 0 < κ) (hκ1 : κ < 1) (hr2 : 0 < nrm p2)
    (s : Finset ι) (P : ι → Set Pt) (cP aP : ι → ℝ) (hP : ∀ k ∈ s, MeasurableSet (P k))
    (hsub : ∀ k ∈ s, P k ⊆ farSet p3) (hdisj : (s : Set ι).PairwiseDisjoint P)
    (hc0 : ∀ k ∈ s, 0 ≤ cP k) (ha : ∀ k ∈ s, aP k ≤ volume.real (P k))
    (hfin : ∀ k ∈ s, volume (P k) ≠ ∞)
    (hγ : ∀ k ∈ s, ∀ x ∈ P k, cP k ≤ corrDens κ c t p2 p3 x) :
    FarCorr κ c t p2 p3 (∑ k ∈ s, cP k * aP k) := by
  obtain ⟨he, hint⟩ := sum_sub_p1Avg_farTerm (c := c) (t := t) (p3 := p3) hκ hκ1 hr2
  have h := integral_ge_pieces s P (farSet p3) (corrDens κ c t p2 p3) cP aP
    (measurableSet_farSet p3) hP hsub hdisj (fun x hx => corrDens_nonneg hr2 hx) hγ hc0 ha hfin
    hint
  unfold FarCorr
  linarith

end Fubini

/-! ## Bridges between the `Gap2` and the `Overlap` forms -/

theorem pw_eq_pmass (μ : ℝ≥0) (n : ℕ) : pw (μ : ℝ) n = pmass μ n := rfl

/-- `P(Po(μ) ≥ m) = ptail m μ`. -/
theorem sf_nat_eq (μ : ℝ≥0) (m : ℕ) : sf μ (m : ℤ) = ptail m (μ : ℝ) := by
  induction m with
  | zero => simp [sf_of_nonpos, ptail]
  | succ m ih =>
    have h := sf_sub_sf_succ μ (m : ℤ)
    rw [pmassZ_natCast] at h
    have e : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [e]
    unfold ptail at ih ⊢
    rw [Finset.sum_range_succ, pw_eq_pmass]
    linarith

theorem Jf_eq_Jexp (a b s : ℝ≥0) (m2 m3 : ℕ) :
    Jf a b s (m2 : ℤ) (m3 : ℤ) = Jexp m2 m3 (a : ℝ) (b : ℝ) (s : ℝ) := by
  have hsf : ∀ (μ : ℝ≥0) (m y : ℕ), sf μ ((m : ℤ) - y) = ptail (m - y) (μ : ℝ) := by
    intro μ m y
    rcases le_total y m with h | h
    · rw [show (m : ℤ) - y = ((m - y : ℕ) : ℤ) by push_cast [h]; ring]
      exact sf_nat_eq μ _
    · rw [sf_of_nonpos μ (by omega), Nat.sub_eq_zero_of_le h]
      simp [ptail]
  set M := max m2 m3 with hM
  have hfin : ∀ y ∉ Finset.range M,
      pmass s y * (sf a ((m2 : ℤ) - y) * sf b ((m3 : ℤ) - y) - 1) = 0 := by
    intro y hy
    rw [Finset.mem_range, not_lt] at hy
    rw [sf_of_nonpos a (by omega), sf_of_nonpos b (by omega)]
    ring
  have hsplit : ∀ y : ℕ, pmass s y * (sf a ((m2 : ℤ) - y) * sf b ((m3 : ℤ) - y)) =
      pmass s y * (sf a ((m2 : ℤ) - y) * sf b ((m3 : ℤ) - y) - 1) + pmass s y := by
    intro y; ring
  unfold Jf
  rw [integral_po, tsum_congr hsplit,
    (summable_of_ne_finset_zero hfin).tsum_add (summable_pmass s), tsum_eq_sum hfin, tsum_pmass]
  unfold Jexp
  rw [← hM]
  simp only [hsf, ptail, pw_eq_pmass, mul_sub, mul_one, Finset.sum_sub_distrib]
  have e : ∀ k : ℕ, pmass s k * ((1 - ∑ j ∈ Finset.range (m2 - k), pmass a j) *
      ∑ j ∈ Finset.range (m3 - k), pmass b j) = (pmass s k - pmass s k *
        ∑ j ∈ Finset.range (m2 - k), pmass a j) * ∑ j ∈ Finset.range (m3 - k), pmass b j :=
    fun k => by ring
  simp only [e]
  ring

/-- Thresholds below `0` act as `0`. -/
theorem Jf_clamp (a b s : ℝ≥0) (n2 n3 : ℕ) :
    Jf a b s (3 - (n2 : ℤ)) (3 - (n3 : ℤ)) = Jf a b s ((3 - n2 : ℕ) : ℤ) ((3 - n3 : ℕ) : ℤ) := by
  have h : ∀ (μ : ℝ≥0) (n y : ℕ), sf μ (3 - (n : ℤ) - y) = sf μ (((3 - n : ℕ) : ℤ) - y) := by
    intro μ n y
    rcases le_total n 3 with h | h
    · rw [Nat.cast_sub h]; push_cast; ring_nf
    · rw [sf_of_nonpos μ (by omega), Nat.sub_eq_zero_of_le h, sf_of_nonpos μ (by simp)]
  unfold Jf
  simp only [h]

/-- The private and shared means `a₂ = |B₂ \ B₃ \ O|`, `a₃ = |B₃ \ B₂ \ O|`, `U = |B₂ ∩ B₃ \ O|`. -/
def mA2 (κ c t : ℝ) (p2 p3 : Pt) : ℝ≥0 := (areaA κ c t p2 p3).toNNReal

def mA3 (κ c t : ℝ) (p2 p3 : Pt) : ℝ≥0 := (areaB κ c t p2 p3).toNNReal

def mU (κ c t : ℝ) (p2 p3 : Pt) : ℝ≥0 := (areaU κ c t p2 p3).toNNReal

/-- **`Jg` is the `J` of `Overlap/Model.lean`** at the atom areas, thresholds `3 - n`. -/
theorem Jg_eq_Jf (κ c t : ℝ) (p2 p3 : Pt) (n2 n3 : ℕ) :
    Jg κ c t p2 p3 n2 n3 =
      Jf (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (3 - (n2 : ℤ)) (3 - (n3 : ℤ)) := by
  rw [Jg_eq_JexpN, JexpN, Jf_clamp, Jf_eq_Jexp]
  simp only [mA2, mA3, mU]
  rw [Real.coe_toNNReal (areaA κ c t p2 p3) area_nonneg',
    Real.coe_toNNReal (areaB κ c t p2 p3) area_nonneg',
    Real.coe_toNNReal (areaU κ c t p2 p3) area_nonneg']

/-- `Q(k, A) = P(Po(A) ≤ 2 - k)`. -/
theorem Qf_eq_Qk (k : ℕ) (A : ℝ) : Qf k A = Qk A.toNNReal (k : ℤ) := by
  unfold Qf Qk cdf
  have hs : {n : ℕ | n + k ≤ 2} = {n : ℕ | (n : ℤ) ≤ 2 - k} := by
    ext n; simp only [mem_ofPred_eq]; omega
  have hf : (fun n : ℕ => if (n : ℤ) ≤ 2 - (k : ℤ) then (1 : ℝ) else 0) =
      {n : ℕ | (n : ℤ) ≤ 2 - k}.indicator 1 := by
    funext n; simp [Set.indicator_apply]
  rw [hs, hf, integral_indicator_one (MeasurableSet.of_discrete), measureReal_def]

theorem dQf_eq_dQk (k : ℕ) (A : ℝ) : dQf k A = dQk A.toNNReal (k : ℤ) := by
  unfold dQf
  rw [Qf_eq_Qk, Qf_eq_Qk, Nat.cast_succ, Qk_succ]
  ring

/-! ## The far bound at one point -/

/-- `farBd` at a far point outside `R₂ ∪ R₃`: `Q(k₀) J(e, i) - 1{p₁ ∈ X} dQ_{k₀} J(e, 00)`. -/
theorem farBd_eq {κ c t : ℝ} {p2 p3 x : Pt} (hx : nrm p3 < nrm x) (hR2 : x ∉ regR κ p2)
    (hR3 : x ∉ regR κ p3) (p1 : Pt) :
    farBd κ c t p2 p3 p1 x =
      Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        Jg κ c t p2 p3
          (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
          (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1) -
      (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x)
          (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x) := by
  have hJei : Jg κ c t p2 p3
      (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
      (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1) =
      ∑ a : Bool, ∑ b : Bool, vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1)
        (bit (gdisk κ c t (nrm p3) p3) p1) a b *
          patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b x := by
    rw [Nat.add_right_comm (k2c κ c t p2 p3), Nat.add_right_comm (k3c κ c t p2 p3)]
    exact eq_sum_mob_bit _ _ _ _ _ x
  have hJe : Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x)
      (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x) =
      ∑ a : Bool, ∑ b : Bool, Dlt κ c t p2 p3 a b *
        patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b x :=
    eq_sum_mob_bit _ _ _ _ _ x
  have hfar : farBd κ c t p2 p3 p1 x = ∑ a : Bool, ∑ b : Bool,
      patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b x *
        (Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
          vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1)
            (bit (gdisk κ c t (nrm p3) p3) p1) a b -
        (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
          Dlt κ c t p2 p3 a b) := by
    unfold farBd
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hp : x ∈ patSet (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b
    · rw [indicator_of_mem ((mem_cls_iff κ c t p2 p3 hx hR2 hR3 a b).2 hp), patInd,
        indicator_of_mem hp, Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (fun h => hp ((mem_cls_iff κ c t p2 p3 hx hR2 hR3 a b).1 h)),
        patInd, indicator_of_notMem hp, zero_mul]
  rw [hfar, hJei, hJe]
  simp only [Fintype.sum_bool]
  ring

/-! ## The seven atom means -/

theorem mem_venn3 (X B2 B3 O : Set Pt) (I : Finset (Fin 3)) (q : Pt) :
    q ∈ vennAtom ![X, B2, B3] O I ↔
      q ∉ O ∧ (q ∈ X ↔ (0 : Fin 3) ∈ I) ∧ (q ∈ B2 ↔ (1 : Fin 3) ∈ I) ∧
        (q ∈ B3 ↔ (2 : Fin 3) ∈ I) := by
  constructor
  · intro h
    exact ⟨h.1, h.2 0, h.2 1, h.2 2⟩
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨h0, fun j => ?_⟩
    fin_cases j
    · exact h1
    · exact h2
    · exact h3

theorem area_split {S T : Set Pt} (hS : volume S ≠ ∞) (hT : MeasurableSet T) :
    area S = area (S ∩ T) + area (S \ T) := by
  have h := measure_inter_add_sdiff (μ := volume) S hT
  have h1 : volume (S ∩ T) ≠ ⊤ := ne_top_of_le_ne_top hS (measure_mono inter_subset_left)
  have h2 : volume (S \ T) ≠ ⊤ := ne_top_of_le_ne_top hS (measure_mono sdiff_subset)
  have h3 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2] at h3
  unfold area
  linarith


section Means

/-- The area of the Venn atom `I` of `(X, B₂, B₃)` outside `O`, in `ℝ≥0`. -/
def atomM (X B2 B3 O : Set Pt) (I : Finset (Fin 3)) : ℝ≥0 :=
  (area (vennAtom ![X, B2, B3] O I)).toNNReal

variable {X B2 B3 O : Set Pt}

theorem venn_eq_012 : (X \ O) ∩ B2 ∩ B3 = vennAtom ![X, B2, B3] O {0, 1, 2} := by
  ext q; rw [mem_venn3]; simp only [mem_inter_iff, mem_sdiff]; simp; tauto

theorem venn_eq_01 : ((X \ O) ∩ B2) \ B3 = vennAtom ![X, B2, B3] O {0, 1} := by
  ext q; rw [mem_venn3]; simp only [mem_inter_iff, mem_sdiff]; simp; tauto

theorem venn_eq_02 : ((X \ O) \ B2) ∩ B3 = vennAtom ![X, B2, B3] O {0, 2} := by
  ext q; rw [mem_venn3]; simp only [mem_inter_iff, mem_sdiff]; simp; tauto

theorem venn_eq_0 : ((X \ O) \ B2) \ B3 = vennAtom ![X, B2, B3] O {0} := by
  ext q; rw [mem_venn3]; simp only [mem_sdiff]; simp; tauto

theorem venn_eq_1 : {q | q ∉ O ∧ q ∈ B2 ∧ q ∉ B3} \ X = vennAtom ![X, B2, B3] O {1} := by
  ext q; rw [mem_venn3]; simp only [mem_sdiff, mem_ofPred_eq]; simp; tauto

theorem venn_eq_01' : {q | q ∉ O ∧ q ∈ B2 ∧ q ∉ B3} ∩ X = vennAtom ![X, B2, B3] O {0, 1} := by
  ext q; rw [mem_venn3]; simp only [mem_inter_iff, mem_ofPred_eq]; simp; tauto

theorem venn_eq_2 : {q | q ∉ O ∧ q ∈ B3 ∧ q ∉ B2} \ X = vennAtom ![X, B2, B3] O {2} := by
  ext q; rw [mem_venn3]; simp only [mem_sdiff, mem_ofPred_eq]; simp; tauto

theorem venn_eq_02' : {q | q ∉ O ∧ q ∈ B3 ∧ q ∉ B2} ∩ X = vennAtom ![X, B2, B3] O {0, 2} := by
  ext q; rw [mem_venn3]; simp only [mem_inter_iff, mem_ofPred_eq]; simp; tauto

theorem venn_eq_12 : {q | q ∉ O ∧ q ∈ B2 ∧ q ∈ B3} \ X = vennAtom ![X, B2, B3] O {1, 2} := by
  ext q; rw [mem_venn3]; simp only [mem_sdiff, mem_ofPred_eq]; simp; tauto

theorem venn_eq_012' : {q | q ∉ O ∧ q ∈ B2 ∧ q ∈ B3} ∩ X = vennAtom ![X, B2, B3] O {0, 1, 2} := by
  ext q; rw [mem_venn3]; simp only [mem_inter_iff, mem_ofPred_eq]; simp; tauto

theorem toNNReal_add4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a + b + c + d).toNNReal = a.toNNReal + b.toNNReal + c.toNNReal + d.toNNReal := by
  rw [Real.toNNReal_add (by positivity) hd, Real.toNNReal_add (by positivity) hc,
    Real.toNNReal_add ha hb]

/-- The four area identities of the seven atoms: `A = σ₂₃ + σ₂ + σ₃ + x_o`, `a₂ = σ₂ + y_a`,
`a₃ = σ₃ + y_b`, `U = σ₂₃ + y_s` (in `ℝ≥0`). -/
theorem atom_sums (hXf : volume X ≠ ∞) (hB2f : volume B2 ≠ ∞) (hB3f : volume B3 ≠ ∞)
    (hX : MeasurableSet X) (hB2 : MeasurableSet B2) (hB3 : MeasurableSet B3) :
    (area (X \ O)).toNNReal = atomM X B2 B3 O {0, 1, 2} + atomM X B2 B3 O {0, 1} +
        atomM X B2 B3 O {0, 2} + atomM X B2 B3 O {0} ∧
      (area {q | q ∉ O ∧ q ∈ B2 ∧ q ∉ B3}).toNNReal =
        atomM X B2 B3 O {0, 1} + atomM X B2 B3 O {1} ∧
      (area {q | q ∉ O ∧ q ∈ B3 ∧ q ∉ B2}).toNNReal =
        atomM X B2 B3 O {0, 2} + atomM X B2 B3 O {2} ∧
      (area {q | q ∉ O ∧ q ∈ B2 ∧ q ∈ B3}).toNNReal =
        atomM X B2 B3 O {0, 1, 2} + atomM X B2 B3 O {1, 2} := by
  have hXO : volume (X \ O) ≠ ∞ := ne_top_of_le_ne_top hXf (measure_mono sdiff_subset)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [area_split hXO hB2,
      area_split (ne_top_of_le_ne_top hXO (measure_mono inter_subset_left)) hB3,
      area_split (ne_top_of_le_ne_top hXO (measure_mono sdiff_subset)) hB3,
      venn_eq_012, venn_eq_01, venn_eq_02, venn_eq_0, ← add_assoc,
      toNNReal_add4 area_nonneg' area_nonneg' area_nonneg' area_nonneg']
    rfl
  · have hf : volume {q | q ∉ O ∧ q ∈ B2 ∧ q ∉ B3} ≠ ∞ :=
      ne_top_of_le_ne_top hB2f (measure_mono fun q hq => hq.2.1)
    rw [area_split hf hX, venn_eq_01', venn_eq_1, Real.toNNReal_add area_nonneg' area_nonneg']
    rfl
  · have hf : volume {q | q ∉ O ∧ q ∈ B3 ∧ q ∉ B2} ≠ ∞ :=
      ne_top_of_le_ne_top hB3f (measure_mono fun q hq => hq.2.1)
    rw [area_split hf hX, venn_eq_02', venn_eq_2, Real.toNNReal_add area_nonneg' area_nonneg']
    rfl
  · have hf : volume {q | q ∉ O ∧ q ∈ B2 ∧ q ∈ B3} ≠ ∞ :=
      ne_top_of_le_ne_top hB2f (measure_mono fun q hq => hq.2.1)
    rw [area_split hf hX, venn_eq_012', venn_eq_12, Real.toNNReal_add area_nonneg' area_nonneg']
    rfl

/-- **The seven atom means** are `meansAt` of `A = |X \ O|`, `a₂, a₃, U` and the shared atoms. -/
theorem means7Of_eq (hXf : volume X ≠ ∞) (hB2f : volume B2 ≠ ∞) (hB3f : volume B3 ≠ ∞)
    (hX : MeasurableSet X) (hB2 : MeasurableSet B2) (hB3 : MeasurableSet B3) :
    means7Of X B2 B3 O = meansAt (area (X \ O)).toNNReal
      (area {q | q ∉ O ∧ q ∈ B2 ∧ q ∉ B3}).toNNReal (area {q | q ∉ O ∧ q ∈ B3 ∧ q ∉ B2}).toNNReal
      (area {q | q ∉ O ∧ q ∈ B2 ∧ q ∈ B3}).toNNReal
      (atomM X B2 B3 O {0, 1}) (atomM X B2 B3 O {0, 2}) (atomM X B2 B3 O {0, 1, 2}) := by
  obtain ⟨hA, h2, h3, hU⟩ := atom_sums (O := O) hXf hB2f hB3f hX hB2 hB3
  rw [hA, h2, h3, hU]
  unfold meansAt means7Of
  have e1 : atomM X B2 B3 O {0, 1, 2} + atomM X B2 B3 O {0, 1} + atomM X B2 B3 O {0, 2} +
      atomM X B2 B3 O {0} - (atomM X B2 B3 O {0, 1} + atomM X B2 B3 O {0, 2} +
        atomM X B2 B3 O {0, 1, 2}) = atomM X B2 B3 O {0} := by
    rw [show atomM X B2 B3 O {0, 1, 2} + atomM X B2 B3 O {0, 1} + atomM X B2 B3 O {0, 2} +
      atomM X B2 B3 O {0} = atomM X B2 B3 O {0} + (atomM X B2 B3 O {0, 1} +
        atomM X B2 B3 O {0, 2} + atomM X B2 B3 O {0, 1, 2}) by ring, add_tsub_cancel_right]
  rw [e1, add_tsub_cancel_left, add_tsub_cancel_left, add_tsub_cancel_left]
  rfl

end Means

/-! ## The density at one far point (Lemmas O0, O1, O2, O7) -/

section Point

open Classical

/-- `k₀ = #({o, p₂, p₃} ∩ X)` as an integer. -/
def k0Z (κ c t : ℝ) (p2 p3 x : Pt) : ℤ := (k0x κ c t p2 p3 x : ℤ)

/-- `m₂ᵉ = 3 - k₂' - e₂`. -/
def m2eZ (κ c t : ℝ) (p2 p3 x : Pt) : ℤ :=
  3 - (k2c κ c t p2 p3 : ℤ) - (bit (gdisk κ c t (nrm p3) p2) x : ℤ)

/-- `m₃ᵉ = 3 - k₃' - e₃`. -/
def m3eZ (κ c t : ℝ) (p2 p3 x : Pt) : ℤ :=
  3 - (k3c κ c t p2 p3 : ℤ) - (bit (gdisk κ c t (nrm p3) p3) x : ℤ)

/-- `A = |X \ O|` in `ℝ≥0`. -/
def mAx (κ c t : ℝ) (p3 x : Pt) : ℝ≥0 := (Ax κ c t p3 x).toNNReal

/-- The area of the Venn atom `I` of `(X, B₂, B₃)` outside `O` at the far point `x`. -/
def sig (κ c t : ℝ) (p2 p3 x : Pt) (I : Finset (Fin 3)) : ℝ≥0 :=
  atomM (gdisk κ c t (nrm p3) x) (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) (Od p3) I

/-- The weights `P(a, i)` of the memberships of `p₁` in `(X, B₂, B₃)`. -/
def wP (κ c t : ℝ) (p2 p3 x : Pt) : Bool → Pat → ℝ :=
  Pw (nrm p2) (gdisk κ c t (nrm p3) x) (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3)

theorem bit_cast_Z (B : Set Pt) (p : Pt) : ((bit B p : ℕ) : ℤ) = bitZ (decide (p ∈ B)) := by
  unfold bit bitZ
  rw [known_singleton]
  by_cases h : p ∈ B <;> simp [h]

theorem bit_cast_R (B : Set Pt) (p : Pt) :
    ((bit B p : ℕ) : ℝ) = if decide (p ∈ B) then 1 else 0 := by
  unfold bit
  rw [known_singleton]
  by_cases h : p ∈ B <;> simp [h]

variable {κ c t : ℝ} {p2 p3 x : Pt}

theorem atom_facts (κ c t : ℝ) (p2 p3 x : Pt) :
    sig κ c t p2 p3 x {0, 1} + sig κ c t p2 p3 x {0, 2} + sig κ c t p2 p3 x {0, 1, 2} ≤
        mAx κ c t p3 x ∧ sig κ c t p2 p3 x {0, 1} ≤ mA2 κ c t p2 p3 ∧
      sig κ c t p2 p3 x {0, 2} ≤ mA3 κ c t p2 p3 ∧ sig κ c t p2 p3 x {0, 1, 2} ≤ mU κ c t p2 p3 := by
  obtain ⟨hA, h2, h3, hU⟩ := atom_sums (O := Od p3) (volume_gdisk_ne_top κ c t (nrm p3) x)
    (volume_gdisk_ne_top κ c t (nrm p3) p2) (volume_gdisk_ne_top κ c t (nrm p3) p3)
    (measurableSet_gdisk κ c t (nrm p3) x) (measurableSet_gdisk κ c t (nrm p3) p2)
    (measurableSet_gdisk κ c t (nrm p3) p3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ ≤ (area (gdisk κ c t (nrm p3) x \ Od p3)).toNNReal
    rw [hA]; unfold sig
    calc _ ≤ atomM _ _ _ _ {0, 1} + atomM _ _ _ _ {0, 2} + atomM _ _ _ _ {0, 1, 2} +
          atomM _ _ _ _ {0} := le_add_right le_rfl
      _ = _ := by ring
  · show _ ≤ (area {q | q ∉ Od p3 ∧ q ∈ gdisk κ c t (nrm p3) p2 ∧
      q ∉ gdisk κ c t (nrm p3) p3}).toNNReal
    rw [h2]; exact le_add_right le_rfl
  · show _ ≤ (area {q | q ∉ Od p3 ∧ q ∈ gdisk κ c t (nrm p3) p3 ∧
      q ∉ gdisk κ c t (nrm p3) p2}).toNNReal
    rw [h3]; exact le_add_right le_rfl
  · show _ ≤ (area {q | q ∉ Od p3 ∧ q ∈ gdisk κ c t (nrm p3) p2 ∧
      q ∈ gdisk κ c t (nrm p3) p3}).toNNReal
    rw [hU]; exact le_add_right le_rfl

/-- The integrand of `corrDens` as a function of the memberships `(a, i)` of `p₁`. -/
def Hai (κ c t : ℝ) (p2 p3 x : Pt) (a : Bool) (i : Pat) : ℝ :=
  Qk (mAx κ c t p3 x) (k0Z κ c t p2 p3 x) *
      Jpat (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (m2eZ κ c t p2 p3 x)
        (m3eZ κ c t p2 p3 x) i -
    (if a then 1 else 0) * dQk (mAx κ c t p3 x) (k0Z κ c t p2 p3 x) *
      Jf (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (m2eZ κ c t p2 p3 x)
        (m3eZ κ c t p2 p3 x) -
    PhiAI (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x) (m3eZ κ c t p2 p3 x) (mAx κ c t p3 x)
      (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (sig κ c t p2 p3 x {0, 1})
      (sig κ c t p2 p3 x {0, 2}) (sig κ c t p2 p3 x {0, 1, 2}) a i

/-- **Lemma O0 with the far bound at one point**: for `x ∉ R₂ ∪ R₃`, `|x| > r₃`, the integrand
`farBd - pBad23` depends on `p₁` only through its memberships. -/
theorem farBd_sub_pBad23 (hx : nrm p3 < nrm x) (hR2 : x ∉ regR κ p2) (hR3 : x ∉ regR κ p3)
    (p1 : Pt) :
    farBd κ c t p2 p3 p1 x - pBad23 κ c t p1 p2 p3 x =
      Hai κ c t p2 p3 x (decide (p1 ∈ gdisk κ c t (nrm p3) x))
        (decide (p1 ∈ gdisk κ c t (nrm p3) p2), decide (p1 ∈ gdisk κ c t (nrm p3) p3)) := by
  -- the exact probability as `Φ` at the seven atom means
  have hP := pBad23_eq_Phi κ c t p1 p2 p3 x
  have hM := means7Of_eq (O := Od p3) (volume_gdisk_ne_top κ c t (nrm p3) x)
    (volume_gdisk_ne_top κ c t (nrm p3) p2) (volume_gdisk_ne_top κ c t (nrm p3) p3)
    (measurableSet_gdisk κ c t (nrm p3) x) (measurableSet_gdisk κ c t (nrm p3) p2)
    (measurableSet_gdisk κ c t (nrm p3) p3)
  have hk0 : known [(0, 0), p1, p2, p3] (gdisk κ c t (nrm p3) x) =
      k0x κ c t p2 p3 x + bit (gdisk κ c t (nrm p3) x) p1 := by
    unfold k0x bit
    rw [known_cons (0, 0) [p1, p2, p3], known_cons p1 [p2, p3], known_cons (0, 0) [p2, p3]]
    omega
  have hk2 : known [(0, 0), p1, p3, x] (gdisk κ c t (nrm p3) p2) = k2c κ c t p2 p3 +
      bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1 := by
    unfold k2c bit
    rw [known_cons (0, 0) [p1, p3, x], known_cons p1 [p3, x], known_cons p3 [x],
      known_cons (0, 0) [p3]]
    omega
  have hk3 : known [(0, 0), p1, p2, x] (gdisk κ c t (nrm p3) p3) = k3c κ c t p2 p3 +
      bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1 := by
    unfold k3c bit
    rw [known_cons (0, 0) [p1, p2, x], known_cons p1 [p2, x], known_cons p2 [x],
      known_cons (0, 0) [p2]]
    omega
  have hPhi : pBad23 κ c t p1 p2 p3 x = PhiAI (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x)
      (m3eZ κ c t p2 p3 x) (mAx κ c t p3 x) (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3)
      (sig κ c t p2 p3 x {0, 1}) (sig κ c t p2 p3 x {0, 2}) (sig κ c t p2 p3 x {0, 1, 2})
      (decide (p1 ∈ gdisk κ c t (nrm p3) x))
      (decide (p1 ∈ gdisk κ c t (nrm p3) p2), decide (p1 ∈ gdisk κ c t (nrm p3) p3)) := by
    rw [hP]
    change Phi (2 - (known [(0, 0), p1, p2, p3] (gdisk κ c t (nrm p3) x) : ℤ))
      (3 - (known [(0, 0), p1, p3, x] (gdisk κ c t (nrm p3) p2) : ℤ))
      (3 - (known [(0, 0), p1, p2, x] (gdisk κ c t (nrm p3) p3) : ℤ))
      (means7Of (gdisk κ c t (nrm p3) x) (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3)
        (Od p3)) = _
    rw [hM, hk0, hk2, hk3]
    unfold PhiAI PhiNu
    congr 1
    · unfold k0Z; push_cast; rw [bit_cast_Z]; ring
    · unfold m2eZ; push_cast; rw [bit_cast_Z, bit_cast_Z]; ring
    · unfold m3eZ; push_cast; rw [bit_cast_Z, bit_cast_Z]; ring
  rw [farBd_eq hx hR2 hR3, hPhi, Jg_eq_Jf, Jg_eq_Jf, Qf_eq_Qk, dQf_eq_dQk]
  unfold Hai Jpat
  have e1 : (3 : ℤ) - ((k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x +
      bit (gdisk κ c t (nrm p3) p2) p1 : ℕ) : ℤ) =
      m2eZ κ c t p2 p3 x - bitZ (decide (p1 ∈ gdisk κ c t (nrm p3) p2)) := by
    unfold m2eZ; push_cast; rw [bit_cast_Z (gdisk κ c t (nrm p3) p2) p1]; ring
  have e2 : (3 : ℤ) - ((k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x +
      bit (gdisk κ c t (nrm p3) p3) p1 : ℕ) : ℤ) =
      m3eZ κ c t p2 p3 x - bitZ (decide (p1 ∈ gdisk κ c t (nrm p3) p3)) := by
    unfold m3eZ; push_cast; rw [bit_cast_Z (gdisk κ c t (nrm p3) p3) p1]; ring
  have e3 : (3 : ℤ) - ((k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x : ℕ) : ℤ) =
      m2eZ κ c t p2 p3 x := by
    unfold m2eZ; push_cast; ring
  have e4 : (3 : ℤ) - ((k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x : ℕ) : ℤ) =
      m3eZ κ c t p2 p3 x := by
    unfold m3eZ; push_cast; ring
  rw [e1, e2, e3, e4, bit_cast_R]
  rfl

/-- The mixture algebra of Lemma O2: `∑_{a,i} P(a, i) H(a, i) = L6 - ∑_{a,i} P(a, i) Φ_{a,i}`. -/
theorem mix_alg (k0 m2e m3e : ℤ) (A a2 a3 U : ℝ≥0) (w Ph : Bool → Pat → ℝ) :
    ∑ a, ∑ i, w a i * (Qk A k0 * Jpat a2 a3 U m2e m3e i -
        (if a then 1 else 0) * dQk A k0 * Jf a2 a3 U m2e m3e - Ph a i) =
      L6 k0 m2e m3e A a2 a3 U (fun i => w false i + w true i) (∑ i, w true i) -
        ∑ a, ∑ i, w a i * Ph a i := by
  unfold L6
  generalize Qk A k0 = Q
  generalize dQk A k0 = dQ
  generalize Jf a2 a3 U m2e m3e = J
  generalize Jpat a2 a3 U m2e m3e = Jp
  simp only [Fintype.sum_bool, Fintype.sum_prod_type, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- **Lemma O2 at one far point**: `corrDens x = L6_x - E_{p₁} Φ_{a,i}(σ) ≥ γ_cpl + γ_ovl(ν)` for
`ν ≤ σ`. -/
theorem corrDens_ge_gamma (hx : nrm p3 < nrm x) (hR2 : x ∉ regR κ p2) (hR3 : x ∉ regR κ p3)
    {ν2 ν3 ν23 : ℝ≥0} (hν2 : ν2 ≤ sig κ c t p2 p3 x {0, 1}) (hν3 : ν3 ≤ sig κ c t p2 p3 x {0, 2})
    (hν23 : ν23 ≤ sig κ c t p2 p3 x {0, 1, 2}) :
    gammaCpl (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x) (m3eZ κ c t p2 p3 x) (mAx κ c t p3 x)
        (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (wP κ c t p2 p3 x true) +
      gammaOvl (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x) (m3eZ κ c t p2 p3 x) (mAx κ c t p3 x)
        (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) ν2 ν3 ν23 (wP κ c t p2 p3 x) ≤
      corrDens κ c t p2 p3 x := by
  obtain ⟨hA, h2, h3, h23⟩ := atom_facts κ c t p2 p3 x
  have hfun : (fun p1 => farBd κ c t p2 p3 p1 x - pBad23 κ c t p1 p2 p3 x) = fun p1 =>
      Hai κ c t p2 p3 x (decide (p1 ∈ gdisk κ c t (nrm p3) x))
        (decide (p1 ∈ gdisk κ c t (nrm p3) p2), decide (p1 ∈ gdisk κ c t (nrm p3) p3)) :=
    funext fun p1 => farBd_sub_pBad23 hx hR2 hR3 p1
  have hmix : corrDens κ c t p2 p3 x =
      ∑ a, ∑ i, wP κ c t p2 p3 x a i * Hai κ c t p2 p3 x a i := by
    unfold corrDens
    rw [hfun]
    exact p1Avg_mixture (nrm p2) (measurableSet_gdisk κ c t (nrm p3) x)
      (measurableSet_gdisk κ c t (nrm p3) p2) (measurableSet_gdisk κ c t (nrm p3) p3)
      (Hai κ c t p2 p3 x)
  have halg := mix_alg (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x) (m3eZ κ c t p2 p3 x)
    (mAx κ c t p3 x) (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (wP κ c t p2 p3 x)
    (PhiAI (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x) (m3eZ κ c t p2 p3 x) (mAx κ c t p3 x)
      (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (sig κ c t p2 p3 x {0, 1})
      (sig κ c t p2 p3 x {0, 2}) (sig κ c t p2 p3 x {0, 1, 2}))
  obtain ⟨hle, -, -⟩ := p1_average_le (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x)
    (m3eZ κ c t p2 p3 x) hA h2 h3 h23 hν2 hν3 hν23 (P := wP κ c t p2 p3 x)
    (fun a i => Pw_nonneg _ _ _ _ a i)
  have hH : ∑ a, ∑ i, wP κ c t p2 p3 x a i * Hai κ c t p2 p3 x a i =
      ∑ a, ∑ i, wP κ c t p2 p3 x a i * (Qk (mAx κ c t p3 x) (k0Z κ c t p2 p3 x) *
        Jpat (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (m2eZ κ c t p2 p3 x)
          (m3eZ κ c t p2 p3 x) i -
        (if a then 1 else 0) * dQk (mAx κ c t p3 x) (k0Z κ c t p2 p3 x) *
          Jf (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (m2eZ κ c t p2 p3 x)
            (m3eZ κ c t p2 p3 x) -
        PhiAI (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x) (m3eZ κ c t p2 p3 x) (mAx κ c t p3 x)
          (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3) (sig κ c t p2 p3 x {0, 1})
          (sig κ c t p2 p3 x {0, 2}) (sig κ c t p2 p3 x {0, 1, 2}) a i) := rfl
  rw [hmix, hH, halg]
  linarith

/-- **Lemma O7 at one far point**: the lower bound `γ⁻` of one count state (`c_state` in exact
arithmetic), under the hypotheses that a checker certifies, is at most `corrDens x`. -/
theorem gammaLo_le_corrDens (hr2 : 0 < nrm p2) (hx : nrm p3 < nrm x) (hR2 : x ∉ regR κ p2)
    (hR3 : x ∉ regR κ p3) {B : MeanBox}
    (hB : B.Mem (mAx κ c t p3 x) (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3))
    {ν2 ν3 ν23 : ℝ≥0} (hν2 : ν2 ≤ sig κ c t p2 p3 x {0, 1}) (hν3 : ν3 ≤ sig κ c t p2 p3 x {0, 2})
    (hν23 : ν23 ≤ sig κ c t p2 p3 x {0, 1, 2}) (WT : ℕ) {fl πlo glo ghi : Pat → ℝ} {mmin : ℝ}
    (hfl0 : ∀ i, 0 ≤ fl i) (hfl : ∀ i, fl i ≤ wP κ c t p2 p3 x true i)
    (hπlo0 : ∀ i, 0 ≤ πlo i) (hπlo : ∀ i, πlo i ≤ wP κ c t p2 p3 x false i + wP κ c t p2 p3 x true i)
    (hg : ∀ i, 0 < wP κ c t p2 p3 x false i + wP κ c t p2 p3 x true i →
      glo i ≤ wP κ c t p2 p3 x true i / (wP κ c t p2 p3 x false i + wP κ c t p2 p3 x true i) ∧
        wP κ c t p2 p3 x true i / (wP κ c t p2 p3 x false i + wP κ c t p2 p3 x true i) ≤ ghi i)
    (hm : ∀ i, 0 < wP κ c t p2 p3 x false i + wP κ c t p2 p3 x true i →
      mmin ≤ mixMin (glo i) (ghi i)
        (DcovLo (2 - k0Z κ c t p2 p3 x - bitZ false) (m2eZ κ c t p2 p3 x - bitZ i.1)
          (m3eZ κ c t p2 p3 x - bitZ i.2) B ν2 ν3 ν23 WT)
        (DcovLo (2 - k0Z κ c t p2 p3 x - bitZ true) (m2eZ κ c t p2 p3 x - bitZ i.1)
          (m3eZ κ c t p2 p3 x - bitZ i.2) B ν2 ν3 ν23 WT)) :
    gammaLo (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x) (m3eZ κ c t p2 p3 x) B ν2 ν3 ν23 WT fl πlo
        glo ghi mmin ≤ corrDens κ c t p2 p3 x := by
  obtain ⟨hA, h2, h3, h23⟩ := atom_facts κ c t p2 p3 x
  have hsum : ∑ i, (wP κ c t p2 p3 x false i + wP κ c t p2 p3 x true i) = 1 := by
    have h := sum_Pw hr2 (measurableSet_gdisk κ c t (nrm p3) x)
      (measurableSet_gdisk κ c t (nrm p3) p2) (measurableSet_gdisk κ c t (nrm p3) p3)
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wP
    ring
  have hAν : ν2 + ν3 + ν23 ≤ mAx κ c t p3 x :=
    le_trans (add_le_add (add_le_add hν2 hν3) hν23) hA
  refine (gammaLo_le (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x) (m3eZ κ c t p2 p3 x) hB hAν
    (hν2.trans h2) (hν3.trans h3) (hν23.trans h23) WT (wP κ c t p2 p3 x)
    (fun a i => Pw_nonneg _ _ _ _ a i) hsum hfl0 hfl hπlo0 hπlo hg hm).trans ?_
  exact corrDens_ge_gamma hx hR2 hR3 hν2 hν3 hν23

end Point

end Gap2.Ovl

end

end TSPConstantL2
