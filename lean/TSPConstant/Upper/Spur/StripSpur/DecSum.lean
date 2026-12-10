/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.StripSpur.Compact

/-!
# The mean over the Poisson families of the windows

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Lemma 9.12 `ub:lem:pieces` and Lemma 9.13(a)
`ub:lem:spurclass`). `decSum G c F` (file `Compact`) is the mean of `F` over independent Poisson
families of points in windows of lengths `c v`. This file gives its rules:

* `decSum_congr_ae`, `decSum_mono`, `decSum_const_mul`, `decSum_add`, `decSum_finset_sum`:
  congruence, monotonicity and linearity;
* `measurable_decSum`, `lintegral_decSum`: measurability in a parameter and the exchange with an
  integral (Tonelli);
* `decSum_prod`: for a product over the windows of functions of one window each, the mean is
  the product of the means of the windows (the windows are independent);
* `decSum_incl_excl`: the same for products of differences of such products over disjoint
  blocks of windows (the inclusion-exclusion step of Lemma 9.13(a)).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

noncomputable section

open BHHBounds (Pt)
open BHHBounds.Upper (poissonProb)

variable (G : StripGrid)

/-- The law of the families of points of the windows with the counts `k`. -/
def famMeasure {K : ℕ} (c : Fin K → ℝ) (k : Fin K → ℕ) :
    Measure ((v : Fin K) → Fin (k v) → Pt) :=
  Measure.pi fun v => Measure.pi fun _ : Fin (k v) => winLaw G (c v)

instance isFiniteMeasure_famMeasure {K : ℕ} (c : Fin K → ℝ) (k : Fin K → ℕ) :
    IsFiniteMeasure (famMeasure G c k) := by
  unfold famMeasure
  infer_instance

/-- The weight of the counts `k`. -/
def famWeight {K : ℕ} (c : Fin K → ℝ) (k : Fin K → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ v, poissonProb (G.h * c v) (k v))

theorem famWeight_ne_top {K : ℕ} (c : Fin K → ℝ) (k : Fin K → ℕ) : famWeight G c k ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem decSum_eq {K : ℕ} (c : Fin K → ℝ)
    (F : (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞) :
    decSum G c F = ∑' k, famWeight G c k * ∫⁻ y, F k y ∂(famMeasure G c k) := rfl

variable {G}

theorem decSum_congr_ae {K : ℕ} {c : Fin K → ℝ}
    {F F' : (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞}
    (h : ∀ k, ∀ᵐ y ∂(famMeasure G c k), F k y = F' k y) : decSum G c F = decSum G c F' := by
  rw [decSum_eq, decSum_eq]
  exact tsum_congr fun k => by rw [lintegral_congr_ae (h k)]

theorem decSum_mono_ae {K : ℕ} {c : Fin K → ℝ}
    {F F' : (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞}
    (h : ∀ k, ∀ᵐ y ∂(famMeasure G c k), F k y ≤ F' k y) : decSum G c F ≤ decSum G c F' := by
  rw [decSum_eq, decSum_eq]
  exact tsum_le_tsum fun k => mul_le_mul_right (lintegral_mono_ae (h k)) _

theorem decSum_mono {K : ℕ} {c : Fin K → ℝ}
    {F F' : (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞}
    (h : ∀ k y, F k y ≤ F' k y) : decSum G c F ≤ decSum G c F' :=
  decSum_mono_ae fun k => ae_of_all _ (h k)

theorem decSum_const_mul {K : ℕ} {c : Fin K → ℝ}
    (F : (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    decSum G c (fun k y => a * F k y) = a * decSum G c F := by
  rw [decSum_eq, decSum_eq, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul' _ _ ha]
  ring

theorem decSum_add {K : ℕ} {c : Fin K → ℝ}
    {F F' : (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞}
    (hF : ∀ k, Measurable (F k)) :
    decSum G c (fun k y => F k y + F' k y) = decSum G c F + decSum G c F' := by
  rw [decSum_eq, decSum_eq, decSum_eq, ← tsum_add]
  refine tsum_congr fun k => ?_
  rw [lintegral_add_left (hF k), mul_add]

theorem decSum_finset_sum {K : ℕ} {c : Fin K → ℝ} {ι : Type*} (s : Finset ι)
    {F : ι → (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞}
    (hF : ∀ i k, Measurable (F i k)) :
    decSum G c (fun k y => ∑ i ∈ s, F i k y) = ∑ i ∈ s, decSum G c (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [decSum_eq]
    simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [decSum_add (hF i), ih]

theorem measurable_decSum {K : ℕ} {c : Fin K → ℝ} {X : Type*} [MeasurableSpace X]
    {F : X → (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞}
    (hF : ∀ k, Measurable (Function.uncurry fun x y => F x k y)) :
    Measurable fun x => decSum G c (F x) := by
  simp_rw [decSum_eq]
  refine Measurable.tsum fun k => ?_
  exact (Measurable.lintegral_prod_right' (hF k)).const_mul _

/-- **Tonelli for the mean over the families.** -/
theorem lintegral_decSum {K : ℕ} {c : Fin K → ℝ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ]
    {F : X → (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞}
    (hF : ∀ k, Measurable (Function.uncurry fun x y => F x k y)) :
    ∫⁻ x, decSum G c (F x) ∂μ = decSum G c (fun k y => ∫⁻ x, F x k y ∂μ) := by
  simp_rw [decSum_eq]
  rw [lintegral_tsum (f := fun k x => famWeight G c k * ∫⁻ y, F x k y ∂(famMeasure G c k))
    fun k => ((Measurable.lintegral_prod_right' (hF k) :
      Measurable fun x => ∫⁻ y, F x k y ∂(famMeasure G c k)).const_mul _).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul' _ _ (famWeight_ne_top G c k)]
  congr 1
  exact lintegral_lintegral_swap (hF k).aemeasurable

variable (G) in
/-- The mean of a function of the family of one window. -/
def winMean (c : ℝ) (φ : (n : ℕ) → (Fin n → Pt) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (poissonProb (G.h * c) n) *
    ∫⁻ y, φ n y ∂(Measure.pi fun _ : Fin n => winLaw G c)

variable (G)

theorem winLaw_univ (c : ℝ) : winLaw G c univ = ((volume : Measure ℝ)[|Ioc 0 c]) univ := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  unfold winLaw
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := G.heightLaw), mul_one]

theorem winMean_one {c : ℝ} (hc : 0 ≤ c) : winMean G c (fun _ _ => 1) = 1 := by
  unfold winMean
  simp only [lintegral_const, one_mul, Measure.pi_univ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, winLaw_univ]
  rcases hc.eq_or_lt with h0 | hpos
  · subst h0
    rw [tsum_eq_single 0]
    · simp [poissonProb]
    · intro n hn
      simp [hn]
  · have hne : (volume : Measure ℝ) (Ioc 0 c) ≠ 0 := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
    have htop : (volume : Measure ℝ) (Ioc 0 c) ≠ ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top
    have := cond_isProbabilityMeasure_of_finite hne htop
    simp only [measure_univ, one_pow, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => BHHBounds.Upper.poissonProb_nonneg (mul_nonneg G.h_pos.le hc) k)
      (BHHBounds.Upper.hasSum_poissonProb _).summable,
      (BHHBounds.Upper.hasSum_poissonProb _).tsum_eq, ENNReal.ofReal_one]

variable {G}

theorem winMean_mono {c : ℝ} {φ φ' : (n : ℕ) → (Fin n → Pt) → ℝ≥0∞}
    (h : ∀ n y, φ n y ≤ φ' n y) : winMean G c φ ≤ winMean G c φ' := by
  unfold winMean
  exact tsum_le_tsum fun n => mul_le_mul_right (lintegral_mono (h n)) _

theorem winMean_le_one {c : ℝ} (hc : 0 ≤ c) {φ : (n : ℕ) → (Fin n → Pt) → ℝ≥0∞}
    (h : ∀ n y, φ n y ≤ 1) : winMean G c φ ≤ 1 :=
  (winMean_mono h).trans (winMean_one G hc).le

/-- **The windows are independent**: the mean of a product over the windows of functions of the
family of one window each is the product of the means of the windows. -/
theorem decSum_prod : ∀ {K : ℕ} (c : Fin K → ℝ) (_hc : ∀ v, 0 ≤ c v)
    (f : Fin K → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞) (_hf : ∀ v n, Measurable (f v n)),
    decSum G c (fun k y => ∏ v, f v (k v) (y v)) = ∏ v, winMean G (c v) (f v)
  | 0, c, _, f, _ => by
    rw [decSum_eq, tsum_eq_single (fun v => Fin.elim0 v) (fun k hk => absurd
      (funext fun v => Fin.elim0 v) hk)]
    simp [famWeight, famMeasure]
  | K + 1, c, hc, f, hf => by
    have IH := decSum_prod (fun v => c ((Fin.last K).succAbove v)) (fun v => hc _)
      (fun v => f ((Fin.last K).succAbove v)) (fun v n => hf _ n)
    obtain ⟨H, hH⟩ : ∃ H : ℕ → (Fin K → ℕ) → ℝ≥0∞, H = fun n k' =>
        (ENNReal.ofReal (poissonProb (G.h * c (Fin.last K)) n) *
          ∫⁻ y, f (Fin.last K) n y ∂(Measure.pi fun _ : Fin n => winLaw G (c (Fin.last K)))) *
        (famWeight G (fun v => c ((Fin.last K).succAbove v)) k' *
          ∫⁻ y, ∏ v, f ((Fin.last K).succAbove v) (k' v) (y v)
            ∂(famMeasure G (fun v => c ((Fin.last K).succAbove v)) k')) := ⟨_, rfl⟩
    have hterm : ∀ k : Fin (K + 1) → ℕ, famWeight G c k *
        ∫⁻ y, ∏ v, f v (k v) (y v) ∂(famMeasure G c k) =
        H (k (Fin.last K)) (fun v => k ((Fin.last K).succAbove v)) := by
      intro k
      obtain ⟨ν, hν⟩ : ∃ ν : (v : Fin (K + 1)) → Measure (Fin (k v) → Pt),
          ν = fun v => Measure.pi fun _ : Fin (k v) => winLaw G (c v) := ⟨_, rfl⟩
      have hfam : famMeasure G c k = Measure.pi ν := by rw [hν]; rfl
      have : ∀ v, SigmaFinite (ν v) := fun v => by rw [hν]; infer_instance
      have hmp := measurePreserving_piFinSuccAbove ν (Fin.last K)
      have hprod : ∀ y : (v : Fin (K + 1)) → Fin (k v) → Pt, ∏ v, f v (k v) (y v) =
          f (Fin.last K) (k (Fin.last K)) (y (Fin.last K)) *
            ∏ v, f ((Fin.last K).succAbove v) (k ((Fin.last K).succAbove v))
              (y ((Fin.last K).succAbove v)) := fun y =>
        Fin.prod_univ_succAbove (fun v => f v (k v) (y v)) (Fin.last K)
      have hm1 : Measurable fun a : Fin (k (Fin.last K)) → Pt => f (Fin.last K) _ a := hf _ _
      have hm2 : Measurable fun b : (v : Fin K) → Fin (k ((Fin.last K).succAbove v)) → Pt =>
          ∏ v, f ((Fin.last K).succAbove v) (k ((Fin.last K).succAbove v)) (b v) :=
        Finset.measurable_prod _ fun v _ => (hf _ _).comp (measurable_pi_apply v)
      have hint : ∫⁻ y, ∏ v, f v (k v) (y v) ∂(Measure.pi ν) =
          (∫⁻ a, f (Fin.last K) (k (Fin.last K)) a ∂(ν (Fin.last K))) *
            ∫⁻ b, ∏ v, f ((Fin.last K).succAbove v) (k ((Fin.last K).succAbove v)) (b v)
              ∂(Measure.pi fun v => ν ((Fin.last K).succAbove v)) := by
        simp_rw [hprod]
        have h1 := hmp.lintegral_comp (f := fun p => f (Fin.last K) (k (Fin.last K)) p.1 *
          ∏ v, f ((Fin.last K).succAbove v) (k ((Fin.last K).succAbove v)) (p.2 v))
          ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd))
        rw [← lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
        exact h1
      rw [hfam, hint, hH]
      have hw : famWeight G c k = ENNReal.ofReal (poissonProb (G.h * c (Fin.last K))
          (k (Fin.last K))) * famWeight G (fun v => c ((Fin.last K).succAbove v))
            (fun v => k ((Fin.last K).succAbove v)) := by
        unfold famWeight
        rw [Fin.prod_univ_succAbove _ (Fin.last K), ENNReal.ofReal_mul
          (BHHBounds.Upper.poissonProb_nonneg (mul_nonneg G.h_pos.le (hc _)) _)]
      rw [hw, hν]
      unfold famMeasure
      ring
    rw [decSum_eq, tsum_congr hterm]
    obtain ⟨e, he⟩ : ∃ e : ℕ × (Fin K → ℕ) ≃ (Fin (K + 1) → ℕ),
        e = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => ℕ) (Fin.last K)).symm.toEquiv :=
      ⟨_, rfl⟩
    rw [← e.tsum_eq (fun k => H (k (Fin.last K)) (fun v => k ((Fin.last K).succAbove v)))]
    have hcomp : ∀ p : ℕ × (Fin K → ℕ),
        H (e p (Fin.last K)) (fun v => e p ((Fin.last K).succAbove v)) = H p.1 p.2 := by
      intro p
      have h1 : e p = Fin.insertNth (Fin.last K) p.1 p.2 := by rw [he]; rfl
      rw [h1]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [tsum_congr hcomp, tsum_prod, hH]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ← decSum_eq, IH, Fin.prod_univ_succAbove _ (Fin.last K)]
    rfl

theorem winMean_ne_top {c : ℝ} (hc : 0 ≤ c) {φ : (n : ℕ) → (Fin n → Pt) → ℝ≥0∞}
    (h : ∀ n y, φ n y ≤ 1) : winMean G c φ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (winMean_le_one hc h)

theorem prod_ite_mul {K : ℕ} (B : Finset (Fin K)) (f g : Fin K → ℝ≥0∞) :
    ∏ v, (if v ∈ B then f v * g v else f v) = (∏ v, f v) * ∏ v ∈ B, g v := by
  have h : ∀ v, (if v ∈ B then f v * g v else f v) = f v * if v ∈ B then g v else 1 := by
    intro v
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]

theorem prod_filter_split {K : ℕ} {ι : Type*} [DecidableEq ι] (blk : ι → Finset (Fin K))
    (N : Finset ι) (i₀ : ι) (hdis0 : ∀ i ∈ N, Disjoint (blk i₀) (blk i)) (g : Fin K → ℝ≥0∞) :
    ∏ v ∈ Finset.univ.filter (fun v => ∀ i ∈ N, v ∉ blk i), g v =
      (∏ v ∈ Finset.univ.filter (fun v => ∀ i ∈ insert i₀ N, v ∉ blk i), g v) *
        ∏ v ∈ blk i₀, g v := by
  have hS : Finset.univ.filter (fun v => ∀ i ∈ N, v ∉ blk i) =
      Finset.univ.filter (fun v => ∀ i ∈ insert i₀ N, v ∉ blk i) ∪ blk i₀ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, forall_eq_or_imp]
    constructor
    · intro h
      by_cases hv : v ∈ blk i₀
      · exact Or.inr hv
      · exact Or.inl ⟨hv, h⟩
    · rintro (h | h)
      · exact h.2
      · intro i hi hvi
        exact Finset.disjoint_left.mp (hdis0 i hi) h hvi
  rw [hS, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    forall_eq_or_imp] at hv
  exact hv.1 hv'

/-- **Inclusion-exclusion over disjoint blocks of windows** (the step of Lemma 9.13(a) from the
void probabilities to the law of the spur classes): for blocks `blk i` of windows that are
pairwise disjoint, the mean of a product over the blocks of differences
`εa i ∏ a - εb i ∏ b` of products of functions of one window each is the product of the
differences of the products of the means. -/
theorem decSum_incl_excl {K : ℕ} (c : Fin K → ℝ) (hc : ∀ v, 0 ≤ c v) {ι : Type*}
    (blk : ι → Finset (Fin K)) (εa εb : ι → ℝ≥0∞) (hεa : ∀ i, εa i ≤ 1)
    (hεb : ∀ i, εb i ≤ εa i) (a b : ι → Fin K → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞)
    (ha1 : ∀ i v n y, a i v n y ≤ 1) (hba : ∀ i v n y, b i v n y ≤ a i v n y)
    (ham : ∀ i v n, Measurable (a i v n)) (hbm : ∀ i v n, Measurable (b i v n)) :
    ∀ (N : Finset ι), (∀ i ∈ N, ∀ i' ∈ N, i ≠ i' → Disjoint (blk i) (blk i')) →
    ∀ (f : Fin K → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞), (∀ v n y, f v n y ≤ 1) →
    (∀ v n, Measurable (f v n)) →
    decSum G c (fun k y => (∏ v, f v (k v) (y v)) *
      ∏ i ∈ N, (εa i * ∏ v ∈ blk i, a i v (k v) (y v) -
        εb i * ∏ v ∈ blk i, b i v (k v) (y v))) =
    (∏ v ∈ univ.filter (fun v => ∀ i ∈ N, v ∉ blk i), winMean G (c v) (f v)) *
      ∏ i ∈ N, (εa i * ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * a i v n y) -
        εb i * ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * b i v n y)) := by
  classical
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ f _ hfm
    have hU : Finset.univ.filter (fun v : Fin K => ∀ i ∈ (∅ : Finset ι), v ∉ blk i) =
        Finset.univ := by
      ext v
      simp
    simp only [Finset.prod_empty, mul_one]
    rw [hU]
    exact decSum_prod c hc f hfm
  | insert i₀ N hi₀ ih =>
    intro hdis f hf1 hfm
    have hdis' : ∀ i ∈ N, ∀ i' ∈ N, i ≠ i' → Disjoint (blk i) (blk i') := fun i hi i' hi' h =>
      hdis i (Finset.mem_insert_of_mem hi) i' (Finset.mem_insert_of_mem hi') h
    have hdis0 : ∀ i ∈ N, Disjoint (blk i₀) (blk i) := fun i hi =>
      hdis i₀ (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        (fun h => hi₀ (h ▸ hi))
    -- the modified window functions
    obtain ⟨fa, hfa⟩ : ∃ fa : Fin K → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞, fa = fun v n y =>
        if v ∈ blk i₀ then f v n y * a i₀ v n y else f v n y := ⟨_, rfl⟩
    obtain ⟨fb, hfb⟩ : ∃ fb : Fin K → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞, fb = fun v n y =>
        if v ∈ blk i₀ then f v n y * b i₀ v n y else f v n y := ⟨_, rfl⟩
    have hfa1 : ∀ v n y, fa v n y ≤ 1 := by
      intro v n y
      rw [hfa]
      dsimp only
      split_ifs
      · exact (mul_le_mul' (hf1 v n y) (ha1 i₀ v n y)).trans (by rw [one_mul])
      · exact hf1 v n y
    have hfb1 : ∀ v n y, fb v n y ≤ 1 := by
      intro v n y
      rw [hfb]
      dsimp only
      split_ifs
      · exact (mul_le_mul' (hf1 v n y) ((hba i₀ v n y).trans (ha1 i₀ v n y))).trans
          (by rw [one_mul])
      · exact hf1 v n y
    have hfam : ∀ v n, Measurable (fa v n) := by
      intro v n
      rw [hfa]
      dsimp only
      split_ifs
      · exact (hfm v n).mul (ham i₀ v n)
      · exact hfm v n
    have hfbm : ∀ v n, Measurable (fb v n) := by
      intro v n
      rw [hfb]
      dsimp only
      split_ifs
      · exact (hfm v n).mul (hbm i₀ v n)
      · exact hfm v n
    -- the rest of the blocks
    obtain ⟨R, hR⟩ : ∃ R : (k : Fin K → ℕ) → ((v : Fin K) → Fin (k v) → Pt) → ℝ≥0∞,
        R = fun k y => ∏ i ∈ N, (εa i * ∏ v ∈ blk i, a i v (k v) (y v) -
          εb i * ∏ v ∈ blk i, b i v (k v) (y v)) := ⟨_, rfl⟩
    have hRm : ∀ k, Measurable (R k) := by
      intro k
      rw [hR]
      refine Finset.measurable_prod _ fun i _ => ?_
      refine Measurable.sub ?_ ?_
      · exact (Finset.measurable_prod _ fun v _ => (ham i v _).comp (measurable_pi_apply v))
          |>.const_mul _
      · exact (Finset.measurable_prod _ fun v _ => (hbm i v _).comp (measurable_pi_apply v))
          |>.const_mul _
    have hprodA : ∀ (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt), ∏ v, fa v (k v) (y v) =
        (∏ v, f v (k v) (y v)) * ∏ v ∈ blk i₀, a i₀ v (k v) (y v) := by
      intro k y
      rw [hfa]
      exact prod_ite_mul (blk i₀) (fun v => f v (k v) (y v)) (fun v => a i₀ v (k v) (y v))
    have hprodB : ∀ (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt), ∏ v, fb v (k v) (y v) =
        (∏ v, f v (k v) (y v)) * ∏ v ∈ blk i₀, b i₀ v (k v) (y v) := by
      intro k y
      rw [hfb]
      exact prod_ite_mul (blk i₀) (fun v => f v (k v) (y v)) (fun v => b i₀ v (k v) (y v))
    have hle : ∀ (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt),
        εb i₀ * ∏ v ∈ blk i₀, b i₀ v (k v) (y v) ≤ εa i₀ * ∏ v ∈ blk i₀, a i₀ v (k v) (y v) :=
      fun k y => mul_le_mul' (hεb i₀) (Finset.prod_le_prod fun v _ => hba i₀ v _ _)
    have hpt : ∀ (k : Fin K → ℕ) (y : (v : Fin K) → Fin (k v) → Pt),
        εb i₀ * ((∏ v, fb v (k v) (y v)) * R k y) +
          (∏ v, f v (k v) (y v)) * ∏ i ∈ insert i₀ N, (εa i * ∏ v ∈ blk i, a i v (k v) (y v) -
            εb i * ∏ v ∈ blk i, b i v (k v) (y v)) =
        εa i₀ * ((∏ v, fa v (k v) (y v)) * R k y) := by
      intro k y
      have hRky : R k y = ∏ i ∈ N, (εa i * ∏ v ∈ blk i, a i v (k v) (y v) -
          εb i * ∏ v ∈ blk i, b i v (k v) (y v)) := by rw [hR]
      rw [Finset.prod_insert hi₀, hprodA, hprodB, ← hRky]
      have h := tsub_add_cancel_of_le (hle k y)
      generalize ∏ v, f v (k v) (y v) = X
      generalize ∏ v ∈ blk i₀, a i₀ v (k v) (y v) = Pa at h ⊢
      generalize ∏ v ∈ blk i₀, b i₀ v (k v) (y v) = Pb at h ⊢
      generalize R k y = r
      calc _ = X * r * (εa i₀ * Pa - εb i₀ * Pb + εb i₀ * Pb) := by ring
        _ = X * r * (εa i₀ * Pa) := by rw [h]
        _ = _ := by ring
    -- the means
    have hA := ih hdis' fa hfa1 hfam
    have hB := ih hdis' fb hfb1 hfbm
    have hsum := decSum_add (G := G) (c := c)
      (F := fun k y => εb i₀ * ((∏ v, fb v (k v) (y v)) * R k y))
      (F' := fun k y => (∏ v, f v (k v) (y v)) * ∏ i ∈ insert i₀ N,
        (εa i * ∏ v ∈ blk i, a i v (k v) (y v) - εb i * ∏ v ∈ blk i, b i v (k v) (y v)))
      (fun k => ((Finset.measurable_prod _ fun v _ =>
        (hfbm v _).comp (measurable_pi_apply v)).mul (hRm k)).const_mul _)
    simp_rw [hpt] at hsum
    rw [decSum_const_mul _ (ne_top_of_le_ne_top ENNReal.one_ne_top (hεa i₀)),
      decSum_const_mul _ (ne_top_of_le_ne_top ENNReal.one_ne_top ((hεb i₀).trans (hεa i₀)))]
      at hsum
    rw [hR] at hsum
    rw [hA, hB] at hsum
    -- the product over the windows outside the blocks
    have hW1 : ∀ v, winMean G (c v) (f v) ≠ ⊤ := fun v => winMean_ne_top (hc v) (hf1 v)
    have hfaf : ∀ v, v ∉ blk i₀ → fa v = f v := by
      intro v hv
      rw [hfa]
      funext n y
      simp [hv]
    have hfbf : ∀ v, v ∉ blk i₀ → fb v = f v := by
      intro v hv
      rw [hfb]
      funext n y
      simp [hv]
    have hfa0 : ∀ v ∈ blk i₀, fa v = fun n y => f v n y * a i₀ v n y := by
      intro v hv
      rw [hfa]
      funext n y
      simp [hv]
    have hfb0 : ∀ v ∈ blk i₀, fb v = fun n y => f v n y * b i₀ v n y := by
      intro v hv
      rw [hfb]
      funext n y
      simp [hv]
    have hout : ∀ v ∈ Finset.univ.filter (fun v => ∀ i ∈ insert i₀ N, v ∉ blk i),
        v ∉ blk i₀ := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hv i₀ (Finset.mem_insert_self _ _)
    have hin : ∀ i ∈ N, ∀ v ∈ blk i, v ∉ blk i₀ := fun i hi v hv h =>
      Finset.disjoint_left.mp (hdis0 i hi) h hv
    rw [prod_filter_split blk N i₀ hdis0, prod_filter_split blk N i₀ hdis0,
      Finset.prod_congr rfl fun v hv => congrArg (winMean G (c v)) (hfaf v (hout v hv)),
      Finset.prod_congr rfl fun v hv => congrArg (winMean G (c v)) (hfa0 v hv),
      Finset.prod_congr rfl fun v hv => congrArg (winMean G (c v)) (hfbf v (hout v hv)),
      Finset.prod_congr rfl fun v hv => congrArg (winMean G (c v)) (hfb0 v hv)] at hsum
    have hrest : ∀ fx : Fin K → (n : ℕ) → (Fin n → Pt) → ℝ≥0∞, (∀ v, v ∉ blk i₀ → fx v = f v) →
        ∏ i ∈ N, (εa i * ∏ v ∈ blk i, winMean G (c v) (fun n y => fx v n y * a i v n y) -
          εb i * ∏ v ∈ blk i, winMean G (c v) (fun n y => fx v n y * b i v n y)) =
        ∏ i ∈ N, (εa i * ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * a i v n y) -
          εb i * ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * b i v n y)) := by
      intro fx hfx
      refine Finset.prod_congr rfl fun i hi => ?_
      congr 2 <;> exact Finset.prod_congr rfl fun v hv => by rw [hfx v (hin i hi v hv)]
    rw [hrest fa hfaf, hrest fb hfbf] at hsum
    -- the final algebra
    have hW1 : ∀ v (φ : (n : ℕ) → (Fin n → Pt) → ℝ≥0∞), (∀ n y, φ n y ≤ 1) →
        winMean G (c v) φ ≤ 1 := fun v φ hφ => winMean_le_one (hc v) hφ
    have hfa' : ∀ i v n y, f v n y * a i v n y ≤ 1 := fun i v n y =>
      (mul_le_mul' (hf1 v n y) (ha1 i v n y)).trans (by rw [one_mul])
    have hfb' : ∀ i v n y, f v n y * b i v n y ≤ 1 := fun i v n y =>
      (mul_le_mul' (hf1 v n y) ((hba i v n y).trans (ha1 i v n y))).trans (by rw [one_mul])
    have hP1 : ∏ v ∈ Finset.univ.filter (fun v => ∀ i ∈ insert i₀ N, v ∉ blk i),
        winMean G (c v) (f v) ≤ 1 :=
      Finset.prod_le_one fun v _ => hW1 v _ (hf1 v)
    have hBa1 : ∀ i, ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * a i v n y) ≤ 1 :=
      fun i => Finset.prod_le_one fun v _ => hW1 v _ (hfa' i v)
    have hBb1 : ∀ i, ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * b i v n y) ≤ 1 :=
      fun i => Finset.prod_le_one fun v _ => hW1 v _ (hfb' i v)
    have hR1 : ∏ i ∈ N, (εa i * ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * a i v n y) -
          εb i * ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * b i v n y)) ≤ 1 :=
      Finset.prod_le_one fun i _ => tsub_le_self.trans
        ((mul_le_mul' (hεa i) (hBa1 i)).trans (by rw [one_mul]))
    rw [Finset.prod_insert hi₀]
    have hBb0 := hBb1 i₀
    have hBa0 := hBa1 i₀
    have hεa0 := hεa i₀
    have hεb0 := (hεb i₀).trans (hεa i₀)
    revert hsum hP1 hR1 hBb0 hBa0 hεa0 hεb0
    generalize ∏ v ∈ Finset.univ.filter (fun v => ∀ i ∈ insert i₀ N, v ∉ blk i),
      winMean G (c v) (f v) = P
    generalize ∏ i ∈ N, (εa i * ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * a i v n y) -
      εb i * ∏ v ∈ blk i, winMean G (c v) (fun n y => f v n y * b i v n y)) = r
    generalize ∏ v ∈ blk i₀, winMean G (c v) (fun n y => f v n y * a i₀ v n y) = Ba
    generalize ∏ v ∈ blk i₀, winMean G (c v) (fun n y => f v n y * b i₀ v n y) = Bb
    generalize εa i₀ = ea
    generalize εb i₀ = eb
    generalize decSum G c _ = D
    intro hsum hP1 hR1 hBb0 hBa0 hea heb
    have hfin : eb * (P * Bb * r) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc eb * (P * Bb * r) ≤ 1 * (1 * 1 * 1) := by gcongr
        _ = 1 := by ring
    have hPr : P * r ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc P * r ≤ 1 * 1 := by gcongr
        _ = 1 := by ring
    rw [ENNReal.eq_sub_of_add_eq hfin ((add_comm _ _).trans hsum.symm),
      show P * ((ea * Ba - eb * Bb) * r) = P * r * (ea * Ba - eb * Bb) by ring,
      ENNReal.mul_sub fun _ _ => hPr]
    congr 1 <;> ring

end

end TSPConstant.WP_U6c
