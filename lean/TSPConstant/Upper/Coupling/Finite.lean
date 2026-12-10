/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.

`ae_mem_stripBoxMeasure` is copied, and `arrEvent_disjoint`, `expectedTourLength_finite_bound`
adapted, from D. O'Keefe, BHHBounds version 2.0.0 (repository
https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit a05881d), files
BHHBounds/Upper/PoissonCoupling.lean, Section 3 (`ae_mem_stripBoxMeasure`,
`expectedTourLength_finite_bound`) and BHHBounds/Upper/PoissonRenewal.lean
(`stripArrivalEvent_pairwiseDisjoint`). Copyright (c) 2026 Devin O'Keefe. Released under the MIT
license; the license text is in the file LICENSE-OKeefe at the root of this Lean project. Changes:
the hypothesis `dpOp automaton4 edgeCost4 V ≤ V + uBound` and the strip bound
`strip_expected_path_le` are replaced by the certificate (9.1) of a `SpurProblem` and WP-U3's
`stripPath_expected_le`; the number `M' + 1` of strips is a natural number `M > 0`; the layout
`4 + m` and the height `11/5` are replaced by `K` gaps and the height `h` of `Q.G`; the right-end
deviations `|stripEndX - 1|` by `endDev` and their mean by `integral_endDev_le`, so that the
bound has the term `3 M (√((K/μ - 1)² + K/μ²) + (w - 1)/μ)`; the nonnegativity of the serpentine
bound holds almost surely (`ae_strips`), so the integrals use `integral_nonneg_of_ae` and the
almost-sure form of `ofReal_integral_eq_lintegral_ofReal`; `integrable_comp_mp` is replaced by
Mathlib's `MeasurePreserving.integrable_comp_of_integrable`; projections of set memberships are
written with `Set.mem_Ioc.mp` and `Set.mk_mem_prod`; names are qualified, docstrings and line
breaks are new.
-/
import TSPConstant.Upper.Coupling.Serpentine

/-!
# The coupling of the strips with `n` uniform points for fixed parameters

Owned by WP-U4 (BLUEPRINT.md Section 4.3), Section 3 of O'Keefe's `PoissonCoupling` generalised
to the certificate (9.1) of a `SpurProblem` without spurs (Theorem 9.1(a) `ub:thm:main`, the
step from Proposition 9.16 to the unit square in O'Keefe's fixed-n form). All declarations are in
the namespace `TSPConstant.WP_U4`.

* `arrEvent_disjoint`, `ae_strips`, `ae_mem_stripBoxMeasure`, `getLast_le_of_perm`: helpers.
* `expectedTourLength_finite_bound`: for `M` strips of `K` gaps, `μ = M h²` and `n ≤ R`,
  `P(Poisson(M μ) ∈ [n, R]) E L_n` is at most `(K g + C)/h + 3 M (√((K/μ - 1)² + K/μ²) +
  (w - 1)/μ) + 4 + (4 √R + 4) M P(Poisson(μ) ∈ [K, R])`. The proof splits `r` uniform points
  by the strips that contain them (`unitSquarePi_eq_sum_assignments`); assignments with fewer than
  `K` points in every strip are the arrivals of `M` independent strips (`multiStrip_hist_sum`),
  whose shortest tour is at most the serpentine walk (`serpentine_tourLength_le`,
  `serpentine_cycleLen_le`); the other assignments use the bound `4 √r + 4` of every tour.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant

namespace WP_U4

noncomputable section

open BHHBounds (Pt euclidDist)
open WP_U3 (stripMeasure stripPoint extR)

/-- Arrival events with different counts are disjoint (O'Keefe's
`stripArrivalEvent_pairwiseDisjoint`). -/
theorem arrEvent_disjoint (G : StripGrid) (M K : ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) :
    Disjoint (arrEvent G M K k₁) (arrEvent G M K k₂) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  have key : ∀ {a b : ℕ}, a < b → p ∈ arrEvent G M K a → p ∈ arrEvent G M K b → False := by
    intro a b hab ha hb
    have hmono : ∑ l ∈ range (a + 1), extR p.1 l ≤ ∑ l ∈ range b, extR p.1 l := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun l hl _ => ?_
      unfold extR
      split_ifs with hlK
      · exact (hb.1 ⟨l, hlK⟩ (Finset.mem_range.mp hl).le).le
      · exact le_rfl
    have h1 := ha.2.2
    have h2 := hb.2.1
    change (M : ℝ) * G.h < ∑ l ∈ range (a + 1), extR p.1 l at h1
    change ∑ l ∈ range b, extR p.1 l ≤ (M : ℝ) * G.h at h2
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact key h hp1 hp2
  · exact key h hp2 hp1

/-- Almost surely all strips have nonnegative gaps and heights in `[0, h)`. -/
theorem ae_strips (G : StripGrid) (M K : ℕ) :
    ∀ᵐ ω ∂(Measure.pi fun _ : Fin M => stripMeasure G K),
      ∀ s, (∀ l, 0 ≤ (ω s).1 l) ∧ ∀ j, (ω s).2 j ∈ Ico 0 G.h := by
  refine ae_all_iff.mpr fun s => ?_
  exact (measurePreserving_eval (fun _ : Fin M => stripMeasure G K) s).quasiMeasurePreserving.ae
    (WP_U3.ae_stripMeasure G K)

theorem getLast_le_of_perm {P : List ℕ} {K : ℕ} (hne : P ≠ []) (hP : P.Perm (List.range (K + 1))) :
    P.getLast hne ≤ K := by
  have h := (hP.mem_iff).mp (List.getLast_mem hne)
  rw [List.mem_range] at h
  omega

/-- Lebesgue measure on strip `s` lives on the unit square (O'Keefe's `ae_mem_stripBoxMeasure`). -/
theorem ae_mem_stripBoxMeasure {M : ℕ} (hM : 0 < M) (s : Fin M) :
    ∀ᵐ p ∂(BHHBounds.Upper.stripBoxMeasure M s), p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  unfold BHHBounds.Upper.stripBoxMeasure
  have hx : ∀ᵐ x : ℝ ∂(volume.restrict (Ioc (0 : ℝ) 1)), x ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
      ⟨le_of_lt (Set.mem_Ioc.mp hx).1, (Set.mem_Ioc.mp hx).2⟩
  have hy : ∀ᵐ y : ℝ ∂(volume.restrict (Ioc ((s.val : ℝ) / (M : ℝ)) (((s.val : ℝ) + 1) / (M : ℝ)))),
      y ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
      have hs0 : 0 ≤ (s.val : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hMpos)
      have hs1 : ((s.val : ℝ) + 1) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hMpos]
        exact_mod_cast s.isLt
      exact ⟨le_of_lt (lt_of_le_of_lt hs0 (Set.mem_Ioc.mp hy).1),
          le_trans (Set.mem_Ioc.mp hy).2 hs1⟩
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
    (hx.mono fun x hx => hy.mono fun y hy => Set.mk_mem_prod hx hy)

set_option maxHeartbeats 800000 in
-- the proof elaborates in about 15 s, above the default limit; O'Keefe's original used the same
-- value
/-- **The coupling for fixed `(n, M, K, R)`** (O'Keefe's `expectedTourLength_finite_bound`, for a
table that satisfies the certificate inequality (9.1) without spurs): with `μ = M h²`, the
probability that a Poisson number of mean `M μ` lies in `[n, R]` times `E L_n` is at most the
expected length of the serpentine walk through `M` independent strips of `K` gaps, `(K g + C)/h`
for the strip paths plus the right-end deviations and `4`, plus the tour bound `4 √R + 4` times
the probability of a strip with at least `K` points. -/
theorem expectedTourLength_finite_bound (Q : SpurProblem) (hcost : IsEdgeBound Q.G Q.cost)
    (V : Q.State → ℝ) (g : ℝ)
    (hcert : ∀ s, ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny,
      Q.G.pGap a * Q.G.pHeight b * Q.bestValue V s.1 s.2 a b ≤ V s + g) :
    ∃ C : ℝ, ∀ (M K n R : ℕ), 0 < M → Q.w - 1 ≤ K → n ≤ R →
      (∑ r ∈ Finset.Icc n R, BHHBounds.Upper.poissonProb ((M : ℝ) * ((M : ℝ) * Q.G.h ^ 2)) r) *
          BHHBounds.expectedTourLength n ≤
        ((K : ℝ) * g + C) / Q.G.h +
        3 * (M : ℝ) * (Real.sqrt (((K : ℝ) / (M * Q.G.h ^ 2) - 1) ^ 2 +
          (K : ℝ) / (M * Q.G.h ^ 2) ^ 2) + ((Q.w : ℝ) - 1) / (M * Q.G.h ^ 2)) + 4 +
        (4 * Real.sqrt (R : ℝ) + 4) * (M : ℝ) *
          ∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb ((M : ℝ) * Q.G.h ^ 2) j := by
  classical
  obtain ⟨C, hstrip⟩ := WP_U3.stripPath_expected_le Q hcost V g hcert
  refine ⟨C, fun M K n R hMpos hK hnR => ?_⟩
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hw := Q.w_pos
  have hh := Q.G.h_pos
  have hMR_pos : (0 : ℝ) < ((M' + 1 : ℕ) : ℝ) := by exact_mod_cast hMpos
  set μ : ℝ := ((M' + 1 : ℕ) : ℝ) * Q.G.h ^ 2 with hμ_def
  have hμ_pos : 0 < μ := mul_pos hMR_pos (pow_pos hh 2)
  obtain ⟨len, hlen_meas, hlen_nn, hlen_path, hlen_int, hlen_bound⟩ := hstrip K hK
  let P_M : Measure (Fin (M' + 1) → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) :=
    Measure.pi fun _ : Fin (M' + 1) => stripMeasure Q.G K
  have : IsProbabilityMeasure P_M := by
    dsimp only [P_M]
    infer_instance
  let serpBound (ω : Fin (M' + 1) → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) : ℝ :=
    (∑ s : Fin (M' + 1), len (ω s)) / (((M' + 1 : ℕ) : ℝ) * Q.G.h) +
    3 * (∑ s : Fin (M' + 1), endDev Q.G (M' + 1) Q.w (ω s)) + 4
  have hae_M := ae_strips Q.G (M' + 1) K
  have hserp_nonneg : ∀ᵐ ω ∂P_M, 0 ≤ serpBound ω := by
    filter_upwards [hae_M] with ω hω
    dsimp only [serpBound]
    have h1 : 0 ≤ (∑ s : Fin (M' + 1), len (ω s)) / (((M' + 1 : ℕ) : ℝ) * Q.G.h) :=
      div_nonneg (Finset.sum_nonneg fun s _ => hlen_nn _) (by positivity)
    have h2 : 0 ≤ 3 * (∑ s : Fin (M' + 1), endDev Q.G (M' + 1) Q.w (ω s)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ =>
        endDev_nonneg Q.G hMpos hw (ω s) (hω s).1)
    linarith
  have hdev := integral_endDev_le Q.G hMpos (K := K) hw (by omega)
  have hlen_comp_int : ∀ s : Fin (M' + 1), Integrable (fun ω => len (ω s)) P_M := fun s =>
    (measurePreserving_eval (fun _ : Fin (M' + 1) => stripMeasure Q.G K)
        s).integrable_comp_of_integrable
      hlen_int
  have hdev_comp_int : ∀ s : Fin (M' + 1),
      Integrable (fun ω => endDev Q.G (M' + 1) Q.w (ω s)) P_M := fun s =>
    (measurePreserving_eval (fun _ : Fin (M' + 1) => stripMeasure Q.G K)
        s).integrable_comp_of_integrable
      hdev.1
  let f1 : (Fin (M' + 1) → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) → ℝ :=
    fun ω => (∑ s : Fin (M' + 1), len (ω s)) / (((M' + 1 : ℕ) : ℝ) * Q.G.h)
  let f2 : (Fin (M' + 1) → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) → ℝ :=
    fun ω => 3 * (∑ s : Fin (M' + 1), endDev Q.G (M' + 1) Q.w (ω s))
  have hf1 : Integrable f1 P_M :=
    (integrable_finsetSum _ fun s _ => hlen_comp_int s).div_const _
  have hf2 : Integrable f2 P_M :=
    (integrable_finsetSum _ fun s _ => hdev_comp_int s).const_mul 3
  have hserp_int : Integrable serpBound P_M := (hf1.add hf2).add (integrable_const 4)
  have hserp_exp_le : ∫ ω, serpBound ω ∂P_M ≤
      ((K : ℝ) * g + C) / Q.G.h +
      3 * ((M' + 1 : ℕ) : ℝ) * (Real.sqrt (((K : ℝ) / μ - 1) ^ 2 + (K : ℝ) / μ ^ 2) +
        ((Q.w : ℝ) - 1) / μ) + 4 := by
    have hsplit : ∫ ω, serpBound ω ∂P_M =
        (∑ s : Fin (M' + 1), ∫ ω, len (ω s) ∂P_M) / (((M' + 1 : ℕ) : ℝ) * Q.G.h) +
        3 * (∑ s : Fin (M' + 1), ∫ ω, endDev Q.G (M' + 1) Q.w (ω s) ∂P_M) + 4 := by
      have h1 : ∫ ω, serpBound ω ∂P_M = (∫ ω, (f1 ω + f2 ω) ∂P_M) + ∫ _, (4 : ℝ) ∂P_M :=
        integral_add (hf1.add hf2) (integrable_const 4)
      have h2 : ∫ ω, (f1 ω + f2 ω) ∂P_M = (∫ ω, f1 ω ∂P_M) + ∫ ω, f2 ω ∂P_M :=
        integral_add hf1 hf2
      have h3 : ∫ ω, f1 ω ∂P_M =
          (∑ s : Fin (M' + 1), ∫ ω, len (ω s) ∂P_M) / (((M' + 1 : ℕ) : ℝ) * Q.G.h) := by
        dsimp only [f1]
        rw [integral_div, integral_finsetSum _ (fun s _ => hlen_comp_int s)]
      have h4 : ∫ ω, f2 ω ∂P_M =
          3 * ∑ s : Fin (M' + 1), ∫ ω, endDev Q.G (M' + 1) Q.w (ω s) ∂P_M := by
        dsimp only [f2]
        rw [integral_const_mul, integral_finsetSum _ (fun s _ => hdev_comp_int s)]
      have h5 : ∫ _, (4 : ℝ) ∂P_M = 4 := by
        rw [integral_const, probReal_univ, one_smul]
      rw [h1, h2, h3, h4, h5]
    rw [hsplit]
    have hlen_s : ∀ s : Fin (M' + 1), ∫ ω, len (ω s) ∂P_M ≤ (K : ℝ) * g + C := fun s => by
      have hm := measurePreserving_eval (fun _ : Fin (M' + 1) => stripMeasure Q.G K) s
      have haesm : AEStronglyMeasurable len (Measure.map (Function.eval s) P_M) := by
        rw [hm.map_eq]
        exact hlen_int.aestronglyMeasurable
      have hmap := integral_map (μ := P_M) hm.measurable.aemeasurable haesm
      rw [hm.map_eq] at hmap
      rw [← hmap]
      exact hlen_bound
    have hdev_s : ∀ s : Fin (M' + 1), ∫ ω, endDev Q.G (M' + 1) Q.w (ω s) ∂P_M ≤
        Real.sqrt (((K : ℝ) / μ - 1) ^ 2 + (K : ℝ) / μ ^ 2) + ((Q.w : ℝ) - 1) / μ := fun s => by
      have hm := measurePreserving_eval (fun _ : Fin (M' + 1) => stripMeasure Q.G K) s
      have haesm : AEStronglyMeasurable (endDev Q.G (M' + 1) Q.w (K := K))
          (Measure.map (Function.eval s) P_M) := by
        rw [hm.map_eq]
        exact hdev.1.aestronglyMeasurable
      have hmap := integral_map (μ := P_M) hm.measurable.aemeasurable haesm
      rw [hm.map_eq] at hmap
      rw [← hmap]
      exact hdev.2
    have hsum1 : (∑ s : Fin (M' + 1), ∫ ω, len (ω s) ∂P_M) / (((M' + 1 : ℕ) : ℝ) * Q.G.h) ≤
        ((K : ℝ) * g + C) / Q.G.h := by
      have h1 : ∑ s : Fin (M' + 1), ∫ ω, len (ω s) ∂P_M ≤
          ((M' + 1 : ℕ) : ℝ) * ((K : ℝ) * g + C) := by
        calc ∑ s : Fin (M' + 1), ∫ ω, len (ω s) ∂P_M
            ≤ ∑ _ : Fin (M' + 1), ((K : ℝ) * g + C) := Finset.sum_le_sum fun s _ => hlen_s s
          _ = ((M' + 1 : ℕ) : ℝ) * ((K : ℝ) * g + C) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (∑ s : Fin (M' + 1), ∫ ω, len (ω s) ∂P_M) / (((M' + 1 : ℕ) : ℝ) * Q.G.h)
          ≤ (((M' + 1 : ℕ) : ℝ) * ((K : ℝ) * g + C)) / (((M' + 1 : ℕ) : ℝ) * Q.G.h) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = ((K : ℝ) * g + C) / Q.G.h := mul_div_mul_left _ _ (ne_of_gt hMR_pos)
    have hsum2 : 3 * ∑ s : Fin (M' + 1), ∫ ω, endDev Q.G (M' + 1) Q.w (ω s) ∂P_M ≤
        3 * ((M' + 1 : ℕ) : ℝ) * (Real.sqrt (((K : ℝ) / μ - 1) ^ 2 + (K : ℝ) / μ ^ 2) +
          ((Q.w : ℝ) - 1) / μ) := by
      have h2 : ∑ s : Fin (M' + 1), ∫ ω, endDev Q.G (M' + 1) Q.w (ω s) ∂P_M ≤
          ((M' + 1 : ℕ) : ℝ) * (Real.sqrt (((K : ℝ) / μ - 1) ^ 2 + (K : ℝ) / μ ^ 2) +
            ((Q.w : ℝ) - 1) / μ) := by
        calc ∑ s : Fin (M' + 1), ∫ ω, endDev Q.G (M' + 1) Q.w (ω s) ∂P_M
            ≤ ∑ _ : Fin (M' + 1), (Real.sqrt (((K : ℝ) / μ - 1) ^ 2 + (K : ℝ) / μ ^ 2) +
                ((Q.w : ℝ) - 1) / μ) := Finset.sum_le_sum fun s _ => hdev_s s
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
    linarith
  -- Step 1: in `ℝ≥0∞`
  have hlhs_enn : ENNReal.ofReal ((∑ r ∈ Finset.Icc n R,
        BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r) * BHHBounds.expectedTourLength n) ≤
      ∑ r ∈ Finset.Icc n R,
          ENNReal.ofReal (BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r) *
        ∫⁻ x : Fin r → ℝ × ℝ,
            ENNReal.ofReal (BHHBounds.tourLength x) ∂(BHHBounds.unitSquarePi r) := by
    have hmono_sum : (∑ r ∈ Finset.Icc n R,
          BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r) * BHHBounds.expectedTourLength n ≤
        ∑ r ∈ Finset.Icc n R, BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r *
          BHHBounds.expectedTourLength r := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r hr =>
        mul_le_mul_of_nonneg_left (BHHBounds.Upper.expectedTourLength_mono
          (Finset.mem_Icc.mp hr).1) (BHHBounds.Upper.poissonProb_nonneg (by positivity) r)
    refine (ENNReal.ofReal_le_ofReal hmono_sum).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun r => BHHBounds.Upper.poissonProb
        (((M' + 1 : ℕ) : ℝ) * μ) r * BHHBounds.expectedTourLength r)
      (fun r _ => mul_nonneg (BHHBounds.Upper.poissonProb_nonneg (by positivity) r)
        (integral_nonneg fun x => BHHBounds.tourLength_nonneg x))]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [ENNReal.ofReal_mul (BHHBounds.Upper.poissonProb_nonneg (by positivity) r)]
    dsimp only [BHHBounds.expectedTourLength]
    rw [ofReal_integral_eq_lintegral_ofReal (BHHBounds.Upper.tourLength_integrable r)
      (ae_of_all _ fun x => BHHBounds.tourLength_nonneg x)]
  -- Step 2: good and bad assignments
  let goodK (r : ℕ) : Finset (Fin (M' + 1) → Fin K) :=
    Finset.univ.filter fun kf : Fin (M' + 1) → Fin K => ∑ s : Fin (M' + 1), (kf s).val = r
  let evK (kf : Fin (M' + 1) → Fin K) :
      Set (Fin (M' + 1) → (Fin K → ℝ) × (Fin (K + 1) → ℝ)) :=
    Set.pi Set.univ fun s : Fin (M' + 1) => arrEvent Q.G (M' + 1) K (kf s).val
  have hsplit_r : ∀ r ∈ Finset.Icc n R,
      ENNReal.ofReal (BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r) *
        ∫⁻ x : Fin r → ℝ × ℝ, ENNReal.ofReal (BHHBounds.tourLength x) ∂(BHHBounds.unitSquarePi r) ≤
      (∑ kf ∈ goodK r, ∫⁻ ω in evK kf, ENNReal.ofReal (serpBound ω) ∂P_M) +
      ENNReal.ofReal ((4 * Real.sqrt (R : ℝ) + 4) *
        BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r *
        (((Finset.univ.filter fun a : Fin r → Fin (M' + 1) =>
          ∃ s : Fin (M' + 1), K ≤ BHHBounds.Upper.hist a s).card : ℝ) /
            ((M' + 1 : ℕ) : ℝ) ^ r)) := by
    intro r hr
    rw [BHHBounds.Upper.unitSquarePi_eq_sum_assignments hMpos r, lintegral_finsetSum_measure]
    let goodA := Finset.univ.filter fun a : Fin r → Fin (M' + 1) =>
      ∀ s : Fin (M' + 1), BHHBounds.Upper.hist a s < K
    let badA := Finset.univ.filter fun a : Fin r → Fin (M' + 1) =>
      ∃ s : Fin (M' + 1), K ≤ BHHBounds.Upper.hist a s
    have hpartA : (Finset.univ : Finset (Fin r → Fin (M' + 1))) = goodA ∪ badA := by
      ext a
      simp only [goodA, badA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        true_iff]
      by_cases h : ∀ s : Fin (M' + 1), BHHBounds.Upper.hist a s < K
      · exact Or.inl h
      · push Not at h
        exact Or.inr h
    have hdisjA : Disjoint goodA badA := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      obtain ⟨s, hs⟩ := (Finset.mem_filter.mp h2).2
      have := (Finset.mem_filter.mp h1).2 s
      omega
    conv_lhs => rw [hpartA, Finset.sum_union hdisjA, mul_add]
    refine add_le_add ?_ ?_
    · -- good assignments, grouped by their histograms
      have hgroup : ∑ a ∈ goodA, ∫⁻ x : Fin r → ℝ × ℝ, ENNReal.ofReal (BHHBounds.tourLength x)
            ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure (M' + 1) (a i)) =
          ∑ kf ∈ goodK r, ∑ a ∈ Finset.univ.filter (fun a : Fin r → Fin (M' + 1) =>
              BHHBounds.Upper.hist a = fun s => (kf s).val),
            ∫⁻ x : Fin r → ℝ × ℝ, ENNReal.ofReal (BHHBounds.tourLength x)
              ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure (M' + 1) (a i)) := by
        rw [← Finset.sum_biUnion]
        · congr 1
          ext a
          simp only [goodA, goodK, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · intro ha
            exact ⟨fun s => ⟨BHHBounds.Upper.hist a s, ha s⟩, BHHBounds.Upper.sum_hist a, rfl⟩
          · rintro ⟨kf, _, hkf⟩ s
            rw [congrFun hkf s]
            exact (kf s).isLt
        · intro kf1 _ kf2 _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro a h1 h2
          apply hne
          funext s
          apply Fin.ext
          exact congrFun ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) s
      rw [hgroup, Finset.mul_sum]
      refine Finset.sum_le_sum fun kf hkf => ?_
      have hr_kf : ∑ s : Fin (M' + 1), (kf s).val = r := (Finset.mem_filter.mp hkf).2
      let e : (Σ s : Fin (M' + 1), Fin (kf s).val) ≃ Fin r :=
        Fintype.equivFinOfCardEq (by
          rw [Fintype.card_sigma]
          simp only [Fintype.card_fin]
          exact hr_kf)
      have hhist := multiStrip_hist_sum Q.G hMpos K r (fun s => (kf s).val) (fun s => (kf s).isLt)
        hr_kf e (fun x => ENNReal.ofReal (BHHBounds.tourLength x))
        (ENNReal.measurable_ofReal.comp (BHHBounds.continuous_tourLength r).measurable)
        (fun σ x => by rw [BHHBounds.Upper.tourLength_perm])
      rw [hhist]
      refine setLIntegral_mono_ae' (MeasurableSet.univ_pi fun s =>
        measurableSet_arrEvent Q.G (M' + 1) K (kf s).val) ?_
      filter_upwards [hae_M] with ω hω _
      refine ENNReal.ofReal_le_ofReal ?_
      let P : Fin (M' + 1) → List ℕ := fun s => (hlen_path (ω s)).choose
      have hPspec : ∀ s, ∃ hne : P s ≠ [],
          (P s).Perm (List.range (K + 1)) ∧ (P s).head hne = 0 ∧
          K + 1 - Q.w ≤ (P s).getLast hne ∧
          BHHBounds.Upper.listPathLen ((P s).map (stripPoint (ω s))) ≤ len (ω s) := fun s =>
        (hlen_path (ω s)).choose_spec
      have h1 := serpentine_tourLength_le Q.G (fun s => (kf s).val) (fun s => (kf s).isLt) e ω P
        (fun s => (hPspec s).choose_spec.1)
      have h2 := serpentine_cycleLen_le Q.G hw ω (fun s => (hω s).1) (fun s => (hω s).2) P
        (fun s => (hPspec s).choose)
        (fun s => (hPspec s).choose_spec.2.1)
        (fun s => (hPspec s).choose_spec.2.2.1)
        (fun s => getLast_le_of_perm _ (hPspec s).choose_spec.1)
        len (fun s => (hPspec s).choose_spec.2.2.2)
      exact h1.trans h2
    · -- bad assignments: the tour bound `4 √r + 4` and their number
      have hrR : (r : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).2
      have hsqrt_le : 4 * Real.sqrt (r : ℝ) + 4 ≤ 4 * Real.sqrt (R : ℝ) + 4 := by
        have := Real.sqrt_le_sqrt hrR
        linarith
      have ha_le : ∀ a : Fin r → Fin (M' + 1),
          ∫⁻ x : Fin r → ℝ × ℝ, ENNReal.ofReal (BHHBounds.tourLength x)
            ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure (M' + 1) (a i)) ≤
          ENNReal.ofReal (4 * Real.sqrt (R : ℝ) + 4) * (((M' + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ r := by
        intro a
        have hae_sq : ∀ᵐ x ∂(Measure.pi fun i : Fin r =>
            BHHBounds.Upper.stripBoxMeasure (M' + 1) (a i)),
            ∀ i : Fin r, x i ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
          refine ae_all_iff.mpr fun i => ?_
          have hnull : (Measure.pi fun j : Fin r => BHHBounds.Upper.stripBoxMeasure (M' + 1) (a j))
              {x : Fin r → ℝ × ℝ | x i ∉ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1} = 0 := by
            let t : Fin r → Set (ℝ × ℝ) := fun j =>
              if j = i then (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)ᶜ else Set.univ
            have heq : {x : Fin r → ℝ × ℝ | x i ∉ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1} =
                Set.pi Set.univ t := by
              ext x
              simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, t]
              constructor
              · intro hx j
                split_ifs with h
                · subst h
                  exact hx
                · trivial
              · intro hx
                simpa using hx i
            rw [heq, Measure.pi_pi]
            refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
            simp only [t, ↓reduceIte]
            exact ae_iff.mp (ae_mem_stripBoxMeasure hMpos (a i))
          exact ae_iff.mpr hnull
        calc ∫⁻ x, ENNReal.ofReal (BHHBounds.tourLength x)
              ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure (M' + 1) (a i))
            ≤ ∫⁻ _, ENNReal.ofReal (4 * Real.sqrt (R : ℝ) + 4)
                ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure (M' + 1) (a i)) :=
              lintegral_mono_ae (hae_sq.mono fun x hx =>
                ENNReal.ofReal_le_ofReal ((BHHBounds.tourLength_unitSquare_le x hx).trans hsqrt_le))
          _ = ENNReal.ofReal (4 * Real.sqrt (R : ℝ) + 4) *
                (Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure (M' + 1) (a i))
                  Set.univ := lintegral_const _
          _ = ENNReal.ofReal (4 * Real.sqrt (R : ℝ) + 4) * (((M' + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ r := by
              congr 1
              rw [← Set.pi_univ, Measure.pi_pi]
              simp [BHHBounds.Upper.stripBoxMeasure_univ hMpos]
      calc ENNReal.ofReal (BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r) *
            ∑ a ∈ badA, ∫⁻ x, ENNReal.ofReal (BHHBounds.tourLength x)
              ∂(Measure.pi fun i : Fin r => BHHBounds.Upper.stripBoxMeasure (M' + 1) (a i))
          ≤ ENNReal.ofReal (BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r) *
            ∑ _ ∈ badA, (ENNReal.ofReal (4 * Real.sqrt (R : ℝ) + 4) *
              (((M' + 1 : ℕ) : ℝ≥0∞)⁻¹) ^ r) := by
            gcongr
            exact ha_le _
        _ = ENNReal.ofReal ((4 * Real.sqrt (R : ℝ) + 4) *
              BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r *
              ((badA.card : ℝ) / ((M' + 1 : ℕ) : ℝ) ^ r)) := by
            have h4R_nn : 0 ≤ 4 * Real.sqrt (R : ℝ) + 4 := by
              linarith [Real.sqrt_nonneg (R : ℝ)]
            have hinv_nn : 0 ≤ (((M' + 1 : ℕ) : ℝ))⁻¹ := inv_nonneg.mpr (le_of_lt hMR_pos)
            have hcard_nn : 0 ≤ (badA.card : ℝ) := Nat.cast_nonneg _
            have hpp_nn : 0 ≤ BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r :=
              BHHBounds.Upper.poissonProb_nonneg (mul_nonneg (le_of_lt hMR_pos)
                (le_of_lt hμ_pos)) r
            rw [Finset.sum_const, nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast (M' + 1), ← ENNReal.ofReal_inv_of_pos hMR_pos,
                ← ENNReal.ofReal_pow hinv_nn, ← ENNReal.ofReal_natCast badA.card,
                ← ENNReal.ofReal_mul h4R_nn, ← ENNReal.ofReal_mul hcard_nn,
                ← ENNReal.ofReal_mul hpp_nn]
            congr 1
            rw [inv_pow, div_eq_mul_inv]
            ring
  -- Step 3: sum over `r`
  have hgood_sum : ∑ r ∈ Finset.Icc n R, ∑ kf ∈ goodK r,
        ∫⁻ ω in evK kf, ENNReal.ofReal (serpBound ω) ∂P_M ≤
      ENNReal.ofReal (∫ ω, serpBound ω ∂P_M) := by
    let allGood : Finset (Fin (M' + 1) → Fin K) := (Finset.Icc n R).biUnion goodK
    have hbiU : ∑ r ∈ Finset.Icc n R, ∑ kf ∈ goodK r,
          ∫⁻ ω in evK kf, ENNReal.ofReal (serpBound ω) ∂P_M =
        ∑ kf ∈ allGood, ∫⁻ ω in evK kf, ENNReal.ofReal (serpBound ω) ∂P_M := by
      symm
      refine Finset.sum_biUnion fun r1 _ r2 _ hne => ?_
      rw [Function.onFun, Finset.disjoint_left]
      intro kf h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hbiU]
    have hdisj_ev : (allGood : Set (Fin (M' + 1) → Fin K)).PairwiseDisjoint evK := by
      intro kf1 _ kf2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      have hex : ∃ s : Fin (M' + 1), kf1 s ≠ kf2 s := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨s, hs⟩ := hex
      exact Set.disjoint_left.mp (arrEvent_disjoint Q.G (M' + 1) K (Fin.val_ne_of_ne hs))
        (h1 s (Set.mem_univ s)) (h2 s (Set.mem_univ s))
    rw [← lintegral_biUnion_finset hdisj_ev (fun kf _ => MeasurableSet.univ_pi fun s =>
      measurableSet_arrEvent Q.G (M' + 1) K (kf s).val)]
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
    exact (ofReal_integral_eq_lintegral_ofReal hserp_int hserp_nonneg).symm
  have hbad_sum : ∑ r ∈ Finset.Icc n R,
        ENNReal.ofReal ((4 * Real.sqrt (R : ℝ) + 4) *
          BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r *
          (((Finset.univ.filter fun a : Fin r → Fin (M' + 1) =>
            ∃ s : Fin (M' + 1), K ≤ BHHBounds.Upper.hist a s).card : ℝ) /
              ((M' + 1 : ℕ) : ℝ) ^ r)) ≤
      ENNReal.ofReal ((4 * Real.sqrt (R : ℝ) + 4) * ((M' + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb μ j) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => by
      have := BHHBounds.Upper.poissonProb_nonneg
        (by positivity : 0 ≤ ((M' + 1 : ℕ) : ℝ) * μ) r
      positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfact : ∑ r ∈ Finset.Icc n R, (4 * Real.sqrt (R : ℝ) + 4) *
          BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r *
          (((Finset.univ.filter fun a : Fin r → Fin (M' + 1) =>
            ∃ s : Fin (M' + 1), K ≤ BHHBounds.Upper.hist a s).card : ℝ) /
              ((M' + 1 : ℕ) : ℝ) ^ r) =
        (4 * Real.sqrt (R : ℝ) + 4) * ∑ r ∈ Finset.Icc n R,
          BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r *
          (((Finset.univ.filter fun a : Fin r → Fin (M' + 1) =>
            ∃ s : Fin (M' + 1), K ≤ BHHBounds.Upper.hist a s).card : ℝ) /
              ((M' + 1 : ℕ) : ℝ) ^ r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [hfact, mul_assoc]
    exact mul_le_mul_of_nonneg_left (BHHBounds.Upper.bad_assignments_poisson_sum_le hMpos
      (le_of_lt hμ_pos) K n R) (by positivity)
  -- Combine
  have hint_nn : 0 ≤ ∫ ω, serpBound ω ∂P_M := integral_nonneg_of_ae hserp_nonneg
  have hbad_nn : 0 ≤ (4 * Real.sqrt (R : ℝ) + 4) * ((M' + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb μ j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      BHHBounds.Upper.poissonProb_nonneg (le_of_lt hμ_pos) j)
  have htot_enn : ENNReal.ofReal ((∑ r ∈ Finset.Icc n R,
        BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r) * BHHBounds.expectedTourLength n) ≤
      ENNReal.ofReal (∫ ω, serpBound ω ∂P_M +
        (4 * Real.sqrt (R : ℝ) + 4) * ((M' + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb μ j) := by
    rw [ENNReal.ofReal_add hint_nn hbad_nn]
    calc ENNReal.ofReal ((∑ r ∈ Finset.Icc n R,
          BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r) * BHHBounds.expectedTourLength n)
        ≤ ∑ r ∈ Finset.Icc n R,
            ENNReal.ofReal (BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r) *
            ∫⁻ x : Fin r → ℝ × ℝ, ENNReal.ofReal (BHHBounds.tourLength x)
              ∂(BHHBounds.unitSquarePi r) := hlhs_enn
      _ ≤ ∑ r ∈ Finset.Icc n R,
            ((∑ kf ∈ goodK r, ∫⁻ ω in evK kf, ENNReal.ofReal (serpBound ω) ∂P_M) +
              ENNReal.ofReal ((4 * Real.sqrt (R : ℝ) + 4) *
                BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r *
                (((Finset.univ.filter fun a : Fin r → Fin (M' + 1) =>
                  ∃ s : Fin (M' + 1), K ≤ BHHBounds.Upper.hist a s).card : ℝ) /
                    ((M' + 1 : ℕ) : ℝ) ^ r))) := Finset.sum_le_sum hsplit_r
      _ = (∑ r ∈ Finset.Icc n R, ∑ kf ∈ goodK r,
            ∫⁻ ω in evK kf, ENNReal.ofReal (serpBound ω) ∂P_M) +
          ∑ r ∈ Finset.Icc n R, ENNReal.ofReal ((4 * Real.sqrt (R : ℝ) + 4) *
            BHHBounds.Upper.poissonProb (((M' + 1 : ℕ) : ℝ) * μ) r *
            (((Finset.univ.filter fun a : Fin r → Fin (M' + 1) =>
              ∃ s : Fin (M' + 1), K ≤ BHHBounds.Upper.hist a s).card : ℝ) /
                ((M' + 1 : ℕ) : ℝ) ^ r)) := Finset.sum_add_distrib
      _ ≤ ENNReal.ofReal (∫ ω, serpBound ω ∂P_M) +
          ENNReal.ofReal ((4 * Real.sqrt (R : ℝ) + 4) * ((M' + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.Icc K R, BHHBounds.Upper.poissonProb μ j) :=
          add_le_add hgood_sum hbad_sum
  have htot_real := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hint_nn hbad_nn)).mp htot_enn
  linarith [hserp_exp_le]

end

end WP_U4

end TSPConstant
