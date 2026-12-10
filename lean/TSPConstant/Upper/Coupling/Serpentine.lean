/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.

`flatten_finRange_length`, `flatten_finRange_getElem` and `serpentine_tourLength_le` are copied,
and `serpentine_cycleLen_le`, `integral_endDev_le` adapted, from D. O'Keefe, BHHBounds version
2.0.0 (repository https://github.com/devinokeefe/travelling-salesman-constant-bounds, commit
a05881d), file BHHBounds/Upper/PoissonCoupling.lean, Sections 1 and 2 (`stripEndX_abs_dev_le`,
`flatten_finRange_length`, `flatten_finRange_getElem`, `serpentine_tourLength_le`,
`serpentine_cycleLen_le_bound`). Copyright (c) 2026 Devin O'Keefe. Released under the MIT license;
the license text is in the file LICENSE-OKeefe at the root of this Lean project. Changes: the
strip points `stripUnitPt (M' + 1) s E Y`, `stripArrPts`, the layout `4 + m` and the strip height
`11/5` are replaced by `unitPt G (M' + 1) s`, `arrPts` and `K` of `Upper/Superposition` and the
height `h` of `G`; the names `tourLength`, `cycleLen`, `serpentineConcat`,
`tourLength_le_cycleLen_of_inj` are qualified; the right end of a strip path is one of the last
`w` vertices (WP-U3's `stripPath_expected_le`) in place of the vertex `4 + m`, so the deviation
`|stripEndX - 1|` is replaced by `endDev`, which adds the span of the last `w` vertices, and the
bound of its mean uses the variance of a sum of gaps (Mathlib's `variance_sum_pi`) and WP-U1's
`lintegral_ofReal_sqrt_le` in place of O'Keefe's `integral_pi_sum_sq` and
`integral_sqrt_le_sqrt_of_le`; the heights lie in `[0, h)`; the scaling of the path lengths is the
lemma `listPathLen_map_unitPt`; the proof of `serpentine_cycleLen_le` keeps O'Keefe's steps (path
lengths, jumps between neighbouring strips, closing edge) with these changes; docstrings and line
breaks are new.
-/
import TSPConstant.Upper.Superposition

/-!
# The serpentine walk through the strips

Owned by WP-U4 (BLUEPRINT.md Section 4.3), Sections 1 and 2 of O'Keefe's `PoissonCoupling`
generalised: the paths of the `M` strips (Proposition 9.16(i) without spurs, WP-U3's
`stripPath_expected_le`), carried to the unit square and traversed in serpentine order, give a
closed walk through all arrivals of all strips, the counterpart of the closed walk of Section 9.8
(paper:3813-3851) in O'Keefe's fixed-n coupling. All declarations are in the namespace
`TSPConstant.WP_U4`.

* `moments_sum_gaps`, `variance_gapLaw`: mean `K/h` and second moment `(K/h)² + K/h²` of the
  sum of `K` gaps.
* `endDev`, `abs_sub_one_le_endDev`, `integral_endDev_le`: the deviation of the right end of a
  strip path (one of the last `w` vertices) from the right side of the unit square, and its mean
  `≤ √((K/μ - 1)² + K/μ²) + (w - 1)/μ` with `μ = M h²`.
* `serpentine_tourLength_le`: the shortest tour through the arrivals is at most the length of the
  serpentine walk.
* `serpentine_cycleLen_le`: the serpentine walk is at most `(∑ len)/(M h) + 3 ∑ endDev + 4`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant

namespace WP_U4

noncomputable section

open BHHBounds (Pt euclidDist)
open WP_U3 (stripMeasure stripPoint extR)

/-! ## The right end of a strip -/

theorem ae_gapLaw_nonneg (G : StripGrid) : ∀ᵐ x ∂G.gapLaw, x ∈ Ici (0 : ℝ) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  exact ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Ici).mpr (WP_U1.gapLaw_Ici_zero G))

theorem cond_gapLaw_Ici_zero (G : StripGrid) : cond G.gapLaw (Ici 0) = G.gapLaw := by
  rw [ProbabilityTheory.cond, WP_U1.gapLaw_Ici_zero, inv_one, one_smul]
  exact Measure.restrict_eq_self_of_ae_mem (ae_gapLaw_nonneg G)

/-- The variance of a gap is `1/h²`. -/
theorem variance_gapLaw (G : StripGrid) : Var[id; G.gapLaw] = 1 / G.h ^ 2 := by
  have h := (WP_U1.moments_Ici G (le_refl (0 : ℝ))).2.2
  rw [cond_gapLaw_Ici_zero] at h
  rw [variance_eq_integral measurable_id.aemeasurable]
  exact h

/-- The sum of `K` independent gaps has the mean `K/h` and the second moment `(K/h)² + K/h²`. -/
theorem moments_sum_gaps (G : StripGrid) (K : ℕ) :
    Integrable (fun g : Fin K → ℝ => ∑ l, g l) (Measure.pi fun _ => G.gapLaw) ∧
    ∫ g, ∑ l, g l ∂(Measure.pi fun _ : Fin K => G.gapLaw) = K / G.h ∧
    Integrable (fun g : Fin K → ℝ => (∑ l, g l) ^ 2) (Measure.pi fun _ => G.gapLaw) ∧
    ∫ g, (∑ l, g l) ^ 2 ∂(Measure.pi fun _ : Fin K => G.gapLaw) = (K / G.h) ^ 2 + K / G.h ^ 2 := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  set Sf : (Fin K → ℝ) → ℝ := ∑ l, fun ω => id (ω l) with hSf_def
  have hSf : ∀ ω, Sf ω = ∑ l, ω l := fun ω => by simp [Sf]
  have hν := WP_U1.memLp_id_gapLaw G
  have hSmem : MemLp Sf 2 (Measure.pi fun _ : Fin K => G.gapLaw) :=
    memLp_finsetSum' Finset.univ (f := fun l (ω : Fin K → ℝ) => id (ω l))
      (fun l _ => hν.comp_measurePreserving (measurePreserving_eval _ l))
  have hvarS : Var[Sf; Measure.pi fun _ : Fin K => G.gapLaw] = K * (1 / G.h ^ 2) := by
    rw [variance_sum_pi (X := fun _ => id) (fun _ => hν)]
    simp [variance_gapLaw]
  have hint : ∀ l, Integrable (fun ω : Fin K → ℝ => ω l) (Measure.pi fun _ => G.gapLaw) :=
    fun l => integrable_eval (WP_U2.integrable_id_expMeasure G.h_pos)
  have hS : Integrable (fun g : Fin K → ℝ => ∑ l, g l) (Measure.pi fun _ => G.gapLaw) :=
    integrable_finsetSum _ fun l _ => hint l
  have hES : ∫ ω, ∑ l, ω l ∂(Measure.pi fun _ : Fin K => G.gapLaw) = K / G.h := by
    rw [integral_finsetSum _ fun l _ => hint l]
    have hmean : ∀ l : Fin K, ∫ g : Fin K → ℝ, g l ∂(Measure.pi fun _ => G.gapLaw) = 1 / G.h :=
      fun l => by
        rw [integral_eval]
        exact WP_U2.integral_id_expMeasure G.h_pos
    simp_rw [hmean]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hES' : ∫ ω, Sf ω ∂(Measure.pi fun _ : Fin K => G.gapLaw) = K / G.h := by
    simp_rw [hSf]
    exact hES
  have h := variance_eq_sub hSmem
  rw [hvarS, hES'] at h
  have h' : ∫ ω, (Sf ^ 2) ω ∂(Measure.pi fun _ : Fin K => G.gapLaw) =
      ∫ ω, (∑ l, ω l) ^ 2 ∂(Measure.pi fun _ : Fin K => G.gapLaw) :=
    integral_congr_ae (ae_of_all _ fun ω => by simp [hSf])
  refine ⟨hS, hES, ?_, ?_⟩
  · have h2 := hSmem.integrable_sq
    simpa [hSf] using h2
  · rw [← h']
    rw [mul_one_div] at h
    linarith

/-- The deviation of the right end of a strip path from the right side of the unit square: the
deviation of the vertex `K` and the span of the last `w` vertices, in units of the unit square. -/
def endDev (G : StripGrid) (M w : ℕ) {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) : ℝ :=
  |(stripPoint p K).1 / (M * G.h) - 1| +
    ((stripPoint p K).1 - (stripPoint p (K + 1 - w)).1) / (M * G.h)

theorem measurable_endDev (G : StripGrid) (M w K : ℕ) : Measurable (endDev G M w (K := K)) := by
  have h1 := (WP_U3.continuous_stripPoint (K := K) K).fst
  have h2 := (WP_U3.continuous_stripPoint (K := K) (K + 1 - w)).fst
  unfold endDev
  exact (by fun_prop : Continuous fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) =>
    |(stripPoint p K).1 / (M * G.h) - 1| +
      ((stripPoint p K).1 - (stripPoint p (K + 1 - w)).1) / (M * G.h)).measurable

theorem endDev_nonneg (G : StripGrid) {M : ℕ} (hM : 0 < M) {w : ℕ} (hw : 1 ≤ w) {K : ℕ}
    (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) (hg : ∀ l, 0 ≤ p.1 l) : 0 ≤ endDev G M w p := by
  have hT : (0 : ℝ) < M * G.h := mul_pos (by exact_mod_cast hM) G.h_pos
  have hmono := WP_U3.monotone_stripPoint_fst p hg (show K + 1 - w ≤ K by omega)
  unfold endDev
  have : 0 ≤ ((stripPoint p K).1 - (stripPoint p (K + 1 - w)).1) / (M * G.h) :=
    div_nonneg (by simp only at hmono; linarith) hT.le
  positivity

/-- The right end of the path (one of the last `w` vertices) deviates by at most `endDev` from the
right side. -/
theorem abs_sub_one_le_endDev (G : StripGrid) {M : ℕ} (hM : 0 < M) (w : ℕ) {K : ℕ}
    (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) (hg : ∀ l, 0 ≤ p.1 l) {j : ℕ} (hj1 : K + 1 - w ≤ j)
    (hj2 : j ≤ K) : |(stripPoint p j).1 / (M * G.h) - 1| ≤ endDev G M w p := by
  have hT : (0 : ℝ) < M * G.h := mul_pos (by exact_mod_cast hM) G.h_pos
  have hmono := WP_U3.monotone_stripPoint_fst p hg
  have h1 : (stripPoint p (K + 1 - w)).1 ≤ (stripPoint p j).1 := hmono hj1
  have h2 : (stripPoint p j).1 ≤ (stripPoint p K).1 := hmono hj2
  unfold endDev
  have hsplit : (stripPoint p j).1 / (M * G.h) - 1 =
      ((stripPoint p K).1 / (M * G.h) - 1) - ((stripPoint p K).1 - (stripPoint p j).1) / (M *
          G.h) := by
    field_simp
    ring
  have h3 : ((stripPoint p K).1 - (stripPoint p j).1) / (M * G.h) ≤
      ((stripPoint p K).1 - (stripPoint p (K + 1 - w)).1) / (M * G.h) :=
    div_le_div_of_nonneg_right (by linarith) hT.le
  have h4 : 0 ≤ ((stripPoint p K).1 - (stripPoint p j).1) / (M * G.h) :=
    div_nonneg (by linarith) hT.le
  rw [hsplit]
  calc |((stripPoint p K).1 / (M * G.h) - 1) - ((stripPoint p K).1 - (stripPoint p j).1) / (M *
      G.h)|
      ≤ |(stripPoint p K).1 / (M * G.h) - 1| +
          |((stripPoint p K).1 - (stripPoint p j).1) / (M * G.h)| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h4]; linarith

/-- The mean of `endDev` (O'Keefe's `stripEndX_abs_dev_le`, with the window term): at most
`√((K/μ - 1)² + K/μ²) + (w - 1)/μ` for `μ = M h²`. -/
theorem integral_endDev_le (G : StripGrid) {M : ℕ} (hM : 0 < M) {w K : ℕ} (hw : 1 ≤ w)
    (hK : w ≤ K + 1) :
    Integrable (endDev G M w (K := K)) (stripMeasure G K) ∧
    ∫ p, endDev G M w p ∂(stripMeasure G K) ≤
      Real.sqrt (((K : ℝ) / (M * G.h ^ 2) - 1) ^ 2 + (K : ℝ) / (M * G.h ^ 2) ^ 2) +
        ((w : ℝ) - 1) / (M * G.h ^ 2) := by
  have hh := G.h_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hT : (0 : ℝ) < M * G.h := mul_pos hMr hh
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  obtain ⟨hS, hES, hS2, hES2⟩ := moments_sum_gaps G K
  have hXK : ∀ p : (Fin K → ℝ) × (Fin (K + 1) → ℝ), (stripPoint p K).1 = ∑ l, p.1 l := by
    intro p
    rw [stripPoint_fst_eq p le_rfl]
  -- the deviation of the vertex `K`
  set Z : (Fin K → ℝ) → ℝ := fun g => (∑ l, g l) / (M * G.h) - 1 with hZ
  have hZsq_int : Integrable (fun g => Z g ^ 2) (Measure.pi fun _ : Fin K => G.gapLaw) := by
    have : (fun g => Z g ^ 2) = fun g : Fin K → ℝ =>
        (∑ l, g l) ^ 2 / (M * G.h) ^ 2 - 2 / (M * G.h) * (∑ l, g l) + 1 := by
      funext g
      simp only [hZ]
      field_simp
      ring
    rw [this]
    exact ((hS2.div_const _).sub (hS.const_mul _)).add (integrable_const _)
  have hZsq : ∫ g, Z g ^ 2 ∂(Measure.pi fun _ : Fin K => G.gapLaw) =
      ((K : ℝ) / (M * G.h ^ 2) - 1) ^ 2 + (K : ℝ) / (M * G.h ^ 2) ^ 2 := by
    have : (fun g => Z g ^ 2) = fun g : Fin K → ℝ =>
        (∑ l, g l) ^ 2 / (M * G.h) ^ 2 - 2 / (M * G.h) * (∑ l, g l) + 1 := by
      funext g
      simp only [hZ]
      field_simp
      ring
    have hB : Integrable (fun g : Fin K → ℝ => (∑ l, g l) ^ 2 / (M * G.h) ^ 2)
        (Measure.pi fun _ => G.gapLaw) := hS2.div_const _
    have hC : Integrable (fun g : Fin K → ℝ => 2 / (M * G.h) * (∑ l, g l))
        (Measure.pi fun _ => G.gapLaw) := hS.const_mul _
    have hA : Integrable (fun g : Fin K → ℝ =>
        (∑ l, g l) ^ 2 / (M * G.h) ^ 2 - 2 / (M * G.h) * (∑ l, g l))
        (Measure.pi fun _ => G.gapLaw) := hB.sub hC
    rw [this, integral_add hA (integrable_const _), integral_sub hB hC, integral_div,
      integral_const_mul, hES2, hES, integral_const, probReal_univ, one_smul]
    field_simp
    ring
  have hpos : 0 < ((K : ℝ) / (M * G.h ^ 2) - 1) ^ 2 + (K : ℝ) / (M * G.h ^ 2) ^ 2 := by
    rcases Nat.eq_zero_or_pos K with hK0 | hK0
    · subst hK0
      norm_num
    · have : (0 : ℝ) < (K : ℝ) / (M * G.h ^ 2) ^ 2 := by
        have : (0 : ℝ) < K := by exact_mod_cast hK0
        positivity
      positivity
  have hlin := WP_U1.lintegral_ofReal_sqrt_le (Measure.pi fun _ : Fin K => G.gapLaw)
    (fun g => Z g ^ 2) (fun g => sq_nonneg _) hZsq_int hpos (le_of_eq hZsq)
  simp_rw [Real.sqrt_sq_eq_abs] at hlin
  have hZm : Measurable Z := by
    simp only [hZ]
    fun_prop
  have hZabs_int : Integrable (fun g => |Z g|) (Measure.pi fun _ : Fin K => G.gapLaw) :=
    ((hS.div_const _).sub (integrable_const 1)).abs
  have hZabs : ∫ g, |Z g| ∂(Measure.pi fun _ : Fin K => G.gapLaw) ≤
      Real.sqrt (((K : ℝ) / (M * G.h ^ 2) - 1) ^ 2 + (K : ℝ) / (M * G.h ^ 2) ^ 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun g => abs_nonneg _)
      hZm.abs.aestronglyMeasurable]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans ?_
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  -- the window span
  obtain ⟨hWi, hWe⟩ := WP_U3.integral_window_span G (K := K) hw hK
  have hDev : endDev G M w (K := K) = fun p => |Z p.1| +
      ((stripPoint p K).1 - (stripPoint p (K + 1 - w)).1) / (M * G.h) := by
    funext p
    unfold endDev
    rw [hXK p]
  have hint1 : Integrable (fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) => |Z p.1|) (stripMeasure G K) :=
    hZabs_int.comp_fst _
  have hint2 : Integrable (fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) =>
      ((stripPoint p K).1 - (stripPoint p (K + 1 - w)).1) / (M * G.h)) (stripMeasure G K) :=
    hWi.div_const _
  refine ⟨by rw [hDev]; exact hint1.add hint2, ?_⟩
  rw [hDev, integral_add hint1 hint2, integral_div, hWe]
  have h1 : ∫ p, |Z p.1| ∂(stripMeasure G K) = ∫ g, |Z g| ∂(Measure.pi fun _ : Fin K => G.gapLaw) :=
    WP_U1.integral_fst_of_isProb _ _ (fun g => |Z g|) hZabs_int.aestronglyMeasurable
  rw [h1]
  have h2 : ((w : ℝ) - 1) / G.h / (M * G.h) = ((w : ℝ) - 1) / (M * G.h ^ 2) := by
    field_simp
  linarith

/-! ## The serpentine tour through the strips -/

/-- Length of a flattened list of `M` equal-length blocks of length `B`. -/
theorem flatten_finRange_length {α : Type*} {M B : ℕ} (L : Fin M → List α)
    (hL : ∀ s, (L s).length = B) :
    ((List.finRange M).map L).flatten.length = M * B := by
  rw [List.length_flatten, List.map_map]
  have heq : (List.finRange M).map (List.length ∘ L) = List.replicate M B := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [hL]
  rw [heq, List.sum_replicate, smul_eq_mul]

/-- Block indexing into a flattened list of `M` equal-length blocks of length `B`. -/
theorem flatten_finRange_getElem {α : Type*} :
    ∀ {M B : ℕ} (L : Fin M → List α) (hL : ∀ s, (L s).length = B)
      (s : Fin M) (u : ℕ) (hu : u < B),
      (((List.finRange M).map L).flatten)[s.val * B + u]'(by
          rw [flatten_finRange_length L hL]
          have hs : s.val + 1 ≤ M := s.isLt
          calc s.val * B + u < s.val * B + B := Nat.add_lt_add_left hu _
            _ = (s.val + 1) * B := by ring
            _ ≤ M * B := Nat.mul_le_mul_right B hs) = (L s)[u]'(by rw [hL s]; exact hu)
  | 0, _, _, _, s, _, _ => Fin.elim0 s
  | M' + 1, B, L, hL, s, u, hu => by
    have hsplit : ((List.finRange (M' + 1)).map L).flatten =
        ((List.finRange M').map fun j => L j.castSucc).flatten ++ L (Fin.last M') := by
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.map_map]
      rfl
    have hpref_len : (((List.finRange M').map fun j => L j.castSucc).flatten).length = M' * B :=
      flatten_finRange_length (fun j => L j.castSucc) (fun j => hL j.castSucc)
    refine Fin.lastCases ?_ (fun s' => ?_) s
    · -- `s = Fin.last M'`
      have hge : (((List.finRange M').map fun j => L j.castSucc).flatten).length ≤ (Fin.last M').val
          * B + u := by
        rw [hpref_len]; simp
      simp_rw [hsplit]
      rw [List.getElem_append_right hge]
      congr 1
      rw [hpref_len]; simp
    · -- `s = s'.castSucc`
      have hlt : s'.castSucc.val * B + u < (((List.finRange M').map fun j => L
          j.castSucc).flatten).length := by
        rw [hpref_len]; simp only [Fin.val_castSucc]
        have hs : s'.val + 1 ≤ M' := s'.isLt
        calc s'.val * B + u < s'.val * B + B := Nat.add_lt_add_left hu _
          _ = (s'.val + 1) * B := by ring
          _ ≤ M' * B := Nat.mul_le_mul_right B hs
      simp_rw [hsplit]
      rw [List.getElem_append_left hlt]
      exact flatten_finRange_getElem (fun j => L j.castSucc) (fun j => hL j.castSucc) s' u hu

/-- If each strip `s` has a path `P s` through its vertices `0, ..., K`, the serpentine
concatenation of the paths, carried to the unit square, is at least as long as the shortest tour
through the arrivals of all strips with `k s < K` arrivals each (O'Keefe's
`serpentine_tourLength_le`). -/
theorem serpentine_tourLength_le (G : StripGrid) {M' K r : ℕ}
    (k : Fin (M' + 1) → ℕ) (hk : ∀ s, k s < K)
    (e : (Σ s : Fin (M' + 1), Fin (k s)) ≃ Fin r)
    (ω : Fin (M' + 1) → (Fin K → ℝ) × (Fin (K + 1) → ℝ))
    (P : Fin (M' + 1) → List ℕ)
    (hP : ∀ s, (P s).Perm (List.range (K + 1))) :
    BHHBounds.tourLength (fun i : Fin r =>
      arrPts G (M' + 1) (e.symm i).1 (k (e.symm i).1) (ω (e.symm i).1) (e.symm i).2) ≤
    BHHBounds.Upper.cycleLen (BHHBounds.Upper.serpentineConcat fun s : Fin (M' + 1) =>
      (P s).map (unitPt G (M' + 1) s (ω s))) := by
  classical
  let B : ℕ := K + 1
  let Q (s : Fin (M' + 1)) : List (ℝ × ℝ) := (P s).map (unitPt G (M' + 1) s (ω s))
  let seg (s : Fin (M' + 1)) : List (ℝ × ℝ) := if s.val % 2 = 0 then Q s else (Q s).reverse
  have hPlen : ∀ s, (P s).length = B := fun s => by
    rw [(hP s).length_eq, List.length_range]
  have hQlen : ∀ s, (Q s).length = B := fun s => by simp [Q, hPlen s]
  have hseg_len : ∀ s, (seg s).length = B := fun s => by
    dsimp only [seg]; split_ifs <;> simp [hQlen s]
  have hserp_eq : BHHBounds.Upper.serpentineConcat Q = ((List.finRange (M' + 1)).map seg).flatten :=
      rfl
  have hLlen : (BHHBounds.Upper.serpentineConcat Q).length = (M' + 1) * B := by
    rw [hserp_eq]; exact flatten_finRange_length seg hseg_len
  -- For each `s` and `j : Fin (k s)`, `j.val + 1 ∈ P s` so `idxOf (j.val + 1) < B`
  have hmem : ∀ (s : Fin (M' + 1)) (j : Fin (k s)), j.val + 1 ∈ P s := fun s j => by
    rw [(hP s).mem_iff, List.mem_range]
    have := hk s; have := j.isLt; omega
  have hidx_lt : ∀ (s : Fin (M' + 1)) (j : Fin (k s)), (P s).idxOf (j.val + 1) < B := fun s j => by
    rw [← hPlen s]; exact List.idxOf_lt_length_iff.mpr (hmem s j)
  let uOf (s : Fin (M' + 1)) (j : Fin (k s)) : ℕ :=
    if s.val % 2 = 0 then (P s).idxOf (j.val + 1) else B - 1 - (P s).idxOf (j.val + 1)
  have hu_lt : ∀ (s : Fin (M' + 1)) (j : Fin (k s)), uOf s j < B := fun s j => by
    have hlt := hidx_lt s j
    dsimp only [uOf]; split_ifs <;> omega
  let f : Fin r → Fin (BHHBounds.Upper.serpentineConcat Q).length := fun i =>
    let p := e.symm i
    ⟨p.1.val * B + uOf p.1 p.2, by
      rw [hLlen]
      have hs : p.1.val + 1 ≤ M' + 1 := p.1.isLt
      calc p.1.val * B + uOf p.1 p.2 < p.1.val * B + B := Nat.add_lt_add_left (hu_lt p.1 p.2) _
        _ = (p.1.val + 1) * B := by ring
        _ ≤ (M' + 1) * B := Nat.mul_le_mul_right B hs⟩
  have hf_inj : Function.Injective f := by
    intro i1 i2 h12
    have hv := congrArg Fin.val h12
    dsimp only [f] at hv
    have hBpos : 0 < B := by dsimp only [B]; omega
    have h1u := hu_lt (e.symm i1).1 (e.symm i1).2
    have h2u := hu_lt (e.symm i2).1 (e.symm i2).2
    have hs_eq : (e.symm i1).1 = (e.symm i2).1 := by
      apply Fin.ext
      have hdiv1 : ((e.symm i1).1.val * B + uOf (e.symm i1).1 (e.symm i1).2) / B = (e.symm
          i1).1.val := by
        rw [mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h1u, add_zero]
      have hdiv2 : ((e.symm i2).1.val * B + uOf (e.symm i2).1 (e.symm i2).2) / B = (e.symm
          i2).1.val := by
        rw [mul_comm _ B, Nat.mul_add_div hBpos, Nat.div_eq_of_lt h2u, add_zero]
      rw [← hdiv1, hv, hdiv2]
    apply e.symm.injective
    generalize hp1 : e.symm i1 = p1 at hs_eq hv ⊢
    generalize hp2 : e.symm i2 = p2 at hs_eq hv ⊢
    cases p1 with
    | mk s1 j1 =>
      cases p2 with
      | mk s2 j2 =>
        dsimp only at hs_eq hv
        subst hs_eq
        have hu_eq : uOf s1 j1 = uOf s1 j2 := by omega
        congr 1
        have hidx_eq : (P s1).idxOf (j1.val + 1) = (P s1).idxOf (j2.val + 1) := by
          have h1 := hidx_lt s1 j1; have h2 := hidx_lt s1 j2
          dsimp only [uOf] at hu_eq
          split_ifs at hu_eq <;> omega
        have hg1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem s1 j1))
        have hg2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem s1 j2))
        have hval_eq : j1.val + 1 = j2.val + 1 := by
          rw [← hg1, ← hg2]
          congr 1
        exact Fin.ext (by omega)
  have hf_val : ∀ i : Fin r, (BHHBounds.Upper.serpentineConcat Q)[f i] =
      arrPts G (M' + 1) (e.symm i).1 (k (e.symm i).1) (ω (e.symm i).1) (e.symm i).2 := by
    intro i
    let s := (e.symm i).1
    let j := (e.symm i).2
    have hget := flatten_finRange_getElem seg hseg_len s (uOf s j) (hu_lt s j)
    change (BHHBounds.Upper.serpentineConcat Q)[s.val * B + uOf s j]'(f i).isLt = _
    simp_rw [hserp_eq]
    rw [hget]
    dsimp only [seg, uOf, Q]
    have hidx := hidx_lt s j
    have hPget : (P s)[(P s).idxOf (j.val + 1)]'(by rw [hPlen s]; exact hidx) = j.val + 1 :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmem s j))
    split_ifs with hev
    · simp only [List.getElem_map, hPget]; rfl
    · rw [List.getElem_reverse]
      simp only [List.getElem_map]
      have hsub : ((P s).map (unitPt G (M' + 1) s (ω s))).length - 1 -
          (B - 1 - (P s).idxOf (j.val + 1)) = (P s).idxOf (j.val + 1) := by
        rw [List.length_map, hPlen s]; omega
      simp_rw [hsub, hPget]; rfl
  exact BHHBounds.Upper.tourLength_le_cycleLen_of_inj _ (BHHBounds.Upper.serpentineConcat Q) f
      hf_inj hf_val

theorem euclidDist_unitPt (G : StripGrid) {M : ℕ} (hM : 0 < M) (s : Fin M) {K : ℕ}
    (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) (a b : ℕ) :
    euclidDist (unitPt G M s p a) (unitPt G M s p b) =
      euclidDist (stripPoint p a) (stripPoint p b) / (M * G.h) := by
  have hT : (0 : ℝ) < M * G.h := mul_pos (by exact_mod_cast hM) G.h_pos
  have hsq : BHHBounds.sqDist (unitPt G M s p a) (unitPt G M s p b) =
      BHHBounds.sqDist (stripPoint p a) (stripPoint p b) / (M * G.h) ^ 2 := by
    unfold BHHBounds.sqDist unitPt
    have hh := G.h_pos.ne'
    have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    field_simp
    ring
  unfold euclidDist
  rw [hsq, Real.sqrt_div (BHHBounds.sqDist_nonneg _ _), Real.sqrt_sq hT.le]

theorem listPathLen_map_unitPt (G : StripGrid) {M : ℕ} (hM : 0 < M) (s : Fin M) {K : ℕ}
    (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) :
    ∀ l : List ℕ, BHHBounds.Upper.listPathLen (l.map (unitPt G M s p)) =
      BHHBounds.Upper.listPathLen (l.map (stripPoint p)) / (M * G.h)
  | [] => by simp [BHHBounds.Upper.listPathLen]
  | [_] => by simp [BHHBounds.Upper.listPathLen]
  | a :: b :: rest => by
    simp only [List.map_cons, BHHBounds.Upper.listPathLen] at *
    have ih := listPathLen_map_unitPt G hM s p (b :: rest)
    simp only [List.map_cons] at ih
    rw [ih, euclidDist_unitPt G hM s p, add_div]

/-- The heights of all vertices of strip `s` lie in `[s/M, (s+1)/M]` of the unit square. -/
theorem unitPt_snd_mem (G : StripGrid) {M : ℕ} (hM : 0 < M) (s : Fin M) {K : ℕ}
    (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) (hY : ∀ j, p.2 j ∈ Ico 0 G.h) (j : ℕ) :
    (s : ℝ) / M ≤ (unitPt G M s p j).2 ∧ (unitPt G M s p j).2 ≤ ((s : ℝ) + 1) / M := by
  have hh := G.h_pos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hy : 0 ≤ extR p.2 j ∧ extR p.2 j ≤ G.h := by
    unfold extR
    split_ifs with hj
    · exact ⟨(hY _).1, (hY _).2.le⟩
    · exact ⟨le_rfl, hh.le⟩
  have h0 : 0 ≤ extR p.2 j / G.h := div_nonneg hy.1 hh.le
  have h1 : extR p.2 j / G.h ≤ 1 := (div_le_one hh).mpr hy.2
  unfold unitPt
  change (s : ℝ) / M ≤ ((s : ℝ) + extR p.2 j / G.h) / M ∧ ((s : ℝ) + extR p.2 j / G.h) / M ≤ _
  constructor <;> exact div_le_div_of_nonneg_right (by linarith) hMr.le

/-- The length of the serpentine walk through the strips (O'Keefe's `serpentine_cycleLen_le_bound`,
with the right end of each path among the last `w` vertices): at most the sum of the path lengths
divided by `M h`, three times the sum of the right-end deviations, and `4`. -/
theorem serpentine_cycleLen_le (G : StripGrid) {M' K w : ℕ} (hw : 1 ≤ w)
    (ω : Fin (M' + 1) → (Fin K → ℝ) × (Fin (K + 1) → ℝ))
    (hg : ∀ s l, 0 ≤ (ω s).1 l) (hY : ∀ s j, (ω s).2 j ∈ Ico 0 G.h)
    (P : Fin (M' + 1) → List ℕ) (hne : ∀ s, P s ≠ [])
    (hhead : ∀ s, (P s).head (hne s) = 0)
    (hlast1 : ∀ s, K + 1 - w ≤ (P s).getLast (hne s)) (hlast2 : ∀ s, (P s).getLast (hne s) ≤ K)
    (len : ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) → ℝ)
    (hlen : ∀ s, BHHBounds.Upper.listPathLen ((P s).map (stripPoint (ω s))) ≤ len (ω s)) :
    BHHBounds.Upper.cycleLen (BHHBounds.Upper.serpentineConcat fun s : Fin (M' + 1) =>
        (P s).map (unitPt G (M' + 1) s (ω s))) ≤
      (∑ s, len (ω s)) / ((M' + 1 : ℕ) * G.h) + 3 * (∑ s, endDev G (M' + 1) w (ω s)) + 4 := by
  have hMpos : 0 < M' + 1 := Nat.succ_pos M'
  have hMr : (0 : ℝ) < ((M' + 1 : ℕ) : ℝ) := by exact_mod_cast hMpos
  have hT : (0 : ℝ) < ((M' + 1 : ℕ) : ℝ) * G.h := mul_pos hMr G.h_pos
  let Q (s : Fin (M' + 1)) : List Pt := (P s).map (unitPt G (M' + 1) s (ω s))
  have hQne : ∀ s, Q s ≠ [] := fun s => by simpa [Q] using hne s
  rw [BHHBounds.Upper.cycleLen_serpentine Q hQne]
  have hdev0 : ∀ s, 0 ≤ endDev G (M' + 1) w (ω s) := fun s => endDev_nonneg G hMpos hw (ω s) (hg s)
  -- the strip paths
  have hpath_sum : ∑ s : Fin (M' + 1), BHHBounds.Upper.listPathLen (Q s) ≤
      (∑ s : Fin (M' + 1), len (ω s)) / (((M' + 1 : ℕ) : ℝ) * G.h) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun s _ => ?_
    change BHHBounds.Upper.listPathLen ((P s).map (unitPt G (M' + 1) s (ω s))) ≤ _
    rw [listPathLen_map_unitPt G hMpos s (ω s) (P s)]
    exact div_le_div_of_nonneg_right (hlen s) hT.le
  have hQhead : ∀ s : Fin (M' + 1), (Q s).head (hQne s) = unitPt G (M' + 1) s (ω s) 0 := fun s => by
    simp only [Q]
    rw [List.head_map, hhead s]
  have hQlast : ∀ s : Fin (M' + 1), (Q s).getLast (hQne s) =
      unitPt G (M' + 1) s (ω s) ((P s).getLast (hne s)) := fun s => by
    simp only [Q]
    rw [List.getLast_map]
  have hhead_x : ∀ s : Fin (M' + 1), (unitPt G (M' + 1) s (ω s) 0).1 = 0 := fun s => by
    simp [unitPt, WP_U3.stripPoint_zero]
  have hlast_x : ∀ s : Fin (M' + 1),
      |(unitPt G (M' + 1) s (ω s) ((P s).getLast (hne s))).1 - 1| ≤ endDev G (M' + 1) w (ω s) := fun
          s =>
    abs_sub_one_le_endDev G hMpos w (ω s) (hg s) (hlast1 s) (hlast2 s)
  have hy := fun s j => unitPt_snd_mem G hMpos s (ω s) (hY s) j
  -- the jumps between neighbouring strips
  have hjump_le : ∀ s : Fin M',
      (if s.val % 2 = 0 then
          euclidDist ((Q s.castSucc).getLast (hQne _)) ((Q s.succ).getLast (hQne _))
        else
          euclidDist ((Q s.castSucc).head (hQne _)) ((Q s.succ).head (hQne _))) ≤
      endDev G (M' + 1) w (ω s.castSucc) + endDev G (M' + 1) w (ω s.succ) + 2 / ((M' + 1 : ℕ) :
          ℝ) := by
    intro s
    have hsucc_val : ((s.succ : Fin (M' + 1)).val : ℝ) = ((s.castSucc : Fin (M' + 1)).val : ℝ) +
        1 := by
      simp
    have hydiff : ∀ j j' : ℕ, |(unitPt G (M' + 1) s.castSucc (ω s.castSucc) j).2 -
        (unitPt G (M' + 1) s.succ (ω s.succ) j').2| ≤ 2 / ((M' + 1 : ℕ) : ℝ) := by
      intro j j'
      have h1 := hy s.castSucc j
      have h2 := hy s.succ j'
      rw [hsucc_val] at h2
      rw [abs_le]
      have e1 : ((s.castSucc : Fin (M' + 1)).val : ℝ) / ((M' + 1 : ℕ) : ℝ) - (((s.castSucc : Fin (M'
          + 1)).val : ℝ) + 1 + 1) / ((M' + 1 : ℕ) : ℝ) =
          -(2 / ((M' + 1 : ℕ) : ℝ)) := by
        field_simp
        ring
      have e2 : (((s.castSucc : Fin (M' + 1)).val : ℝ) + 1) / ((M' + 1 : ℕ) : ℝ) - (((s.castSucc :
          Fin (M' + 1)).val : ℝ) + 1) / ((M' + 1 : ℕ) : ℝ)
          = 0 := sub_self _
      have h2pos : 0 ≤ 2 / ((M' + 1 : ℕ) : ℝ) := by positivity
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    split_ifs
    · rw [hQlast, hQlast]
      have hl1 := BHHBounds.euclidDist_le_l1
        (unitPt G (M' + 1) s.castSucc (ω s.castSucc) ((P s.castSucc).getLast (hne _)))
        (unitPt G (M' + 1) s.succ (ω s.succ) ((P s.succ).getLast (hne _)))
      have hd1 := hlast_x s.castSucc
      have hd2 := hlast_x s.succ
      have hdx : |(unitPt G (M' + 1) s.castSucc (ω s.castSucc) ((P s.castSucc).getLast (hne _))).1 -
          (unitPt G (M' + 1) s.succ (ω s.succ) ((P s.succ).getLast (hne _))).1| ≤
          endDev G (M' + 1) w (ω s.castSucc) + endDev G (M' + 1) w (ω s.succ) := by
        have := abs_sub_le (unitPt G (M' + 1) s.castSucc (ω s.castSucc) ((P s.castSucc).getLast (hne
            _))).1
          1 (unitPt G (M' + 1) s.succ (ω s.succ) ((P s.succ).getLast (hne _))).1
        rw [abs_sub_comm 1] at this
        linarith
      linarith [hydiff ((P s.castSucc).getLast (hne _)) ((P s.succ).getLast (hne _))]
    · rw [hQhead, hQhead]
      have hl1 := BHHBounds.euclidDist_le_l1 (unitPt G (M' + 1) s.castSucc (ω s.castSucc) 0)
        (unitPt G (M' + 1) s.succ (ω s.succ) 0)
      rw [hhead_x, hhead_x, sub_self, abs_zero, zero_add] at hl1
      linarith [hydiff 0 0, hdev0 s.castSucc, hdev0 s.succ]
  have hsum_jumps : (∑ s : Fin M',
      if s.val % 2 = 0 then
        euclidDist ((Q s.castSucc).getLast (hQne _)) ((Q s.succ).getLast (hQne _))
      else
        euclidDist ((Q s.castSucc).head (hQne _)) ((Q s.succ).head (hQne _))) ≤
      2 * (∑ s : Fin (M' + 1), endDev G (M' + 1) w (ω s)) + 2 := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M'))) fun s _ => hjump_le s
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    have hcs : ∑ s : Fin M', endDev G (M' + 1) w (ω s.castSucc) ≤ ∑ s : Fin (M' + 1),
        endDev G (M' + 1) w (ω s) := by
      rw [Fin.sum_univ_castSucc (f := fun s : Fin (M' + 1) => endDev G (M' + 1) w (ω s))]
      linarith [hdev0 (Fin.last M')]
    have hsc : ∑ s : Fin M', endDev G (M' + 1) w (ω s.succ) ≤ ∑ s : Fin (M' + 1),
        endDev G (M' + 1) w (ω s) := by
      rw [Fin.sum_univ_succ (f := fun s : Fin (M' + 1) => endDev G (M' + 1) w (ω s))]
      linarith [hdev0 0]
    have h2m : (M' : ℝ) * (2 / ((M' + 1 : ℕ) : ℝ)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hMr]
      have hM_eq : ((M' + 1 : ℕ) : ℝ) = (M' : ℝ) + 1 := by push_cast; ring
      linarith
    linarith
  -- the closing edge
  have hclose : euclidDist (if M' % 2 = 0 then (Q (Fin.last M')).getLast (hQne _)
      else (Q (Fin.last M')).head (hQne _)) ((Q 0).head (hQne 0)) ≤
      (∑ s : Fin (M' + 1), endDev G (M' + 1) w (ω s)) + 2 := by
    have hlast_term : endDev G (M' + 1) w (ω (Fin.last M')) ≤ ∑ s : Fin (M' + 1),
        endDev G (M' + 1) w (ω s) :=
      Finset.single_le_sum (f := fun s : Fin (M' + 1) => endDev G (M' + 1) w (ω s))
        (fun s _ => hdev0 s) (Finset.mem_univ (Fin.last M'))
    have hsum0 : 0 ≤ ∑ s : Fin (M' + 1),
        endDev G (M' + 1) w (ω s) := Finset.sum_nonneg fun s _ => hdev0 s
    have hunit : ∀ (s : Fin (M' + 1)) (j : ℕ), 0 ≤ (unitPt G (M' + 1) s (ω s) j).2 ∧
        (unitPt G (M' + 1) s (ω s) j).2 ≤ 1 := by
      intro s j
      have h := hy s j
      refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hMr.le) h.1, le_trans h.2 ?_⟩
      rw [div_le_one hMr]
      exact_mod_cast s.isLt
    rw [hQhead 0]
    split_ifs
    · rw [hQlast]
      have hl1 := BHHBounds.euclidDist_le_l1
        (unitPt G (M' + 1) (Fin.last M') (ω (Fin.last M')) ((P (Fin.last M')).getLast (hne _)))
        (unitPt G (M' + 1) 0 (ω 0) 0)
      rw [hhead_x, sub_zero] at hl1
      have hx := hlast_x (Fin.last M')
      have hx' : |(unitPt G (M' + 1) (Fin.last M') (ω (Fin.last M'))
          ((P (Fin.last M')).getLast (hne _))).1| ≤ endDev G (M' + 1) w (ω (Fin.last M')) + 1 := by
        have := abs_add_le ((unitPt G (M' + 1) (Fin.last M') (ω (Fin.last M'))
          ((P (Fin.last M')).getLast (hne _))).1 - 1) 1
        simp only [sub_add_cancel, abs_one] at this
        linarith
      have h1 := hunit (Fin.last M') ((P (Fin.last M')).getLast (hne _))
      have h2 := hunit 0 0
      have hyd : |(unitPt G (M' + 1) (Fin.last M') (ω (Fin.last M'))
          ((P (Fin.last M')).getLast (hne _))).2 - (unitPt G (M' + 1) 0 (ω 0) 0).2| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · rw [hQhead]
      have hl1 := BHHBounds.euclidDist_le_l1 (unitPt G (M' + 1) (Fin.last M') (ω (Fin.last M')) 0)
        (unitPt G (M' + 1) 0 (ω 0) 0)
      rw [hhead_x, hhead_x, sub_self, abs_zero, zero_add] at hl1
      have h1 := hunit (Fin.last M') 0
      have h2 := hunit 0 0
      have hyd : |(unitPt G (M' + 1) (Fin.last M') (ω (Fin.last M')) 0).2 - (unitPt G (M' + 1) 0 (ω
          0) 0).2| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  linarith

end

end WP_U4

end TSPConstant
